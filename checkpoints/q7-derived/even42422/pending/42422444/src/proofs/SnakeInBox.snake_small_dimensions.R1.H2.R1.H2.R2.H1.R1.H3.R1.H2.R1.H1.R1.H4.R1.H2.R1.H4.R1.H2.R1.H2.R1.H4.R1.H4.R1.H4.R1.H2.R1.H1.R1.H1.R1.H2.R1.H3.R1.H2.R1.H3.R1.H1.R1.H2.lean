import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1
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
private def s36752 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3391789) (lf 7748524314949199642662) (lf 90117)) (node (lf 34637770711055) (lf 8043555121041219354652) (lf 34637770711055) (lf 34637770711055)) (node (lf 128107668906181) (lf 9298239990318203011150) (lf 128107668906181) (lf 128107668906181)) (node (lf 15369543845) (lf 108863597101106) (lf 15369543845) (lf 15369543845))) (node (node (lf 927837191354310790) (lf 3424597) (lf 1126034055449444462) (lf 927837191354310790)) (node (lf 16443154611) (lf 9150566932148176764958) (lf 16443154611) (lf 16443154611)) (node (lf 16174948559) (lf 17249026170) (lf 16174948559) (lf 16174948559)) (node (lf 16443662515) (lf 6567788564747913576460) (lf 16443662515) (lf 16443662515))) (node (node (lf 102265185861787) (lf 702640709056036880) (lf 102265185861787) (lf 102265185861787)) (node (lf 138001394393243) (lf 7600878309163263246382) (lf 138001394393243) (lf 138001394393243)) (node (lf 16577650887) (lf 1157540563961659428) (lf 16577650887) (lf 16577650887)) (node (lf 136905775554793) (lf 9076545759876487626766) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1026919682362613892) (lf 1117012562409111587) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 1548449) (lf 9372026953419035902006) (lf 1548449) (lf 1548449)) (node (lf 16980353229) (lf 1157559260223012968) (lf 16980353229) (lf 16980353229)) (node (lf 2105597) (lf 9002902905366661087258) (lf 2105597) (lf 2105597)))) (node (node (node (lf 13221798021) (lf 3391797) (lf 882803390882021426) (lf 13221798021)) (node (lf 3288703017) (lf 9297996768450533867548) (lf 3288703017) (lf 3288703017)) (node (lf 1486246156383649802) (lf 9372062999808240975958) (lf 1486246156383649802) (lf 1486246156383649802)) (node (lf 136905372803303) (lf 13288456262) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 12147957893) (lf 3309923) (lf 12147957893) (lf 12147957893)) (node (lf 12416639155) (lf 8855256902879259574312) (lf 12416639155) (lf 12416639155)) (node (lf 133605361377491) (lf 1157552656979132428) (lf 133605361377491) (lf 133605361377491)) (node (lf 139104664576213) (lf 7748515293456293724172) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 121508719730843) (lf 918820090991108124) (lf 121508719730843) (lf 121508719730843)) (node (lf 8389107765) (lf 9371900848231422787630) (lf 8389107765) (lf 8389107765)) (node (lf 14564368585) (lf 1157552658723962918) (lf 14564368585) (lf 14564368585)) (node (lf 68727732002875) (lf 9224263827654508593166) (lf 68727732002875) (lf 68727732002875))) (node (node (lf 819750800968704134) (lf 8043492064049366286352) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 46734412128261) (lf 9371900854828492554298) (lf 46734412128261) (lf 46734412128261)) (node (lf 17114587355) (lf 115458116829196) (lf 17114587355) (lf 17114587355)) (node (lf 3449251) (lf 9224470999834437779482) (lf 3449251) (lf 3449251)))) (node (node (node (lf 42333143965709) (lf 3547567) (lf 9002902928456405270596) (lf 42333143965709)) (node (lf 8855234388183685070992) (lf 8043537107742221467678) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 1695823) (lf 9396297740) (lf 1695823) (lf 1695823)) (node (lf 16980517069) (lf 135256305746036) (lf 16980517069) (lf 16980517069))) (node (node (lf 14429659271) (lf 3539313) (lf 14429659271) (lf 14429659271)) (node (lf 1515577) (lf 8043699242826365239336) (lf 1515577) (lf 1515577)) (node (lf 14564368595) (lf 945833995731091470) (lf 14564368595) (lf 14564368595)) (node (lf 66528440148023) (lf 1044912086746726412) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 14966579343) (lf 963877534184423468) (lf 14966579343) (lf 14966579343)) (node (lf 8523341883) (lf 9371864822732938641460) (lf 8523341883) (lf 8523341883)) (node (lf 8255135771) (lf 1157540566109143108) (lf 8255135771) (lf 8255135771)) (node (lf 1144052860663513274) (lf 8560027925209495666714) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 128104984289445) (lf 8043483061248158040088) (lf 128104984289445) (lf 128104984289445)) (node (lf 1630279) (lf 9371864833728054919240) (lf 1630279) (lf 1630279)) (node (lf 106390194915959185433296928) (lf 135249460641806) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3408153) (lf 9224173767756588924964) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1171471) (lf 3195211) (lf 9002956972751445442630) (lf 1171471)) (node (lf 1482805) (lf 9150422816960100646942) (lf 1482805) (lf 1482805)) (node (lf 114363102445710) (lf 17248583748) (lf 114363102445710) (lf 114363102445710)) (node (lf 69826438324271) (lf 6567734521552385032204) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1777817) (lf 3219847) (lf 1777817) (lf 1777817)) (node (lf 12416622745) (lf 9150566937645734903848) (lf 12416622745) (lf 12416622745)) (node (lf 65426781003847) (lf 1157552657918656538) (lf 65426781003847) (lf 65426781003847)) (node (lf 140204310323415) (lf 6567779558648170446862) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 10773132750418941878306) (lf 1117002666804314147) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 17114325151) (lf 8043708257722201391158) (lf 17114325151) (lf 17114325151)) (node (lf 6241869901) (lf 1157560357452955718) (lf 6241869901) (lf 6241869901)) (node (lf 115457138711704186634616894) (lf 7748434236359582302234) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 11068316686594672459788) (lf 6862900449926877265948) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 7896134315035445444742) (lf 9372081006510169096264) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1892581) (lf 108862657576996) (lf 1892581) (lf 1892581)) (node (lf 3178789) (lf 1125990074984284196) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1597573) (lf 3522861) (lf 8560235097389424853030) (lf 1597573)) (node (lf 11142328850567662002190) (lf 6862999529118679597084) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 1044953874766045380) (lf 9371909876321398472788) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 16577781959) (lf 134152364916786) (lf 16577781959) (lf 16577781959))) (node (node (lf 10035389090458612408334) (lf 3318163) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 16443154597) (lf 9372062969021915398174) (lf 16443154597) (lf 16443154597)) (node (lf 14027432081) (lf 1157503178955145228) (lf 14027432081) (lf 14027432081)) (node (lf 16846315731) (lf 8560036924712169029644) (lf 16846315731) (lf 16846315731))) (node (node (lf 119859250970779) (lf 918813493921341456) (lf 119859250970779) (lf 119859250970779)) (node (lf 138001528610971) (lf 9150404811357684154414) (lf 138001528610971) (lf 138001528610971)) (node (lf 8120901719) (lf 1157560355171254308) (lf 8120901719) (lf 8120901719)) (node (lf 136905641238745) (lf 7748434229762512535566) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 10846928735012546469922) (lf 1144046255204073507) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 2105529) (lf 8043681238323460374586) (lf 2105529) (lf 2105529)) (node (lf 6376087639) (lf 141303753916526) (lf 6376087639) (lf 6376087639)) (node (lf 3187075) (lf 945840591525789722) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1368199) (lf 3424567) (lf 8560181060790966075442) (lf 1368199)) (node (lf 7583703081) (lf 8043699236229295472668) (lf 7583703081) (lf 7583703081)) (node (lf 5436448837) (lf 9298276025712291807322) (lf 5436448837) (lf 5436448837)) (node (lf 132506789159081) (lf 127557442535506) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 14295474309) (lf 3309929) (lf 14295474309) (lf 14295474309)) (node (lf 16577405111) (lf 7600896320263237877800) (lf 16577405111) (lf 16577405111)) (node (lf 1089990970954113218) (lf 1157509776159227918) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 139104664461525) (lf 9076680866765797359628) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 34636696870927) (lf 981891931620196380) (lf 34636696870927) (lf 34636696870927)) (node (lf 12685107381) (lf 8855419035764380090414) (lf 12685107381) (lf 12685107381)) (node (lf 1794139) (lf 1157562554328760358) (lf 1794139) (lf 1794139)) (node (lf 69827243499579) (lf 9076743918260092289038) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 1035927981531652230) (lf 8043618164838932889616) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1459212463857246212) (lf 9371909862027747311674) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 14967038111) (lf 135249326424076) (lf 14967038111) (lf 14967038111)) (node (lf 3383707) (lf 7305658340891777351716) (lf 3383707) (lf 3383707)))) (node (node (node (lf 86321394720901) (lf 3293509) (lf 945863681269973060) (lf 86321394720901)) (node (lf 1378131176279400482) (lf 7379481342685233922078) (lf 1378131176279400482) (lf 1378131176279400482)) (node (lf 7449731143) (lf 9530515470) (lf 7449731143) (lf 7449731143)) (node (lf 16980418733) (lf 6124958620587021942796) (lf 16980418733) (lf 16980418733))) (node (node (lf 14429905055) (lf 3342709) (lf 14429905055) (lf 14429905055)) (node (lf 8120639543) (lf 8043708250025619996712) (lf 8120639543) (lf 8120639543)) (node (lf 14295916741) (lf 1157559254183215118) (lf 14295916741) (lf 14295916741)) (node (lf 1684412239320891446) (lf 6051225688587089690638) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 270365) (lf 981880382318559267) (lf 270365) (lf 270365)) (node (lf 4228243487) (lf 9371900851529957670964) (lf 4228243487) (lf 4228243487)) (node (lf 138003676356819) (lf 1157559257807093828) (lf 138003676356819) (lf 138003676356819)) (node (lf 2072701) (lf 9224110711864247484442) (lf 2072701) (lf 2072701))) (node (node (lf 1044931881915957412) (lf 9371765728147973521432) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 179225630408775) (lf 9298086864632337252424) (lf 179225630408775) (lf 179225630408775)) (node (lf 2105567) (lf 97866870046746) (lf 2105567) (lf 2105567)) (node (lf 3244315) (lf 9076680879959936892964) (lf 3244315) (lf 3244315)))) (node (node (node (lf 43433863667727) (lf 3342667) (lf 1098987168515080262) (lf 43433863667727)) (node (lf 64325255864357) (lf 7600959365160463040542) (lf 64325255864357) (lf 64325255864357)) (node (lf 1712209) (lf 17248600134) (lf 1712209) (lf 1712209)) (node (lf 13503584177088541343790) (lf 693631315811188748) (lf 13503584177088541343790) (lf 13503584177088541343790))) (node (node (lf 32437539397643) (lf 3375485) (lf 32437539397643) (lf 32437539397643)) (node (lf 16711622809) (lf 9298239969427482083368) (lf 16711622809) (lf 16711622809)) (node (lf 12618104422856315822150) (lf 1098962979258638362) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 9372063017957968363734) (lf 8560027918612425900046) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 99517413531813) (lf 963883583041880142) (lf 99517413531813) (lf 99517413531813)) (node (lf 499769) (lf 8855392018564662329398) (lf 499769) (lf 499769)) (node (lf 8389369941) (lf 1044950573076250706) (lf 8389369941) (lf 8389369941)) (node (lf 140204578889919) (lf 9076599809669085937690) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 11879686285) (lf 7822131141761518780444) (lf 11879686285) (lf 11879686285)) (node (lf 1646665) (lf 9372062994310682837068) (lf 1646665) (lf 1646665)) (node (lf 1892547) (lf 134151425392676) (lf 1892547) (lf 1892547)) (node (lf 3326245) (lf 7231925408891845099558) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 2483134469) (lf 3457327) (lf 9076843010646034153510) (lf 2483134469)) (node (lf 11745419407) (lf 8855256896282189807644) (lf 11745419407) (lf 11745419407)) (node (lf 7181393997) (lf 9372062998708729348180) (lf 7181393997) (lf 7181393997)) (node (lf 1908841) (lf 115461874925636) (lf 1908841) (lf 1908841))) (node (node (lf 792721505079378060) (lf 3473761) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 65424767508531) (lf 7895990182247599030312) (lf 65424767508531) (lf 65424767508531)) (node (lf 1728595) (lf 1157516373094875148) (lf 1728595) (lf 1728595)) (node (lf 2007157) (lf 7305712370893166362636) (lf 2007157) (lf 2007157))) (node (node (lf 10478020867438799962124) (lf 1135014318145765392) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 16845856923) (lf 8855337970971087274030) (lf 16845856923) (lf 16845856923)) (node (lf 5973385241) (lf 1157522971909570598) (lf 5973385241) (lf 5973385241)) (node (lf 9445854497302812229816) (lf 7748515294555805351950) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 100617059377319) (lf 9371630615761105649680) (lf 100617059377319) (lf 100617059377319)) (node (lf 9445588753034933305504) (lf 9371846811632964010042) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 6376054863) (lf 1157562559697469558) (lf 6376054863) (lf 6376054863)) (node (lf 3252619) (lf 1044919783328120858) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1812045835) (lf 3522875) (lf 945853785665323058) (lf 1812045835)) (node (lf 11879702673) (lf 8855419025868775440412) (lf 11879702673) (lf 11879702673)) (node (lf 14027432133) (lf 9372063014101892137072) (lf 14027432133) (lf 14027432133)) (node (lf 8855486620552901755048) (lf 137453047332946) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 116558702772356) (lf 3309935) (lf 116558702772356) (lf 116558702772356)) (node (lf 12282388647) (lf 9297996775047603634216) (lf 12282388647) (lf 12282388647)) (node (lf 64327672045651) (lf 1157522970298957838) (lf 64327672045651) (lf 64327672045651)) (node (lf 9298276040563618513076) (lf 891789699415851020) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 10551960982613844549658) (lf 927828389891694622) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 12685058221) (lf 9150666020136072118318) (lf 12685058221) (lf 12685058221)) (node (lf 6241869851) (lf 945853783786012705) (lf 6241869851) (lf 6241869851)) (node (lf 13946297033705294348346) (lf 1107963581578461198) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 10920724719606218145828) (lf 9150512881256066826256) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 117111478853765) (lf 9371927876426256826426) (lf 117111478853765) (lf 117111478853765)) (node (lf 778333) (lf 91268994875406) (lf 778333) (lf 778333)) (node (lf 3293455) (lf 9076545771971115532324) (lf 3293455) (lf 3293455)))) (node (node (node (lf 95118293049477) (lf 3227975) (lf 1044942873072304196) (lf 95118293049477)) (node (lf 133602945179827) (lf 6863008537417445982238) (lf 133602945179827) (lf 133602945179827)) (node (lf 7449731087) (lf 10335821850) (lf 7449731087) (lf 7449731087)) (node (lf 131956697825452) (lf 7748272099076415275020) (lf 131956697825452) (lf 131956697825452))) (node (node (lf 117659959279768) (lf 3309943) (lf 117659959279768) (lf 117659959279768)) (node (lf 3825541145) (lf 9371873823335123632168) (lf 3825541145) (lf 3825541145)) (node (lf 14832804037) (lf 1157516374034399258) (lf 14832804037) (lf 14832804037)) (node (lf 136905775538359) (lf 7305604285601620901902) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 1319069) (lf 927841584031383587) (lf 1319069) (lf 1319069)) (node (lf 12819325103) (lf 9372062981116543303732) (lf 12819325103) (lf 12819325103)) (node (lf 1126021967399051474) (lf 1157562556342026308) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 14020102025499227422780) (lf 7748380193164053757978) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 12550791341) (lf 9372026936926361485336) (lf 12550791341) (lf 12550791341)) (node (lf 127007486189767) (lf 8855419050058031251528) (lf 127007486189767) (lf 127007486189767)) (node (lf 2105565) (lf 127553684439066) (lf 2105565) (lf 2105565)) (node (lf 3473693) (lf 9002902910864219226148) (lf 3473693) (lf 3473693)))) (node (node (node (lf 96216999387271) (lf 3490127) (lf 9076843034835289964626) (lf 96216999387271)) (node (lf 101716973740197) (lf 8043708244528061857822) (lf 101716973740197) (lf 101716973740197)) (node (lf 5436465169) (lf 17248878696) (lf 5436465169) (lf 5436465169)) (node (lf 111225898279995991730552880) (lf 7231862344203410636812) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 50031738707979) (lf 3473789) (lf 50031738707979) (lf 50031738707979)) (node (lf 67624193450011) (lf 9372080988917983051816) (lf 67624193450011) (lf 67624193450011)) (node (lf 14564384967) (lf 1157562553523453978) (lf 14564384967) (lf 14564384967)) (node (lf 9372063017957162926262) (lf 9224110705267177717774) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 125906229469349) (lf 1135020368882270286) (lf 125906229469349) (lf 125906229469349)) (node (lf 96718788214909369626001440) (lf 9150548930943806783542) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 8389369885) (lf 1098993768604794962) (lf 8389369885) (lf 8389369885)) (node (lf 1153061709118423230) (lf 8560172040397571784730) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 1417381) (lf 9150296715071022415900) (lf 1417381) (lf 1417381)) (node (lf 12101532535098593321030) (lf 9150548944137946316878) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 16443580645) (lf 107763280150566) (lf 16443580645) (lf 16443580645)) (node (lf 3260711) (lf 9224173768856100552742) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 11074117765) (lf 3227955) (lf 1125991174495911974) (lf 11074117765)) (node (lf 3288719405) (lf 7600896313666168111132) (lf 3288719405) (lf 3288719405)) (node (lf 7181295627) (lf 9371927891819419615318) (lf 7181295627) (lf 7181295627)) (node (lf 66527500509225) (lf 135253084520516) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 936845490254913676) (lf 3162467) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 11437260579666835947558) (lf 7527082322370501181480) (lf 11437260579666835947558) (lf 11437260579666835947558)) (node (lf 185823505580115) (lf 945844441829752844) (lf 185823505580115) (lf 185823505580115)) (node (lf 68727329169461) (lf 9002812825677532119052) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10478164998020239958028) (lf 774704900767768604) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 4094124061) (lf 8855364992568851546158) (lf 4094124061) (lf 4094124061)) (node (lf 14564384981) (lf 1157533967026012198) (lf 14564384981) (lf 14564384981)) (node (lf 69827377979499) (lf 8560181040999756775438) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 127004935774343) (lf 8043483056850111528976) (lf 127004935774343) (lf 127004935774343)) (node (lf 1613893) (lf 9150512904345811009594) (lf 1613893) (lf 1613893)) (node (lf 6375989279) (lf 91268860657676) (lf 6375989279) (lf 6375989279)) (node (lf 3318163) (lf 1098962979259269146) (lf 3318163) (lf 3318163)))) (node (node (node (lf 221195) (lf 3440961) (lf 1125997771565678642) (lf 221195)) (node (lf 16174686381) (lf 9372026939125384740892) (lf 16174686381) (lf 16174686381)) (node (lf 121509793800333) (lf 141296773898254) (lf 121509793800333) (lf 121509793800333)) (node (lf 8255299691) (lf 137454523727976) (lf 8255299691) (lf 8255299691))) (node (node (lf 10671562887) (lf 3441009) (lf 10671562887) (lf 10671562887)) (node (lf 135802505322663) (lf 8043681228427855724584) (lf 135802505322663) (lf 135802505322663)) (node (lf 12544308438262711230546) (lf 1157532865903755278) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 9298276040562678857908) (lf 8560235083095773691916) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 12819095707) (lf 1144001175226703902) (lf 12819095707) (lf 12819095707)) (node (lf 16980091053) (lf 9371765743541136310324) (lf 16980091053) (lf 16980091053)) (node (lf 67626341195803) (lf 141299190448178) (lf 67626341195803) (lf 67626341195803)) (node (lf 139105067032763) (lf 6567779565245240213530) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 101716168335525) (lf 9372062961325334003728) (lf 101716168335525) (lf 101716168335525)) (node (lf 7822338331541218279556) (lf 9372062984415078187066) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 761937) (lf 115458251046926) (lf 761937) (lf 761937)) (node (lf 3440913) (lf 7748434241857140441124) (lf 3440913) (lf 3440913)))) (node (node (node (lf 918820095555379332) (lf 3424585) (lf 1126007667170328644) (lf 918820095555379332)) (node (lf 1089973376620331187) (lf 7527109338470707314718) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 114912858267791) (lf 17248337958) (lf 114912858267791) (lf 114912858267791)) (node (lf 62129856929839) (lf 9076437672385918910476) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1261056277933719577) (lf 3506553) (lf 1261056277933719577) (lf 1261056277933719577)) (node (lf 12416639145) (lf 8855401018067335692328) (lf 12416639145) (lf 12416639145)) (node (lf 1761367) (lf 945844442769276954) (lf 1761367) (lf 1761367)) (node (lf 136905775440087) (lf 9002704740385986658318) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 319523) (lf 1144021519950659638) (lf 319523) (lf 319523)) (node (lf 12819292319) (lf 8855337975369133785142) (lf 12819292319) (lf 12819292319)) (node (lf 1126020867820241050) (lf 1157552660871446598) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 16980598973) (lf 9076545766473557393434) (lf 16980598973) (lf 16980598973))) (node (node (lf 1523884) (lf 6346391615862070296604) (lf 1523884) (lf 1523884)) (node (lf 127008023109831) (lf 9298239987019668127816) (lf 127008023109831) (lf 127008023109831)) (node (lf 2105553) (lf 137449289236506) (lf 2105553) (lf 2105553)) (node (lf 3408159) (lf 9224317882944665042980) (lf 3408159) (lf 3408159)))) (node (node (node (lf 783713206245908614) (lf 3277139) (lf 1099005860212752488) (lf 783713206245908614)) (node (lf 12685058227) (lf 8043735266125826129950) (lf 12685058227) (lf 12685058227)) (node (lf 5436416017) (lf 17248977012) (lf 5436416017) (lf 5436416017)) (node (lf 1153054011328954544) (lf 738667312084975628) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 102815008792731) (lf 3383707) (lf 102815008792731) (lf 102815008792731)) (node (lf 12685107379) (lf 6715425586424339398702) (lf 12685107379) (lf 12685107379)) (node (lf 14430134471) (lf 882795697723179044) (lf 14430134471) (lf 14430134471)) (node (lf 66528305946681) (lf 7748380186566983991310) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 125906229436549) (lf 981902379597906006) (lf 125906229436549) (lf 125906229436549)) (node (lf 1564833) (lf 9298140897932261146678) (lf 1564833) (lf 1564833)) (node (lf 14832853149) (lf 1126015366369067090) (lf 14832853149) (lf 14832853149)) (node (lf 1056893) (lf 9224254827052323602458) (lf 1056893) (lf 1056893))) (node (node (lf 11611185293) (lf 8043537106642709839900) (lf 11611185293) (lf 11611185293)) (node (lf 128106595147973) (lf 9150566958536455831630) (lf 128106595147973) (lf 128106595147973)) (node (lf 1876165) (lf 134151559610406) (lf 1876165) (lf 1876165)) (node (lf 3424553) (lf 882796793812254758) (lf 3424553) (lf 3424553)))))) (node (node (node (node (node (lf 286725) (lf 3440941) (lf 891803993067012134) (lf 286725)) (node (lf 61026049777679) (lf 9297933718055750565916) (lf 61026049777679) (lf 61026049777679)) (node (lf 8560262142083443769540) (lf 9372026966613175435342) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16577798375) (lf 115460666966066) (lf 16577798375) (lf 16577798375))) (node (node (lf 26939175854093) (lf 3359063) (lf 1126035154961088622) (lf 26939175854093)) (node (lf 12416622757) (lf 9298140884738121613342) (lf 12416622757) (lf 12416622757)) (node (lf 14027448465) (lf 639588115115261964) (lf 14027448465) (lf 14027448465)) (node (lf 16846348531) (lf 7231871351402665394188) (lf 16846348531) (lf 16846348531))) (node (node (lf 119857371906203) (lf 711647908310794256) (lf 119857371906203) (lf 119857371906203)) (node (lf 12819325107) (lf 7822239238048180518958) (lf 12819325107) (lf 12819325107)) (node (lf 9076798002144061571270) (lf 1157552658589745188) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 136905775554777) (lf 9224119712466432475150) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 1026919682631049348) (lf 1135026961187029027) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 2105533) (lf 9298276005921082507318) (lf 2105533) (lf 2105533)) (node (lf 14832738461) (lf 1157560359734657128) (lf 14832738461) (lf 14832738461)) (node (lf 2105593) (lf 9076689881661633511450) (lf 2105593) (lf 2105593)))) (node (node (node (lf 1171591) (lf 3424565) (lf 9002893911361545863218) (lf 1171591)) (node (lf 3288702993) (lf 9371783744745506291740) (lf 3288702993) (lf 3288702993)) (node (lf 1486246157188956170) (lf 9150666044325327929434) (lf 1486246157188956170) (lf 1486246157188956170)) (node (lf 132506789404841) (lf 134153707094086) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 14295441541) (lf 3342691) (lf 14295441541) (lf 14295441541)) (node (lf 135802102669491) (lf 9150404808059149271080) (lf 135802102669491) (lf 135802102669491)) (node (lf 981902380739748034) (lf 1157559254048997388) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 139104933028053) (lf 8560172032700990390284) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 12684861581) (lf 954870333855924252) (lf 12684861581) (lf 12684861581)) (node (lf 4094009373) (lf 8855401021365870575662) (lf 4094009373) (lf 4094009373)) (node (lf 16711885013) (lf 141298385141798) (lf 16711885013) (lf 16711885013)) (node (lf 68727731871803) (lf 8560235084195285319694) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 1035927981531660455) (lf 7379472327789397770256) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 1459212463857270853) (lf 8043744288718243676218) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 14967070879) (lf 127552744914956) (lf 14967070879) (lf 14967070879)) (node (lf 3482023) (lf 9224480007033692536858) (lf 3482023) (lf 3482023)))) (node (node (node (lf 42334217707533) (lf 3178821) (lf 9076689904751377694788) (lf 42334217707533)) (node (lf 1466419) (lf 6862963501421172195358) (lf 1466419) (lf 1466419)) (node (lf 5436465223) (lf 17248124940) (lf 5436465223) (lf 5436465223)) (node (lf 16980517037) (lf 137455463252086) (lf 16980517037) (lf 16980517037))) (node (node (lf 14429905049) (lf 3178869) (lf 14429905049) (lf 14429905049)) (node (lf 3825655861) (lf 9150503887250951602216) (lf 3825655861) (lf 3825655861)) (node (lf 121510330785989) (lf 1157540562485264398) (lf 121510330785989) (lf 121510330785989)) (node (lf 69826975031351) (lf 1098955282677874700) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 8191210140627843104910) (lf 981879282806915107) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 4228309039) (lf 8043708256622689763380) (lf 4228309039) (lf 4228309039)) (node (lf 138003542139091) (lf 1157552660737228868) (lf 138003542139091) (lf 138003542139091)) (node (lf 1144052860663316666) (lf 738675008666370074) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 128105521160357) (lf 9371648634557661675544) (lf 128105521160357) (lf 128105521160357)) (node (lf 47834058006599) (lf 7896134315027861192776) (lf 47834058006599) (lf 47834058006599)) (node (lf 1827037) (lf 137448483930126) (lf 1827037) (lf 1827037)) (node (lf 3424537) (lf 7305793448880598712356) (lf 3424537) (lf 3424537)))) (node (node (node (lf 25840603766799) (lf 3244363) (lf 9224317901636362715206) (lf 25840603766799)) (node (lf 31339638579237) (lf 9297996769550045495326) (lf 31339638579237) (lf 31339638579237)) (node (lf 122059751022734) (lf 13288128545) (lf 122059751022734) (lf 122059751022734)) (node (lf 69826438094895) (lf 7231817308207136849932) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 1269787) (lf 3244411) (lf 1269787) (lf 1269787)) (node (lf 16711622837) (lf 9298140890235679752232) (lf 16711622837) (lf 16711622837)) (node (lf 65427317907527) (lf 84669777584154) (lf 65427317907527) (lf 65427317907527)) (node (lf 140204310323383) (lf 7231862345302922264590) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 10773096719422698307588) (lf 981896874993221667) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 516157) (lf 8855364996966898057270) (lf 516157) (lf 516157)) (node (lf 8389369947) (lf 1126008769299300422) (lf 8389369947) (lf 8389369947)) (node (lf 115457138711704186097745982) (lf 8560090975604278968346) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 1351112876781576228) (lf 7379409283991684235292) (lf 1351112876781576228) (lf 1351112876781576228)) (node (lf 8486430125394151096454) (lf 8043708269816829296716) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1990885) (lf 115459727441956) (lf 1990885) (lf 1990885)) (node (lf 3195173) (lf 9076897052742051069988) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1597575) (lf 3359023) (lf 945847188595556390) (lf 1597575)) (node (lf 11879702695) (lf 8043591149838238384156) (lf 11879702695) (lf 11879702695)) (node (lf 6107553869) (lf 9150566961834990714964) (lf 6107553869) (lf 6107553869)) (node (lf 16577781927) (lf 135251876560946) (lf 16577781927) (lf 16577781927))) (node (node (lf 10035389090458612408332) (lf 3375457) (lf 10035389090458612408332) (lf 10035389090458612408332)) (node (lf 9002857885867424759972) (lf 9372080983420424912926) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16174948553) (lf 1157509776025010188) (lf 16174948553) (lf 16174948553)) (node (lf 16846315699) (lf 747674511339733004) (lf 16846315699) (lf 16846315699))) (node (node (lf 1286173) (lf 927820693310300176) (lf 1286173) (lf 1286173)) (node (lf 12550824091) (lf 9297978763947629002798) (lf 12550824091) (lf 12550824091)) (node (lf 5973401625) (lf 1125990077601628196) (lf 5973401625) (lf 5973401625)) (node (lf 136905641238713) (lf 8560090969007209201678) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1324083581899038754) (lf 1144046259834699888) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 1450145) (lf 8855337977568157040698) (lf 1450145) (lf 1450145)) (node (lf 6376087631) (lf 141304022384750) (lf 6376087631) (lf 6376087631)) (node (lf 3195139) (lf 9002956948562189631514) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1630343) (lf 3473719) (lf 891810590136778802) (lf 1630343)) (node (lf 7583703057) (lf 8043708243428550230044) (lf 7583703057) (lf 7583703057)) (node (lf 6241755205) (lf 9372063002007264231514) (lf 6241755205) (lf 6241755205)) (node (lf 136904835670185) (lf 14093762642) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 14295670941) (lf 3211631) (lf 14295670941) (lf 14295670941)) (node (lf 105015642841255) (lf 8043618178033072422952) (lf 105015642841255) (lf 105015642841255)) (node (lf 1744981) (lf 1157515273717448718) (lf 1744981) (lf 1744981)) (node (lf 139104664461493) (lf 9224254819355742208012) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 52228882915343) (lf 1135014318951071772) (lf 52228882915343) (lf 52228882915343)) (node (lf 12685107373) (lf 9150566940944269787182) (lf 12685107373) (lf 12685107373)) (node (lf 6241869907) (lf 1157532868319674418) (lf 6241869907) (lf 6241869907)) (node (lf 67627146502203) (lf 9003056021156922195982) (lf 67627146502203) (lf 67627146502203))) (node (node (lf 1384489) (lf 7527172381168909221904) (lf 1384489) (lf 1384489)) (node (lf 117111747322053) (lf 8855419042361449857082) (lf 117111747322053) (lf 117111747322053)) (node (lf 17114587343) (lf 137448349712396) (lf 17114587343) (lf 17114587343)) (node (lf 3178765) (lf 7748380198661611896868) (lf 3178765) (lf 3178765)))) (node (node (node (lf 95117487743109) (lf 3342661) (lf 9002956971651933814852) (lf 95117487743109)) (node (lf 1378133375302656034) (lf 7600842271570151194654) (lf 1378133375302656034) (lf 1378133375302656034)) (node (lf 5302181903) (lf 17248141326) (lf 5302181903) (lf 5302181903)) (node (lf 16980222125) (lf 6567680478356856487948) (lf 16980222125) (lf 16980222125))) (node (node (lf 14429905031) (lf 3211639) (lf 14429905031) (lf 14429905031)) (node (lf 3825639465) (lf 8855364989270316662824) (lf 3825639465) (lf 3825639465)) (node (lf 16443416787) (lf 1157560353694859278) (lf 16443416787) (lf 16443416787)) (node (lf 1684415537855774774) (lf 6125012664882062114830) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 270361) (lf 1080959575597105187) (lf 270361) (lf 270361)) (node (lf 8523341871) (lf 9150566944242804670516) (lf 8523341871) (lf 8523341871)) (node (lf 122610245066907) (lf 1107993268392067105) (lf 122610245066907) (lf 122610245066907)) (node (lf 14020102025499227619420) (lf 6567788572444494970906) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 1044936279962468516) (lf 8043618169236979400728) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 179226167279687) (lf 9371873840927309676616) (lf 179226167279687) (lf 179226167279687)) (node (lf 1826977) (lf 107762474844186) (lf 1826977) (lf 1826977)) (node (lf 3277083) (lf 9224254832549881741348) (lf 3277083) (lf 3277083)))) (node (node (node (lf 9961593105863934074890) (lf 3391821) (lf 9076897071433748742214) (lf 9961593105863934074890)) (node (lf 64325524299813) (lf 7896107270340352737310) (lf 64325524299813) (lf 64325524299813)) (node (lf 5436465229) (lf 14094180434) (lf 5436465229) (lf 5436465229)) (node (lf 13503584176538449985582) (lf 9002704739286475030540) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 50031738724379) (lf 3391869) (lf 50031738724379) (lf 50031738724379)) (node (lf 1531963) (lf 9372026945722454507560) (lf 1531963) (lf 1531963)) (node (lf 119311441748167) (lf 1098962980131733530) (lf 119311441748167) (lf 119311441748167)) (node (lf 9372063017957968363702) (lf 738668411596603406) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 95119098552453) (lf 981897974504865827) (lf 95119098552453) (lf 95119098552453)) (node (lf 499761) (lf 9150539923744552026166) (lf 499761) (lf 499761)) (node (lf 6241820701) (lf 1157552661676752978) (lf 6241820701) (lf 6241820701)) (node (lf 1153061709118619870) (lf 9224173762259030786074) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 1450157) (lf 7895918118056491204636) (lf 1450157) (lf 1450157)) (node (lf 57729259987013) (lf 9372081008709192351820) (lf 57729259987013) (lf 57729259987013)) (node (lf 1990851) (lf 135250937036836) (lf 1990851) (lf 1990851)) (node (lf 3162407) (lf 7305712385186817523750) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 4630618117) (lf 3506479) (lf 9224416963235979001894) (lf 4630618117)) (node (lf 12819226767) (lf 9371765730346996776988) (lf 12819226767) (lf 12819226767)) (node (lf 6107537419) (lf 9372081013107238862932) (lf 6107537419) (lf 6107537419)) (node (lf 66528037642313) (lf 127556503011396) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 936836693155233932) (lf 3490145) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 34638307680295) (lf 8855220874082240544808) (lf 34638307680295) (lf 34638307680295)) (node (lf 50033618231379) (lf 801729253753634828) (lf 50033618231379) (lf 50033618231379)) (node (lf 68727597867093) (lf 7748434228663000907788) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10478164982626875817996) (lf 1143993478645309456) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 9224227824150620029082) (lf 9150485876150976970798) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8120901705) (lf 882796797234806822) (lf 8120901705) (lf 8120901705)) (node (lf 9445854497302006923448) (lf 8560172033800502018062) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 96218610196615) (lf 5829873768000938803216) (lf 96218610196615) (lf 96218610196615)) (node (lf 1614019) (lf 8043699252721969889338) (lf 1614019) (lf 1614019)) (node (lf 8523604055) (lf 78074720927756) (lf 8523604055) (lf 8523604055)) (node (lf 3260675) (lf 9003056027753991962650) (lf 3260675) (lf 3260675)))) (node (node (node (lf 106507) (lf 3350935) (lf 1044932977467654194) (lf 106507)) (node (lf 16174686383) (lf 9150566931048665137180) (lf 16174686383) (lf 16174686383)) (node (lf 114912724033677) (lf 9372081028500401651824) (lf 114912724033677) (lf 114912724033677)) (node (lf 9150634525732254580904) (lf 15570157672) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 116560313417880) (lf 3342703) (lf 116560313417880) (lf 116560313417880)) (node (lf 135801968418983) (lf 9371783751342576058408) (lf 135801968418983) (lf 135801968418983)) (node (lf 64327135158341) (lf 882783596853862414) (lf 64327135158341) (lf 64327135158341)) (node (lf 9298276040563618382004) (lf 9002902897670079692812) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 86441664369572614550798350) (lf 981871586225446942) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 12685058205) (lf 9372062977818008420398) (lf 12685058205) (lf 12685058205)) (node (lf 67626206978075) (lf 945853786940391474) (lf 67626206978075) (lf 67626206978075)) (node (lf 13946306040904549089338) (lf 1125977980356378638) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 89464347826477860678582308) (lf 9371873810140984098832) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 125907571875973) (lf 9150666026733141884986) (lf 125907571875973) (lf 125907571875973)) (node (lf 778329) (lf 97866064740366) (lf 778329) (lf 778329)) (node (lf 3326223) (lf 9224119724561060380708) (lf 3326223) (lf 3326223)))) (node (node (node (lf 112711552835717) (lf 3260743) (lf 9003056050843736145988) (lf 112711552835717)) (node (lf 133603213615283) (lf 8043600158137004769310) (lf 133603213615283) (lf 133603213615283)) (node (lf 61028197523471) (lf 11007172644) (lf 61028197523471) (lf 61028197523471)) (node (lf 138554572898476) (lf 8559928838321111941132) (lf 138554572898476) (lf 138554572898476))) (node (node (lf 117659959230598) (lf 3408249) (lf 117659959230598) (lf 117659959230598)) (node (lf 8120639529) (lf 8043735271623384268840) (lf 8120639529) (lf 8120639529)) (node (lf 16443482325) (lf 1157522971104264218) (lf 16443482325) (lf 16443482325)) (node (lf 140204444672231) (lf 7748326143371455447054) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 1319065) (lf 981884780365135907) (lf 1319065) (lf 1319065)) (node (lf 12819325087) (lf 9372080995515052818484) (lf 12819325087) (lf 12819325087)) (node (lf 999920078253867162) (lf 945864784204152902) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 14020102025498824769596) (lf 8560036932408750424090) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 12483674284) (lf 9372062965723380514840) (lf 12483674284) (lf 12483674284)) (node (lf 113812943986823) (lf 9150566955237920948296) (lf 113812943986823) (lf 113812943986823)) (node (lf 1810593) (lf 10335666202) (lf 1810593) (lf 1810593)) (node (lf 3490077) (lf 9076689887159191650340) (lf 3490077) (lf 3490077)))) (node (node (node (lf 113809185431687) (lf 3162451) (lf 1098993765584846930) (lf 113809185431687)) (node (lf 12416622771) (lf 8855364983772758523934) (lf 12416622771) (lf 12416622771)) (node (lf 5436448841) (lf 1319022) (lf 5436448841) (lf 5436448841)) (node (lf 13577380161131920359472) (lf 7305649320498383061004) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 10404368998033204142090) (lf 3506557) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 67623924949019) (lf 8043618180232095678508) (lf 67623924949019) (lf 67623924949019)) (node (lf 122609976631495) (lf 1157516374705487908) (lf 122609976631495) (lf 122609976631495)) (node (lf 9372058511608756486326) (lf 6567788565847425204238) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 125905424130181) (lf 1144027563506122787) (lf 125905424130181) (lf 125905424130181)) (node (lf 1564861) (lf 9298122883533751631926) (lf 1564861) (lf 1564861)) (node (lf 14832853205) (lf 1157559258746617938) (lf 14832853205) (lf 14832853205)) (node (lf 1153061708849987774) (lf 882790196742488090) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 12684992653) (lf 9297870667660967264284) (lf 12684992653) (lf 12684992653)) (node (lf 12101532535098593321028) (lf 9298122896727891165262) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 15638241477) (lf 108862791794726) (lf 15638241477) (lf 15638241477)) (node (lf 3309863) (lf 7305793449980110340134) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 13221601413) (lf 3277107) (lf 9224471006431507546150) (lf 13221601413)) (node (lf 3288719401) (lf 8043618171436002656284) (lf 3288719401) (lf 3288719401)) (node (lf 7181393931) (lf 9150666042126304673878) (lf 7181393931) (lf 7181393931)) (node (lf 1621361844068098088) (lf 137452107808836) (lf 1621361844068098088) (lf 1621361844068098088))) (node (node (lf 10537345157) (lf 3195235) (lf 10537345157) (lf 10537345157)) (node (lf 93696104730989123407855654) (lf 7379517376979811090472) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 185823505596499) (lf 1157540562351046668) (lf 185823505596499) (lf 185823505596499)) (node (lf 1675407239156768820) (lf 9076599801972504543244) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 10537361549) (lf 878296495806578716) (lf 10537361549) (lf 10537361549)) (node (lf 8389107771) (lf 9150512897748741242926) (lf 8389107771) (lf 8389107771)) (node (lf 14564384969) (lf 945847186716147745) (lf 14564384969) (lf 14564384969)) (node (lf 69827377979483) (lf 891790798927478798) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 100617059360903) (lf 9371648630159615164432) (lf 100617059360903) (lf 100617059360903)) (node (lf 46734412161093) (lf 9298086856935755857978) (lf 46734412161093) (lf 46734412161093)) (node (lf 8523603999) (lf 97865930522636) (lf 8523603999) (lf 8523603999)) (node (lf 3326211) (lf 1107970178648227866) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1155085) (lf 3473729) (lf 7748524331441874059332) (lf 1155085)) (node (lf 11879653521) (lf 9372062967922403770396) (lf 11879653521) (lf 11879653521)) (node (lf 13758931085) (lf 141301337702433) (lf 13758931085) (lf 13758931085)) (node (lf 909419) (lf 16375513198) (lf 909419) (lf 909419))) (node (node (lf 12282224793) (lf 3457393) (lf 12282224793) (lf 12282224793)) (node (lf 16577454263) (lf 9150485872852442087464) (lf 16577454263) (lf 16577454263)) (node (lf 12544308438262711230532) (lf 891790800202547214) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 2023543) (lf 945832894944395276) (lf 2023543) (lf 2023543))) (node (node (lf 14966579355) (lf 981877083783626787) (lf 14966579355) (lf 14966579355)) (node (lf 4228341815) (lf 8043618184630142189620) (lf 4228341815) (lf 4228341815)) (node (lf 8255135827) (lf 1157559256599134258) (lf 8255135827) (lf 8255135827)) (node (lf 140204578660539) (lf 7231862351899992031258) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 128104447402149) (lf 9372080975723843518480) (lf 128104447402149) (lf 128104447402149)) (node (lf 8412634141899923931268) (lf 9372080998813587701818) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 729169) (lf 127552879132686) (lf 729169) (lf 729169)) (node (lf 3457297) (lf 8560090981101837107236) (lf 3457297) (lf 3457297)))) (node (node (node (lf 918828891648401540) (lf 3457353) (lf 9224471022924181962820) (lf 918828891648401540)) (node (lf 133053122248883) (lf 7600896314765679738910) (lf 133053122248883) (lf 133053122248883)) (node (lf 122609439662223) (lf 11946696754) (lf 122609439662223) (lf 122609439662223)) (node (lf 69826572574799) (lf 9224011624975863758860) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1261056277933719577) (lf 3539321) (lf 1261056277933719577) (lf 1261056277933719577)) (node (lf 12416639129) (lf 9150548923247225389096) (lf 12416639129) (lf 12416639129)) (node (lf 48934106587207) (lf 1157540563290570778) (lf 48934106587207) (lf 48934106587207)) (node (lf 136905775440055) (lf 9076491716680959082510) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 417827) (lf 981886979388424227) (lf 417827) (lf 417827)) (node (lf 17114325175) (lf 9150485880549023481910) (lf 17114325175) (lf 17114325175)) (node (lf 1126021967331868826) (lf 108860309094470) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 9445872513900345000124) (lf 9224119719063502241818) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1523886) (lf 6420178592157042720796) (lf 1523886) (lf 1523886)) (node (lf 127007486173319) (lf 9372026963314640552008) (lf 127007486173319) (lf 127007486173319)) (node (lf 1712289) (lf 91270471270436) (lf 1712289) (lf 1712289)) (node (lf 3440927) (lf 9224416962136467374116) (lf 3440927) (lf 3440927)))) (node (node (node (lf 927828394321764486) (lf 3293523) (lf 1126027458379628648) (lf 927828394321764486)) (node (lf 134702859460787) (lf 9371900839435329765406) (lf 134702859460787) (lf 134702859460787)) (node (lf 7583965201) (lf 16510099574) (lf 7583965201) (lf 7583965201)) (node (lf 16577896691) (lf 9002749775282748817420) (lf 16577896691) (lf 16577896691))) (node (node (lf 120407194837147) (lf 3473791) (lf 120407194837147) (lf 120407194837147)) (node (lf 138001394393267) (lf 7600869301964008489006) (lf 138001394393267) (lf 138001394393267)) (node (lf 16577650899) (lf 882795695575695396) (lf 16577650899) (lf 16577650899)) (node (lf 113643749955258445950943288) (lf 8560036925811680657422) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 810742502202318980) (lf 1135024766928781398) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 2105535) (lf 9371927874227233570870) (lf 2105535) (lf 2105535)) (node (lf 14832804045) (lf 1157562557281550418) (lf 14832804045) (lf 14832804045)) (node (lf 1056889) (lf 7748524308352129875994) (lf 1056889) (lf 1056889))) (node (node (lf 12684992653) (lf 9150341751067296202780) (lf 12684992653) (lf 12684992653)) (node (lf 128107132035271) (lf 9298140911126400680014) (lf 128107132035271) (lf 128107132035271)) (node (lf 1876133) (lf 135251071254566) (lf 1876133) (lf 1876133)) (node (lf 3457321) (lf 9002893904764476096550) (lf 3457321) (lf 3457321)))))) (node (node (node (node (node (lf 141839281766404) (lf 3457325) (lf 9002902911963730853926) (lf 141839281766404)) (node (lf 11142112670088899641358) (lf 6862972507520915324956) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 972891882211819716) (lf 9372062995410194464846) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 15638257863) (lf 127555295051826) (lf 15638257863) (lf 15638257863))) (node (node (lf 44531361898509) (lf 3424599) (lf 44531361898509) (lf 44531361898509)) (node (lf 16443187381) (lf 9371927861033094037534) (lf 16443187381) (lf 16443187381)) (node (lf 14027432137) (lf 725157614727577612) (lf 14027432137) (lf 14027432137)) (node (lf 16577880275) (lf 7305658327697637818380) (lf 16577880275) (lf 16577880275))) (node (node (lf 981886983952629915) (lf 774698303698001936) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12819325083) (lf 7896026214343152943150) (lf 12819325083) (lf 12819325083)) (node (lf 5973401685) (lf 141298250924068) (lf 5973401685) (lf 5973401685)) (node (lf 136905775554745) (lf 7231925395697705566222) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1368103) (lf 1144034160575987747) (lf 1368103) (lf 1368103)) (node (lf 1515697) (lf 9372062982216054931510) (lf 1515697) (lf 1515697)) (node (lf 16980353181) (lf 1157562558757945448) (lf 16980353181) (lf 16980353181)) (node (lf 2105585) (lf 9224263834251578359834) (lf 2105585) (lf 2105585)))) (node (node (node (lf 11208351879) (lf 3359031) (lf 9224254840246463135794) (lf 11208351879)) (node (lf 7583703085) (lf 7896107269240841109532) (lf 7583703085) (lf 7583703085)) (node (lf 1486246157188972554) (lf 9298239996915272777818) (lf 1486246157188972554) (lf 1486246157188972554)) (node (lf 136905372803273) (lf 135253218738246) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 14295670937) (lf 3178857) (lf 14295670937) (lf 14295670937)) (node (lf 12416639143) (lf 9371765736944066543656) (lf 12416639143) (lf 12416639143)) (node (lf 1089988771796639938) (lf 1157560353560641548) (lf 1089988771796639938) (lf 1089988771796639938)) (node (lf 139104933028021) (lf 882782500161093644) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 8117414157133615939724) (lf 963877533110681628) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 8389107757) (lf 9150548926545760272430) (lf 8389107757) (lf 8389107757)) (node (lf 16711885001) (lf 1157559255793827878) (lf 16711885001) (lf 16711885001)) (node (lf 69827243630683) (lf 945833994456023054) (lf 69827243630683) (lf 69827243630683))) (node (node (lf 1035923583082487942) (lf 7379481334988652527632) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1459208065542299652) (lf 9150548933142830039098) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 14967038159) (lf 9396142092) (lf 14967038159) (lf 14967038159)) (node (lf 3514795) (lf 6567788577942053109796) (lf 3514795) (lf 3514795)))) (node (node (node (lf 42334217805837) (lf 3195205) (lf 9224263857341322543172) (lf 42334217805837)) (node (lf 32439284441139) (lf 8043555122140730982430) (lf 32439284441139) (lf 32439284441139)) (node (lf 5436465167) (lf 9529729038) (lf 5436465167) (lf 5436465167)) (node (lf 16174915757) (lf 5682236762817187397644) (lf 16174915757) (lf 16174915757))) (node (node (lf 12282224775) (lf 3277173) (lf 12282224775) (lf 12282224775)) (node (lf 3825655849) (lf 9298077839840896450600) (lf 3825655849) (lf 3825655849)) (node (lf 14832804051) (lf 1157552657113350158) (lf 14832804051) (lf 14832804051)) (node (lf 1684415537923154006) (lf 1107962482066833420) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 1318945) (lf 1135014320024813612) (lf 1318945) (lf 1318945)) (node (lf 4228309023) (lf 9150512901047276126260) (lf 4228309023) (lf 4228309023)) (node (lf 121510733439131) (lf 141300398407748) (lf 121510733439131) (lf 121510733439131)) (node (lf 1135045111048782010) (lf 9002749782979330211866) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 828759099802173604) (lf 6862900447727854010392) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 1468220762757857351) (lf 8855365006862502707272) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1827033) (lf 90170288537626) (lf 1827033) (lf 1827033)) (node (lf 3490073) (lf 7748515306650433257508) (lf 3490073) (lf 3490073)))) (node (node (node (lf 43432789811215) (lf 3260747) (lf 1044943972583931974) (lf 43432789811215)) (node (lf 33538661834789) (lf 9371783745845017919518) (lf 33538661834789) (lf 33538661834789)) (node (lf 999913480378695822) (lf 13288874054) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 13503584177088541573198) (lf 7748326142271943819276) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 32437673631771) (lf 3277179) (lf 32437673631771) (lf 32437673631771)) (node (lf 12416524441) (lf 9371927866530652176424) (lf 12416524441) (lf 12416524441)) (node (lf 12617996333166656897094) (lf 84671053283354) (lf 12617996333166656897094) (lf 12617996333166656897094)) (node (lf 140204310192311) (lf 7305649321597894688782) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 10773132748219717271556) (lf 1144026463994478627) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 516153) (lf 9150512902146787754038) (lf 516153) (lf 516153)) (node (lf 6241869853) (lf 1157562556476244038) (lf 6241869853) (lf 6241869853)) (node (lf 115457138711701987074490430) (lf 801725403449671706) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 1351112876781576204) (lf 7526983236581629083676) (lf 1351112876781576204) (lf 1351112876781576204)) (node (lf 8486466154191170060422) (lf 9371900864724097204300) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1876163) (lf 127554355527716) (lf 1876163) (lf 1876163)) (node (lf 3260709) (lf 9224471005331995918372) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 13020217476) (lf 3408175) (lf 9224317884044176670758) (lf 13020217476)) (node (lf 11879702671) (lf 6863008536317934354460) (lf 11879702671) (lf 11879702671)) (node (lf 7181295693) (lf 9371927890719907987540) (lf 7181295693) (lf 7181295693)) (node (lf 15503777959) (lf 137450899849266) (lf 15503777959) (lf 15503777959))) (node (node (lf 97316511015053) (lf 3408225) (lf 97316511015053) (lf 97316511015053)) (node (lf 1499191) (lf 7379481348182792060968) (lf 1499191) (lf 1499191)) (node (lf 14027399313) (lf 738678858970333196) (lf 14027399313) (lf 14027399313)) (node (lf 16309182643) (lf 9002758782482003574796) (lf 16309182643) (lf 16309182643))) (node (node (lf 33537051025421) (lf 963877532305375248) (lf 33537051025421) (lf 33537051025421)) (node (lf 16845856947) (lf 9371783754641110941742) (lf 16845856947) (lf 16845856947)) (node (lf 5973385289) (lf 1157562554194542628) (lf 5973385289) (lf 5973385289)) (node (lf 9445854497302812360920) (lf 801718806379905038) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1324087979945549858) (lf 1144050653250650147) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 2105521) (lf 9150485882748046737466) (lf 2105521) (lf 2105521)) (node (lf 8523604059) (lf 1157560360539963508) (lf 8523604059) (lf 8523604059)) (node (lf 3219847) (lf 9076743924857162055706) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13356032135) (lf 3391803) (lf 9076689894855773044786) (lf 13356032135)) (node (lf 11879702701) (lf 8043735265026314502172) (lf 11879702701) (lf 11879702701)) (node (lf 5167947789) (lf 9372081016405773746266) (lf 5167947789) (lf 5167947789)) (node (lf 9150666052579048063176) (lf 134154512400466) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 14295670917) (lf 3244399) (lf 14295670917) (lf 14295670917)) (node (lf 12819292339) (lf 8855274917277769089064) (lf 12819292339) (lf 12819292339)) (node (lf 48933972369477) (lf 747675612126429198) (lf 48933972369477) (lf 48933972369477)) (node (lf 139104664330421) (lf 7748524300655548481548) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 52231030431771) (lf 783713199668355102) (lf 52231030431771) (lf 52231030431771)) (node (lf 12685107357) (lf 9298140893534214635566) (lf 12685107357) (lf 12685107357)) (node (lf 51133398278171) (lf 891810591411847218) (lf 51133398278171) (lf 51133398278171)) (node (lf 13946306041455445885018) (lf 9076842997451894620174) (lf 13946306041455445885018) (lf 13946306041455445885018))) (node (node (lf 26940786663461) (lf 7600959357463881646096) (lf 26940786663461) (lf 26940786663461)) (node (lf 112713432342661) (lf 9150566947541339553850) (lf 112713432342661) (lf 112713432342661)) (node (lf 14966972575) (lf 84671925010446) (lf 14966972575) (lf 14966972575)) (node (lf 3211535) (lf 747687705479266340) (lf 3211535) (lf 3211535)))) (node (node (node (lf 112710479126669) (lf 3162439) (lf 9076743947946906239044) (lf 112710479126669)) (node (lf 1378133375436873762) (lf 6862999530218191224862) (lf 1378133375436873762) (lf 1378133375436873762)) (node (lf 7449862223) (lf 10335035418) (lf 7449862223) (lf 7449862223)) (node (lf 138554573095116) (lf 7231763265011608305676) (lf 138554573095116) (lf 138554573095116))) (node (node (lf 100066162573446) (lf 3252619) (lf 100066162573446) (lf 100066162573446)) (node (lf 3825639449) (lf 9150512894450206359592) (lf 3825639449) (lf 3825639449)) (node (lf 14564368581) (lf 1157562552718147598) (lf 14564368581) (lf 14564368581)) (node (lf 140204444672243) (lf 6567734522651896659982) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 270353) (lf 1144009971319816227) (lf 270353) (lf 270353)) (node (lf 8523341855) (lf 9150666023434607001652) (lf 8523341855) (lf 8523341855)) (node (lf 138003676356763) (lf 1107993271278157892) (lf 138003676356763) (lf 138003676356763)) (node (lf 14020102025499227619388) (lf 7231871359099246788634) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 1044936280432255142) (lf 9371846792941266337816) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 179226167328839) (lf 8855401035659521736776) (lf 179226167328839) (lf 179226167328839)) (node (lf 1810649) (lf 108861986488346) (lf 1810649) (lf 1810649)) (node (lf 3326235) (lf 7748524313849688014884) (lf 3326235) (lf 3326235)))) (node (node (node (lf 9961593105864873598986) (lf 3440973) (lf 1044950569653698642) (lf 9961593105864873598986)) (node (lf 11363464596172608782372) (lf 8043681222930297585694) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 5436465225) (lf 17248698450) (lf 5436465225) (lf 5436465225)) (node (lf 1974385) (lf 9076491715581447454732) (lf 1974385) (lf 1974385))) (node (node (lf 50029859659787) (lf 3416479) (lf 50029859659787) (lf 50029859659787)) (node (lf 67624059232307) (lf 9298275998224501112872) (lf 67624059232307) (lf 67624059232307)) (node (lf 14564384979) (lf 1157559254988521498) (lf 14564384979) (lf 14564384979)) (node (lf 9372063017957968232630) (lf 9002749776382260445198) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 125905692598437) (lf 981897981551394894) (lf 125905692598437) (lf 125905692598437)) (node (lf 466993) (lf 9371900852629469298742) (lf 466993) (lf 466993)) (node (lf 8389369933) (lf 115459526344786) (lf 8389369933) (lf 8389369933)) (node (lf 1153061709118619838) (lf 7305793443383040573466) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 12684992677) (lf 8043492070646436053020) (lf 12684992677) (lf 12684992677)) (node (lf 57729796874309) (lf 8043744299713359953998) (lf 57729796874309) (lf 57729796874309)) (node (lf 133056343867586) (lf 137449960325156) (lf 133056343867586) (lf 133056343867586)) (node (lf 3211559) (lf 801732000519438374) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 4630814725) (lf 3162419) (lf 1098969576329035814) (lf 4630814725)) (node (lf 855780697969049742) (lf 7379535384781250838556) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 7181279243) (lf 9150566962934502342742) (lf 7181279243) (lf 7181279243)) (node (lf 66528037642281) (lf 13154238532) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 7674638256168252850316) (lf 3514795) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 65425170161715) (lf 9150368779262130241576) (lf 65425170161715) (lf 65425170161715)) (node (lf 1522266157846528083) (lf 1157522970164740108) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 68727597867061) (lf 8560090967907697573900) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 10478164998020239958042) (lf 981868287690563608) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 4094124085) (lf 7896134300734210031662) (lf 4094124085) (lf 4094124085)) (node (lf 5973286937) (lf 1157532867514368038) (lf 5973286937) (lf 5973286937)) (node (lf 9445854496202495295672) (lf 9224254820455253835790) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 127005338443943) (lf 6862891436130552741904) (lf 127005338443943) (lf 127005338443943)) (node (lf 1630403) (lf 7896134307331279798330) (lf 1630403) (lf 1630403)) (node (lf 6376054815) (lf 84671790792716) (lf 6376054815) (lf 6376054815)) (node (lf 3285391) (lf 9076843004048964386842) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1812062219) (lf 3375425) (lf 9003056040948131495986) (lf 1812062219)) (node (lf 11879686313) (lf 9298140883638609985564) (lf 11879686313) (lf 11879686313)) (node (lf 14027432077) (lf 9372081032898448162936) (lf 14027432077) (lf 14027432077)) (node (lf 9150666052579047833768) (lf 134155988795496) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 116560313385092) (lf 3375473) (lf 116560313385092) (lf 116560313385092)) (node (lf 16577388723) (lf 7600959370658021179432) (lf 16577388723) (lf 16577388723)) (node (lf 64327672045637) (lf 882794047180668942) (lf 64327672045637) (lf 64327672045637)) (node (lf 9150688575524852891828) (lf 9076689873965052117004) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 10551960982613844549646) (lf 981891931754414110) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 16980091061) (lf 9372080992216517935150) (lf 16980091061) (lf 16980091061)) (node (lf 6376087635) (lf 1157540564901183538) (lf 6376087635) (lf 6376087635)) (node (lf 140204713140467) (lf 9076897040647423164430) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 10920940896786848227366) (lf 9371900831738748370960) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 117111747289221) (lf 9298239979323086733370) (lf 117111747289221) (lf 117111747289221)) (node (lf 778321) (lf 107761669537806) (lf 778321) (lf 778321)) (node (lf 3375377) (lf 7231925407792333471780) (lf 3375377) (lf 3375377)))) (node (node (node (lf 112711552966797) (lf 3293511) (lf 1098986069003452484) (lf 112711552966797)) (node (lf 133603213631667) (lf 8855256897381701435422) (lf 133603213631667) (lf 133603213631667)) (node (lf 61029271330831) (lf 17248321572) (lf 61029271330831) (lf 61029271330831)) (node (lf 138553767592108) (lf 639588120282644492) (lf 138553767592108) (lf 138553767592108))) (node (node (lf 117659959279750) (lf 3424633) (lf 117659959279750) (lf 117659959279750)) (node (lf 8120639513) (lf 9150539916047970631720) (lf 8120639513) (lf 8120639513)) (node (lf 16443416773) (lf 1157532866709061658) (lf 16443416773) (lf 16443416773)) (node (lf 140204444672215) (lf 8559982882616152113166) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 1319057) (lf 981891933365026870) (lf 1319057) (lf 1319057)) (node (lf 17114325179) (lf 8043618185729653817398) (lf 17114325179) (lf 17114325179)) (node (lf 9224371956933029675162) (lf 945864782056669254) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16980599029) (lf 747682207921127450) (lf 16980599029) (lf 16980599029))) (node (node (lf 12483674284) (lf 9372080980121890029592) (lf 12483674284) (lf 12483674284)) (node (lf 127008023060679) (lf 9298140907827865796680) (lf 127008023060679) (lf 127008023060679)) (node (lf 2105561) (lf 134150754304026) (lf 2105561) (lf 2105561)) (node (lf 3522845) (lf 9224263839749136498724) (lf 3522845) (lf 3522845)))) (node (node (node (lf 113810124955783) (lf 3195219) (lf 1108000964973805650) (lf 113810124955783)) (node (lf 134702591025331) (lf 9150512888952648220702) (lf 134702591025331) (lf 134702591025331)) (node (lf 5436448785) (lf 2105454) (lf 5436448785) (lf 5436448785)) (node (lf 16175145169) (lf 7748371178268217606156) (lf 16175145169) (lf 16175145169))) (node (node (lf 10404369013426366930954) (lf 3539325) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 11584834534455804051482) (lf 9372026947921477763116) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 14967038163) (lf 1157522971775352868) (lf 14967038163) (lf 14967038163)) (node (lf 2039929) (lf 7231871352502177021966) (lf 2039929) (lf 2039929))) (node (node (lf 99517413499013) (lf 1144027568137027662) (lf 99517413499013) (lf 99517413499013)) (node (lf 1564857) (lf 8855419040162426601526) (lf 1564857) (lf 1564857)) (node (lf 14832853197) (lf 1108000967859552338) (lf 14832853197) (lf 14832853197)) (node (lf 2105473) (lf 9002893898167406329882) (lf 2105473) (lf 2105473))) (node (node (lf 1548461) (lf 9371657643955939688476) (lf 1548461) (lf 1548461)) (node (lf 114912455614661) (lf 9371909873022863589454) (lf 114912455614661) (lf 114912455614661)) (node (lf 15638241445) (lf 115459861659686) (lf 15638241445) (lf 15638241445)) (node (lf 3326247) (lf 7748515307749944885286) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1351813) (lf 3309875) (lf 7748515314347014651954) (lf 1351813)) (node (lf 3288719377) (lf 8855274910680699322396) (lf 3288719377) (lf 3288719377)) (node (lf 1486246157188972620) (lf 9372026971011221946454) (lf 1486246157188972620) (lf 1486246157188972620)) (node (lf 1621357445551554600) (lf 115462009143366) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 12147990681) (lf 3228003) (lf 12147990681) (lf 12147990681)) (node (lf 11437512784544570728486) (lf 7896026211044618059816) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 120410953392339) (lf 1044912086343491596) (lf 120410953392339) (lf 120410953392339)) (node (lf 1675405039931916340) (lf 9224173754562449391628) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 12684861595) (lf 878304192388087836) (lf 12684861595) (lf 12684861595)) (node (lf 4094074925) (lf 9298086850338686091310) (lf 4094074925) (lf 4094074925)) (node (lf 16711885015) (lf 945847189870624806) (lf 16711885015) (lf 16711885015)) (node (lf 69827377979451) (lf 9002902898769591320590) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 127005875364007) (lf 6862900443329807499280) (lf 127005875364007) (lf 127005875364007)) (node (lf 42336097181701) (lf 9371873833230728282170) (lf 42336097181701) (lf 42336097181701)) (node (lf 14967070935) (lf 107761535320076) (lf 14967070935) (lf 14967070935)) (node (lf 3350935) (lf 1125984577426145306) (lf 3350935) (lf 3350935)))) (node (node (node (lf 15944059559941) (lf 3506497) (lf 8560181070686570725444) (lf 15944059559941)) (node (lf 16174686377) (lf 9372080982320913285148) (lf 16174686377) (lf 16174686377)) (node (lf 14832738445) (lf 137449759055994) (lf 14832738445) (lf 14832738445)) (node (lf 1007723) (lf 16509747310) (lf 1007723) (lf 1007723))) (node (node (lf 14429708441) (lf 3482023) (lf 14429708441) (lf 14429708441)) (node (lf 16577388711) (lf 9371846801737359360040) (lf 16577388711) (lf 16577388711)) (node (lf 119311307530437) (lf 1157533965415399438) (lf 119311307530437) (lf 119311307530437)) (node (lf 69827109511255) (lf 9002956940865608237068) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 122606218076303) (lf 1116985074618007587) (lf 122606218076303) (lf 122606218076303)) (node (lf 4228341807) (lf 9150485879449511854132) (lf 4228341807) (lf 4228341807)) (node (lf 6107586587) (lf 1157560356110778418) (lf 6107586587) (lf 6107586587)) (node (lf 138005018534075) (lf 7305649328194964455450) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 128104984289447) (lf 5829873772398985314328) (lf 128104984289447) (lf 128104984289447)) (node (lf 8412670170696942895236) (lf 7600977402648716738632) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1056857) (lf 9530359822) (lf 1056857) (lf 1056857)) (node (lf 3490065) (lf 9002812838871671652388) (lf 3490065) (lf 3490065)))) (node (node (node (lf 918828892453732493) (lf 3490121) (lf 9224480030123436720196) (lf 918828892453732493)) (node (lf 133053390684339) (lf 8043618172535514284062) (lf 133053390684339) (lf 133053390684339)) (node (lf 122059751022790) (lf 17248436274) (lf 122059751022790) (lf 122059751022790)) (node (lf 69826572574767) (lf 6051225687487578062860) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1261056277933719577) (lf 3187075) (lf 1261056277933719577) (lf 1261056277933719577)) (node (lf 16711622839) (lf 9371909852132142661672) (lf 16711622839) (lf 16711622839)) (node (lf 65426915254343) (lf 1044919782924886042) (lf 65426915254343) (lf 65426915254343)) (node (lf 136905775308983) (lf 9224065669270903930894) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1351717) (lf 981891933633462330) (lf 1351717) (lf 1351717)) (node (lf 12819226783) (lf 9371846809433940754486) (lf 12819226783) (lf 12819226783)) (node (lf 1810525) (lf 141300532625478) (lf 1810525) (lf 1810525)) (node (lf 2089087) (lf 7231925402294775332890) (lf 2089087) (lf 2089087))) (node (node (lf 1417261) (lf 6641539521041959993372) (lf 1417261) (lf 1417261)) (node (lf 127008023044231) (lf 9298276015816687157320) (lf 127008023044231) (lf 127008023044231)) (node (lf 9445732885817342951584) (lf 97867541135396) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3490079) (lf 1098968476817408036) (lf 3490079) (lf 3490079)))) (node (node (node (lf 927837190414786694) (lf 3342675) (lf 9076897090125446414440) (lf 927837190414786694)) (node (lf 12148170917) (lf 8043744273325080887326) (lf 12148170917) (lf 12148170917)) (node (lf 14027448525) (lf 17248993398) (lf 14027448525) (lf 14027448525)) (node (lf 16846332147) (lf 9076536751577721241612) (lf 16846332147) (lf 16846332147))) (node (node (lf 120409073885339) (lf 3539327) (lf 120409073885339) (lf 120409073885339)) (node (lf 12685107355) (lf 9371756733043346669614) (lf 12685107355) (lf 12685107355)) (node (lf 135804653068487) (lf 1157532867380150308) (lf 135804653068487) (lf 135804653068487)) (node (lf 113643749955258445950812216) (lf 747675610851360782) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1026919682631073957) (lf 1080983764853276707) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 1548473) (lf 9150666024534118629430) (lf 1548473) (lf 1548473)) (node (lf 16980353237) (lf 141302814326888) (lf 16980353237) (lf 16980353237)) (node (lf 1056881) (lf 8560181047596826542106) (lf 1056881) (lf 1056881))) (node (node (lf 1433647) (lf 6862963500321660567580) (lf 1433647) (lf 1433647)) (node (lf 128107668906183) (lf 9371927887421373104206) (lf 128107668906183) (lf 128107668906183)) (node (lf 16443547845) (lf 137450094542886) (lf 16443547845) (lf 16443547845)) (node (lf 3506473) (lf 9076680881059448520742) (lf 3506473) (lf 3506473)))))) (node (node (node (node (node (lf 1106053) (lf 3506477) (lf 9224263840848648126502) (lf 1106053)) (node (lf 11142328850567662002214) (lf 8043564128240474112028) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 1044953874766045382) (lf 9372081009808703979598) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 15638257831) (lf 11946278962) (lf 15638257831) (lf 15638257831))) (node (node (lf 82209907429036952849072140) (lf 3539287) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12685058213) (lf 9372026940224896368670) (lf 12685058213) (lf 12685058213)) (node (lf 16174948557) (lf 639588121557712908) (lf 16174948557) (lf 16174948557)) (node (lf 16577880243) (lf 7748380185467472363532) (lf 16577880243) (lf 16577880243))) (node (node (lf 119859250954395) (lf 783705503086960656) (lf 119859250954395) (lf 119859250954395)) (node (lf 16845889723) (lf 8855256906177794457646) (lf 16845889723) (lf 16845889723)) (node (lf 5973401673) (lf 1157559255659610148) (lf 5973401673) (lf 5973401673)) (node (lf 136905775456473) (lf 7305712371992677990414) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 30239724216359) (lf 1144034165206794330) (lf 30239724216359) (lf 30239724216359)) (node (lf 1515681) (lf 9372080996614564446262) (lf 1515681) (lf 1515681)) (node (lf 1826911) (lf 141303619682414) (lf 1826911) (lf 1826911)) (node (lf 3162371) (lf 8560235090792355086362) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13355835527) (lf 3408183) (lf 7748524321546269409330) (lf 13355835527)) (node (lf 3288670225) (lf 9371846795140289593372) (lf 3288670225) (lf 3288670225)) (node (lf 1679437) (lf 9372026973210245202010) (lf 1679437) (lf 1679437)) (node (lf 136905372803241) (lf 137452242026566) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 12147990661) (lf 3211625) (lf 12147990661) (lf 12147990661)) (node (lf 135802102669479) (lf 7379535391378320605224) (lf 135802102669479) (lf 135802102669479)) (node (lf 1089990970819895490) (lf 1157562552583929868) (lf 1089990970819895490) (lf 1089990970819895490)) (node (lf 136905641074869) (lf 9002893890470824935436) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 1302559) (lf 981870486713819164) (lf 1302559) (lf 1302559)) (node (lf 8389107741) (lf 9371909855430677545006) (lf 8389107741) (lf 8389107741)) (node (lf 16711884953) (lf 1157560355305472038) (lf 16711884953) (lf 16711884953)) (node (lf 69827243630651) (lf 9002956941965119864846) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 1035927981128999046) (lf 9371765723749927010320) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 1459212463588810756) (lf 9298122885732774887482) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 17114587351) (lf 134149814779916) (lf 17114587351) (lf 17114587351)) (node (lf 3547567) (lf 7231871364596804927524) (lf 3547567) (lf 3547567)))) (node (node (node (lf 81000834017453136196747268) (lf 3227973) (lf 8560235113882099269700) (lf 81000834017453136196747268)) (node (lf 11289668611578937106466) (lf 6862972508620426952734) (lf 11289668611578937106466) (lf 11289668611578937106466)) (node (lf 6375989319) (lf 10805690382) (lf 6375989319) (lf 6375989319)) (node (lf 16980418765) (lf 6051171644292049518604) (lf 16980418765) (lf 16980418765))) (node (node (lf 14429708423) (lf 3309941) (lf 14429708423) (lf 14429708423)) (node (lf 3825655833) (lf 7896134297435675148328) (lf 3825655833) (lf 3825655833)) (node (lf 134704470319301) (lf 141296774529038) (lf 134704470319301) (lf 134704470319301)) (node (lf 1684415537923153974) (lf 1125976880844750860) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 270367) (lf 927837185984806947) (lf 270367) (lf 270367)) (node (lf 8523341879) (lf 9371873829932193398836) (lf 8523341879) (lf 8523341879)) (node (lf 138003542139035) (lf 1098986069875916868) (lf 138003542139035) (lf 138003542139035)) (node (lf 1144052310303523002) (lf 9076536759274302636058) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 8560118009301034123428) (lf 8043492068447412797464) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1468220762757857351) (lf 9150512912042392404040) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1827025) (lf 91269800181786) (lf 1827025) (lf 1827025)) (node (lf 3522841) (lf 882795694300626980) (lf 3522841) (lf 3522841)))) (node (node (node (lf 43433863553039) (lf 3293515) (lf 9003056051943247773766) (lf 43433863553039)) (node (lf 64324987412517) (lf 7527172388865490616350) (lf 64324987412517) (lf 64324987412517)) (node (lf 122059683840142) (lf 13288611910) (lf 122059683840142) (lf 122059683840142)) (node (lf 13503521126143666798638) (lf 8559982881516640485388) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 50029859676187) (lf 3309947) (lf 50029859676187) (lf 50029859676187)) (node (lf 16711622825) (lf 9150666016837537234984) (lf 16711622825) (lf 16711622825)) (node (lf 12618104422856315822162) (lf 141297579835418) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 135805189939383) (lf 7748371179367729233934) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 10773132750418740527108) (lf 963883575726948387) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 516145) (lf 9298086854736732602422) (lf 516145) (lf 516145)) (node (lf 6241820749) (lf 1044950569250865185) (lf 6241820749) (lf 6241820749)) (node (lf 140204578889951) (lf 9002812833374113513498) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 11879686309) (lf 7600770212876601507868) (lf 11879686309) (lf 11879686309)) (node (lf 8486466157489704943750) (lf 9372026965513663807564) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1990887) (lf 11006754852) (lf 1990887) (lf 1990887)) (node (lf 3309861) (lf 9224480012531250675748) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1089541) (lf 3440943) (lf 1044926380397887526) (lf 1089541)) (node (lf 12819226791) (lf 8043600157037493141532) (lf 12819226791) (lf 12819226791)) (node (lf 5302231051) (lf 9372026969911710318676) (lf 5302231051) (lf 5302231051)) (node (lf 1108013067185733798) (lf 108864805060676) (lf 1108013067185733798) (lf 1108013067185733798))) (node (node (lf 114908697059469) (lf 3440993) (lf 114908697059469) (lf 114908697059469)) (node (lf 31339772796967) (lf 7600842277067709333544) (lf 31339772796967) (lf 31339772796967)) (node (lf 16174948497) (lf 1157515273583230988) (lf 16174948497) (lf 16174948497)) (node (lf 9224480056519836713138) (lf 9224119711366920847372) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 51129237069837) (lf 981863889644052496) (lf 51129237069837) (lf 51129237069837)) (node (lf 138001260109979) (lf 7600959373956556062766) (lf 138001260109979) (lf 138001260109979)) (node (lf 8120901717) (lf 801732003941990438) (lf 8120901717) (lf 8120901717)) (node (lf 9445854497302812360888) (lf 7305793436785970806798) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1324087980348203042) (lf 1144052856904466556) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 2105505) (lf 9298059835337991585850) (lf 2105505) (lf 2105505)) (node (lf 6376087583) (lf 1157562559563251828) (lf 6376087583) (lf 6376087583)) (node (lf 3227907) (lf 9224317877447106904090) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1006739467) (lf 3473723) (lf 8560235103986494619698) (lf 1006739467)) (node (lf 11879702697) (lf 9371900838335818137628) (lf 11879702697) (lf 11879702697)) (node (lf 12249052440094493409292) (lf 9298276037806919712880) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 9150666052579048063144) (lf 135254024044626) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 98966516727940) (lf 3285391) (lf 98966516727940) (lf 98966516727940)) (node (lf 135802505322675) (lf 9150422822457658785832) (lf 135802505322675) (lf 135802505322675)) (node (lf 51132995625029) (lf 1157516373229092878) (lf 51132995625029) (lf 51132995625029)) (node (lf 9298276040563618513108) (lf 8560181039900245147660) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 10551960966121102983182) (lf 878304192522305566) (lf 10551960966121102983182) (lf 10551960966121102983182)) (node (lf 16980091067) (lf 9371927869829187059758) (lf 16980091067) (lf 16980091067)) (node (lf 8255152219) (lf 1157533967831318578) (lf 8255152219) (lf 8255152219)) (node (lf 13946306041455445884986) (lf 1098956382189502478) (lf 13946306041455445884986) (lf 13946306041455445884986))) (node (node (lf 57727112241189) (lf 7896107262643771342864) (lf 57727112241189) (lf 57727112241189)) (node (lf 125908377215173) (lf 9298140900131284402234) (lf 125908377215173) (lf 125908377215173)) (node (lf 17114587295) (lf 90169483231246) (lf 17114587295) (lf 17114587295)) (node (lf 3244303) (lf 9002758795676143108132) (lf 3244303) (lf 3244303)))) (node (node (node (lf 112711552868493) (lf 3211591) (lf 9224317900536851087428) (lf 112711552868493)) (node (lf 102816619602099) (lf 8043591150937750011934) (lf 102816619602099) (lf 102816619602099)) (node (lf 6375989263) (lf 10805788698) (lf 6375989263) (lf 6375989263)) (node (lf 138554573095084) (lf 7305550241306580729868) (lf 138554573095084) (lf 138554573095084))) (node (node (lf 117658348617862) (lf 3277175) (lf 117658348617862) (lf 117658348617862)) (node (lf 8120639541) (lf 9298086847040151207976) (lf 8120639541) (lf 8120639541)) (node (lf 16443449557) (lf 1157515274522755098) (lf 16443449557) (lf 16443449557)) (node (lf 136905775538391) (lf 7231817309306648477710) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 1319071) (lf 981883680853491747) (lf 1319071) (lf 1319071)) (node (lf 12819325111) (lf 9372026952319524274228) (lf 12819325111) (lf 12819325111)) (node (lf 138003407855771) (lf 1157560357318737988) (lf 138003407855771) (lf 138003407855771)) (node (lf 114852675792889672658288700) (lf 7305658335394219212826) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1044936280432255140) (lf 9371900836136794882072) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 118211393167559) (lf 9150548940839411433544) (lf 118211393167559) (lf 118211393167559)) (node (lf 1810641) (lf 115459056353306) (lf 1810641) (lf 1810641)) (node (lf 3391773) (lf 891802893555384356) (lf 3391773) (lf 3391773)))) (node (node (node (lf 87420906365063) (lf 3457357) (lf 9003056058540317540434) (lf 87420906365063)) (node (lf 11363716799950966136882) (lf 8043699237328807100446) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 7583965263) (lf 15570575464) (lf 7583965263) (lf 7583965263)) (node (lf 13577380161132323012656) (lf 6125057699778824273932) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 50031738740763) (lf 3441021) (lf 50031738740763) (lf 50031738740763)) (node (lf 67624059232283) (lf 9372062974519473537064) (lf 67624059232283) (lf 67624059232283)) (node (lf 135804250415303) (lf 1157560354500165658) (lf 135804250415303) (lf 135804250415303)) (node (lf 9150697582724241866934) (lf 9076536752677232869390) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 99517145063557) (lf 1080977167783411747) (lf 99517145063557) (lf 99517145063557)) (node (lf 1056825) (lf 8855401025763917086774) (lf 1056825) (lf 1056825)) (node (lf 6241755165) (lf 141301337931858) (lf 6241755165) (lf 6241755165)) (node (lf 9445881521099733975230) (lf 7748515301152875118618) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 11611185293) (lf 8855148809891132719132) (lf 11611185293) (lf 11611185293)) (node (lf 57730333745221) (lf 8855401038958056620110) (lf 57730333745221) (lf 57730333745221)) (node (lf 1908965) (lf 97867675353126) (lf 1908965) (lf 1908965)) (node (lf 3227943) (lf 9076599816266155704358) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1155205) (lf 3195187) (lf 1107976775717994534) (lf 1155205)) (node (lf 1450033) (lf 7527109337371195686940) (lf 1450033) (lf 1450033)) (node (lf 7181393999) (lf 9298140915524447191126) (lf 7181393999) (lf 7181393999)) (node (lf 62129453998121) (lf 134153572876356) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 936845490254913678) (lf 3539297) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 65424633258023) (lf 9371729708147047514152) (lf 65424633258023) (lf 65424633258023)) (node (lf 185823237144659) (lf 1157533965281181708) (lf 185823237144659) (lf 185823237144659)) (node (lf 66528305913909) (lf 801717706868277260) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 85837127663781805736280076) (lf 878288799225069596) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 4094124077) (lf 8043708253324154880046) (lf 4094124077) (lf 4094124077)) (node (lf 8120901657) (lf 891803996489564198) (lf 8120901657) (lf 8120901657)) (node (lf 2056315) (lf 7748524301755060109326) (lf 2056315) (lf 2056315))) (node (node (lf 127005875314855) (lf 7379400270195359711248) (lf 127005875314855) (lf 127005875314855)) (node (lf 1728707) (lf 8043708259921224646714) (lf 1728707) (lf 1728707)) (node (lf 8523604047) (lf 90169349013516) (lf 8523604047) (lf 8523604047)) (node (lf 3293443) (lf 9224416956638909235226) (lf 3293443) (lf 3293443)))) (node (node (node (lf 122891) (lf 3408193) (lf 1098976173398802482) (lf 122891)) (node (lf 11879686289) (lf 9371927859933582409756) (lf 11879686289) (lf 11879686289)) (node (lf 14832738501) (lf 88520082333708) (lf 14832738501) (lf 14832738501)) (node (lf 9150666052578913616040) (lf 135255500439656) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 116560313417860) (lf 3408241) (lf 116560313417860) (lf 116560313417860)) (node (lf 12819292327) (lf 7896107275837910876200) (lf 12819292327) (lf 12819292327)) (node (lf 12544200349672429731908) (lf 882783600947789838) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 9298262528114529304756) (lf 9224263826554996965388) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 10671579279) (lf 1080950779503992862) (lf 10671579279) (lf 10671579279)) (node (lf 12684992669) (lf 7379517383576880857140) (lf 12684992669) (lf 12684992669)) (node (lf 6376087579) (lf 1157552659529269298) (lf 6376087579) (lf 6376087579)) (node (lf 139105067229371) (lf 6125057707475405668378) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 97318121824421) (lf 9372026932528314974224) (lf 97318121824421) (lf 97318121824421)) (node (lf 8412670172896167502018) (lf 9298276008120105762874) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 761945) (lf 108861181181966) (lf 761945) (lf 761945)) (node (lf 3408145) (lf 7305712384087305895972) (lf 3408145) (lf 3408145)))) (node (node (node (lf 774704907479523460) (lf 3342663) (lf 1107993268392411204) (lf 774704907479523460)) (node (lf 102266796671155) (lf 7379535385880762466334) (lf 102266796671155) (lf 102266796671155)) (node (lf 100949364644900102929432590) (lf 11141390374) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 69826572574827) (lf 9002650696090946486284) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 153935386247193) (lf 3449251) (lf 153935386247193) (lf 153935386247193)) (node (lf 12416639157) (lf 8043744278822639026216) (lf 12416639157) (lf 12416639157)) (node (lf 9003002018649834406084) (lf 1157533966220705818) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 140204444672183) (lf 693632415322816526) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 303139) (lf 1144014369366392867) (lf 303139) (lf 303139)) (node (lf 12819292335) (lf 9297996782744185028662) (lf 12819292335) (lf 12819292335)) (node (lf 1126021967399051418) (lf 1157540566243360838) (lf 1126021967399051418) (lf 1126021967399051418)) (node (lf 139105067245789) (lf 9002758790178584969242) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1425580) (lf 6198817663272125448220) (lf 1425580) (lf 1425580)) (node (lf 127007083520135) (lf 9371927884122838220872) (lf 127007083520135) (lf 127007083520135)) (node (lf 1777825) (lf 135250265948186) (lf 1777825) (lf 1777825)) (node (lf 3359007) (lf 9076743930354720194596) (lf 3359007) (lf 3359007)))) (node (node (node (lf 113811198828687) (lf 3227987) (lf 1126015363751723090) (lf 113811198828687)) (node (lf 103915996995749) (lf 9371873817837565493278) (lf 103915996995749) (lf 103915996995749)) (node (lf 7583965257) (lf 16375881844) (lf 7583965257) (lf 7583965257)) (node (lf 16175145137) (lf 8560027917512914272268) (lf 16175145137) (lf 16175145137))) (node (node (lf 10404369013426501148682) (lf 3359103) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 11585104751533025091610) (lf 9372062976718496792620) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 135804116164807) (lf 882795691481792545) (lf 135804116164807) (lf 135804116164807)) (node (lf 66528440393833) (lf 7305658328797149446158) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 125906229502117) (lf 981902372551442467) (lf 125906229502117) (lf 125906229502117)) (node (lf 1564849) (lf 9150566945342316298294) (lf 1564849) (lf 1564849)) (node (lf 16980353243) (lf 1157560358258262098) (lf 16980353243) (lf 16980353243)) (node (lf 1056895) (lf 9076680874462378754074) (lf 1056895) (lf 1056895))) (node (node (lf 1417357) (lf 6862945485923151052828) (lf 1417357) (lf 1417357)) (node (lf 119310502125765) (lf 8855419053356566134862) (lf 119310502125765) (lf 119310502125765)) (node (lf 2007269) (lf 11140972582) (lf 2007269) (lf 2007269)) (node (lf 3375401) (lf 8560172046994641551398) (lf 3375401) (lf 3375401))))) (node (node (node (node (lf 1613957) (lf 3326259) (lf 8560172053591711318066) (lf 1613957)) (node (lf 7583703087) (lf 9150422815860589019164) (lf 7583703087) (lf 7583703087)) (node (lf 1486237360290627594) (lf 9298276023513268551766) (lf 1486237360290627594) (lf 1486237360290627594)) (node (lf 1621361843598065704) (lf 127556637229126) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 14295474329) (lf 3260771) (lf 14295474329) (lf 14295474329)) (node (lf 101717107957927) (lf 8043600163634562908200) (lf 101717107957927) (lf 101717107957927)) (node (lf 133605361361107) (lf 1044912088021794828) (lf 133605361361107) (lf 133605361361107)) (node (lf 1675407238955171892) (lf 7305793435686459179020) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 14832345243) (lf 900827138327379996) (lf 14832345243) (lf 14832345243)) (node (lf 4094074909) (lf 9371873826633658515502) (lf 4094074909) (lf 4094074909)) (node (lf 14564384921) (lf 1157540564095877158) (lf 14564384921) (lf 14564384921)) (node (lf 68727732002907) (lf 9076689875064563744782) (lf 68727732002907) (lf 68727732002907))) (node (node (lf 127005338427527) (lf 7379409277394614468624) (lf 127005338427527) (lf 127005338427527)) (node (lf 46734143692805) (lf 8043735281518988918842) (lf 46734143692805) (lf 46734143692805)) (node (lf 14967070927) (lf 108861046964236) (lf 14967070927) (lf 14967070927)) (node (lf 3416479) (lf 9076897047244492931098) (lf 3416479) (lf 3416479)))) (node (node (node (lf 24740957921293) (lf 3522881) (lf 891820485741428804) (lf 24740957921293)) (node (lf 16174686353) (lf 6862945487022662680606) (lf 16174686353) (lf 16174686353)) (node (lf 990906280989720716) (lf 10805673996) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 16980517093) (lf 16778215534) (lf 16980517093) (lf 16980517093))) (node (node (lf 12282175623) (lf 3506545) (lf 12282175623) (lf 12282175623)) (node (lf 9076653869361651925158) (lf 7822338313941447966760) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 134704738771155) (lf 945833992576573454) (lf 134704738771155) (lf 134704738771155)) (node (lf 69827109511223) (lf 9076743917160580661260) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 12819095695) (lf 918828887084204067) (lf 12819095695) (lf 12819095695)) (node (lf 4228341791) (lf 9371846808334429126708) (lf 4228341791) (lf 4228341791)) (node (lf 67626072694811) (lf 1157562555134066738) (lf 67626072694811) (lf 67626072694811)) (node (lf 1144052860663513306) (lf 7748371185964799000602) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 128105521160359) (lf 6862891440528599253016) (lf 128105521160359) (lf 128105521160359)) (node (lf 8412670172895966150788) (lf 9150503904843137646664) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1056849) (lf 134149948997646) (lf 1056849) (lf 1056849)) (node (lf 3522833) (lf 9076599815166644076580) (lf 3522833) (lf 3522833)))) (node (node (node (lf 918828892453707908) (lf 3162443) (lf 945864780781600838) (lf 918828892453707908)) (node (lf 133053390700723) (lf 8855274911780210950174) (lf 133053390700723) (lf 133053390700723)) (node (lf 999913480378695822) (lf 13154656324) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 62129856700463) (lf 6125012663782550487052) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 1515673) (lf 3195259) (lf 1515673) (lf 1515673)) (node (lf 12416622761) (lf 8855419032465845207080) (lf 12416622761) (lf 12416622761)) (node (lf 52232641470535) (lf 1044919784603189274) (lf 52232641470535) (lf 52232641470535)) (node (lf 135805995245751) (lf 6125057700878335901710) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 29139809902597) (lf 981894683016511560) (lf 29139809902597) (lf 29139809902597)) (node (lf 17114325167) (lf 7896134305132256542774) (lf 17114325167) (lf 17114325167)) (node (lf 6241869909) (lf 1157559257941311558) (lf 6241869909) (lf 6241869909)) (node (lf 69827243729007) (lf 7305712378589747757082) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 26941055082509) (lf 6715326497336932417564) (lf 26941055082509) (lf 26941055082509)) (node (lf 8486466157489772093634) (lf 9372062992111659581512) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 23757406242) (lf 107763145932836) (lf 23757406242) (lf 23757406242)) (node (lf 3522847) (lf 1107975676206366756) (lf 3522847) (lf 3522847)))) (node (node (node (lf 927837191354318991) (lf 3391829) (lf 1108019656671527022) (lf 927837191354318991)) (node (lf 134702322573477) (lf 8855419026968287068190) (lf 134702322573477) (lf 134702322573477)) (node (lf 14027448521) (lf 16778535034) (lf 14027448521) (lf 14027448521)) (node (lf 16443662547) (lf 9224110704167666089996) (lf 16443662547) (lf 16443662547))) (node (node (lf 120409073901723) (lf 119859854393379) (lf 120409073901723) (lf 120409073901723)) (node (lf 16845873339) (lf 7379517380278345973806) (lf 16845873339) (lf 16845873339)) (node (lf 16577716439) (lf 1157533966891794468) (lf 16577716439) (lf 16577716439)) (node (lf 113643749955257345633878072) (lf 9002758783581515202574) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 1026915284316102788) (lf 1080983770423492698) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 1548465) (lf 9298239977124063477814) (lf 1548465) (lf 1548465)) (node (lf 14832803997) (lf 1099005861085216872) (lf 14832803997) (lf 14832803997)) (node (lf 2105599) (lf 891797395997245466) (lf 2105599) (lf 2105599))) (node (node (lf 26941189316623) (lf 7379472334386467536924) (lf 26941189316623) (lf 26941189316623)) (node (lf 128107132035269) (lf 9150666037728258162766) (lf 128107132035269) (lf 128107132035269)) (node (lf 16443547813) (lf 107764085456946) (lf 16443547813) (lf 16443547813)) (node (lf 3375405) (lf 9224254833649393369126) (lf 3375405) (lf 3375405)))))))
set_option maxRecDepth 524288 in
private def p36752 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x300646688e2977707dc02b4ac583de015a557c6870bd9220e47c8882955b441c0c5472b9136177a393c7850f021dfc603865d18011c8629f8c948e3f1e043bf871f0e421c9c3958c2c954f1e143c18aaf154e184c55647258d0a2b1238fc7810efe1c945d8871f17751c963928719175d442e88583c8a293222442a50d7a1ae10923c7c78f0009451e87587ea977f10b45df50cd8f0a1e0c866479d8f3a212a8a2c0050f331e643cb5143884a450685883c8a27f1e743fa513d8fea0f3489dc79d10ad44e642783cc8f5b23843d6513789f200ac06a50fd82b243f40c750f782b20a5c87b90f0a26b05643c287830c5a18bc1f481ab0792062c885c85511121fca879c12701a92df63c287830c2e18645be50cd8c2e186460d4c9589c22dae1e6849b1533213c470887490f72334431479182b21e143c0877f15321d0c39f82eb0bc6179c2f5867d0d061a243458b6b0f2221ec69d8d3519a634ac259864d0c9e444421381f719ea325400a803121770ea457cc8430f121e1e3c3800490f70bac43d818506f60e2415f82eb02b21e143c18781070619343279111084e07740e881f705162be46a490f31a0e005440a87890fc2058c0d5862f21752be60ac90cd21ce43b457c50cd9a124334878884311ba205257cc1590efe099c57c8167052e00546a750cd99fa442c6474af984ce2ce457c8d018cc2437243dc1590f0a1e046a08d731aee43c440a87890fc2193c88881dd1a02099c40cc01502cd1e4617581590f2234d46b98d7721e220543c487e10f0a1e04326864f222210ec0ee8d011936099c00881668f230bac5b58159103221dc43d87910f32218c40e90f3226a43c466987850f021934213913b0c764332878c15921e144d669e90e722223422879c15921e634ea40cc2eb16d644d440c8d3b052e363240cc159226e0a5c677863b007214f424c84ab003e0efc213842310c61e44888881921ce342289bc7830efe34f489d849b0d821b0c615513585d62dac1bd818507120afc0ac9137226a126c24b913b227214f4676513b8a7a334a89cc7850f02093440b878d11961b2c364869321ba195c5bf51378f061e0469e8d8d19de14f45bb912316f144d6175913519a618ec88151358f0644d429e8b76a26b1dfc35e853d16f52dae0c2837b07120afc0ac87831a7235bc6c38d89052e093440b881d0f1a1e64465887b16d644d426c84e11aba00ac1f283f9212e35f437b8b76a26b35bc6c487850f061e042ea85c90d92125c37b86931afa2dcc31683f90a052dae6b78d870f061dfc2ea85d109ae3514259849716d61af45b651338f3a1fa2898c1af225f1e0c3c085df1132227c3c487950fc221e40b2849904c212ac359512d8d1644ae1868740a25342b443951118f0a1e04888509f800a427c0b34a998ba2172454c8552815b02b40064b638cc619745b151278bce17843c18781224e126425586af18f12cde0ac8b36a24f179c2f081590f061e0443d8799103a092c13086b118f1449627090e2a2471a54349824b224342a424c511f911221ea88cd1190bbd447634c911b8bbe126488cc89f222f22bc43c511583a2193a889c01d030544460f8864ea21f1e143c1877f170a2df432d8b64a21b0fe4316510b8966004c1d451098312441e2ef87ed11c2226a882c01f0019438e24d824d215321ec444881c966f080c0c74a998a5206143c0877f07120dec1cb86890e820bac18690e30bda2b1415f8a9921522cda85cc1af03192cde59b90b9220633ba59bc18506f60e2415f85d90baa0e0c31d8d891aba17dc2fc85fb0bde0a5c6c3828b1a8a100c6828d7d04ce0fac59b50b9807242e421291031b1211246b0510382b20a5c86ec5df21ba093254cc3970bda14a469c8cd30c7600e454c50ff80360032562c7830efe2b0e27d86e8953306140ac87850f020e341c483830bee17e42fd85ef1a760a2c67a8d37038e06bc54c81f721fe194a54ccd2b0f061e042ec85d1087e32542168ac515861a5454c51018c9a43fe21390c0a1c71a243c0877f0e820c3487150fd8fda1e3440b824ca1f717843c287830bb2175430284050c6d43e600e800ca1ef063c87ad08b102d43ce6c690f1852e0932877c89f0bbd43b640a90eb91ba1f82874d0e721ba177a873c2670495438e87390e28f5723743d550e78bc21e143c085d90ba20e3c1c4838321be193c0f881f70516049421f801f099202da872d08d10c5438e2f090e18f0a1e0432650df8f061e0426586aea1bb227c86dc8af1035436621190d7800a218c466878ea1ab180c6c450d38d862cca868c6c3219f1b0460250cd8072108a865c7830f0209fc35850c78072431a864d0b70849431e2ef84491142431621290c39112219a860d0b7084542fe3c687ed031542f6013800ca177341c0d78d8095cf1e143c1877f15de2b9c32e8a94a173056485bd09510c542d621290b3879a42c684c8860a15f217c856c8dd108542ae3c1877f09ee1ba2854c02b09f21294853c0d301460032852c7850efe2ca4597865b0849428e011800ca1430a04358509f8fc223743c3509d8bbe0f3484dc89b21332384427509799ce14f46b750958f22424e44e85de95f71e0c3c08afb16361a5458e509197fa19745fb508f89f212a2846c8cd1139422e47087eca11300e42248424a10f05640c7424782b6091a842c15b0491) (ReplayFast.packedGroup 6 0x33d60ab815b19e947d63c1877f23e91e4e3c98004a3ef1e0c3bf838906f60afc33d860923eb14043744b8187262e028e5c5d50bb210143c287830f0217c431b862d23c6179c8e550a18f061e0485051f3814200328f8c61915d547be2ff8180a3db185455e51eb8f021dfc3c18c350f0a30cc2ec85d5081247a65f091e78c2631c28f2c7850f0617542ec84050c6e1dfc42d8bdea3c71e143c185d90baa0e341c481c5080a181c3164b8189aa2e028f0c53b1b1d475e1d4879d02c9428634090a0a1cb08440d247bf8f4e1efa84dc3c51947426c2ef4beb8bb20e3c1c6809897d31e043bf82971b222f9e3a08be586221e425e0c5f50f0a1e0c30381bb0c5d2d0614b82d292cb22642ef48df806621262ef90e5084105de8ee8b4104c2475c3c087850ca607743bf89650f062fa45f58be70bb217542e881770d262f9465190e10bc2178c2f785f909ae212437b86131782100c8558d4f11be3422424cca11a06350c008884899471e043c281f10ca505de5a091d70f021e14329877f12ca1e0c5f48be7194605dc3264b41a3ae1e043c286530efe25943c18be917d62f9c5a091dd0d2a07c4651cca30f021e1432981dd1a0e438400885ef0bf236046a486130c2a477e1d2879d02c547763c287810bee19328edc7cf11da1f028ecc7a31175475e3c0878503ee194a31bc6370bc218d242dcc6918c20fac63846b9917a216a359c6b90bc61aca8e7c38d22fb0e240e64b878f0a1e0c0bb81690c6d2e163c287830f0217c435785e70c592e062fe8b7b803e0efa5b6c02b00192d760458a138f7227263d087c301b9269e014800c8f4b42b442642d3a39e0b4c2f78c7085a7473c3bf8783170a1e145c08781170e1dd42ea85d10c9e193416987a50b6e16ec28785130a2e2db45ae89c90756135c348809f14260c9c3a988eb0f3e256445b89a7167308ac33947a585a61e043bf8783170a2e1c3ba85d10b921e94349869516da2ce405280ab1392284c0a58571064e45f43cf87cf11d604543a880e30aa615045bd517d8efe1e0c5c282d502961f0406c47a5a39e1dfc3c18b850f0a2e043c08b870eea17641c7838d22fa284c0a48571064e2a943a9836d11d623cc3cf87a5116e1f4c339811908f600ec04c89a6a2fb1e143c0864d0c9e473c3bf8783170a2e043ba917d0dfe23543d088b912b2269c8eac22b08f619ca190c3210ea545f616a82cf1392027459c4aa5864e15c437f875312af234c3c6c8ed11d50b4e3bf8783170a1e3455282d309221e048e78b870eea255c8be8b6c92b317641c7838d12b145f63c2878318e2132487d862e92b3013c04c49578d26143c2b486ff097245f4469484990920ea246fc3a3002a2126425913302cd1e363c687e98cfe437a3cec7e70f2b2224424478d8efe1e0c5c2878503561e0432684270c9e07748e78957170e25641c491d5167245ac0b4868d0bda097c175878d0d262db426487951a06350c0b080150fd21e741d447958f021e1432783890c0e46ba3c6cd810c0e180c6928d8d1b0e46dc6c7818d0c721fb43f8878d0f2a237c46787330d9614a426c84a8a3ab1dfc3c18b850f022e1c34a8c78a39f1dfc3c28b810f062e1430a8aa50c220e341c491cf23a744440e751d191ae23ba8e7c77f0f0a2e043c18b850c262d7430885d90baa17e420447c78f4e1f1a8e6cd850a7635aa8e5c2890d61210e2ef88432393237444c51c78ae20c9c08a91c58fa61e944798752a3870e0c1bd8791062546de34491b6861f1a2c187825ea38300dc21051bf9aca11246c550cb8bfe1a0486551bd893621e60028879115e1e4a8ddc137020546e6883818ea36f1e043bf873f0a9e1e4289dc7f522760f2a8dac4f9235546ce01591aaa363189c38a51af846a05a40e24a03a35e0c6c18b8a02a35f27f41928a20a35b1dec28485890b8146ae1ca83e6a33b12148ce5185a30a04628d4c37b0b92050a8d3c5f3077d46962e0888d0f3e21ac217517f8b8245fc25d51a38b82468c3b051558b8245548d1c8f7111546868cc8552a33b0eac202518f8726167c8ce918ea33f0eac2bd843ea33b15cc2ba83bea33720dc1b8518f88fe463c2ee519989461294344855694d317e41de4a4994d2019c0328a4894d329a40318b0ea32f07140e78607035146561c983bca32705a40e751918cf61baa8c7c3f708bd46361ca83d300191bb637685e70de1462e343825ca31317ac00651878f4e225a8c2c5c10f9e23b444651818abe4602400c8ed100146062c49180a30705442c180550249460628284930b8212dc8bfc88d22fb23b443f48938f4a224c2e048f791f223da8bdc53d1fb120864768820a2f314943895161869e0d4467ec02d22c11f2646687c899f333f467c8390a2ef17cc1de5175841e076a8b9c68b04bd323e3158714991b323c6468390a2e30d3c0ed4d0b9a1634341c8482391ae208a8b7c6830bd945b633e85eca2d705a4198828aa2d317bc2f65167866208d41c851658b46154a8b1c02d00190a0e14181b9030145461c99150a2c318340d4515f84fa02ba8aec68b0bd9456e225903a90ef21ec43b48e79112239a8acc2eb22af07c40ec47af80da1fbc46687ae8ecb0c340ed43df872a0f7a2cbc7770b2e1d928aac7770ec9454e1b888bb117a20ea8a8c4c9094d453e00080f70f961e544328424a29b23b445b514b90ee)) (q (ReplayFast.packedGroup 6 0x1f0c46b87b88157303c0558b4e945f17dc86f49cf8efe1e0c3c28c3110fe274416a8517029600ec3c08c330eea17642e4838f004600ac06c87c10f861e7c3d087cf111e1cf451c811b23522a1c51785c10b32273a517c77f0f0a17641c6838f012e26dc2e48471139f117c601487f8efe1e143c18c3110fe02fc06082d30dda30743608c7c90ff005c3c2877f10b7262c00648258f021dfc3c28c330f0630c43498695181e02945a747c591f2209237cc77511d61d4a2ddc8d908df22543e240738f0a1e0c2ec85d500e6101423785ef0c6e16ec0f891e288df17542ec8073080a1e143c1877f10b62f6c5ef887f00e6216c2ea85d9080a1dfc3c18bdf08de1be46c08695167e1e143c0838d0712073c4dc89b58bf6193a37cc07308de17543bf85d9080a216c3c18bdf071a0e2454481cf0bf61e0c3bf8bdf15121e143c089b518f101ce3c287830efe17642ea838d07120e4c00f8073080e1be46188bdf12b22bbc4d381cc92b3185c63846f98bb2172422e80730bb2175420389590df126d634a8b85167d2566634844918e91e8e6ac84491af91be63c2877f1796479c60140738bf21e143c1838d071201cc31686370c0e44440e240738bf201cc3c1877f0baa1be44ac8c108df7009400646f98c2201cc3c2877f0eea17642ea838f071a1bec55e81770876467404c8c0f181226d40a6847b045619cc45b88b911761e7c3d087a311d61f0c46a883b17422d2460686f9145e0b5416489cf01860b4a517c77f0eea036451746f98efe1dd428b86f9145f273c04e80bd018628bc53d82d3064e0d141b84c0d8efe1dd45d08b4923021d4c1b483270dfe28bc28b8c0ca3031dfc3ba85b70ae21bfc51782d5181b02744e74ba18d2a0b3c19085b70dfd2af62fc842721c11cf619381188df701cc23786fb0c2217e42ea873d12b34674870473d89b20e4c3c287810efe1dd42ec85d10b920e3c1c68c0f23fe10ec04c89b5029a11ec1158673116e22ec3cf87a30f9e224455e8c0d094a15442a9874101c603f45178571064e045237dc6110bf21e143c187810efe1dd42ea83890bce18bc326864f233a256460789b5029a11ec1158673116e22e445d879f0f421e8c47588d511221bec6048abd2302303438b868b0e7a45ac5d08b49062a1a543a646fb8efe1dd42ea85c90712460c28186bb0d0e1b7c8b582d316920b2434a86faa3071dfc3ba838909421a34606916b0ac62d24190c695064146063bf87750ba217241c48509157a30342a8868d22d62d2434a82cf0dfd2af62b191ac88df01cc3c287830f021dfc3ba85d90baa17442e4838f071a47742fb846f0726007c26a843b077a303c60886af0132101c33d867d0cfe26d430885030aa2053423d822b0ce6302460688bb0ac61e8c44891ac88df1e0c3bf85d90baa10148e5885b17be472c2fb838d0712474c2ea85d9080a472c55e40738f061e042ec85d5095601cc2378693080a31e435991cb167226e455e4b878bde478a5c2c1690c9d2ce63c2878115ef17dc3274abd98e22a263c2877f1512184c8f84a898f0a1dfc8f68bda90ff21fc55e49b9871a0e248c9487f8c2a31c22ddc7850f0216ea237c07308dd16ee2f7864e8b6b1f0c46b888e88df1dfc3c1878509561e042ec85d5080a47945ef885b0bde2e1432791e318f22e1c2374569802e003225bc7a30f7511be34c8b5080e747f43c1877f0bb20e3c1c6843b240601cc0a68099137101ce3c1877f2406007c1c984ab0bf20ef48fe843b00e616cc2dd85050a2230844e984b701c61dfc3c1878518621dd42ec85d5071e0e3406180bd0132101c1698a89137218441a2846e896f1dfc901878300e61414610851113a616ec2d987851862007c1c984ab0bf20ef48fe843b0ad21dd42ec85d50ba217241c7838d0706049451d8327096e155c38b875111d61e7c45b8099080e26e43088b388b17112460244b78f061dfc615877f0f061e1461887750bb217541c7838d018602f404c840705a62a244dc8611068a039c237c22b0ce604c445a807591f21f5a039d20323fa007c1cc83930ad21dd4237887f00ea01cc2e04075a3fa0e4c1cc801f240611bc255843b0ba20e3c1c185b500ea049425b40758f061dfc2ec85c900ea30ac2c58a890b321174602458b81f6003405c80b080eb1e0c3bf85d90b92162c2c78c051512117c03a800c896f15a43c1877f0eea17442e48af71856154c2ab84910e2e12dc3a891d111012bde25587830efe1dd48c0858f18422a2405e80b080e701cc006487f8ad21e0c3bf87750ba21724446879f10fe23ac25b875109221c5c2a887a98a7630aa237c7830efe15a43ba838306c60c9c18d832514762ee457b918301c603f407c800d18562a242c780730b82222c3d487d7026101ce3bf87830f0a30c42ec85c908de11ec60289b900e6117a901c01f072612ac2fc83bd073215a43ba85d90baa1a4c28784bb10fe22043cf87a111a623bc3a983690dfe184420351fd895647f4900c39323fd47f690091dd02ee1dfc2ec85d5071a0e2487085fb0bde100c8fe86931a9236041cd8615039e2af28fed1fd18c148068ee817709561e143c1877f0bb217544c58c310d2647fc6a4839b17b6100c2f790e0a3ff17e45bd51a7803e469a8fec7830efe17642ea83990736100c5ef40dd81ba476c08c51fb91c2232a8fcc2f321b9) (q (ReplayFast.packedGroup 6 0xe3c3ec8099137622dc8f58611009a1dd445cc8b923a91f663c0877f131e005c3ec49918d061d0245bc01f0f021dfc4c787d98fb2003243fd13b03191f6601181128faf053416a8517142602223e7c21103b51eee3c287830c0a19c61fc887e83271824338411383261f3c3eb83f90f76064c3eb85d90c0a044c2e4846323691f5e3c0877f0f0630d40268c710c2a2bc43e9c3bd071a0e240e747cf809a1e043bf8783186a2f843098c710f061e140c986050c5a17cc3c0877f131e044c1f284f90f751ef66648cc50dee332a3ddcc61009e31e43c0877f0baa174463684d70966304a338c6852155064e0c9801f003a16ee2ea85d9080a1e143c187d9170e18da0fcc5ef0c5d064e08987810efe263c0064113805607e43bf87810bb20e341c780971376044c3c287830b920dec31b84650b76064c10a45bb8f021dfc603804d166a197c2dd41f98efe1e040268783186a47a4089c1130efe1e041e989bb071a0dec60381f9005208542ddc7810efe301c59a8067198d166644a87bc87a70e3c2ec838d012d07e63c0877f009a0e341bd865f166a00a410a41138bb217241e98464817308ac23d8086809f2ce43c187810bee013c05c86b30d5e0a242f3802b0f0a1e0c1c48029235e18bc3ec40b9809e00ac26a80b8809f013c37c87810efe263c006801f0173472c8f540558cf617c430185ec809f01343bf878123ba013c4dd847b0456015451e801700761a443c18c35131e1dd40fc811301c615a445b8611004616646038111151602e42dd89d48b3317642e48462822305340328599010e1ed43dd88f9117a1f5c3e8813306c60442089c9910f021dfc3388c2d131e0e3c2e4837b0c2200340898a8b0046050a338c5d10b92155c2a9867d145d044e026847b045605343c0877f0eea17642e4856501ce044c3e987cf112a23b445f87b70ce2021c228806108c6301a4c8c7810efe263c00688b780561f6602687810efe17642ea838d0712073c2038af112b22f8239ec571238a1cf23cfc4f9019d1e262fe8b3e8df31e240718691072a1e0c3c0877f0eea17642ea838f071a00343ec801f013222dc3cf84090c221be40a585bb186a471c51d45bb82960b5428b80d90b761bfa3cfc04d0f061dfc3cf86f913a6184c4e648b78f061e0405180a10d651e7e02687830f021dfc3ba814b116e471c61a89bb0f3e2f8245bc04d0f061dfc3ba8a3b144e266c3cfc2d50c261e7c8ea47c391e61e8644a87d28f3f052c3c187810efe22dc45c879f0f421f0c06c85b70a2e30d45ae8a3a8df301343c0877f0eea26444e189d508f608ac2b883270ce6453437c4a238cf617b21f3c3950bb217541f383e113eb18142044789872a0e0c1bd878913ea0c4c34088990bc242824fac67d0f061e042fb86af0d620e5405649b78bfa17b244cc5f70bd91e262e88383071e04943bf89d1136e28e42f185e70d0207640ed81dd23ba109c44c882519a6056c0f88788904b209451b8a2301de27d244cc3950bb217441c791a900ee0f8c21f83ad00191e263c28783191633c466780110f123384317862d03560fa41fc91df19a91e2638f804d0f061e043bf85df11321e243f081630356185441b8c350e4630aa412c82514ca039c5d84a398f061e042fb86af0ba217648ee84d5087d27463c0877f0cfa1d024dbc5f70ba217243f4855493170e5433f908e91d71e043bf87428f4f1e9c3ef48d3a2a619ca41bc04d0f061dfc5dc86151565209607580e5150902ae17990e280e734846c182971a6d0136055877f0f0a013451c87d913162db43c2877f0f0201cc61947d98f061e0405380a90d6502ae63c877f0f0a013451c878118661e0c61886930d2a02aa25cc8ef0f42220425c404d8f021dfc3c28c33064e15c40a48775009a1e7c3e788eb0ea2045407187170f0a1dfc2e885c90aae150461343bd8bf64442164c601077905de15a86ec8177052408c404d8efe1e140a4878318621f0402689d10a2e0b5406c404d809a1dfc3c285d9071e0e3405d8099136d02ee3bf87830f0a30c441b8c1d0a1222343ec8781186615c40a4804d0eea05dc1b282c905a602ec54385950b8204d40428c4282ef234c3bf878502ee2d3c3c18c31106e3074284898b0eea209405086fd0d820b4c05fc0bf001920de3bf878502ee2d3c46988370f0230cc1938149009a1e0c61887750bb20e3c1c680bd01862a1c16982c9068a0dc441280a50132303c4db850f044e088c37f8aeb15ea18444dc4177906e1f643e087810efe1e146198327029201343c18c310eea17641c7838d059e2f6c4e881770b66142460e80bd01862a1c169834506e204d40308095136e300c3c2877f06ce020c09a80bd150d05de3bf87830f0a30c4167878118661a543ba88d30dfe300c308877f0f061e146188261021601344c585d9071e0e341c48099136e01040bb8c09151207340e7802921f130262ec85d50812007c1d580b6980701346214bdb859e052428b80d897431e0c3bf860b05661a1c37547fb917a1fea5c2c01703de05fa06ec14b01b92d7619386f896931e0c3bf9190967f1e0c3c084c70cfe1aba4e7c37101b620e442dc8d70f8501363bf8785002e013442d487f8be618b2026c77f0f061e14618887f13a20b5428b803b0f0230cc4e785b90ae215b451c817700aa013457a89b704462af60a58b5c94f7) (ReplayFast.packedGroup 6 0x29cc8e781370f061dfc6948d3f1b0a362c0ac8a890fbe1bb4067828d013604041758d0121f91f7e2f48023001a04dc2f087850f021b9c5ac83c5819a026c88a810084932a9c30187850f061dfc2e885c907060dec189855503b607f4124828d0dda136464087df1a42348c6888d1f19a214fc179849b17562eb45d888750c26196c470884f07891f7e38f8c2f19a61f7c69a4c2f8e3e30bc619844918691f7e29f87de986b056484e4c3382b21e143c18ce71ade0bcc29f849b17562eb443a8615217d30be3c2877f1afa33846b582f30a7e2ec424d8bab10ea196c470913897a30ef40e34b7d8f0a1e0c5e88c230c322b7a124c38306f60c4c0ed81fd0b9217442aa82490e3e31746888c2f19a109261c1837b0626076c0fe85e70bc21e0c3c0838d07120922553cb7d154d2a4e3c2878315252df62ec85c9026e11745be4aa78c0617a43c1877f07060dec18981db03fa13ec376828d004600340078c33186a30e46308d211a222a9c6684c618c7231760ac91b898870bcc6704c399a5233c465381590062063c3ccc0050f321fca61ac5e90ad130ce1c1837b0626362c6be8d3919ce2a9e1798aa6986300440b14aa78f06473c5398aa7150e185c30a8b8c985f056c8fc4c2d96e204ba607c023181d2dce1bd8389057e1e046c58d231b1234e46b78159052e13841698b730e3a306e38d90e29823347c668875f09c214fc60c4b718c1e17a41c68389004600345b890f903892dc600f90fa849334a469f8159031e1fb44708817049209843588d8f04ce0ef46854a1186f60e2415f8d5d1aca358468c8c111a5d1e5e14b83cd1a7e214431c875f119a22b433540e98bbe00143cc88a080a3003c1bd8389057e1e141698c1b0ebe34a46788159031e2dc43f9888910aa1e5c1e680050cb600c40748ca700a2284260dcd911a4e34f467782f321f92d662f4838f0bb20e340118137001a2d6403c412f8f061dfc2ec85c9071a0e0c1bd8ccd195e32f4658815918260854663846503b618e41758313025e330c29d87df09b22c9659286ec8fbf05645ce45098f0a306a097c0e303b6331c35d8c390bd2179c3c287830efe124461686e7095203fc22489c9160a165409787df1082221c2738509162b301458d865d17fd2c163c2877f160a2c52616c7830efe13ec3764c1ba1fa2d8c1694c13982633325c1c71d17052f360fe90fc97672d7c35f8bf096df1e143c18c1b0d7e2dba56cc78515b12e2e15880d4962717a4012800d0bce0e341c482b11626096a056c2b1015a096a577c6bf21c52a1e54487850f062a1c38e8aa7176618645c54a878f0a1e0c3c08a8695d31e143c081870cba2ba438d8ade95b32b648668bcc95131e0c3bf804d15122bbc30b8bde984f1ccc8a5849a983b1e0c6ae8d7d1b1235bc54d84e115ba1afc56d90cd179d2c4e0d0816f232d2a463c2878315212c4630a861716252a4e5988a930c322c4260bc71b16d5304e1bd8389057e331c6578ccb196230463af8b40981f04dc06a4add8f061dfc0268c210c2a2b72606c13700460034080809b019d302686e8d3c964b0a3486e4a91964a2a4430a8b22980f1afc86e4c038bce097a5f0c84f15152f6e26c909c97b300340078bb9879a001442788e10f152e7688c849a96fb17a45adc38f0bb20e34011800d00f62d6600b809895371e143c18a9b16fa2d6430a8b5a973731f414b8c5c96e3364487b8d3e959b34840398aa1a1fa34da54dc7850f062a84551861315352b2e883818c814317a400685e704b602840664a9d96de2a7430a8b70956b2b2c566861315692bbe3c1877f15122bba5c3cd7d0f462d763af866a931f1e0c3bf898e961f1e143c18b1b1632184c5874b0597ea19745f7498f931e2d7435f86bd16092d763bf8783131e0b4c3608b2696af008c09b808096a721843358b4f91c222aa59fc38906f60afc03982d2966b184c56d4b0d852e34d257acc170e3a3062575c5e90bce2baa578c8a30bbd2bae12e8ab3804604dc0068aad814e0402545c4d907992a1e6178ae90c322f62539c5d90baa101a525c78105a62d5438d8b56947b1ca4391804e947704dc0844a39945e2ff451bc71d17f528be3c0877f172e2e7438d8b9a944f1dfc0278b2f0e462c32509c6630cbe01324eacce70a82362a4e9c15915592736026865f165d27263c2877f14ee29cc32e8a4a938725cc2ef49ad961e2f2c32e8bc48d5329244d646a18d421aa42f649bb8b421dca4cdc5a70a05263e58490d316492356247823f012d22e624285750bb91ab6356857d0eb522de3c082e30d4a1c42038c07100191f6619387508b7717e41df45b5873611cc2174513804601e208cc14d008215bc08c450f82920c8c01f8118822719fc1cb84cb094d036616a8517017b17042da80d8809f1e043bf8783186a0e3c2ec838d0fb202644dd814d009e275416a85171335013e2ec85d5116e013c20486110226008c3bf8781071a0e3c3ec809913761e0c61a898f009a1dd48f98b53001a0b3c0518c130a1e1a5c37f88d511ae22e2027c11300461dfc3c085d9071a0e3c3ec8099116e013c3c18c35131e01343c2838917c2184c28989d523e62d4c006801d014616ec60986971b02008c31b81c50c0a08441f280bd00f1144e3c0877f0f0630d428985d9071a0e3c3ec80991376053416a899b93921dfc3c085d9071a)))) (q (q (ReplayFast.packedGroup 6 0x2c7458b8afb0e36363a097c07300c20dec1c6812f042a17242ec84650c0633240ed830b153e05dc37391cf15262a520bbc177025d2a7e228844b1ab92a562e485d10aaa1e143c18b1916362c5c5478cdb0c2a3612549c5c90ba215542ec806108ca1e143bf8a931a32348c68f8d2908a614ec8484a938b9217640308465040635746be9097153e112c0c38ac8951b2a4c5888a950c262a32097c12f18f92ae65be8ae10c262ae2863c30b04bd423e3c0877f0ba217245fa8bf317521c742aa830b17292f3e68c84e11a3d1c863c18721179d342e64a8d1e825f0ef40974cc98bce1e043bf912a825f0e34039806106f608540974caf820e042406280a700192cd62708d7a825f17542e4850300e61e143c185d1071a0e240ed876506161554097828d049e183c6088b3507d2071431b4c118b92176403084651b16357456c844b17512cd62e485d900e6018423285e70f0217843c186b1166a34646af820308a22bea59ac5c90ba215542ea850300e6114c6808c1104062e9a56ccd5d09c235ba390c78315b2433459a412f8b9217443b281db061615542ea850300e6263c09782031a323044694412f8eca076c18580731b163574225872080e7179c3c0877f00e6183409787410e7e0c341888529195e32f46588cc71952056c31d90c6995f01cc30685e9042200940eb90d3001932ae69c815b1b12357469c91251add2fae1c68389119606823dec15b049904be097838306f601cc3de821103b60c4c2f48025001a04dc5f58078919705ac0e747bd825e179c2f087850f061e046668cb1198e18e40ad864f077a07dc0ee8cab19120044611826104ce1ac4664412f80e6182c30385e70bc21e143c18781025e33346638ccb0c721d7c32783bd03ee07746558c8902ae004461185df04c2226c358825b11c21ef414688cb0d8d2f3e56c8bcf0c2a2ada611c1670fc3177c8e487e09627055c8eb4aeb83b6067412f412f80e6084458940738bce1e043bf812f00e61d0418683110f2232bc6888d23004e056c575881f1066228e4518bc98c76177a575cd1102b60bac2f485e70bc21e0c3c0824b04c21ac469290e721f233ca039c12f0c1217a42f385d10b920e241bd8aeb057e304c03984f90952303c2ab4b7987a20ec61d883e680e717a4013800d0c0a473c304837b07120afc0398c0f026e0f645f5807a96971d7c6918d391ade056414b8bc880e717442e485510c1218143c1838306f60c4c0398d911b0634f46778cdb16e20bcc5d68615155501ce1c1837b062617442e485510c120e2415f860500e634a46c28cf11af634fc29e8297153d01ce304837b07120afc3028cdb16f201cc611910695d717442e48b4b15d6155a625c2610d612bae1c6837b15d5302e2e885c9071a0dec2aa8aeb8616076c5758214969704bc2f485e7211e04bc30491310c0a17a42f38783071a0e241c1837b181644046668d291b0a36446788d7b004e473c0ac863b0a7a0034883800f18462a7c5a5824f03b205d468581af15c244bc6254b4b8bce17843c187810d62363c37b8b4b223a30a2880cc0b025e18248988cdb2216349c6778159007218e42f087850f024402898c38d06f64466185911183b628ec10a510b981604bc66d875f0c0a473c8838c7099b714ec2a08cda981704bc2f48cc71b16348c6b780270c7a14ec0068b77801e05646b786051afa18242f38b77219644c46824b779ade35f46c487830baa17446c3801f0dee135c6a284b318152a7e3c2878316ee2dd430a8a9ea20f1e0c3bf804d185618545724c238f0a1e0c36186bf182a308c57083d521bf185c5e94c4b8dee363a525ca4b147a2de2612c7830efe1d7c3608c2a96f31e041698a4b0e3a2de25e4c2d30f061e0429d8b7916ee1c7435e90e296e31e143c0804d184a1c745d5412f8bce1e043bf812f0e820c443c88caf0efe179c3c0874106221e44668873f0a520bac6918d190bd217642e4845d0c76112401c842510ca22bc3e580f7024e2d6a567cacf0c2e2f22428d0bf10a104be0978b7118952ba65448ae915352dc65b885e90bc21e143c081770dce300c011800d222a437a87dcd231ade339c84b8159093600e443c50df83ae434e1c785d90b920e3422e807d0097012c04c41778f061dfc0bb4beda27a421a4d6c7850efe26b25d4c7810efe2fcc5fa871b17d92e9e8859086954f1e043bf8aa7147a2ea438d8ba6946f1c7c3c0866b145e28f451b50bf919a22b2855c53d17d930463bf8c111a451c866b7872119cd2bd63c2877f1b1235dc224853b15e934068df8d00a1432df45e9861715c142566938ca51aee056431e853b0066435a680cd911af633c429e8c9498c3422c4224c2f99c230b631e8039174715042124b598c322ffa57ad091162d2a9e3c0877f15ea2e8a1e2c0a501a10926399909511c504be2f487830efe04bc6168aa7004609246ae8d651a3234bc31c8159078a1bb414687df026e0034067809b02020bac86e47df9a5e35948fc8cd6878b35940ac8d5d0c72008c2f485e10f0a1e0426c86e70fbe04dc5ac83c500191f7e6ab8d6519ae14fc5ce4249804617a43c1877f049204dc0068c2f0fbe1bb4067828d01362fac080851305d607f46308d231a2218e4634c15b21b931860ac818f0fea20cc45190fd1a7230e631c85de97d7005c5f54c2f8bd2008c124800d0c06) (ReplayFast.packedGroup 6 0x5da575c5c90bb201cc0308a9d88ca2a7c1ebc3d7160127263498b2087af1e0c3bf8b1f0d7e2c6a1eac1db00e61e143c183d50c0a18dc1f483d7139234646918a931a220f240ad884f11c2218444d8a91062230e46944a9180e6179c3c0877f07060dec1898cd10e7e00d4294863b0849272635d837b07120afc3c187850c6e0fa430282eb025e01cc8db8203142234e414b89c909b22a441e549c985a617242ec807300c211943c18a9f16be1c8635e8b6487af0f5430285c90bb201cc030846503b61dfc1c7838d19920c2c8d483d71a462a4c69489c90ebe018c04b89b287af01cc0ed830b19921e0c3c283d50c6e0fa430282031aba0f5c26c83cb109e23844308ce7006a362c54f89d50c7a10921ebc12f199217242f485e70ba2155c25443d58d76076c0398061071e0e241bd8b2317ca0afc5bc8d231a42284c3908b7715d60c441eb83d523520352390cd2307a22a743904b798d760dec1c482bf025e01cc2f485e7040613e46be8d39094a0a5c54d83d716f200325f2cb230d7601cc6648bb31a4634846948b770ebe0f4454443b1801a0f841d884a49767305c0394b238d76183a548c84f11c2205c8784a8f879a1b2442988cf915e233a40cc1571031239645788e487cf003405180ce87bb1e143c18a8f1636185458c412f825e18341c68605071207340978a9107ae2c8c1ee84d90bd2003400f83e696ef1e0c3bf8a13040634846938d290ebe0134602861515a12c9e6908d271a3e34a429d875f220d2c8e0398061025e18341bd838d042a075c30285e907120f441ed8a91038e05ac0064a9180e60184097860d06f60e3410a83dd09b21824302838915222a740ac8203151a360c4c7828d057e063c66487f51b0a20cc31c8af0953b0e241bd8d211a4e2a24361875f153634a43b282be952301cc030812f0c1a0dec1c6821503b60f7430486050f060e246c48d6f1afa2a2435e86c315360afc664830b153a362c673853f21410f76097860d071a18141c481cd176601cc548845107b92a76097860d1992302a1eec12f07aa1824306860507120dec6c48d231afa0f7415f8d39052e2a6a1eec12f1ade183469185c907ba01cc030837b071a08540ed85e90ba233241858d8b0aaa339c006853f0c7a2dda548cbb300e60184097860d06f60e3410a87850efe2a445098b230cb62c9a548cbb300e60184097860d06f60e3410a86090c0a0e246c48d231afa2a440348be5057e34e414b8a9c97cb04bc6b7807300c218341bd838d042a076c1c785d10b9233241858d8b0aaa46a4673853f14f92ece097860d071a18141c48bd100e60184097860d06f60e3410a81db0c1218143bf872117660f5463a8aeb1a42360c1018b1f0ebe2f946c24aeb935a1e143c18aeb15112ece3c28783158e2fbc5f88b050c2a35f2390c07300c218341bd838d042a1824302877f07120f441ec87211a4235f46c18203131e2c9c15f875f19923612097c5c90efe179c3c0812f0e820c442e885530e7d2bae55a9091161d2aa66ac84531af904be2e485d900e6018409784650c16181c57581db032a2ecc57d8b35183629cc5438a890cb62aa25d9c12f15d6076c0ca819d0baa172430585030bb201cc03084650c0e2e545398721183a114c6ac4b958f0a1e0c3c0877f172a2fbc5fa8bf117e62b1c30a871d1b092d665d98bf495d71724097860b0bb201cc03084650c0e17843c2878115d62bec5398c1b222a17a4014800d0c0e1e143c181d717d6065c5448a8d142619744d68b591569306e56c8d8897d700a45f54aeb8bc21e143c0911515d60bac2ea85c9025e182c28185d900e601842328a9f12cf1e0c3c0877f17ea259c5f88bf3160a362469c8d6f1b161afc60d4aeb825e179c5758cc90b9204bc30585d900e6018423285e10f0a1e042e8830b0aaa2a7c55091150baa172428187810efe2a5458f8b1d162e1c6c59a4aa18b9217442aa85d50a061e143c1877f03fa2a5459a8cdb17f22fdc5fe86bd0cba362254acb05211e362a373c6ed051a43f2097c77f0f062a5437384d90dda0a34039806106f60e3410a81db05d604bc3018a73239e342c5468aa11a41342e54a8603239e29cc03990cd182f080c63a46e780e601841bd838d042a076c09785e70f021dfc373873f062214a48e18d191a3e2a4c5b546e780e601841bd838d152a08542e485d908ca180c3c0877f14e6473c3738a8d1ab235f46c28d6b08a62c7c60b8b1c951b1e0c54646e780e6180c86682031a1635f43738720a19b01841bd838d042a17242ec84650f0a1e0c6918d21152626b45448ab5212319745ac4d0b8b921764039806108ca180c1018d7d1536061c54f8ab58f0a1e0c55a4a9580e601841bd838d042a17242ec8465025e0e2415f85d50a061e0c3c0877f03b60bac54a8a1117322dcc5e78b3508a60564101898f163e2c6c58e8d3d1aee1c6c8919126952b01cc030837b071a08540ed812f06222a548e18a92973301841bd838d042a17242ec84650baa140c5088b7308a62c1254ec7850f062a72567c6bf1b212aa654387830f022b3c38e8aa90c2a2e6259acd65166a36425e7cbcf1a4d2fa65f48d3e962307dc0ec4afb9ab2360c2708d6a95731e0c55c4a95825e179c3c0877f0e7e0c4429491c31a32342c6934a939a32114c69141778b921764039806108ca1e043bf8a9f163e)) (q (ReplayFast.packedGroup 6 0x1c7c52585df11362384455895f152207f42248a369523470c0ed495f9a720a5c6c445098616097c657825c875f06142ec85d5075e0e4c2018a9112be259c2ea85d90726100c0c28a910a12076a4b3c18506f60e2415f85d50b92140c1c6896692bf1e444af4a918ba217241c6837b0142154488c895f8ba217242a8877f12be35746b08d650ebe336c4c3495f8ba217242a885d908ba17542818d0119b6257c4b683c312f10ebe2ea85c90a0606141c6838906f62a4454982bf075e1ec64b381da875f06142ea85c90a061e4450881db03fa0ebc68085c90ba21e442aa818506f60e2415f87850f061c7c5538a4b0f6233bc6bb8d3d05e614fc5d68bab0c2a274a549c0730bda1e0c3bf85d10b9202843408aa10aaa2a745494aa1952217542e48503030a0e341bd81db181a085254eca9103b206141bd838d152202840ed82150b9217442aa85d50a06340466d8aa716e2306c57d8023239e00340fb9107001e196c3af9094952317542e48503030a0e341c4837b15220afc8e1850912cf303c10a4509a3860c4417581850baa17242818a1116e60dec1c482bf0bb211744b38d3f1b220a5c28449678ba217242a8818516e60dec1c482bf15ea2d2c4c782d314261ec44b34a9180e617b43c1877f0ba21724050830b0d0215545488a939aba35846ac8d6519ae355c6af875f0dee14fc6154a918f0a1e0432780a1061601cc2f682550d0207442e485d10aaa175428187830bb211746808cdb15ea263c55087a314262b646c386f71829185e0ad861694ef0eb42024a7580e61c92465c6850616232a539d099102d26c686e85df051a226c37888e117c126b618589518d0e232e15a825e8dcf136437343d58f061dfc42787ed079a0f5484347f586221d0a3d9c0730bde44d23d7c7af210d1ec62708b0c8e4301cc8b443d780e644d42f183d6833317d42f981988c6b0bac871461784ce05821ebc0730f061dfc37586e9051a13645f643af9b0a185c69b41f990661eca0cfc8890f61066603987850f0617642ea838d07120714202863482e30e341c48171038d06562ec85d5075e100a0b7c68702d70ad4375412f80e61e143c181f881431e043bf912c80e701cc1c4860d01420e343028bd080e701cc05081950332181c2f4838d0712075c465800c80e701cc54f807300c20dec1c6821503b6075c2e485d908ca05bc050812f0bd2179c1c489ad0c06067c1888a110e420f5c07f84a9018e05aa390c60300e601841bd838d042a05bc05081ab0f021dfc69e895921aa349c6c8815b163e2c740c58639006e1c6c1edc7f5084a20cc43443d780e60dec0b783890c060afc030838d042a02840d587850f061dfc1c785d907ae06741e6885511121fcc04b872107b61afc4a88b63031a348a0cfc37b02de0e244d68603057e01cc030838d042a076c2e485d908ca470c68c8d231a4e2a440ce90b282df02842f485e7071a0e240cf86070332065c006825b02de073a4d6c38d22fa02824accd27040636220cfc07300c20dec1c6821503b60c2c66485c90ba2155c0cf472194ee018c4d943db94ea018c4d8419f80e601841bd838d042a075c09780a10bd2179c1c484a9033e032c0b5c00d02d607120cfc07300c20dec1c6821503ae02842f38389235e096a0cec7830efe067486782d2833b1af43618b6482ef1e0c3c08bdd0e362f4a050c07300c2179c3c0877f0bb217240bb86070c1a182c23280a114e635646c18aa91a6e1c840fe819d033e25641ed8d8506221d021edcd7d0c7635643af83db170d25662f4800d001e056c0398061071e46a467080351772218e26c80d48e4305dc303860d0b921764039806108ca0284539860b1b062aa43908d7d0efe076c4d68863062236143af804d12b22b42431c6070c1a01cc5548d3702b635f42f485e70f021dfc1c1837b19c20c4c01a873f0a5218ec212802910c60034466800f0f1d02860bb860d0b921764039806108ca182c30387210142360c6b08d8908a60ec2050ccc902ee18342e485d900e60184232860714e635646be8aa91b0a18e43af80a103fa067433583db85a622c48a483da814301cc030838f03b60c2c8d4802905620282539c1770e4218342e485d900e601842328a9f07611c86306860714e505de0398061071a0dec10a81768c2f310c56643dd8e422fb21edc7830efe43441e643d98dee1b221d8c785156a0ec430c861517890ec63c2878317fe185c5e3417780e605dc1d886050c12349c6c18d8904062a341e8845107b90ec60bb807300c217642e483b107b2349c301846515260f7469043d9876205dc097807300c21e143c187810efe17642e491b708ca2a7c58f83dd163a2c641ec86030c6e43546b08d9107d2195c38d803722850f660398a9f025e46dc3c1877f0c1e35646be8d850cae1c6c01b842510c2238442787ed079a2cdc1eac4d9051a1bb21d8c17700e617642ea8bb31a4e180c20390cc82ef0f540bb83db0d760e241bd82bf025e13e401581db00e601842f485e7071e0c2c8d483d907610f6e09784f9131d0f6609785e90bce0f641ed83e7094905de1ea86bb00e601843bf85d90b920e241bd817708ca348c5498b1f07ae1d7c15f8cc91a5105de1ea86bb00e601842ec85c907120dec0bb82bf153905de09791b707aa076c2f385e10f061e042e885c906162bac12786b10aae) (q (ReplayFast.packedGroup 6 0x117469c815b0c6a331c54f803717b6362469c815b216e10942948397134e34e41cb878307120e0c254867f1b0e007437b8d0505161c7e1338b4482f305ac03983970d1a17b40558d23071a0e2401482b1001a069c12d8179039d1c6603982b104a902b605683ae8dcf0e3c2ec838d0422009403e81d30097012c00640ad8d1a0e5c2e885c90616155c2538029015905ae0b585d50b92140c38b87830efe17642e8838d071211742a8824915f631f43af804d089230141de8615039e2b42124c5d90b921174124463584222d5a0b8c5d10b921c5c2a885d50a062f3c124416b82d617542e485031a72362460d815b1ade1c5c3c1877f0ba217242a88aa70a760bac60a8aef183105ae0b5809b02e10ebe158825e80a7014c0064255842200940d4409b8baa1724281871700e60e3c2e8855100520ac40d480d501a608448d4830b020e097c04d9188849311245d441718baa172428180ab071a0e246908d27179e1d7c0b88add0dee071c8658d2482d717542e485030156348c6be8d89183605c437b8d870bee05aa0b8c7170f061e043bf85d10b92307c610871d0e362e9460a830b0aa905ae6b7871700e617442e48551154e304429d8cc712f2084401285ed04aa06a2055c7810efe0ebc2f180ab02d62f9c6b2416b82e201cc0ac83af01562ad43c185e30efe1bac14686e909b2362c0b588e111362f246c5417181560ebc2f1818507120dec0b882bf049246dc6c88be907bb0b4c6c587850f0617642e4845d16c646fc1ee42498baa1724281818506f60e240b882bf0156063c4b38c0f0492142618881da84932cd45cc8c12831f1e44680417181560284640416b82b2213c3f683cd1426063a065c6390ebe0922055c717075e178c0c2815900e61e0c3bf85d10b9218f405580cb0dd61ba414684d902d61c9469785511aae1f7c29d8635153905ae3c183af0bc601cc3bf80ab02d6032e6ac8d5d075e06142ec85d5071a0e246b0875f077a17e40e38403151102ae38b83af0bc606140ac80730f061dfc2e885c902e21bac374828d09b21424392855101962aa454e8d6f1a7227540558ce68197178c3c1877f00e61ba437587250192032c2e885c90e2e154426c828d0c7a176422e85e502b20e3c1c682eb2386040c0068719153e1b9c03d804901311c6603985e30f061dfc51c4509875e178c3c1877f00e605ac0b8c3af02e214242fb871e8a13056431e81710bbe226c470884f030a0dec1c482bf0bb2172422e8717071a14241e683c909b206741f48c0f1b12360c10a8c1304062c3a284c5d90b9211740c28a9f182622ac0cac1fd16ad05c61d785e50bc606141c6837b10aa142412e8171032a076c5598214832b17642e4845d0e2e0ebc2f285e3030a17442ab858b094e1e8c0ca8a371571142638b83af0bca178c2e885c90aa2142438c48558bb2172422e8717075e17942f181850ba20c2c2ab8719094e12a40ca84d910aa1e8c2248ab98ba217242ab878313aa473c55c8b7d0c2a437a42ac5e3030a05641e6884f10aa238444488610fe630bc1d881ab02e20634146825a8e3306141d785e50ba21c5c2e4855719b61c6454f844915d7306c66390fb159b008c548c00f00191c662ea85c90a06176422e87170f021dfc8478bfd17f6306c57d8719152126c6697815905d6439c87c8cfe87ab04dc5ad43af87aa0ebc4d88d65156b1e44550c311132126c61ea85d90b9211741d78073030a1c942e889b1132235ec2a88d8b0c762a746c28cf10a7a46fc5484a9d871a0dec8884a918f0a1e0c3bf8bfd17f22fdc30a865d13a526463c0877f132126c61ea83af00e62a440ac87830efe0bac8e183111b1634fc8df863b13610f561ea83af00e606143928d570a7635646ae85d10b921c5c2a885d908ba0e341c48a9d0b162dc432d83bd038e441a54ec3d5030a2a442e487170bb211743c2878107060dec1898aa1153e2a7465e4aa195423562373ccc3196214ec87143d595220ebc03987250dce0f54554c5d10b921c5c2a885d908ba28be224858b945e28f42c543d58b92176422e84490e2e0e0c1bd831305d618e40ac87830efe177c44d88e1109e0f541e681fd040613645ab8b25196125d63c0877f12da25c438d8974954317642e4845d0baa0e341c483bd038e2a4e20383b08dcf0ebc5488d7d00e61c946b7853b1a7217442e487170aa2176422e8a930b162a7c66381db03fa28ec3c1877f19ce30cc17986e6952701cc3928d6f0a7634e42e885c90e2e15442ec845d02b21e143c0838306f60bac1898a93153e331c54ed11516ad2a4e03987830f0225b45fd8bf90bda448c33d8d8695230ebc0b7c0730f061dfc0b74a87872e17b251cc6e909b230d251bca890cb62a1a2c5c7810efe28e21d7c18506f60e241d78073072e17b434682bf0cfe46dc3c185d90b9211742c58d3f1b2236146c791bf052e1bdc5b2458b8bb2172422e8185075e46dc03983970bda1a34508837b07120afc33f87830f02162c6be8d891b0e257c51b86f717060b4a2c5cc7d030a0dec1c482bf0f061dfc3af8b3f05a60a5c69d86f70b1528de3468d391b1218f488148ab82b2177c44d88e10fda2e6c843471f830a1e44508837b07120afc2ec85c908ba1c7c69f8d911b0a363c8df82970dee0674547471f8ba21e442e485570bb211740c28a1123860dec1c482bf02b2) (ReplayFast.packedGroup 6 0x1754281816b15ea304405646358bde18b20bcc5d90baa29da0b8c0730bb217241c1837b08ba05c412a87cf056218d418941718ba217242a885d908ba1754281838906f605e45b982bf02e20f766948d3f1b220a5c1ee417186f60e2415f8171089217542e485030b16303c8e141798ba217242a88061015a05ac455830b147505ae2e885c90aa2176422e81710c7205642ef8a2f113a233447188a11112219c31c82eb0616336c399875f211233ba056c5d10b9215442ea85031b1635bc60d8aa70a760c2c4bc8aea815702b46ae816b02f21dfc3c086890c760284697874105d6056c03983970bda02ac68c90dd051a1e8a0bcc16b00e61e0c3bf87df015a1c7c65e85c90bb211946ae8d6502d635843af8a9f02f12756175824d83ba07620bccd590f061dfc2ec85d5180a05e437b824d08051c7e05580ad1a3201cc0128211034a06ac0eb81dd1aba359431c83bd03ee33fc64b815700221f840b1424d8f12357a0b5c0ab015a346403987830efe1c7c0b58683057a1baa0b5c71f015a093465e85c90bb211940b58d2f0baa3584281896782b635743c0877f153e18ec01b87ed0bbe0a3445090dd11120bac43387430a52109238fc0ad049a32f46ab816b1a5e056c6ae8d650c72177c450888910ce357431c8a9f0a761c7a126c0ab015a34640398211004a06940d58255051a05ac697815b0f9e075c17581dd049a206c45787e5077a07dc67f8c31192d05ae0568d5d015634642ec85c901422e846b28d610ebe05ac2328cbd0e3335946ab877f0ba217242a88a9f0a762ff20b5c0ad01561c6468c40ad82d629d405647df8d0a2b0a38fc03708490ece1088025010105ce18581da82d702b405580730f061e043bf816f02d61a0c4c8873f0dd61ba41758529051a136415e8d111a3e056c871416b815a05bc03987830efe05cc0b5871f0766136401482bd0dd606a42f187df1a7e33340ad8453079a213c470889b17911f7e3c28781222a2aa21d9c16b076602b238fc16b02e602b46c58d6f198e0ecc26c8a9f07610ece3c1877f057a1bb21d8c53b16d505ce056807302d605b615e825482d717442e485510bb2117405587850f06348c6908d291a3e14ec2248bf717f218548e78ac8815b05ac05580730f021dfc2ec85c908ba215438f80ad12ce0e5c0b684490fbe1a242f6874105d61e8c14689d5005201cc2f685d90baa00340b9819107620ecc2014173805201cc0d280730bda0e341c4817300191e8e0148073071a0e243d149d5946e34da3efcd3f199a18ec01b815b216e10948e08529084e1f7c5ed86e7872e12a20b6c39700e60e0c1bd86350dce0c4c344816d0bd9259e056871f015605ac42a85d90b9211743c0877f0baa140c025844912ce2754188874303b614a451c87ed1a7a332c0ad863b006e432251cc5d50b92140c2ec819114722a4c57d4a398f0a1e0c5f88bef158e18545b58d6a93ab05ac05588550e3e02b4025844913aa34f46bb8ccb19de056c31d80370a7a43224eac16b0bb2172422e80ab10aa1c7c056844912ce1dfc3c085d10aa61cfc2f1874305d6175428187ed051a27542708d35146f056c31d90dc93ab1e143c091151609259e2ea85c90a061e143c18d911b0a2cd43f68bf1160a2fbc30a8191158d012e2ec85c908ba1e043bf838f0ba20e34108802500fa18d42a988ab0e7e075c2f5804a915717642e4845d237e22aa056c0ab02d6215405080ad02d602846c8871f015621542ec85c908ba17542818449166a2a5445587ed03220c2c5ca48ab8b9217442a985d50a0635ec59a90ab19e11c7e055816b10aa17642e4845d00e61e0c1c483831afa362c6c480a11a721fd41cb86890bda05b46638a9f077a17dc6828d8705161bdc38f416d80e60e341c48211004a075c0d2816d039d1fd66c480a10f021dfc56c8d6f1156331c54f8b6b0a521fd484b48ab8bb2172422e80730422095431a81db051a425c1758caa90ab17642e4845d0f021dfc2ea838906f6348c6938d290c76112405082bf1a22056c3f685030d121cfc294854f0bbe3344450803921891fb60ce87830efe2d623d1c00d034e05ce0b981ce8e4b00a45c541798f061dfc0268c050c262f2a0b5c1790c7205ac1cb80ab0bb2172422e87250f4622ac37384490b1614a442a84d90fda331401b90b490ab172445585d908ba05e40b5839701561c943d186e70892162c2948639005221540068d37198a003c0ad803721ad22ae3d180ab02d605e42ec85c908ba1c941cb871707060dec1898635089222ac26c8029001a003c3f68d37198a056c01b8bb88fdb18e43f6875f1a7a056c84e48ab82f202ac0b585d90b92117439287a30e2e0e0c1bd83130c6a11241758639072e00a400688551b06331401b875f115614a421288e78e66239c43348ab8efe1e0c602804f072e0e241c184a90cfe00741458d810d2a2d1a42ac639072e1e143c087ed0ebe34f4665815b006e42dc21291c10a52109c25485e30c991fb63c1877f0bb217540268c050c26101c5e547df8bc643823d1c0ab02d605e42ec85c908ba1c9438b80ad8d1a02b2392c7830efe17642ea8d211a4e1d7c224804d180a1bdc3098d2517961e24201417982d602ac6918d7d02f234e40ad8d890e2e1e0c3bf85d10b920e0c1bd863d0e4a155c1898ce713aa0bcc5d88c0717591c9631e85d90b92))))) (q (q (q (ReplayFast.packedGroup 6 0x4c60a381308267051c0994089829a02223cbc15b21cd092e0ad824a831b05640c6418982b206220c5c159031504d60a381348eeb1dfc4dd46ad8f021ab23b9c78322f10b2601082c88b770e4c2dd40b9829a02e23b8c77d23a91dbe1c98b7a8edb00ac8da476b8726469a3adc07323e91c9e16f91ae8e4312148cf471f80322b1238cc39322ed1c5616f916a85070074141471394261c9a04cc1550131024e0aa809281230554048409782aa025a1ddc393077502560aa8094824b054409246798f0a19e21dcc39307710efe1c983be894b0e5c25244a3872e128a1dbc393076d0f961ca83e487c30e541f043e3872a0f8a253c397094d1c463c187148e1f1dfc3b9470d8f061c4a378c7830e21162e3c1870e89c71e0c3864143829e050a254c77f0ee1119e3bf876e88c31dfc3b643dd8efe1daa1ebc7810eb50f560aa88d487a706d41d8c37110720e3e46b87f884930dc42e09187107d067608d8106833720d41b8419986e2210441f4195826e01ea0bcc159217105c627083b08157177c84688ac80a3119c2e384608097012c02880730d0a02ac1cb916880a3012c1cb80ab00e601440b7c68922d1014602880ab0bde012c1cb8029001a02ac03987850f0618b40bc90e082db18e45ae405180960e5c055807300a228440b5c68d22d1026e26c8c0e80a317642e4845d00960e5c0558073071a0dec02882150136304c54f816b0c7a05b40b784d909420f342f6884f0bea238467a872a82df17642e4845d06f60e24028809b057e304c54f80ab00e61fb46938959033244d20b6c63d06f60e2415f87810efe05b40b7817109b20f3442788e110c2226c0ca8959006e2c7c852871b163906563bf875f1385063e33f85ec82e30e5c03984a90fda178c6938959226905be4af8d2282db1e041698b670e362d820b5c37b07120afc1ee40518bb2172422e804b072e174402883d50aad04be47c880a80a317642e4845d00960e5c1ea85d90b92117404d812f02d60dec1c482bf00960e5c1c1831303b607640fe816f02da1364011800d00a20a5c5178d2882df28bc6c8416d88921fb20b5c37b07120afc1c18d3f1a2234f43af844905a606742c58797032a0c4a097c37b07120afc6918d8b12be34e431e8a4b05d6440c6c4409b80960e5c05580730d1a06642f6404b8f021dfc2e885c90136012c34189910e7e0c442a9404b813604bc0b58d61014234bc2ea85c90a061c5c2ec845d0096259c65e416b815604bc5e085d50b92140c04d80a100e61e143c187810efe17642e8845d02d611240b6855306221d044e881db03b2178c0ee862d0c5e0fa40d581910fda34f46c68d090c2e0f2484c87e282db04bc04d87170142012c0b584490bb2172422e80ab178233d42ea850300e61e143c187810efe0e3c1bd87430e7e0bac18885e3028618bc01480d5051a0644582863b02da437469a416d99ea1384604416b825e1fd404d412f8baa1724281809b014217641c4837b057e04bc6ae8d2f1ac2346414b82d308ba1fb4887865b0d7a2dba097c09b01420dec1c482bf0baa17242818717071a21540c783110f61026e04d816b197a355c097816f1a5e056c6b28d5d01561e0c3c085d90ba2172422e85510a7605c454f858b17f22fec175912300aa357a0b5c16d02d604ba0b6c12f02de026c68c8d651aae35742ec85d10b920e341bd845d0aa214ec0b68cbd042a2a7c1018b1682db35746b2816d02e31e143bf8975130e196c4bf416d8046357468c8d2f02b618e405580551abe177c44e889f119a22bc471881b1362162c54e8b7119ae196c1798732825f04bc04d8d651aba35843af8d570efe17642e885c908ba154438c853b197a2ff410889cc825f026c68c81591aca35746b0875f0baa17242818d570c721dfc2ec85d108ba154429d8c1917fa3094509812f03564422097c12f015502b60ac887e81373204039878301561e1404d877f015a0af437585e30c5a0fa45e086f109b22d242e885c90aa217640b5846502de33d431e816d0892426a0b6c38307120a2c69c8d6f198e361c682853b0896099c5a1416b80e605b2056c09b015605ac0568d8b1a523334224819a815b0e342e885c90aa2176422e809b015601cc3c28783071202b4224897502e2178c31783bd0389066e10183d682d717642e4845d013605bc055838306f605ac69491bf07ae07f40ed8b57062505ae04d816f0bb2172422e80ab00e61e143c185d507060dec0568aa9062605ac0b885e507261c7a0b8c721015505ae09b85eb16b502b631e8d231ade056429d80ad09b22e72056c15900e61e143c1877f0dd21bb42f1828d0c5e06ac565409b82e202b404d80ab178233d42e485d908ca1754281816b089209246c88b35199a1fb45828969006e066c5ec424982d611242e885c90aa202ac5e08cf50bb211942ea85030c22092431e858b05d60f4c3d1828d18121dfc3ba875f09c2138c26e804d17fa26cc61d852f0f6711ec2e08891117a22ec8ea47a38fda31f204dc0ad02e2026a38fc4050c59026e2e485d908ca1754281816b013611246c882b10fd905ae2e885c90aa217542818d891822331a056c5c902e2175428180ab015a2dcc6098b9908a62f3c10187b2815b05c41bd838d042a17242ec84650baa140c0568d8b166a112458240ad8ba217242a8817106f60e3410a85d908ca) (ReplayFast.packedGroup 6 0x1a0434688819a92135c4e4486b9a2a0e241bd82bf168234aa36fc69317de0e241bd86830d1621ac15f8d151a562d046a7469397de31d43c287830f0217542e8838906f61b7c33e86890d061a2c15f886b1a2a34ac6a784d71a920a5c5818b090d262c2a435c5e30f021e14326843b00961eec34586830cfa31d4213888110d63492440c86b1a2232446938d2102b62202435c5090f211b7e5f78c750bc61e043c2864d084e012c36f86870d0221ac6a88d291b22363c3dd843b02b2361465388818c761bdc0198b31109121ae63a86df0d0e1a345f88bef0bc61e043c2864d0ba2172431c875f1a9e349c21d81590aa2329429d80330bbe430c44046df97de012c039838906f6263c8fb86df057e064c01591ab07ca320457f8d2b1a9235042e885c90aa214ec4354aff8bc61e043c2864d00960e542ec85c917f1263e5f78c7500961e143c18781131e136428084f9165a2c245838b0b0cb62ca45808d51079e1eec5b48afe931f012c0158bef0bc61e043c2864d072a01cc3c1877f0bb217248d5898f0dda0f946a78bf9875a428c2314b2d98ea1e0402585d10b92136428084f917e22fdc59485510a762cb25fbcd291b220a5c69f4b2998ea2fc43c285d10b921d7c38d8d3d02b6154424d8b29223e195a5b4c6131b092c0e5b4865d16052fd627c83e48dbf1b7c27c868e97e700540b14bf19aee1d7c6bd4bef87322cae3c287810bc6193c32685d90ba22fa232bc6570bbd21ae3c187810efe2cbc5958b2d0e3a21aa4dcc9b90d652fae3f1908b03192fa60fb843e97cf1cac5f2c81b0c3d2f862ec85d508112f6e8a0842097b3216c06d4b3194261e143c1877f1662196c5994bd387d60e945e8c7a507912f3e63881af18b12f2e1ca800c97930b743864bc7865a04925e2c5730aad2f061ae8142976732d465c85dc97631a242a784a697530fa43184ba5803a05fa5d0c08100f608c404c46c98dea1b225ced11f09352e6e2248420973313841e64a7394e642125cac78d23352e2e2558529094d2e1e14681a697070a5c0c64b7d89b22dee25584a496f3153c5614b73872e00325b7c331045a0e425b3cc9b19320e425b2c6f70c3d2d8614b818896bf12cc34f4b5d852e42125adc6f70d352d263038b488a3f033428f850296b313841e54b4b89020f8a5a4c1bb03492d1e13f825a968723344474b35895614a424c4b2589b2125a591c49716430fa426c83e4963f0afc0664b1d8a522b0c26c8a2e963313e43b683e508fe2c6258dc4ab094d2c661f28ac307fa152258bc78f157221ec44e4b0f8d12129c25284eb0a912c363a2874106b61dd2582c55f07512bee16e86f0912f112c44b83c895f307f48434af5898a129a577c5fd098e0efa575c6890992129425383b909d60fd42a4489d87d2227256ec52909b22b0a56cc4c90e312b4617386f08a93150c2a485dc958f006c1dd4ac5898e1292561c6890dcd023604680569567181c5594ab995f20e9255ac44b22920f32559c1bf054a069a554c02d11a92a9e1f483b6954b109454fc87709312a768a483ca95331bc431b4a958cfa17c42f648c38a7a230a549d0af074929de1fa83e294eb18141fc83e294d3120c22e4a4b803e0ee251ccca3145d28de23e83ba936718144d94a2f88920f32508c449078d27461f489d09117233c44549d189561c624e6d0b10849270e345897e93770a5c84349b7803e0eea4d9c3f907c90e7e1cf83ca9363328c1e54991884e12ac1df49878a3a1bc24bfc3930be617b24bcd0af084125d600a8df092d3099c842496787d212ac8ca495f87d60f2a4acc6f70d39226e44d85de91f30f2c476ca99092d238e40e9084861304dc289430186020c22470c489012d0c26184839091bb149c05a4287850e060a46bc7350bd923561ca8568887310e41df489d913a0f8a466c4d9088246aa462c53d07c60f9422084d91187109443b888e917b06ac0d248bb892e22be85490848eaf19f43ab8744915b099c455d08521da059a1d7c68b075d229e1c988a58cfa26da450d1fb0d91227e08d805e913b1104210489ba23e125a44bc42107d2109c1dd4895a1320f2a448c39516d9223e29e849a911b112c1e6488b8d96126c3ae85290e8d22260ab8c22910b05248c248818c76429243fc39314d10446238811081b3052c06c473d82921cf2438c779154921be1cb919890d7056c89148678292471a2dac5670b691f663bc87d886431dec190485d8f0646c242cc2df22cd21063c18c8e8dff1dec37f41178292045a08ac14902291d863bb87608ec71ddc3b146fd8ef61bf23a6c7790e99058e0ab816282cf055c0b3416582ae05920b0c15702c1022e0a6808a810f053404346738efa19ca06bc14b01ad036e0a580da8e9f1de43a747538ef21d4a3a5c7790e951d463bc87508cdf1df43374831908220c2404c84110111f5642087d490ab22544384833912a21723eec8950fb900164198004903f20cc40f47cd90661f32427c8bd10dd204645e8810900b22f4402483f91ae221241ec8d7110120ee46b88589053235c414483991da21aa416c8ed105920d645788c48f9722bc3e5481b91c2229a405c8dd11851fe646e88a48bbf22842ef45c1912e17023fac8910b811fb644785c08fbf22342e047b1911617021b8c83d06e11e6e41d8370800b1e6c002478b8f1600123d1c39321fd)) (q (ReplayFast.packedGroup 6 0x13403985d90ba217dc02583bd167243844358d0d03ba07dc2138157194e10fc01980111092222422082610baa0f8a050c177014235ec1c187e91b1d0e0e0bb80a11b221bdc6bd83970c220134039804b06f61a342f685f917c20e0c00b8960870735443c185d90ba2329c21f8bbe86f70ef46868d910dee1a443088783071a0e241c1837b1a7e0a2c133877f1a522fdc0e382bf035e2a8a3bfc7830f0a2d343bf8b51009a17642e482111b16118c32d8b44814331b403987810efe0e5c34487e90cc21cfc294854f131a02846838ced02ae00e43d484271b0e18ec86040a18efe1e04344873f0a9e1fa41cb86f70efe1e0439f85290e820bac03986610f0a1e0c1c483830f5202842f6842719ea0a2c2fc8a13199e334c66a8267002a0e945a88b4d0f2a195c6734a1399ea00e4860863b1a0a351469c8015074a212c40f8796931b01cc2f685f91a9e263431d8d888fd317dc3f449b9851a098412d498f8bb217442e487a90f2210fc2a9883786222c422eac7830f0247741d586b28943128441b417782ee184402685d90baa012c4c78409075b17e41d690e0931f0e544b0c86b001920de41b8a3d220d12863c287830f02128451e871b176a2edc30a8ab089431e045b884a10c2a2b8c38e8aaa89431e0c3c08c290e3a2eb20bbc4a113721e0c3bf81771a9e1bdc5ef875f1a8905de31e89b90d221c5c02687850f061e043bf85d10b920e241c183bd131a1bdc4b08bdd17be177c38e81770f2a2e342ab81d10616194c1458427167a1a641d1498d877a1e143c08d0902ae00542ef8795074a109c216865303ee3292250c04b093f17e402687850f02127c32781d11319127e2fc83950e2e013403987850f0217442e485ed0c9e07444c78551093e12848ca800707c926e64dc8c78939307740b149b980960e544dc498d947a1e043bf898c937317dc38b804d00e61e043bf85d10b922ce42f681d10cfe15444c78a3d1319263e3c0877f17122f5c38e8bd4931b2e4438d8b8e91d7055c00a86de91bf23b41e646c58dee1b12462c4f90dcd22be24b8267115d22068a483c890d70e341bd8027005a08523d4c04d0f0a1e043bf86530c9a07442f187408f2301343c287810efe1cfc47585e322291c4e47287328df3080c0c54133806a4512026cc7500960e5402680730bda1a4c2f783bd02660e241c68073005a073c0d2469383ee075a099c69314260ef40258395009a01cc2f685ef071a0e240e385f70bf21e143c085d90baa17442e4843f0ca6077437c846302661c4c3d4886b04061e446668bb3195232242ab8541085a2f8a435cd1519e6349400a863b0d2a22223d4c50902e61d6c5bb8c128df31be4039802717c20f9237cc02714260e341c481c70f021dfc2ec85d10b922f8404c807910d6140406484f90df2154c5e7873f15ce18ec59387a915d22a245678a9a90d7009c1c685d9013204dc03c47a980e632846708d6b00662312349c04b072a013403985ed0bf217bc1de86928df30e341c4838306f633e46798c8d0c760564019842d10911b7e42183a68d270e341c481c70bb217542048a8d18e119862fd85ec8cb31e343ef40498202012403c42d382b6177a164cb210c3d04ce59887850f061dfc58a404f8a76126a026c04b16561eec2f187810f0a01cc026802d034a193c1c6838903e2073a026c7850f02178c327864d0bb217445f4813318ea012c3c1877f0ba217243dd804d0d0e1a2c34685510c760b246938d211a52347c37b875f0f5101362f187810f0a193421d804b18ea013c5098427009a064c31d82d3059331d402781590bc61e043c2864d0876284c213838d07120e0c1bd82c90bbe430c210841d006614ec5b3404d98ea012c2f187810f0a1934213804f02661eec21d804d14261984349875f05920b4e6488d110066056c42442c98bc61e043c2864d087631d40278a13084e05642ef90c3084200cc01c8ca70a12322a026c38906f60afc509804d167e0b4c32c802b05921a4e6938ca502b2237a164c0730f061dfc37b898d0bbe43bc39590c3119e206c36284d907ca0fa430f8187192200cc210413397de31d40258c7905921a4c3dd81328d2719ec34086df10d6353a099c04b18f21a0416491f70cf619fc33e804f18ea1e143c085e30c9e193421d813300561be2099c5d10b9215445f881330cba1e141c6838917ee1d7c69381870a762b7c0f881c6826719741a587850f0217642e48b7f16c62dd4231858d0ac61c6c030874b11d214f403a8cf1026604dc52a42c998ea2fbc025802d0d261eec16446938f0a1e042f1864f0dbe1a4a164c073009600b40d287850f02178c327864d0f060b221dac15921250b2616483ab13710b263dd839505920ed400642c9871a0e2416481ce809f2cac02587bb00e6013c01687d303491b7e33e867b1aa21d7c6a7469383ee1be2027cbef00961e0c3bf85d50ba21a4c0278b330dbe263c0c9867b1102012c3bf85d10b921eec2a88b2f239a1eec3c1877f166601341c68389144d263e3c1877f0d262ccc0268bef00960e341c4898f1a9e1eec5138d82931f1b7c3c1877f0d262ccc0268bef00960e341c4898f0f76272459f8a278c2a073454b49c98efe17442e486810d1a154459789c923c235ca4e4c7830efe2ccc02786950dee2bf46c28253144d263e3c1877f1666013c2ea85d110d6) (q (ReplayFast.packedGroup 6 0x97c1a9c353028613d46084c138d1a0d6406481431823168c37345218a4214641f24c0d8b86173c2314c0b892e44a41d346ad866a1ab25f0cbe1169619e2604c22d0721301e305916e980b147427142b780520adc0d44bff891a025a5fec11b0201251e0d3835705ae012a141c283072124b620483e492170d842d78142920f120c04c4903920e24c44968902920f251c48380691215251e031892d128d2f9e1078390970b07bc5c24bbb8c0645ba5c2c1d703b22bac5c24bb587d60e924b7c4b31231253638e87291305252e4a68bb51296198c4b74bb58cba196c4a34ba5976a07c45dd8bb5008a17ec5f38bf1174926261af835503b525364b989890cbe25325fcc35722e122e62ce88b897d310b41d24bdd8b522f02496c06700ca24b25c2c01903de2e145ee8be903052a9629d8aa497ef14ec24c4bef800e07640eb817f03062f8c1948bee97d30ca45f44bf183b2075c5f7c35117d308bc1c84be7976a00745f1c18305be05fa5eec1ef00322e1416f818297772ed40f68bdd17760a1a5f0c48b0cf12f7e00e817a97bb17ec5da4bd78246017a5eac57b0bb92f3e28080d2979700b48d54bbf83da07625ddc01d17692ede2d584a8976b055c0ad8ddc976716ac3874ba385ca03325c8c4e111852e3e10581d68657076c19581d6971b07d40ec411d85fa04740804b7f82ae056416883b1876206c25bbc48f047e025634980949173146c45c4b7588a2109243bc87709352dc633f889896df0b745e487110da222625b4c1f505ff0bfc0ec4b4d8c1a00b45a64b6383ae0d3c5a8c2d916792d360d282d903b60d3c59fcb3f03b52d16028802d0b5a0144231860d08fe03241f24b4183e6076259fc1d7167b08d4195839096730b641c84b33a2e20682580c1e703ad240601289008fc3053c0a987e09243053c0a8830b020124260aa814f1201011602283931212248487c815b02b200a4687471f872600a42b44045870e05540a8838107160de40ab80450e3e323449fc01717751c7e0aa815102b6248438f8c92808b01140f88908924300740a8815322bd246659983a89213055c6294901842201e2022c03b12020112482c609160124062e985db087d01160aa8151008a24fc4828041123101160aa8901008a00fc484490182aa0544490804312012cce89484989663007c0584b2f82a2054c0584b2d8d1a12922c0c64f0ca20cd42c083d69657120411986789653178432a864f090e19e2593c68b04b92c6631e8ba2962b422c84c83cb0d820632587c68b04b52c2e04c823103ad2bee16e8afb0e221b4436d9168961314743864b0789f61a14252484185ce21024ffc80103c9268e112866e932f265c02080451345265e4ff8043132d2c0e00b80ae960300ac28091aa95ff476c06d45278a4e1c4257ec5e90bca18ba563c43b158d2bae0eb835103b12ba62ba857b094d2b9e11b809695c706fc15381a68097012c5b74acf80962baa565c04b16312ac60258b0e8a93012c2a4430180960c0245cc04b11712a8e025918e90b3012c42c45dd809617721c8c04b07212a8627083c6953719e41198a9783d6075a546c04b03ae06940d481eb05b20e42544c6c30cd5299617581da90d721ac5414a2181ce288252ac02f22891e7600a83a70f3a0592522c1dd03ad290e2cd834d2345263e4c783a8947b28a453780e5172527664ec8a4501d6290a51ac49d0aa5289e18881d8822b1e8408a4a13896e1f424c7c157108526360ac8aca8143110405091aa92c30fa41e4493d8f2a0e9a444c501057d21ae5d780e514691fa634085ec8fc30ac406647d382ae1a543f081648f7714f424c47a9807210923c8d0b708391e2600a83a4815702ac0b6478587d20e9a3c1c4b3074d1e0601681a68eff43bc3add0db2109194e49e8be68c6b07f40eb45d984c2175600b811b016d174618581088b931d7c61344a1a1d6206224fc71b14c9108626584a4877b112c8a091c0875b1af484d438d805a0f921c4c6890bd90e0e35d876086f70e548b140a189b2126a039c29717d9013600a83a880970dec2ec804b00e61724231804d0422028431d863d1b16348c8db898e81430ef462a815715e244fc026804b10d6176403985c908c6084405081fd18b2064e0d7818a8143012c0398441072a0e246908d43032605641c18849006615a4650407381420fa4026807310d60f8a1c4c0a107d201cc3c287830c6902861c480a10f76012a050c0a107120e343c48d6b0bf201cc1de90e1114e340c213843b1b0a055c650863d0a7600cc00890d8871b02846c0804b07120e4c0268073071a21ac1f183ad00190e3605083bd1a060e242fc90e10876328400880330f0a1e0432781dd084e0e4c03985ed08820e3442f90eb02ce099c69b801f231a1a2c24f8d84871b108420f863d0a521e446c243898f0a1e042ec85d1071217bc3278be90c990e2605083bd1a06350c00a8383074a42b40c9815712c90e0e3c28781084e10b432981f71941064e31d8d7c81430e0c05081930f2218443e984a119010e0e050804b009a1e143c081d10c9e178c3ad41938096064c2e885c90aa22a842a94177a242092a050c177014212444c7837b809a012c435801f179505de0bb8d910706363c37b8d8b0c760134039804b077a0dec4358d0d02ae1cac40d861f035606bc69482b1034d0e0e0bb8d8b0c76) (ReplayFast.packedGroup 6 0x26a40a989cb029e05140a88c9b175a20943bb8369175608ac4e781990b6e144447a8b9f0ea61a8c5d74369829e054467f8c9b175a343c412431f81ba04340aa89a902a6272c0a78a5d19fe05140a8836f058e0b541668a0d14662cec66988250b360c7c35286a710d62e7c2b885110ea61cf4479803f0082224c5798a3d08f619145d5431f82a6272c16a8a33058e28344ae85d715f503760a989cb12ba175c34880dd058e0b545068afb146503760aa89a901ba2bcc111810d02a6272c67f8145063e16f42db85170a1e28cc3d08ced06e10c7e0aa89a901ba2bcc01f822302a6272c18f85b915790c7e0aa89a902a6272c06e8af3025b2bfc28740dd8d2204340aa89a902a6272c2eb838706d221ac2b8812d06da089c1158aab175621743228a331726145c02080dc825b0da443581551352053c52e85cb0bb604b45d58645172611d402087d1096e021c0308065063d1f460aa89a906d221ac0968bab0c8a2e4c08687d1023104b62b88779021a05544d481531396053c52e8cff0bae0e1c0a28151025a11ec519871119da18443b888bf118247642cc81991a1a0b1c5558a0d1082334c5c488250a2a166c3fa4369821a05544d486430c962eac5c980410ade0da43e880ba86d305544d4847b0456172c2ed84b723b202e4337806108a20c7e2318b96821b33fc1b4836b0646043418f832715e62cec5d78643175605544d4847b02a6272c2eb808b157a16642888517117e2e7c51986730c2232ba32cc75308ea1962469c22b08f6234a665c15102aa266450d8cff044608ac500864314612eb62e58379095124763208a628e9733fc68c8c9b0d22053c0a88153123a2eb44128ccb029e05444f0834d0b1e288453185631a2a1d2a68ccc9b0d2233fc0a7815101d603bc48b8bad104a1ca42c683411a2227cc18d874d1a2b23a447b87610d76342a688c15302a2332a53fc14f02a233fc64d8929175a20944f6833f138e1a440a282ef197a0bcc3528a0b059a466c410826e9463053c0a88a3101ca29fa233c14f02a233fc2e5837908ce342c4124d0f9a12342a686c2d1011604340cc4d0b98fe31ec3af8c729a13176c1c587010cf12eb62e5837908ce1b4c6514a3399fe28cc5d6486b99fe053c0a8886a9a0f0d043b04d05a1ea06325aac1f103a929460728a0a9467053c0a88a32941b33fc0a7815116aa29440738a0c91af00a406746478c8e235a681c60b0bd92ece3a287430d062eca418c83111e9340622090c899ff053c0a88105189d33e634284f70dcd33d63af86ca99e71a04140825c9427284c0454a858be21c04316462f8be21c04317487790ee108a039c4e100e5127e24f87230e3a2a1224fc49f14b9045608a837099e305440a78153137a142c28b89eb19b227c2677c7c701b5273e11589ce825b08ac28b82d5064e33bc09689ce99df15c423d80d899db053c52e8151069a0d144128cd316a9339e2378ce18a2a036a66dc5d7029e0b441668a41149e1a9c4204ccd8bae0e1c0a788fd11ea1d8435d86f10d221a8c6664cd98b960de436a870e99af053c0a8833b0682294c66accd3104933261688cc899a7172c1bc86d70e1d33462e58379199f1c3c51684a8999b1d3c5414ccb8d4a1a8c0594cc9844e273a516c6830e8920fe3538a2c89cf1fb441f84e6998f05540a7899d0456297a662c14f02a229840738a1e9443053c0a88a20937f053c0a88153137e039c4e24a81833223043374a33946603945404cc381ca15c454149c7829e05440a989c701ca270265ec14f02a21ca438e886a94c7053c0a8871b144328845314b198052069a473c63b00720bcc2a08b190ebe239a65ccca710ae0f223abc5750ead24b6652892c93630fac4d8442f8022005421740fb81f632d62bc81249963141c2c885c0995f0b8c3538710995708dc04c4ca9806a0012653c1590009230e01c88c2994b0f9423f91aa994719ec44c4ca18d061d1a64dc67d0eaa1d1264cc81b0fc512062408678992f114486b4c9390d2109259cc30b003a09f412b825d0bc605cc0ec8181045a0d5c0f68b38992312ac05b4c8f86160762646c4b312b1322e109820d072110e600d84389913097416b825e93eb17142e391ab13ea0f82038c1f70d260e4c21d801b00e2016a642c16713aa092a640c5fb17dd2d461a7818316a247ba63ec039089228bc8588b1898f30e9420683c898eb12f438c4c71898213b42514c6d8932452c3984c598c0625fa62ac67d0eaa1d143a0835f0ee9310e30283f90be618c203dc5d30b9601ec24885530aa205440a78311020130ee0b38c39a28e421a61ac14f02a6001c0674889870e053c1bc81530056033444480ce9867421c3de8c3183fa2992617c0cd01a200ac28145c98c721722615c28b016530a6000896e96cf0fa40d58632927f1a148b4445da28e058a03dc07b006e00cc642815502a224fa03dc155029e008c03d85cb0bb6117401c8b670f3e172c2e98cd9106e15425b3c033070e0e041c5837916ce1e7e0a781530f3d309e38086b08f2318f43c84c25802e30fa611c1dd02cd3086340825a983f0fac6324c1d85b6069a60dc2df05ae069a143c1ed050d28d62b9859d1469306629f849a982f112c5dc4b9b8c762e6a57ec22f04662bf260ac3950902117253dc0db14f60222609c2d9045e06440e646fd85aa1bf2608c68d1826)))) (q (q (ReplayFast.packedGroup 6 0x28640788a1d0ee222fc23780d681e3180c2e585db07160de4312821508ca14041c640ed82aa05444ca89f7044e0b441c385d70e2218443dc859910b622fc3398a1d0c4a338450a40dd870e175c020874b0e22184408686bb19fe05540a7815102a603bc4c989bd05e2275c168822701ba27bc31289e318e6145423c80ed0ffa06d453d8185029e05441c5837900c2080c10a89da81db05440aa814f132611e40a989bd0a2a172c2ed8599106602241f880610782114c23289e681bb053c0a9815119fe010407789bd02aa264c3b888b5117e23dc06e8cf1104a1ca468340dd88de0b4406d408b99fe010417783870bae1d2c388861101ba2104078804502aa053c0a28151137e26544f08a1d142a03b42c7877d045611ec3b88515117e1664419889301160fcc2b0855f002642ea078c3870bae01043a587110c2233fc0228155029e05140a8815301e203bc4c989bd13de278c3be822b08f61dc428a88bf23b21664419808b07e6004c002884b05e21fd42b08b0485e3010467f814f02a216342c4882519b227aa177c14f02a2331407789f0821b01042eb83870e961bc206ec0410bae0e1c0a880dd143e1d2c42e40dd808233fc2eb8387029e054407789f11a322172020ccff0bae0e1c0aa81510082286c4cc810d044e08ac4fc8a3101ba28cc42e86271a121c3206ec041021a05441b681531382145c06d8041021a332c435815102aa26641118a0119fe286c1158a310c8a28a42b6836b0f821e3406e8750823304ac05e410d829e0544020810d00c227b40aa899900ca28ac087c5cb0bb6118a086c119021a05440208a1b19fe053c4f6833f02a627040aa8999028a0e042e9810f0e2e0bbc1eb8bad104a1ddc53f82f0859b166c09a410f823204340a880411436053c4f6833f02aa26642eb8387028a02242cc810f06d228cc37882cd116e326c5058c3d062a0dc21b4c15102aa01044cc810d02a61f5c4e0410f82a205540208999021a02242cc81531382043c3eb8a32821f04640a880411436053c4f6833f12520514166838306e20c5c18a8a011416192408786cd06d10e0e0a88041143624a467f814f0efa1ddc61e8a31104a1cd431f83698da617b2166c15302a201044e082c7059a283c5058cd3021d046608681510082286c67f814f13da0cfc0aa8999023216c406e8cd1104a0da404487b508aa23dc1c1445581ba05440208a1b10d60c6c3bc814f13da0cfc0a989c10bae0e1c0a287b70b321e341b8874d05aa1a443788a3286d333443a1814f02a233fc4128d0b02a201040a789ed02aa26640318a0700c233fc6688825023203742d88a1b10d60c6c3bc833f02a627040a2838b06f21aec3b088fd03320b4416389f9141e064410a42f194660b543cd84b701110466435811901bb1c5c2e58379029e054467f886b0082037450d411982a2010450d831b0ef204340a789ed067e054c4e08cff0bae0e1c0a2875111d223cc47a88f703320b1c16a82cd141e28cc5058cd3104a166c3b088930d76144441f86f0821b05440208a1b029e27b419f8153138205544cc8cff028a0e2c2df85b908ea11ec2388a3d146228ac322864110d6280c086875111ea066416882d513f228cc3138480821b33fc2e5814f02a20de438b80dd8e3a01762548824808333fc0a780dd138e039408c8041021a0d941788cd71466145c02e886b19861f64094cbd911dd017667f80dd01ca0464020810d029e05441a088250676294c0aa89a106320174518812913b219240a789350b960de418fc4a90e1e1b8c8b7412988f600fc0f288070b32022a02ec14f126a172c2ed838b06f218fc33c84a917761c3a020c155029e33fc06e80e5134205443be877914622a0c320864314de01740208c36823305540a78cff01ba03944d085cb02a20de4111822b13b228c43218ccf02aa053c67f80dd01ca26841158a3102a2088c4ec864514de190c661886b0632127c3ec88f30f420462086c14f19fe03740728319138e05140a883810ba604342d985b70a16144428b851514fa29e45198a6d19b2336c4128199199a1c5c65e86a307ad04360a78cff01ba03944e38151021a0b1c16a82cd14a628cc5278cd3104a043c4358cc30e8632f43ec88e911ee04a42c98a7d0dba119a094c7610d76119a087c5d70702174c45b86a519420f5a086c155029e33fc06e80e513420c644e385d7028a05442ed879b23360dc48ec8ce714da043c664810d02520924661856f0ad628f453c8641075628c4204861111a504a667f80dd01ca053c5208a6d0bb60e2c094866f146218a433c412980c2053c67f80dd01ca172c2ed845508c629c2086c14501ba0c648cd810f033223d43cd84b702aa053c67f80e51342172c0a88379021a021c2d8803f0082276451e864b10d61d4438b84a9093d043e0aa814f19fe037407289a10632054423a847b147a28c432289d9007e27fa086c79b049212dc087808681bb054c4e583691466145c3bd831f021a05544d4814f14ba33fc0a280dd175608ac23d89cf02521f5a06ec14f14ba257467f85cb02a2176c1c5837901ba0d34412867909521c3c301836f8d0645a206ec15313960da45198517063e03740868155135205142ed838b06de184433c45bd8ae21d4a1b7c77b10e21bfc5d788db0c8606641118af286d3037463b8cff19da0c7c06e810d02aa) (q (ReplayFast.packedGroup 6 0x1b8c32340d7829e054467f80bd104a022c020805d01d6054c07789bd05aa145c0aa8993122e1dec2eb85cb028a176c1bc80d701b2276418b80890ac615842af89f313ca27a432089ef11a6184430989e309521c3c1d586470c12100a044c8f5029e05140a885c10ea202244f940d982a205540a78993028a03642e0847508f6279432289ee81b3053c0a880da81af022c67f804100ba03ac0a7815302a203bc4de82d502aa264c3bd814501b2276406b80db8ac615844f9864b13c9035e67f8151029e010402e80ef028a022c3bd80eb02aa264c0a989bd05aa03644ec80bd104a145c48b85cb070e0e2c1bc80d713e602243fa91d90c8619244f7822b0f6603c4124861113ae0c54254870f13ba1cd40b485ed0c16071a06cc3170446066206bc08b19fe010402e80eb029e054c0a880ef137a0b5428b815513261dec0a2831b0ea20664479822b0446224c4f789d908ea19144f240bd811633fc020805d01d6053c0a9815101de26f416a851702aa264c3bd81450e5216341a080bd13e6158c18d875111e623d4449819908ea11ec11189e513de19144ec40bd80ba0d04020858d0e52022c67f80eb029e054c0a880ef137a0b540aa89930ef6175c0a285db017a15842af89e513d2190432589ef13b208ac18b88d30332184430988fd13c61d8c3b083ab0cb61af420189e7079e27aa05eccff0082017407580ef01121634045814f02a605444de82d50a2e1dec0a285c10f8e053c0a9815101b626f2044c15102aa053c4c9847508f6279432089ee80bb022c3bd804119fe05540a7814502a226fc28b82d500ba326c04480e70aca26745d688250b1a03b4020814f02a233fc02e85f719360224073892f175a20942c68155133a1594348808b137e145c3bd8045028a295c05e84751126150429e840b082223646bc8a5b0dfa19fc1d685ed07a2358a05ec04119fe0224073814f02a2017464d8bad104a16340aa899d0aca022c4df82d50a2e1dec52c812d029e05544ce814514be11ec05e4089829e054467f805d19362eb4412804113c2163c0aa89950d22022c4df82d50a2e1dec0a280d701b22874044836b044627f43228643142e1964510408982a205144df8155132a053c4f0858f01b228741a6808908ea037448e8a1681b308ac23d808881af33fc02e8c9b008214cc29681131af1017667f804101b2039c0a88155132a017450e808b137e035c0308065021e286206bc15502a2265423d822b0fad01760208cff01b2039c2c7808b137e145c3bd8145036a01742e087c7137e0b5428b80da80bb010467f80d901ce054402e89f702aa265423c8a150c52035a02eccff0082039c0da815502a226542c7808b137e0b5428b877b0b96053c0a28379023211d450b8641144204a438b871b00b904a6073815102aa26540a289bf0b1e06d408c8475142e19045108645140604a43a841b582a2158c2b08a210c82285a08cc227011304642e087bf011103760aa8151132a05142dc8475142e19143208a031442066447a875081b3022c67f8041137e0b5428b8155029e05444ce89e10aca037406c847508f6296452f812d8c8a04b44ec40dd829e037451f8155133a022c0208cff0b960de40da847508f6296452f870f0952190451641b5937e053c0aa899d02a227842b2892f05aa145c3bd85cb028a0e042e9837919de23d446085c10a721f6451083d70e6a03c452f80d722d20436301870e81e318543b840dd829e24bc0aa899d19fe05442ed838b01ba331c11189d90c8a296423a80d901e219e206ec041029e05444f0856502aa26740458cff137e0b5428b877b028a0374412858d01da295c08681b501b211d423d847114b2297c52d86450c822cac4ec8a21148e0c8c3a8834b1729036667f8041029e0544412858d13c2159404589bf0ef603620dac3810ba61c5c1eb8a62821b053c0aa899d028a1844314810c81db11e405e40dd8082053c0a889e10aca24bc0aa899d011633fc4df85170ef6051406e80ed0c2203c4086c7b314bd03c62e583790c461c3c1b784a881db053c49785cb070e0e2c1bc870f09521a0c0e681cf0c16198206eccff0a6e010206bc5db071619e2045c04119fe175c1c38155029e05140a881530116039c2b280eb133a271453080d701da2104388885d14ae184406e8a5f0a2a1df43b888bf19ce224c163858d19aa2832076c0d7008233fc04580e7029e03ac53085db071603b466386270cf103b6348808b19fe010407580e7029e29846888a21064e15943a988f123b223a447b815119362eb44128a630b1a035c0aa899d0bae0e1c07683650ec21aec38686110c4e03743398a5e81db1a440458cff008203ac073814f14c2344451083270aca1d4c47a88f302a2326c5d688250eee035c0a2819901da0d1c50640ed829e24bc0a989c50bae0e1c6738a570c561c3436d8b6e81af010467f808b01ce053c0758a6102a627142b28a3f05a203b43488d1114420c9c3a988ef10b6035a076ccff0082022c0758153029e039c530892f0bae0e1c37887110c0645a436886cf01a1037623d847914be189452b408b808233fc2eb838702aa0544177874b021a1c4404580dd137e265407880ed08f611e450e8625142903b60aa8151132a27dc11380ed011103c60aa8151132a27dc168814f13c20e1c2eb87110c2201840318065140a) (ReplayFast.packedGroup 6 0x1c0435a49f783fa06224f9c7010dd116fe0ac85be928f2d240dd8181128e05fa4f8cc1b009527be1aa870e907f2e140f7883e93db242410883d093d71adc35782e3161123f60ac88fc913b1e54861889d074927a63a489e784c21ada4f2c1dd03a527860ab81af13c1278e2f185e10a021bba4edc35f176d271e0a985d3070205441c385d709ae30aa4bcc693138e2c4221ec01513b510d621a843c8f1325e43c449e18f321be222dc45b08b2177227ec4fd08b646aa4efc795218622743c4441380021e5488f84130751277631d84512191276e0ab80e893b318ec2ef46698eba19a2055c6390155275e3f9818c939f05640ab8fa891ef1e5447b49cb83ae271e1758bcc91a3447c46849c590fa212c4df49c18f2a447c4dfcb23074d1ace3a486b2937b1bbc1ad8bb689df13bc1f2479b80721e6a4cec5f9133926a601c844b1952324a4d0c44b139a22324cec5f71ee9266620b849a932b12cc44d483190620bda4c9c4b30f75263e4348b9a926b17ec49a496188822a2a4aec1af08ba064a49ac5f91ce124be3f9881d18652476876824a806300c48a245bf8b7e2bc247bc26711ed202613388089087210c5da491797d6059247ec03501d123de3f3881d190923d637a861e91e706bc3f387f30c6b058c31a819291db42644b0487390e621f487588ec91e324242f0821104aa0dc45b187ce91df44cc476c81f190923a610880da91c306940d482d9039d236e2fc8fc491b3084434948d38bde38ca460c2bd034d22fe18681d88adb14f401c856c917b0fac5e8810c8c5f18bc3b248b783d2076221ec43d0bb9227e2cf8bc4912f136419f48938c7636f243cc11b016121c62f1830304be0d5c0ed486b85f20cc40ec486780ae238402f485d85160ccc058485b85c61c42420c63b147120fe0a8815500ad1f4608580f4812f0ccc19887d106fe0ccc198809700ad20ce87582eb049a059a30cc0150c312096139839090134214455881703ba422c57c81d6900f42a424b47fd86ae012a3f7c857109631e23ecc85707951f5e10781a88fa3017c244805689d70d3c1c840eb8bc6178427540e781ce1f444ee80eb149d1f460778a5081cf282459d80e714991f1e89981fd117a059239cc7390f8d13ae275852109491f1e19783d68f8300a406f80c3034e06a411781ce8f7f00a41528ba3034d1ee676b84491da11ede22488e68f6b054c0a880ae8f6708c404b475b82ca1d6c3f247a586be12a20fdc1fb03d20e423d0d133103e1dc23cfc2670ee11e761758b108c3343ac856880b02ca0e9c30c869c8f3714f4211478d8fce20743b8c77102c91dfe0b389d50f2d1dc60d58b8721091d8e159825a8ec317944d347538562096a3a6c15715e2005438e474b85d606d23a1c4e111351cf6843873583fa1422399c02b07fa13c41f24729835e36ea38ec03900091c6e01585688dfb099c5ae46e389da130425246e1802e02d236fca4502cd1b765e883a68db70c340da46d3874e1e941e5463583ba18d2368c5730bb91b3e3ca804c8d9b43ac40a87968827104c24c46bd86160972353c5010d4b00ac1f246a3953e108a339c1fd0d2519668a4879518f1192e0d7826702c9192663083a68c8f12ac583464585f20e42320cca715e118fe20884150ad918be0fe81928c53099c309462787d61b7a311c53b0c7a446a309c1af07d61e722dfd13f18d216e661890868b6f0a3437745b389b20a3437a86ee8b632bac18945ab884e01322c7c7bd0e660a343ae86f285ff07cc17f458d8aaa01022b7c30d162115b643c84988acb00dc44b45638c76325a2adc15b0efd15663be87b28a73056c8de4533806e305a296c15721d1149e0a68b7e8a2f051c5214049800e012228ac605159504a62fd812881170cec045451188da32c2285c15b195112de00a898e893f00e45c844818bfe2d4223dc01f159d11d6193873c88df19fc5624467841e2cca22accab16150f465a68cfc879f082c58043ad8ef2219a1c6c60315090e0e301862e86e30094872436f8bfa007c26a919483971a3437341c983960e140e4436d880231d21b5c1f119010da600b889e86cf180c571436586be1c3a06dc02901b502261aa808886c7148c657434180561e7a19fc60d17950c7e2d58c1485e318341c642ef85d2149a16ac5f9158d08ae346825e838f00a455941b58d1a09720b4c3eb162a187a0a2cb5909c223b2096c52909b21b9a094c1f102fa075c609825a8233069c0d481b9036e2f9a087c3950c1a17b2086c3eb0f1103c617c8c8a81db156c2e1855881bb42fc3f740db8c160af40d440d98d0e0ad412d40d78aee0f5a05ec32f0e6e0f5a045c31505861e6a044c73b0b4212a202ec5cb06f20432020c5cb029e05441bc8cff017a2094667814f02a233fc05e88250082017407780eb011602242c489eb01ae245c5d687350bda19240ec40d78b960de4370870e81171c5c5d64089829e054467f80bd104a022c020805d01d6054c07789bd0a2e05544c9877b0b9605141bc80d706c60cec4ef80d9011227cc3a888f3112611c44f38bb309510226045877b19fe010402e80eb01de053c0a98151137a145c06b8363017a209419d89df01b20224404836702aa264c48b85cb06f2036c4f280dd13b2192418f40dd8086079206dc64b03b103660a78151122e158c2b089f313ca172c1bc84a90e1e))) (q (ReplayFast.packedGroup 6 0x243c033893300c62e940ab815905562d5476f40679292025403a890f03b602540218ba5008a056c0ac830b05f20c0c1c8814305820a842d6895312d60a64033882b1022081204acba506960cf41a4898512b624cc185890a80eb02544a4815900ea081a0f1c043165502560218135012a252209ac765174901d64a48043174a1d9403a8095812a2cac4be40958cba197c4c2896b13122eda03ac12f116a010c03a809481730c2c083408781ca0c6417a407588d2123c337897c808723fc5d2815702b2085c1bf80751292010c487823704762cec05c813512662d0c485817b0b5a26144b5834b1dfa3eb4103844b010e400c00c8b6c826b2e9459d894902b20d241038693010d02e6021890f047e25f403a894906ee2e9432e865f130a25ac3b28bb6810f250c0ab880d1002021c493832303c5021e4a18157024a16144c1832503c5010e03a894906fe085c5d28159026a24ec11a823d12862cec4be80871266018c1a482051026166405c803b007e010c49389630b06049209ac1ab00ea252410b8ba502ae05640bd82cb1dbe079c4a18b3b010e24cc6568134859701d44a48ba500c624cc0b9808682f700a415881a0826b0d2409a82d10b862452043c07512920ddc5d28c111216050c4c285870b5a16a42cb896b12ee021c4934135829a05640318349040a0b44409812f122a1f740cd8135058a16544a980c312ed01d61bb8ba5045a05ec03a8985117e12a20f0cfb11f661d7c7d6407586ee05ec1168231045e24ec119897d0efa115c0a18933069a243c0a68943042e055c0ac82d1122a170c03a894f05960ec203ac943042e243c1a682d1122a170c293859b069a05345d28157007e07843ff880100ea466c09882c501ca254c127895a8b870c74191894f0a4f027449342d1974a055c0ad815905a2149c0d8831d062e1fdc4a7895b0f8a093c14c895288af323c5d2417b974a05ec2e885ad08ad05ee118890f045e08b41058ba50b86005c331827d02f5198e0ab81591bb5170e2e1894306fe2e940ab8159024a249c01f8e6f04fa2f7a2cbc5c306fe273c092445794be25aa043c471042e055c0ac80670696198c10388131022166442a88fb010e115c2cb803f09c2250c0f38ee694bf2e940228b3902e6055c0ac820b1dbe11447d649cf8b5225dc5d281cb0b5e26142d6896b11fe055c0ac8a5f16921b0c4a982b1018a003400d801913ea273c7d54a5f80762e94022815702b21a1c48282b50de617843058b8514be3b7c2298fac969307a40ac81d704163c04228901696870ddc118823702862cee18581d2939f13844e74b3396ee240a595c48f01291206240825c964719fc2534b138a4a138a386c67d0d6e1abc29282e30e19189e00a81570c4d22e645c91949617237435a4423806610b42114b098a7618f43964b0585ae0b7435848b9877e22e42534519a32a0eec28c8bd495ff0fac63c43fb87f62d2c3164afb83fa05ca3ccc159005e1e62563c22d158d2bce130817695c7046c43349dd806e27724d0c037134115660a685588a4f089c29345178eee145a28ac02b0a2929be2fb8a6e87fb18141fe44758ef211d2567c015162529ee2f88a7a94a717c45294389872e0e2227ec02709f91cce30287328d4f182435347e180521f82565c31103392b1e0848ac586ba085255ec60919452ace294810895570e5485e410f8cfa17dc0874a9f8eaa1cfa545c5f722d9282e0d78a0a907f006441f48f1804a23c2542c1dd05d6074a4a3c5f5128d27b601689ec837f009430381be950717d42f64a7f872a45a2001c53d0c7a000a4e2c02d002a12cc13387a1138916ce25982670d3a125c2d990848b6f13642db48ab802a4214455881d03ba1e542d5865494fb0e5402a4a7b8cf6309a53cc4490791287e50f8a2c94e31d5432a4a6d89c229b2537c75503ee19520a2c3eb028928b684c908b079228b40c54909896623e20dfc90904221f3c1b881d7060e06fc59e4a6d802a302a531c5df082603a2530c1f1144d000e001800122360e848604a5f9f52345c5c28e8494bb082c54b4a5b87d606bc056480789c2201c8784a598c763cca49ec3eb127a23ca52bc0390a7a14e24a3c607128d294e33d87010d5d27a686d88e513d2092a528c1ab034127a64f48730949f19ec6814a4d96221a4c0fb835117ae0c4a50cc53d0072446c50c90c08c6b44fc31a4a47889205c2522c7550c99290e84590eb0c6929063af872c947f18ec31e8f9c947b05640ab8f36947318ec31e903883eb07d417e81d8946714f43d44a318a7a21f44348b430f51272e4e581d8945b06ac5d44a2996221a4c17581fd21ed16e62dc90f094430d843874a058c72281250fc66d0ccd1e663cc8b36850f1d5435b4283850e0a0a50ec297166d234629d8cf511a2126a50dc7370ca9172647388cd0b91283e2ef911f141d28661d080e8941f223c29e8039141d285e01b8ed891eb098447a86b4937f12cc4df487384ce21cc4c94a15910613a2507c4d91a0246aa506c4b3223516361bc85d307020c4c2c64563806e158a505cbeb02c5282645f8765140f07740fe895c8c6b06bc31a49c98b4e12a2384c9c903a50ff61fe87090c5926f6843824502cd1ba64de86e88063004c01841f980da07e443e4a05a1de233c67a4a038066397a500c037006639224fcc67b13f127f617987bc93f3) (q (ReplayFast.packedGroup 6 0xbe4022809d04160e4414f80290f7e066c03a409d974a025418182f9008a0ac401480cd02f60b9408c4091974a010c2d1859d0e4a027404a80430b3e16842d1859d02b606042e28ba5061a0c0c02281d7012203c4097409182b62e9404882a1029902765d2815b0122053404a80430b3e16842d1818106060be402281d1013a06dc11c8190813b02540e88ba502b602440a680430b3e16842d1818106060be402283b3053e0e4411b809c81230254021859f0b42168c0ad81810b8e2e9418182f9008a093c0dc81d110b2074c1d981a30c0e2a6c573809083a72e9402281b7047220920dccba504e60254021859f0b42168c2ce815b030217145d2830d06060be4022839103ae03c4105812e836f055c0ac894b1f5906065d2827d174a0c0c17c804502b205340f88bdf05b20e44117823b047a01fc481894b036e3bf208ccb3d17e1018e5d2830305f201141e78391053e2e9418182f9008a0f3c1c8827100ea2e9418182f9008a046400380630bc6094c5f7818103a206e459f4063808a2e9417c830304b609c4031415b974a0254186830b01da010a097c15702b23b7c7d68ba5042a0e141198231025e074c4b9815b0d0e036415a86ed0de60a04301871083a7055c0ac8fad08a601947d48913120a056a097c9391262196c49b409583b604bc0ab8159012a376a0e1c861169e05b20d9c04b117d02565d281db041e02520d8cba504e20a7c041412f974a06c412b835703b2079c09741b184fa2e920cdc2a105c203320adc15702b207820a5c86b04ad04be5d28045177e0e4413882a104ad025602282b10052082c12f82570bce306c04a409d847202460ab859f0b42240c4a58eea80c70f3c1c8404380c6010c47f802321f1021e0e88bde80c72e9403182b5174a02741868303010e055c0ac80911f6102760438063174a055c0ac8fad025e0d5c1ad82af026a0272097c087174a04bc12e814b00c6011416b804b03b1052e0ab8159010e018c5d2876501220ad47d84087974a0ac4031c043174a021c031807504a9018e5d2814b0eca018c0ab815902b61a1c0ed8fb1060602420adcba5010e096a0a6c68d04b5024635d815902ae3ecc7d684610121052e043806300862e94108821304b604be0ab81591f5a2e94343868b029a02767d88fb301231d7c4c240878122021c0218ba5008a21ac645408b8606076a043c0630086021c16f8ba5008a076c1818b3e810f254c4a4834300c22e940ab815b02b224ec10d82c5040a203c1c7882903660a6c0338273174a0a0435d861102ae05642c58faf0dee2602033c0250341018e5d2827d12a6010c0308ba5008a021c041830300c6022c48a809d101e019c4a48c8b03a20b940f14067808a05641028067042e0e4204ec9530106018c414809d12a6020c0ad894f0586208c5d28303010e01140ab839103ce06c2045c9530106018c5d28303129e0b0c043804300c201140ac814b0116322c1c88949042e079c102894303c604bc18e823d03361df44be408b92a6020c031894f0586010c030815702b6022c415882710222084033894903a206c60d8894280cf0e140ac82050436087c10e893b12fa243c0e1848f0cf1018e5d2830d06060d1c1a28985126616bc2544043974a019c0e9804304ee021a021c067174a09f40e98083008601145d283030722019c03181d104e217ec88941e382fa178c12d41d38086018c1ab8045174a019c092819185420e42092c2f9177d021e17c82568107095c5d240758bce096a033cba501060ac4041807500ce018c0218ba5008a055c0ad8953010e24cc1a2812505f207441c889430582027441588270ff620840c8894f03630c74136419185820d140ab815905c20b8c16f8915130224ec3bd81b305a2185448783d512f90496041808712662e942e88075008604920a6c6870d161182092c95b174a01140ab825f04ae1a1c3458461130a02441c88333066a249c4a680e51e91021e03a8043174a011404382570122025613c8390812309cc5d24087974a01d44a98063008601140ab830b05f22f745e0890b072200a40e389770b8e16b44c280d30cf225ac36182e912fa1bb432d8fde810701d40318043042901d60318ba502ae05641b9830306ba0d5c107835f12b617444998a3d130a03944939173024a25347d9406780c6055c0ac8075121e088c4a1808700ce083c76f808303ee39ba033c075121e089c49d80630446250c0e8808700ce010c5d2804502ae056442c839103e6095c0c88edf010639ba033cba505be019a043c075121e088c0f8894280eb010c1ea897d044a08a44a1893b00ea07bc048407580c607445d2804500ea0644107885904ad01d603181d100862e940e2872700cf0b6412b40639292018c10f821d12fa078c4874063929202540218ba5008a055c0ac8075121e019c4998063040a203c1c78829010e0be41818391058202744a982d9036224ea04ec2c10117056c0ac8298810f25240ac809500ea243c033893300c60814406882d025e2e942e8814d008601140ad895b010e249c04e812513061de418d819b0582022c1c8409d866e074a045c15b12920254033893302b201d44878063040a2034416895b010e249c408812f174a17440a68373040e254c4ad812513061de418d808b0336253c163809d122904962c28b110249081e4a4809500ea) (ReplayFast.packedGroup 6 0x180c2f8858d001645b21b2c5d70b960e1c0a7837902a6140c46b82be811718fc0458243029e05440a98c65072a00ac44480cd019e18342e1828d09b20d94255849710fa207c3de82eb0202163433e86a116190d9630683950452090c2e5814f02a20e2c0a980b304c2421440e911f093614a4081858d22da19f42f886ab11c20d9439f463f8116090c0a881530c2a007c05887b509560984311802b18c9188e0a78153019a033c14684d9117517fe1fc87188377001443e408b829e054c6a985ff03760a3404541bb8bfe170c015814f02a606ec06784d90c4635d40878d79095235b2311c2430c2b175c2e984d702a2054c058801d138d06ee2ff85c31aea183401582430bae0e1c0a781510702054c00f87b5019e02c413084d909aa42146b886f10516205c30091fb07b235a41fc81bb0c6516362e5858c8bff090c44445df800a1f622d4c14f02a616a2032c155029e26ac53380651779170e016814f02a6140406745a9856a033210dc21b18bd166e467827c8b33053c0a881028b2f0f240028856843f1d54321821e8b17112c1e44587819e161624e80b08adb172c0a781510ba6040c08083110aa1055e12987e68087010c0ab456380862952299c0430e85149e021884089d7010c4ca44cd8086298a254c043140900c60218030891f010c32044818086283a230c0430c45115e0218a18878b010c45143b1808628321c7c04313b90dfe02189d886b3010c4d4434b8086210a1a4c043213d04ce0218132868b010c6544337808615b219ac0430e390c8e02189b08633010c31f40e9808603a217ac0430a650ba6021856285a3010c88d42cb80864322163c043113502ae02180aa8583010c86040cb8086032a157c0430cad0aae0218b168547010c424429f80861e2a14dc0430f0d0a66021878e8513010c3c9427f80862bc213ec04321dd09de021896484e3010c849426f8086177a136c0430e55094e0219144800b010c002423d80862ee211dc2610f6908d614587b48453007414487b4843f175c1c385db043d085e0aa814f042d08960218ab8843f181430184051531087602190ba8437307c63742179492085c4d28069133d085e0aa814f0d51081e26684d10bb90816021879083e700ac5e741ef8d022d1a0f6c80b16bd079e29188dc832f179c0cb825a83c70fac36941e18a52044a0e9c1a7045e06a20e0c51d10b506e63438762836f08ec04c41b39dfa112477b41b18586091413741a38336418c2a08f7a833714f429d8f8483230f0c1f8417f8bf605fa0c0c5e10c9905f64ab86fe82b314f4079415794aa275a09ac68104fe1202094c157002a0fac45e83c9213232e420a872a824b0b5c275409585ae22fc3fe876481231d5464d87410b4215cc2a94087854609cc12d4083857a2c6203ac68104b9018e30285ec808b011429e8541209d01167bc853b1edd010e0928063008614a45d2830d0d161d1c0228075010609641ad81d91812076a041c063026a01d403180430a522e94186868b0e8e01141af81b280eb018c5d2830d0d163222031c043174a01140ab80630106021c0ad817d029a08ac1818075012a2e940be81570086018c041815b04560c0c17c814d010e0114105882480eb2e940be81570086018c041815b045614a403a814d0d5a021c303809104160744594409180c6020c5d281570086056c34685290dce136404880870c1a04a40c0805102fa08ac181860b08c20564599894a8303055c7648ef118fa3b920becba50562021a0adc15b1e9214ec79f415b8a8245ea0acc087174a0ac45d28083010e02440ac85a9008a056c107820b0052034c0be85e7034e0b941c882f9029505f65d280450ea6097c170864482b72e940418087012205642e3812f02ae010c03181291216252c014817b035208f4303867882b3050c5e082b10606300c15b412f80a22d142d68bc119f902460438ba5056209542f380910f9d04a67f085411e8502460488752824b2e9417c8b8c81af0c0c8ba4091842202440334095834621640eb408b80520332043c08300c6010c0ab8159147a15047d94083808614a45d280450ba2020c043808b06b202540258c8e812b05cc5d24087974a09cc041cba50616010c29481070ba2011412b835902e6076411683370321018e5d280451672020c5d2827103e2018c16c8bde80c7020c0318ba504e2010c0ac814d010d018e03181b081072e940228083012a455c17c83030722079c1e780d707ae1a0413f812f038204a206bc0430a522e940ac857d00ea021a04acba5008a2ce2045cba5008614a42e8830b008a095c0b981d906ba012a041cba5008a02540f381ed07220c0c045835704fa020a045c08b174902565d28125174a01144da81d704660e4418181d8810f021c80685411ea1021e29d853d1eb501d634684a6808701d45d28095061a0c0c17c830b0086011407680d7072209c40a682d9010e2e9404a830305f2011406b839100860c2c18680ed00ea09c40a682db03ae07bc65a80af003a01d206bc15b174a025403a81e700860c3417c80d682b72c0403a40d7845e08cc09780d7136904be13f85ff02f901d603a866282330ad4379409d960e13ec15a83c501b102465d28303008a0b7c0788b3e80eb02445d2809506060c2c022807502860ac4108806704aa179c0eb88590ea501d65d280950606)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7be1978390807b00f40f74787802600cc10e477386260d4434944218cfe10822dec3270b791c66286839b22fd189631287728803100438c477b806e0b2a3bcc0230ad11d8e249858909cd1d3e24285da897312e43a7475386520d441c847318a760b0234cc6990e611d1e00a893c8e8701ec5ac41b7890606da39fc0131b2d1cae09f813700ee076c393c32b06251c4e389827c8e2b1c546f7471d826e033238acdf904ce376a18acde71c0e099c71d41b1862a06c234ac07b07910c861369099091e103c1e442cf884e0a8a0bec2cf06421a540be47119f1614ec7d044bb873616d425d883d10d9191600f84c90c891bfe86386bd061605cc13986e583b20d5c02546d380520e5c15e84fb214e2c1a368c59f13e91ab6306833f194a167c2ed45df8b3e15cc25e845b0bb6177c51b46ab804604dc06746a980562fd22a2c60500561db446284f90a2a1ccc2cf866f194a15142ed46a3857a1404304833f05e200b40d487810d4624b431581c513b61bb2351c5c50a4a07143d286ec838718e422881c308491a8623e83ff077519be252889f0dcd05be1cb816e8cc714ec16543a387d60e8a32ec2cb09b214a425146458c8a129232bd13d031504d612f825b22c20ca41c8403d807a04d2322c03d1171190e01e89f08a3300f428c4207807a081a04ac03d0129049601e8124850700f41414435807a10d2320c03d128d116e01e845a83f700f40fd40f1807a03c21b5c03d06d518fe01e8c8a8c4700f459e43d1807a0f4230ac03d1519012e01e804a88f700f423d4515807a14522fac03d1561152601e8548860300f418045df807a2a8a2eec03d10b1176e01e85dc872300f41c845d7985212cc35145d3806e0012075c03d0bc246ac2cf8ca5094a03ac36845cb8c7209b22e1c63d0a7621da2d4c13d174116661d4858da15a09da2c3c63b0a7a0b022c2c63b0595140e1c985fd149d117e22591c082ff0e4c0bf443f8c0a25fa1c5c3930bf2301a1c3c44918590e061c9910486f30fac112436589b208f21a0c1dd047717dc5384169835e05a211ad13304fd089e0088348843714f416841c58d061bba0a9c3950c0a054a0bfc5f90bd905d60f8817e82ab099c3ad41538d1645a20a7c68b061a097a020c30d045500f601e8921029e054c02082b5013a16a434381f301a2097c635802318ca1364627830d188e31fc29f844b16d5010601e892102aa0c340208175038a172c2e983970aa5071601e87e10eca0e2c1bc800d004608520b0c1af02c105d610d8155007a0c348b9828d164e098400788bf0eca07740ba81fd1876314a0aac14f02a605540e280ce82ab05540e2c02b004631ec63f821b18ca311c63981c5040602aa0aac4d918f631cc0a78153019a0a340aa87f1119e33d463f4155829e054c066828d0436055459b908703fa01e4623421b807a1f8462b403d807a316a10bc0e50315073622881518c7628ca088c53d00b90396845829e8117445c13e407ba13209b2032c01502c901760dd849a807b022c1a08c650a06022c1a08065046a0d94011821b029e054c01e84d901a20a3402e88170476421202ed099038a0f2201ec5db0bae140c045834100ca100c2e583650046117c01483870716073410d805d00f605540a7815102a60f2c2ef885321b6085c27d80d1156e26bc5e18a2514d60a34113803d022203943de421786ca00a4045823500ba090c1c3814f02a20de40a9821686cb022c11a805d029e05440a98586846b022c11a805c80cb022c02e8065046b053c0a98007019a30d424e828d001e01ec0a880b304c2087e12988e280cb0174045814f02a2054c2c3805d0116053c0a8815300ca00a40458243070e0de415f8b070c061a141cb8243070e0e0426587b515060a2a10bc2bf00cb1614068405d8a06022c1cb824307020e2c1bc80410b320c4c3448ac309f61634032821706ca08d402e873f042a075c08987b50e2a087a11ac387070217b454a8234842f022c34483970c0e45a2032c08b0682140c10d85db0bae100c1c0804104860de42cc8313158613ec2c683970b96117c2e18029042e05540a885db0ba607440068c250076265c21f8065188d170e04583790702090c020859906261a2456184fb0b1a0d042e585db08be140c10d84a7095613640a8838b06ca0f2c4268857215a44fc10b81fd03a2219c2e183a7002630fa2e1cd4d1376344a2c6c243070e05540a7837902a6008c4808b1e842f086c2ed85d70806085a11ac5f50469140e281808a8adb225440b450382a2054c2648b3088cb132458343658116090c1c3814f06f2054c0038c35019a13ec15f408b811631aa0abc15702c9022e1b280230052022c003824307160de410a83870702075c3da81f105150d96045824306ca007c30a4365965e12ac3da82610c4508a631d844917b5022e2b6808a838b0d94623408b84860714114808b0726163430188a48117022c2ed83c1038a175c203836e86cb114c63942298486022c1e085d70b96053c0a98228838b090c04583c10bae172c0a78153038a08a61b28c2e838b022c1e085d70b96176c1c58379038a100c11480290046086c2328215042f085c6234229829e054c121858d019a033c372867d0b96174c2a98a9e838b090c0a781530a06033415e87010c0617c404583c10bae0e1c2ed838b080a18cc11481c48a07) (ReplayFast.packedGroup 6 0x2b0a11fca150f6108e61af83510e81088e2d389ee837b07ac1c841998e8a16843a040ff84a22c341a782be807f0a1c01f867d0bee1d5435782e301fd050e11c867881ff0cc40f58391060e1d040ed835f009503e60cc8510807f19f42fb87550d5e08ec327848708ea0e5c0de80ff0b5e0d8401f87450eae176c3818774807f06f411d8475072e03fc1b085af0bee1d54327831f0cfa1abc24383950a3a002c1c9828705c61a4438b83290e760e4433b8233047e100c510807d0e06050c2ed80e301f2157401f82231252248c48d892b123e124c28683250971088e1d68971128a24442388222807f25044bd890d007e249207fc7550cfa1d0444a85750b4603fc2a941bd8cfa17dc3aa86af0476193c2438475072a0e5c28e800b0bd20a1c24387550cfa03540de8741049e04920dec2e306b61b5c31281bd0e1d147628e8525112a1b544cd45258aea16742ed44038a4a100a23ac5f70eaa193c33e86af0ece18848b4403f807e11d23b3c23b0bee1d543278487153506f62fb87550cfa171c0de85a10e8204940f5864f049f19dc54d41bd85c617dc2e2889519360d6c3b3824f024a2f2415f8677037a18c249ecddf1c2606bc6f8493b88a618e449cc07b0799245654e826e86f3152c2ed436380260de2044c2b512a213ec0448362918311244e68a2e86c7053434681cb165a2454379860306c51e4602080950db51b8618581730f22076215cc02b19490a9e29e82e8838b1a9c280860500560af406d88c101aa18ac1ae81c484f70ae41538390816709d413d839080eb0a0403a84210996044c05986e101fa15e45e348518f2a447c4df483f8d0a1b9a3c5c5fb107d095e18582568e0f00cc21682a2834b00b430681a48c8300a4320462d8236015a0e2c9050a0218240e28bb70dd90ff630283f90be618b41fe87070a461e2a427c85102d90f8e1fc83e287531d5457b410b8f5642b402383a90216324238cc4730ace1c622dac5670a1a1fd442785b48d3737dc0d78e328b27099c13b880b0d3515862c985610ace2b4a2c9cac10abe2afa1a3c5930eee0d1c3618d4b22a924de014868d056224c6498825a926700cc16043f588b2009c1fa83e0850f19f42fb8286922f06bc48b49158456022437648958cfa2a7a2efc9050a0218243428895160e03ac46285df122924c6407822a924f131c59149218dde1bac1aa89c8901f074c0d48c1b0ea51f762f98644893b046c58140fd893a03f4059450f8fba2562111c2230a1d1a8633f85fd0c890cd619a88688a33178c1f5880f12bd0f8e2f983e507c61a842f98518922b00ac29085451259244e01680bf8be602fa487c68d0c89242e34486449207103413648ff8956128a47dd19511c7178c25241598292051c0ac46638c7a198a470c63d0896198a46fc3e9164a1a92465c02b21f122f614080d8873f0a04610437b8966118213cc4e1151e0f3446f869714e505d629489a0812f003c46b801502ea378c00a817504f222f4007873f005200342f48c1b03a606a404b88e11b89025e3a9811b06d604041c88137012d09e600a817504f2377445e8261001e0dec6f0828d00520af40068deb072e378c84284e1102e42641cf88ca8517025c1454279802a05d445e827904e61cfc06b839103d22e3a45ec01502ea003c45e8dc5005200341cb8de311c305d400a845711bb18ec6f348bd801e22f446bc02916e522f600a81751bc600a400a81750e7e1754255800f023602bc1bd8de1119622f400a8175001e00342f585e90e7e046c1bd8de111be136406f80db057a303c37981d306be07ec43348cb802a05d4007837b1bc237ac27088df117b11246f346958b3a155a1b5c75306ba04020f3c3eb0d2905d60f881748307079c2714175801e0dac0ba8183001922ee1f58b5887ab0f5432848b996ae2584607485190a20f3245ac63b16a6227a452c44b006e0b3c1df48a3806e45248618253001e159244fc0370c762dd244dc68b0dc9218e0938862912b001c444c60909ee220e3738881894a46ac652859f0ae614842ed48778c7209ba092c329024913963d8888309c911f62cf847d0bb514662d2851880c70e54031486d8c0627ca3c4c42d0f1121761f5858a8dcb0c341ddc25d0dca097a05fc9b314ea0fe42d283ba816b1a041c9801f016a02fc12d485b8dee2f94136485988a218ec21691c08dcb0b5c37281da90ab0b5c15f83730515094612782511619212631e854105811e063068780830717940c1484383e205d40c1c1d903ae060c5f1822f0ea521065138a070a110eee00f83bb232a11f41034825816a0b5c412483d80561a94067882d81c210220dbc513036e0202414cdcd07d63742413c33309491f063f38064866700a43e080b50162306c199482590ba02d2199c333051520860d7829717d60192409cb071c49203e26c8b7b074d031e0638108901b2ec42a783110152041a400c1d903ae0c1417e87f68fff00ac1f147fd889222041bf47fb835e0192075c4f901d51fde10583908fc31a743eec80b04ed1f662648bb08f8b132c5d847bfa2b63c42075c5e30dce00ac075409d9196304404e47b584ae17740ec4793856233f23c8c25d1912012a187c68b061e025435e457184622ffa287c50f007e284a08bc571064e045a3c7c59f08c51e2e2f985ff221a310c00382e7130e26ca311c34f0c45)) (q (ReplayFast.packedGroup 6 0x266413747c3919a0172324c18d07d619222dec4f90945045e08b87c30b7924ae1f58280925318f429d8932924b1124383492388963b6a48fc3e911d5246e21584e4922314ec2a08f608ae712ac19b410b84c2042a06aca350ae6459406a490d89661f822d0c5a11789240e6fa88fb9c5206bc6f1405f8036017a471c2f304951e9e27c801f0992238c1df42cd8f4e0b3247bc68d0699237e07585ec87ef03ac1c443df8b8e0f7a1d5c57b090a0eac1fb8379094523060148380916b007c26488fa8aeb21c426485750b3e4682442c02b07c1065601181948af715d42bd84a28f67009c1f0448989121eca438c4c9094521b600389b290931784421c5e70c891d3e2f9890e8aef17f433f89eb0aee249a261c01b0bfa131c57784390e9e465221cc4c308711f460168380816f1f4405b483187f20dba40bc01715551fde3028a948fcb1a242a18af48e87008423a42c7858e259c3a147d38c02242a2a4c6890bb6152427a86e68eeb142408e87f68b631a14322434d8c1a12941a686e68247048c2d8475384be0ca412d43df8b8a167420483de8dc316341d2469f9b3a00446ef469d802a378a330c1ab06e1187607584f90eda0e2433745cb89c222322becfff0a763fd22aec20d0426012c3a981d88a6b00e401b8e448a4312ac31342f984160be41c841c183821baa1a6c02d06990c9e2f285e10bc619846cb81478b961a7c30885f7064e051c3ba8d9a89af44cc89f84d689e32114425908b2266135e2f181af02f226e40324327828e366c34f8327035e1b846cc43ef8f2a447c46f8402864f17dc6d3869d0fa618742fc85f70d3e18442e5815d0bc212cc370802b039236a437b8c410a4230142788ad509ae15742e785730afe15f42048ae113f62bb455d832707da0fbc29a88848a430f944968b130a422b523e9c61d1b411ec60ee800f02c51e2613b827f21d644fc032818d04c20a340a647838c7a09fa3bac2b50ec5187607585ca8c3312cc53645cb8b96051c3708d9a8adb178c8a487950ada0f2a2e5cd990d3e18740a386191d22172c0bc46ef85f22a5c1c845cb8bf23a7c0d785e30fd6422c875806504c20974758830d0b963ada30cc61d0d3e1a740bc913f002a186413f461d8c3a1a7e2f78da28c3b0a3430e85e3028e3a0412f830d1d1e17e474181471d0217ec72f80390cbf18f421e461d851a051c0d7869d0cbe1874422810d120604a232fc5e31d22097c12d830d04c23adc03290eb04ee18e4758461da116062c40d90990bc617841f5895f0792187c30e84d90dea2c5432f86ef1d89051e2fc81470d3e00546ce469f828e17942f085e30cc211c449a4147828e1a762fc8d9c8c33212c42b8afe8adb13645bd8402850300dc2258596828f0a043ba85ef028e099c2b6869d12d2205430c84b30d3e368234ec28d0ada17bc0a387750d3a06bc0d58d990f02367a34ec56d0d3a1a7e0758d9e8d3b1e0c3ba826702ca1f9441a87e70f2a013434e869f0fa610541294783896636823bfc03704a515b63ba82670bde051c1f587890f06100c255856d0f620a3441882670bc606bc74384a509b2257c426885321d6436c3bf47b184ce178c4b4875b102e06bc84c88431d0d15b63ba85ef028e0fac3c4840309561e0c2f187b10ada13642528da08adb15b44b447b18eea17bc0a383eb0f12100c255878304ce0a343d8883182ca1f8c84c881b0c3e1bd437b88310bc6178437784a51d7d210e252883189b2257a3d8c5e103562c623c4c8f70eeb17942f085e30cc2365a3b3c5e10f191d8e0f982ef13c51d5e42b8518850317dc6d340b5850202d20b8c44b02e105d600f84c91149052626c8174828f051c40f8148828f051c8998149878a3b020a3c73b028e25a4133824b067617e47518c9f193a20640328221062e0b144ff919a828f17942f185e10bde198473b40f3828e052407947518c7a18ec83d473f8926107a39dc5f70bde38d239cc01715c51b8601482b106a117ee2f188710dc10d462f185e10bf6096a0f7c35103dd1cc601180808d6f0b8402544e58b220f0c28384e48127122404945ab8bee1adc32a84ab0b551c8e1818087072104d62f082b302691c0e37b859b0d8d04d601681d30bc604d460d825a8daf0a5c49745b9852e16e236ac0111b351abe01c8eca89df0fdc27742e585ca30722e9c5d307891ab613382970ab5189614b86248cf314f41c74637969e199a31ac0111c9918b689986348c4b34144b446238a76022a291c6f50c6d0f6635886b70a462f22164c6f705920f620dcc1b9056617ee407825e8b5f1c8c4188750869b15cc290834c880b1c042f88603070618cc24584048b53007c56c41b7804606da1b5c37706d50b4e28282d28b0f00e42c34091812200fa267c4cf1615169e31d88c08b4700e4424455f80661e22292c4511169070e01b81c28a3b18f439845118b8e16a227ec63d154912e631c8a4082b300e40ac41198d0e046205ac4d501690d3601686ac8507007414142cd869a0b32243c0170c5911f633d886c88eb17ec4214471802a1cfa201c015074d0f8e2f889f885b30b6431143cf8aea11f21d6c5770e710d862d78a2086b7182427e4283879e0a0a198c6ef0b4e1baa18fc60507c50b8e1188aeb0429022e045849a83c712cc0f142d38abe1d8a143c7550d610646283819084a3094c169424f8a92) (q (ReplayFast.packedGroup 6 0xa5c40f8dd5210e099c0fe8a65048d0fbe14b876d226e11042d6870717821a4c73043638eda1cac89b42c982f23e5a0b4c81b1ec605a47af41e383ba206207fc8eb095616f206ac4490155010602080d503c63ddc7b88f3b1e9a06bc07f84171ee9078e06a8041051a0d8c0f18f471eb23e5400a81af01fe3e7c25986491f06104c3e08f6883c70d8c06a80411b8a03fc0f18f571ea612cc1648f4b07de05147a742c989661a2c186825d1622098472f8c8d085a1b3c46341e39b8a03fc00a828d03c60b2420581af031a1fcc3f5914921d622ec4b542c9802a0a34209802b035e282c0c681dd0fd61fc43fc88cf0592272c7b34413802a102e146868b061a09741ecc261122d078e00a8f930966078c209896283ab07748458af903a90d8e06a8041051a0d8c7a38f591f1a3e5400a8689035e0e240c687f322921e5428c88831f050d8e6e3804101aa0d8c07f840b0c621b041ec8f8a8d8303ac4b94631808203541b180ff081601042f180948c2710b44998b8b096d102e1c48f8b03c60f66404897a81ff19f43aa85f707b22c1407f43a984c21d2a1b1c28d1e6e3cfc7a086890f223ce430e8f3d12f23974216803306c5035602088df07523cec7a68f77051a17bc06a8f750816133631d8f72882f18940f18f5c881709b413f91fb103e1bf47ae868b00c63db427086c912890ea66e280d5002a07b42598dd485f712cc16cc01503d907ee25981ec83c71a2c04ac30d012a097206ac5ef02de19f401f875501220d3c58282bf05f60e4433b83a90c9a0b640fd87210c61010636080d51f063d1c7ac8f77002a078c7ca804108163e32020c0411ed21a241cb83eb151617b47cf84118ada099c3f387fa83c73d1c00a81e3081707b425584b3079b00fc7cf41ed899a0c6410e841b1231078e0b78f8c81ab1b046e3861303da0f340a780d51ee23db47ae81af100e18947ba40d5802a0354270840b03c60a5c52d8dd083c73d8c0f18f66881700fc40384ab0e8e3d8a06ac4911efa3d7c0d786251f0219f4545803f01220bac06a43cd9e763d0479e84e111f107b63098dc503da3db4270814f1eba0a5c4038f750dfa099c13c881d0ab6105c5ce41ed8bde053c20881ed09c20f3414b8dd5096622ba1e6c4e11ece12cc4aa826d04fa12dc84c9117079a102c24a41ed9f023d7c25981ec8823124433e8a95007e024425582eb01aa201c20884b712ab18ec7b24411884e10b45378e6081ab12ac00584911ebe0a5c63487bd103a03543ca8955082201321a0c4270681201e248867d007e024425582eb100d184e46f86131ee23cec7b78397035e2a2c7ba80410c4a3d72309c8df1b8a184c0a7897312f73dec7c38f8b1ec206bc1f5897784ce25224b9c015071225cc4bb81af07d615b43f988a917062d947b349779f263d8c14b826712f2087c0198e6692e73df47c089611ebd25ae7be8f811ebe099c3fd4613802a2a2c01f839709563dec7c38613035e09843248c21052e3d8240ac2971029237e0b78dce902b421c0fe8a6522051b061ca86c1102a25ac7a38f591eee3e540a78f6911be1f060d7802b0f8125ae1ca896b1ea63cdc7a6814f1e960fbc5458f5687df12cc1338c8d07de231a4b5c39512d63dc479d81af029e3d743128a8b1ee925c62b48e6292d737140a7896b035e00541ca8a8b1b920a5c3ad82671ba925ae1ca8a8b1f26258c25983ef1039258e7b186fd1f25205640a83f71f19237e5458f9e902b20547b786890c3922ae0d7898c902b0e5445588151ea122ae1ca8a8b1156237c0a78809802a258c14b880892c70fdc7b04961852e099c0d7875a91bf0e5440a8f8a91570e5479f88158d12237a360c96112c61b047a38f771f3e3e6c25983950c7612dc213842d1cda17bc4b391688d83372c4b089630d823d0c7aa839522d217bc7cc84b312d607b614b82670dfa22ac40a874903d925ae3458f6492cb10b410e4413903a104c12946c18c761b047ba8f3b1e9a09f486d86fd029e3d72360c39522d21a2c2f7863b12ca09f486d896b1e963d5c13386c112d125ae31d827d21b61a2c6ea84b3096e109c21689670dfa39824b3c1f714362c424b2cf371e8a3ce4259826f22060bac0158b1108e227024b1c5151b9d25861ca8a9492bf0a5c4c6435186a245724adc4d5007d2566255803e92af073c17280d3819a2f7406942c789c20b1a0dcc687037123d613f827711d644cc3fc84ab11ea0192041c60b0105254e1ca8abc8f8312cc00a826713821f020d2c1a50f0207f414680ab0952225e2208896929f0fe435346ef8726015218fc02b063d0c0e2ae81da81e303c418186ee8caf114c1018656929b454c4d14943805602fa37ac6f5128524361ca88ca8d8313ac360890c92970c340484825803e20924a4cb65193201924a3c68518b1250e84c8942928b09bc13691491287422c1e58b67031925062f8867f150d24d60728b36910319fc0158881131500f600e803c92631a34441c4f90056220a48fc4ab123d24be3468930921300ac1cb90f88f8f0fe42d447698c7202ac3e3827e8c6717c4031438d895614a42de41258c0605bc2f786830eaa1c041c6809114f618cc33b812506520b7c3758769072123e61f5832311f2242431e84ab1e8a00fc7a443a384de1e5413e9117096612641d1840b03cd08a621383e90451203e407825a919b) (ReplayFast.packedGroup 6 0x2c22194ca7d0e0219ec00a8f6b1f0a07b425583e304c216dc7ce417784ce12cc0bb41e3864a135c2f786870d1e18f406c8951065209dc87581e30cee1c8a347c0150b4307ec7d044f183762fda192c49101da3d240ad863d064a3cf41d88f450e0219ec2788ca28b0300dc47044f19e8611245b5896d09b21ba226bc7010d0e1a3a192cf490c7a29fc33d832487bf01dc02083df1e763dbc7bc86850c7a135c7b881af131a0a3458384fb0dce168437944d789ee3dba208cca7131d0f7e03b80410d2a0f7c79f8f8f1f0e18f420883211ef510467c38395157a10447c58f6104ee099c87587fa88233e1c1ca8581155d0f7e03b8041072e1a1465185ed07be371426b84110c7a13c2208cfa11ed63e142088f9689e308d413788290ad9135e26b863d0d81135e00a8f851f2e135c27846c18f1206bc6e8469589ee373a347c951056a248227bc397127d0f7e27b868519f219bc1ef84a48b03135c13f43df87be2f120f1c26103c6160203bc0771b9516ce008897085b30fbc13641c184da290c13b40778b6601040e08dc500ee0b6444d868e8c470fac00a8623081a1b72347c0150a0218a42598f811f3219ce1f587fc8c53188c31d8f991eca18a47bf46238c4e08d2280c1fb1f250b6601f84ab05b101de1ca8ca305f63e647c981af078a44cc89f8bf30df2077476c89050a020ae441e807703ad16ce02081c10b6637122dbc63b0a4e16dc2ad45b3802a16cc31d81ed095612cc01f8f988b671a0c44d826f04fe09f4311911f103e20d46ea85b31b91188e01f891f0249093625584b3007e3d120e0c04111be09347b78f3f1f0e00543118f7b07d618b447988571096094c1e4840f0219046606c82b503820462311c3951f0e06bc00a8683194617b47c586231ec2099c3ad828d0ec5188e7c3814f061a0a341ec918a849b372c02088df1b8a188c1c48397194600541268a090ce63e647bf8f6508230fac20846738c7608d4318c449025108d611a896a849b3e4c7c8863b0f2209347b144f189e21d5a311c0410d06220a2bbc6731cc910e61748f7e849b099c13f852d22660bac126881887df2d3c50f40418082371a003c3f90c7a09f4230911709560f9400385fe808301046eb418389560b42020c72b0082371421c818307de1244347817e87df0fbc6e88dd90e8e37222bac63d12bd13b68518ecc87df20c436041838e5610e424880ed1b8a010427680b50306376431e87830a7609b489f91fb039237346ea83ef1ba213840d786230d89060e6e284ed00821cac21c849101da02d400f8dd90f0614ec89981c91baa374431886f7035e00440b28ae104c2060a276c4390e5601044a18dd90c7a14ec13e91171b9a007c270891513a2125221ccdc50e56010421c857709da28fc136908b0aea05e413f881f1ec625a47c94575852e37222abc7a7072613e42ba876c89db3714020872b0872373c1dcc4f30d1a007c2649151165a13b427a85570b9e2ba420383b889e71a343d384c922a22ba459684f30aad15de020872b1b8a10e42bb86951f1e3e1c7b087478c7a06bc4af46958d4201022bbc5fd07261fa221cc577128610e434a8f8f1f163d8431e86ac8d2b376431e826d213216a41f48dcd079211246e944398872373a2bbc5770c7a250c3a78f7b0be609bc861826d213219c61c9801f0aca428c76945778be6243c7c743fd988619c41fe8ad0898f131c23789270aee1a5221cc67f0fb902f621d843903ee2c4405e86548e5701046e2872b0fd63e544538f9f035e17e40bf868b0e963da413387471cda00440ab47eb8082371439588a702fe1a2c6e881af1baa18946e447c18726007c5b647478bf21d1a395c72b1bad1d2e0198e6d0e8f10ec4b3472b80821cac6e2472f93720592395c393152a270c6ea8dc9052e099c2ad86cf8c76374a364c68902fd01060208dca8d7f0e5c0b540418082375a06ac2eb13d1010602080d50d7e1b066ec8dcd07a718f41e946bf808203546ec863d0a7609bc86184230c6119662b48e6a87cb117c1f24631872a1c6c6ca46238d7e1b0c5708c0515ad187634088988b2710b401989de88bf1364027440b8c7a14ec1d88dd487a7138431143638c7a0ec2192c3b11e89035606a8dd686430fac00a832106950b2613f91330ff6099c27c84211f3d035606a8dc6852310b422f41e184ce18f413b90eb10320194110827d11ca0a4414a83d3064a0bb42c986bf0e5d03560f08dcf0082371406a8015051a102c1b1863d1f2e0b247c287f307d6196228ccaf90d25102e1b1863d1f2e06bc4988f6b0c3a13e433f86a51f420fa44bb4363851a22ac6e840d5808228fc0208dc506c609fc40f9133051a0e5c8b4867f0d1a37346e480d51baa099c0fe841286c709b45a78dd90eda11043838dd31b2a19cc0b641e18082102c6e78dc506c6078431e8f851f2e0fac0d785191ed60a5c4108a5b04ce13642108fa08a330e5c0a6868d04c222644a48fa083c309b413f908b2266207c28c8169052e22ac84381fd0d26104c7338267085a24cc0f08f928a3309fc899814d04c21fec6e84363947e0d8a20bc1af03fa1a4c73343ef82f237421b1c9310eda44dc1b184410b5a2f041f787070d2622ac733440b8082373c51f840b1b8903566ec80d51ba5102e1cb85ef0bda19fc346840a8827091c5428818881709fc136908b1b92)))) (q (q (ReplayFast.packedGroup 6 0xb2c26c8529107d091e11e8add05310786159814e81ff01ec5174065800e019407f8f6f1e7e3e1c0f08f871f1e18f413791491ede091c7bd83eb0b16110c76942478c7a3dbc00a89ed064a3b4a0f0c2471ef6078400a802906a23d8431382910956099c01f8f8a86a31a2c01482b1101e0eba123c02d072a00545458f8b012a3d84133829103c318ec7c44095805a0e54345809506a103fe0328007048e03fc7bb8f9503c23e0c1f58fa30c7a09bc8a4858b08863b6a0f0c1e11eed0a4613e827f21b644cc3b841e1800e3d1c00a89ed1db6174c7cd418f8a520b0207fc24700ca001c14880ff1ef23dc431e826f229207847b689371eba063c22182671d9e143c01b844b111a12ac32e41e18c7a07847ae89ed1d9e00dc205418f872e3dd44ce818e8817220c27c876d0cfe11047ba82cb0dee099c29488ff0fc1078601688f7125e136414684a91ee503fe0038065048e0a4425880ff147e078400a826f2292102c1cb8029082619fc20b844308fa0fac1a5858b085a135e2b48e44888700a410882b706561852209c01504de452420583970bda135c2fb88f10885102e7af83eb0696162c2168ecd11b239820f0cf9700523d8c66f8cdd04fe44cc13e90db04de430c00a8397030a102c2f6867f1f26099c0f08413042215a47c88ed510b2399a205c5f711e2102a26bc27f226609f486d80150f3d03fe0328247147e001c14889ed01fd12c649b800685233cec7a4863d04de452449b84b1052208443e782b70e4d12c64f682ed1d9111fe01b843c848f01940038dcb072e2a2c3c886890bda091c31d83f71e8600a400a88f108163dfc1f582811dad110e7c0892b1db1102e7c98f631daa099c3bf8766848f0e5c34485ed11e20fdc1379149048e0a467a08f3d10ba3b22123c82904de15b46e6406591be102c0328f8d1ede3e3c7bd847f1f11019620588df1b8a001c0328f6d1eee3de431e839722d219fc3468f751eba099c1368b4f00523dcc224816d0ed207f400886931cc5019620588df1b8a001c1238fa30c7a0e5c8b4867f0d1a3da47cf8267002a001c137827f226601940d583710efe3b6a123c39722d219fc3468443005218f4308818508fa09bc3c190c32266207c23f8f6519c633947cc826703c2091c20982eb04222c4476b82911cd111fe31e844901561c1c0fe86931b2911f600a8f5f1efe3e0413387830ed244cc22880650cc23b42221cf6b147e105e7d08267002a09dc13e90eb21b600a43b8440b91be001c2058f6f1f1e18f47c689ed1da63e2422880ab0e0e15da205cdcb1b8a001c46f840b147e00b41ca876d0d5211041f4855f081f15a4734440b93da18ec07fc4f90eda1aa415c878f07d203fa194c8a104d90c963bf826e85db3d0c43b8451218602ac42c81fd0d2639720c1c53b0c7a1474213801f030616ea10ccafd152d0466224866280ef12cc2784041938209ba003cdc70652001c08c840b008201dc6e28a3f04310a3e00885628433374413e911704ee43ac136908b035e37340c6818b068637246ec828f08c2013c28284df18a231346ea82670a5a185c258816505da08641248325000211ac33140778f8201da020c07706c60102205c077072601042fe8a2287bf124479e8f4902b63d0c2248461040a1ff42558427154d0ca61948dce86c71a0c0bf432980ee01040f9c68502fd06c689983c482f3080c4e940d5851a2632003c17900ee01040d880d5000e1bbc4a781f31bb10c9631e827721d614ec28e82050002110c0b281ad18a2313412441f38c7a07cc23084ab04de17cc192852d05d62c446e688a30a7618f41c9801f0ed6109c49990a31c890c9631e827d222e013c136909908c214ec6748ceb1f020c9426f82050e320f2214cc42510f60a62192c4491f3108d6011838083e717cc1c98f6b1ebe18f4136826f003e4264861856509d9001e0bc804100ee03547a480071e9212440ad8f3d1e8611241c9801f03c600dc8518ec883c718f427e842509562184476887e836301dc2f98393155e01020bcc0770be6010406a89471f1e18f4136826f2132430c4a786711ef5046602080770d0e05fa06ac5f3072645ba03bc04100ee0f7c0f1811901aa372c194801502f214040d8863d04ee09fc11a90ad194e079c2078bb4836306bc7b58fa11f0a12cc1338623159d05e600a81f30b4103566e580410cf60f7c03b811903c605e4192863d0a7609dc13e90eb222e03540d787fb17e6013c26c831d035e18f413790c3084609b4845867b0d22064c4c68219051a079437988030eba208c0d8871281ab18f429d826f2186108c13e80150d2207b47b18e6709561cec06a8b1083e718f4136826f2116430c31e853b08462414353847f105a07cc146818d082e421a192c0150cf63e5c0d783251f0a0fac2fb88f50c5a1fba192c67b0d4e0fa42fb8a3f11e905e62488f4902b617dc79c863d05a209f413784ab218627a421182eb1622397208cc1e300ee0f7c248804102323cec0228f791ee218f413e911704da422c3438179009e0a3426c86f30eba1c4c175825e8233010434381e307be01dc19283290d1e18f429d895102320bac3ae8712865312447a4815b06c63d12192c8bd0081078e6e5807707be010419281e30652102c34743e3962239aa194c3290c7a09bc138911f1802118402784ab09b2294c23e87490eba) (q (ReplayFast.packedGroup 6 0x374a0a0c0070282180c6eb86051b9a374c31d826f229228bc2708dce82eb179c3724141800e181c0a08dc682db19147a641418282001c0ba85e70bc21914301861102da0c6c6eb8a3f0bce09b4845817d1ee63d9430982970a3239a20bec26f218645242f38449145e136426e86e70a5210946e4817d052e0a520bec27d11ca233c2f384a50dce12ac29484b7085637246ec82970ebe12e42ad817d0d8d05b63018dd71ba60c6c51f84491b9609f413782710f12233c8a490bf1bb206ac1e4816d0ebe0fa40c386650d8e19b4291431b8c0a3732181c20302d90a5601989791cc509e60788303036905060ba80070c0a180c30385e71e6e3d247a38f3d1e86112443b80ab229207f41018a2f1d921364011866f094a1b9c0408141178905d600386071b8e001c0ba86031bad05d60ba8dd283e7132c01f41758c7609b48458791102a37220a5c0331cc503fe27080fe822f1b0c5174095889209bc16591491639010642b8a2e800f001c2218041012a052c6d640519eca3b347b58911071d010602081f300a20254020823506ce05d47c18fa31f1a3b6c491811682eb08d40ba425586c63b420bacdcd06c6052e6ec8dcf081e374a028c1750082025426380070296090c2218a3f1b5a00dc028417582960254020800704f20a540ba831b1bae28fc1998dcd06c600dc225825486c73b7476b8a471da505d604a829504f201042f98a3f1b9a05d46d642798082244c003414b9b92052c003844300520ac40d481a703a7074c4ab414b800e010404a82790be60a540a58f6b1ed23d7c766863d02e205d47b0414b800e00a40e382b1029606a218dcf491e8e3cf476481711e7d0a56221800684f30ebc6e44095812a0d8c020409586ce37140208007079a00a41d180950886229c1c9845f08fe18ec7c88f891f36110c1338ed71efe112c2e58c9504f22134429852b052a202c86d8b5b04960c6c2d7447f8746229c199445f9f3e3e2c7c08ed909c20bd40088658812b06fc3678094887327541a440959bae17cc6d6803704de02544518f7a86670e4c0148332882f45248618564879b1b2402043a3913637221b3c0070fa20102199cdd50ad2099c6ca801105210bb658d850e84ab17f426a836f0ede0fa42138bda831f1324252915109b214a42d34051803e014426485e30ede0ccc213818f10e10936270805c83c3099c255850e83732ad41374095812a03b600780e8812b0b1c6e6406584ce156a028c01f0fba13244134041800e0194248804100a202540228f7901da3db415e82551ee63b3c2248117806e198a076cf790c7a00b41ca84431d9e00dc03b845e812b014479d8041000e23a4767803700520af406d80d303a6083c1728f73072218ec17f8e63002203a203bc5b31e7501460328491037203b404a801500ee0f04020800708860784126803700663b3476e85350a762c443b982eb065e0cb402887b902ee2fec08b8a2a8567001442b829b215a0fac63c80e8849b28fc07441e18d0e0acc12f875314ba1c8a0dcc0070082025403b800b11d200540dc863b089203a401b81e71da906e676b892b1f21066e1308156812b01dc0328491000e02547a4815b0c7a110c76480370896025c14c4095800e0194126809703d901de0038065008202546e28015088601dc0cd84391da101de00a8491072a00b455e81b906ce01dc4e28fa10e2218f422f40779ed601dc7b340958082371400381e1012a37320a2c42714dd02560038443002a01940878095138a3b642e98f98812b00540fd8f66808301940208095028a3ddc26684e104de45245178f72828b0054003814505da3e8c31e853b08863b6c491803705310bb627083d30a4e3e720a2c007028a0bb431d8f9a85db00541768f9501d200dc0df8eda85db189c1d184ab0799051600a84e1082e0bd423f84431daa0fac0a2861905d911fe31d81bf1dad105e270826f2292447c22185cb092e13ac176c4ab007e3b6209ac4e10a4d02560208065000e3cec7a3809507a63d2204ac24d09c2051424b8f4110ea06fc84c85cb1d91010602080951eda001c7bf863b08fe110c768409580ca124400381351eee02540228f790c7a0bb40008037082e3b3a22fc299112e017220bc21106e23dcc0d5847c85db18f41764095812a3d740168395021e13347ba82670b660a42207c53b071d0bb6331826f0882447c22f833e826b019409a800713da0bb47d18edb0a760e3c7cd42ed89ae27b4016839505da105c28e842d081d135e4f68a3f08fe3b72258c4510cc511f6065827705d643ac38444178a76032c28e866305d610b42288b111c89104e3318897009d0ebe01681c705621e4c0a5c1d3041e0be40a5839086cf00dc50b89c51d990bb601b803309ad04d60328007021e226c17689c512aa04d2176c065000e043c09a863b1f310aae428826e826b0054016826f10a23752020c0651e763cf40038f4713da3b2402082ed1e910106020863b1e85010604b824d005a0102032c00700ca0ebc7b78f3f002a0d9c7c381351ef60fac14088e91da509ee00a82aa826b0ebc00380651ede3cfc09a8f61002a09ec79f4135872a1a1c09a85ec8817099c148436780163e3c4748ed3006e197a13dc02d072a2af44f68f8b1da6099c3bf878c80171a0c8b4800b16d229741b3839104f61f5a1d7c0650da6001a1a8c44b1276) (ReplayFast.packedGroup 6 0x89625584b3007e395a079c0f30512001488b886913260734761419b833601a2085c10b0535066e216803903be066c161803904a60874112881d09560fa401f8f270d4e0922161c039085a077c0cd856303c6001411287e70fe6207445484ab10d200fc42c82c3063a38a40d7819307da1fec5f9820103fe099c134826b0d2e34cc698894d0c350c760aa906e858700fc1ca85ef177641cc124ce2f0dfa380a0cdc68b02a6092479181af061a066c12e42498ac600143f3886910b241b40d787fb0666010a11dc9e50691077e01c81438a7a0a240028225222e21a41f4849b083e1364220888481e70e54071845f007e17dc0a1875509a608ec32680f30aa50646345894a828f1a2c0a380631d760bb475c418b851a053a0c0c63b0879050e1ca845f1516225464d8755047618240c083550e1e03ce2e3814280d300e41298289000a1f9c3e588690a0203cc0348ead1e2e3554216821d044a107c255850d08da113c01f9061096a1fb441d818b04c2099c813830d164d062e3fd83f080d300e4144911700d2264c75980f98ae600fa034c03905121f2c079800510d2445c12987f30fce10b42118787044a107c31d84ad095e11b4466859103220e940ab8bf303160c740ef8069031a32ec1a182c301f101a6079804306860b0c034824901ee091469641918b2211b40d781910d72356c3fa45018a7a387227ec01301d113c65dd8ebe89db1a0c62c44eb82620fce1f9883b0fb513762ad815f1319135e14b85be899b2da41c8863f152d131e77180131c8d1286238869e8927407c0aa8f04816f12ac24980b6892f12ac23fc03f1c69096670580551c11089e345830d117e1d940ee81fd210e0a3412c8261044d10e614b821e87b3094c40e826708721e5a120c28d07b1024e2f786770ca2024c120410b82160d2222fca950bce178400a803f0eaa12ac0f18427047606040ee862118960d22199c2610665105617181d681cb00d4072440d8eaa16aa1d2c01507490f8e78e815520cd0f7e3668166879b0fa45b243af9e1e055481e43a584a6055c3f98261031a0cce1468b0e8637077432842ed806a2782159c0351269095612986d683c700d410e41a3894209da072c0e50df1055601a818680a302b40a080070bc218ec1908051089205546ec853b148e0c6c1bf91492186447c1e4841d17ee079c1f4842709560edc159415580a20c8431d80ad028205546e88dd902320ccc13f41558282001c02883c108920c8431d80ad0bc23d040f383df1e75035614c800f03c5014605680770282001c02882ed0d7603547c281a30c1e032c1c782eb0f9e095206ac00702aa01461908077015a05040038dc500a218246e640519bae061430785e9074a06bc31d826d21161be413b90eb04e230040c2860f0bce178406a8dd90a76032c25c82eb0e92118425583ad00a20a5c312855b13ce3b621d6c5e9004e07643d8800c81ab18ec06a82eb1bb214ec06540d5835e179c06a825e8387080c0e143a58c7600ac2b48e6700660e0421e8f7086c70bac0654333800218b2190c0771b9d05b60b68f9a86373d4c3058f9485db0c6c7c1860d1eb10a567aa860d1efd061e12988f2815b374c03b80070bc218ec0568187052a0dfc8a48dcd1b9e19cc17685cb11460aca176cdcb1b8e36b4164c02507010ace7a6860b1eed0a560c380ad0c7601dc0a080071f0e3df47a984490c163e542708938830f371405680070bc20e8c1bf90c3075e000400a8dcd1b961ff45cd83e902fb109c4db40ad800e18346e38dc5000e182405683a3078a44fc6eb81af059105d61f48aa082db182c7aa41698bce445c44540ad82ea001a03bc187000e02b451f86090c160e8c2f385e100ee3d3c7aa844903ce05b203bc187000e02b451f8609074617a42f385e11b8a09b48458077064205f203bc1af1efe1be476883af0b62008c03b40ad830e28fc05683a31b8a001c2f385e102d205f63228dca82d305f46e640ad815a055400340ad874637140c38141000e179c2f08295056619140568fa31f063ddc31e8320815b06bc0568f790aea3d72056c1af0bce00540b48297115618f47c283eb0c922df405642b3800e21240c383a31b8a0a5451f82b3035e09b484582c997063722159cf7705923da214ac0070bce17843228dcb030e0e8c6e281af147e1e220c3c0071b8a0e8c04a82b30bce17841b18007028237141d1809505661e441d282950c1e179c2f08333030e112431d85e90bce17844858f77005215a4731803305960eb4294826705d90e9614a85e107490ace0aa8dcd02fa00541598419082a2f4a0aac60d1b8d02561d18007028237140aa8609079a18242f083e3074a00042d88f730c7602521f1c5e70bc20ebc0c343cd802a28240f986470c510ebe31683c4875b242c0f98f74874b242c7b64155800e05041d18dc50f2205520b4c0151ed23d7c0b483eb108a09b41d2840d025105560aa81af0bce178419983ad131a18ec0c343ad852e375a0aac1850c1e00540d78dc9075a3e6c14b81f302aa3e621d6c1af0bce178431d83c50c2644cc3fd8bf304ce077446284f9094a12ac25b84270caa08ec1d683e280ef005403b43a3828237421b3c03701290d8e305816c866719147ae431b8c1618247a742958bce1784306816c830f19147b9417d87d6179c1378627229212ac25284d91422))) (q (ReplayFast.packedGroup 6 0x57c2968c3113a5080605d889b1b65057e16082cb04da0b4423584472132159c38c83cb09b645fa05dc0430022005405d815f1c2236840ff88fb028e38aa0ffc3930be62eec0ddca291c5d0646451826e82ef0bac296415f8176056644d8e0282a718ec15140bb808606140ac80bb0022003c6d281f70876054a0acc015017638520aac3950287003c5b640f590fa207c43a908b1706057c5ae40bb8a7a073410184510c7621848618525169e0abc333404381c6010c05d8039028603d4784828921b605547928ca710ae32fc66084490c7610445178cb90532141c23985370a62139a0aad0f1052e25a417581df1e4d054e20a805a8287226c0a98043017600e40a1828105ea141c14f87ad194e22cc434844b02aa41b4101863b113e199c03585370a6215620a1c0390d063164308828107d2056434180e30bde04940a183d920e5056614082f50a0e0a7c3d68ca7116621a4225901d2062080c31d8411113e199c035842b0a6e15620abc41704dd054e07a8043017600e414f908b0512436c071871702b2054c1019031052e25a4839867d02ad056617a82810a0e0a7c3d68ca7116621a42259075040618ec208889f00da19ac23985310a2d055e0a9820320620a5c878896905d602448394153a10e0a5c70140f5807203d2099c203089642648458b4f111a2a2459b40f58d1603d205dc043017604cc01c8337091e12ac31d803f1e1a0f64797413382661a0c01c80f584a61fcc07a4133807214f41268dc0825715c402d40bb808600d409983450fce21a409580bb08960a0429e81cd00d20fa420f8427063212ac1cd803f14964084828864b20a902ee021812b006a0d14434885705ea112c2e582810a7a073403484df07d2107c213831908e612ac1cd856702ae054c071812501760f6481041578be60eda0a9c5ef076e415a0a1c603026622c401a829f08a6080c159823d145a0a3426c866d0cd21bca095c1330fe600d434580f5861a053c12e828d04c2421c0fe823a80d314f41ac404380d2010c6dc40e584a603d2026ce0307b238b2021c0690086013447d80e502aa41b207ac7f3032101360c285ef02a600e42b790270a160f64425906114de00fc213843b0956013481d40f3807203a2034c069008603cc2b78039030e00e478583d9066e256479540f3830a17bc0fb80f300c614f407a8f0f003610ec1ea805a81eb15bc7838b1105d605dc78e8a6f007e109c255891881770a243e581590a7a408c6a38539066e14148bf4069808602ec021806902ae00d414491170f96094c40e853d02b215bc588815505d603d407b812b01f20cdc447856b0a0a06ec1ec90f120a635fc11f8429028506ee2498993206906460d7824082af02ec01a82530512445c14d90ad103a15bc0fb8b1102aa0ebc17590291326092c1f182610cfa1032034c069030a17bc0a9c06301e717bc0fb8b110d262bac39b82150cee193a05dc01b087615cc2dd4069806a001443482890f96094c40e803b0ade14f40e68b1105d603d407b812b205614e412590f1066e1414132856b09d2221c3ea80ba8087010c6dc804300d200e40718e1d012603cc0a98ebf1d260a5c10f82530566099c40e82451d79054e07980930072054c0ab82530fe6064447d8b831c5d0646479902e82af024c30283fd0cda38ac10184510c76199c3bf88b082a7024c1c980e30cfa02443fb82eb04a6054c40e903121e241d20a9c9e10f3240bc14b907081e7054c079815302ad03ce34580f320d9055e31d8203030a240c4e9404380d200e402181911c9e024c72c81571c9606ec72981af0c4a256c72b41578126396429e8c87190600e40a98e531caa055c0d7863b1cae0b04165885b05a211cc22685b4832317e40718253051200143f9881d222e21a40c88093039a0a840ff82450512445c12988a9103a0cdc44784ab0402089c37e8da8844f3a5474d801f035e089a100c2530fe6080474c42458cfa02441758e9721e23b120ffc62f1d8106460e68eb08087010c0c841bb83760a820c8c039112603a20abc0e30321010e03480390ac60a243f9881d222e010c049853d04920a8407c81ff0a720cdc10086fd04ce055c0d78e3684030a243e58e35035e06340ab8261048a007c05b41ff8512445c150800510d207343e581590ac622a43f982c3066e38140d7819302ae08040ff826904d61a5c30f861b08ee1df454042c391e640d2150c337111e12ac26c886d0bfd092601c800510d207342b187f3030a054c34d8241831a0ccc0ab40938d0618240bf40438072001443481cd0086024c07c90692056099c0ab81af20c9089e1e69194812700e42b187f3044d010e2b1881d0bf20e4c5dd8043066e12ac01f8e231c021bf471240438bf20e4c5dd85630fe61a2c186814f161a0a3415682a10eb2010c8438391035607f40f5809283bf19f40484179872a1fda034c069007205e4824819b8c7603a20bcc069007205e4726800510d20734752417980d236d403480390ac6001440e88691c1e07340bc80f90336061482a902104ce24f40ab419b81f20e542f78bbb1c2e37fc37e8e1882f300e40028869039a1a2c0a9830d029e09741468261122e41420a3c63b02f103ce186814f04820972034c069033600e40798e51028e3a4c0ef83d91d79077e1ca845f1d72278475d40f38072077c21380f3066e) (q (ReplayFast.packedGroup 6 0xc44284819d144d01ae0238011002a010c0568155106e3a7a023c043015a01ac02388411b75011e08a806b008e08fc02180ad026217cc1c9810b018e057a085c717021600cc06388371ca104c602180ad072617cc098816900662eec41b8e5882d317cc1c982510c762eec79841318be61c5c085813102d105f641b8d9282d3138414b910304da09f419482eb02d21bd2098c41b0832325208ac11500d6010c056813102fa2104035804701263cb20bec8411e3104c611f811500d6010c05686bb052e0c442848a2703fa0774456813118aa3caa098c1af08ba2d8208ac04700d6010c0568115026207546dc4131818e3c5a08ac23f008e01ac02180ad022a04c430283f90be60e4c8b7916d07fa1ffc35285a50cea118a098c4ed1e3d045638b810b00661cd414b908721fa1fcc3f882eb223e436c37e8b5d04c209a41618e4e82170a5c12984390fe620741328b83210e43c40d680e9067a0bdc31d8209102220ba035c10b008602b408a806b006e061417a8ca709b221a45bc8841049e0804836406b8216011c1cc823f008602b401b844b05021dfc17a85070fe6137c14f87ad0a1221040fe806a82131cd422582970be6421c5d387af0fe60fa409390c306220424294817d083d045602180ad047e011c08581310be60e4c08a82f509b22de45dd8e2e822b0a5c3bf8114826318441cc803708960a043bf82f5053e1fcc26d84df0f5a1cd4035d08700da01ac149813108f20fca08ac7f30e79012e3f9804a8217042c023823f008602b43bf87f30096210470f80931c6d042e023823f0be600dc1c98043015a1dfc3f9804b010a18141ec916f22da3902042c5f307262eec712404b852e1cf2023c085008602b4023804b10823c4a025c043015a04540f684ab009607b425988411ca600cc08541158a12289c06381fd03ba25747914047810a011c0428db4808f010c0568047018e36e2023c043015a07b425580470097005c08d85d510f20b842848a2706d6012a023c23f008602b415981ed095e142451381dd05da0994131822503fa07742478ca704a60a6c10b885710961fcc3d581ad18f2421c1cd82931b2631246228115008d0bb60f68349044b00cc11242b39b6e07ec15942c3872a1fdc72b42b3872a1fdc6df4085810a010c41b80ac855f037c1c8419d802e06745fe82690a520d7424c86b7095621e2134c5d5166a0672042c23f008602b404288411b46367451381dd018e09a46d082a1889600dc0f6800505020bd4434839b0e7d09a601b877f07b20d243f9881d04c216e413483950fee369a134ceb304d63ad2122c39517761fdc7168e2f04ce09a2042c02f047e010c056800510fa0c442848a2710820f640ee822d010a042c82987c5007e326c59a9046821710b424b821c810b00bc1ec873b03fa158c3f9881d0b720a7c3d6818502160a84122844b05ea0a04843806b00da141c14980850b2a13aa150c3950fee385a122d041048a0852085c02f000a21a4216885902160024144cbbb1c7909ae3aa8a7a84d3206414b8c38849311442948298847f08fc02180ad049236ca127c3110a122b1c51341998eaa19f4188850903321d04122870e8447326c1118894849306141888509144e08b410a835d021214a412380370596114470342478c76381a122c67d0eaa08e2120c07b0b95031e1cb854f16f2203418880c7001908fe021830f015908ee29e8039043f11242c2418b8072066a0a8c44902a103be1ec8e228177114431d91c0808702ec02186890fca1b8c2a485c7113603bc00a8011031636cc3948db51b2613242618b071b7e18946e0418b8d121f746da40ef808603bc05d8039025236f20b7c4bd0a9104a6224863b048d03be05d804301de00540088db71b6a04a46c940ef8176010c0c28db7007214540e487291b761f946228c490d12124437185df01d6231427c85491b82191429484a5084211a46da84ab1b7e138c6de86f70c7616643298adb12360b2a05dc0430d12039402180bb002a05bc3c88689030a37fc077893d043e3852077c5ef072e2eec70a80ef1c3105be05d80430d1205bc3c8818b099219142fe82271c3e388c70081af0c4a204a113c68901d619120c5c015072e1a7c38d8e0e82df005434487dd0a2a383a094c4c908f610cc2fa40e58bf2191205dc03500860394094816f000a215c225888d0b16091c26c83e90c7622d471980bb1c2905be3448243006a001443488570896223412384d90c7612943738421098214a4127841f084e184446983150cea0c6c1a4412981ca010c0948035053e422c0b7818b030a1a6c5c185df1c79062e01a829f2116278450e822682df387c1768e208253039402180350a2a0a7c845816f1c42180c50e8e2481cb010c0728035089604a2072c043047600d40c580e484771e4428a8e00844f387c2ef8e3681cb381c0728e32831700d44f082b30316381210fc6f90cae1fcc26c90c30dce0806294889e8253091c31d81291c0d0756344843e829f44fc40f85b8826707cc83340ef88960a5c01a82030c7643f43d7813301de218444f4129829e0a3436d8261061a0a7c0ea83488177112c09440438176010c6dc415f97763ca2021c0bb0086005400082011b6a3124622853d043e36dc1138dc10d063164394889302bd089e27080f5111d087e00a8db50726004438d8d9282bf) (ReplayFast.packedGroup 6 0x212c43d850b2072216474e41f9985a217c43290c3215a436c20189fd10ee40820ecc25310ed075631e8541053102a60168397001a181427c91b30572118c3c7813b020602a42de409d83aa07e480981ff074602742798ff6813b403c80985411df6076417580cb013a40420ffcefb061617ec80781d9121e3fda0ecc1d9085a2c4474441f98c1a24da0ecc0bb218621da0eac6050d7d06ee27c83ab0f4d06c623185c5125904162a2868509f2181415c876d00561e3c23185bd027644dc06782db013e0afc1a78104835b10b42c34187807e3f720b4c0390a7a0a62099c10b1ce9018e0048de28087116453b40098012003c0218125001200540318043010b08d470840318ef23682004c009018e061a004c13302d200c400480ad0072021409481b108720f640d641b1810a04cc0568039006204a4129881d0fe605a400482670b7206b671b84fb084241e2042c031015a00e4129881d0fe604cc0b480630012359c2dc808520d904ce0b480310012010c0c38133033b031c05641338d1200e409980271112067413384391c6d0676099803904a620743f985b90d12009c44481f320f904ce01c83d90265061e0b48063001238a20acc1af0c760f14881913305d60eb2085c03301d100c60ac889b0216010c01883970ef2366a018c04300460e046ff801100610436216810c82b3018c0ac416f8d1223142a184f907ea05ba0bec53d02630b444c882c080c7010c11a800902fa000400a8063030e06bc70a863b043e274c29e81fd0261061e00a8e1280c7010c0be801500c505f6004817d02d2384a0bec169001207b425584b308fd00c64798841006105a60c38841007202b2098c509015900c601880ac8217002444d8e04810b00e465388b310ae18ec2248411145e0a642cb84730b1214c428384e70efa1ddc33240738a7a087a023c4491929002602182350216011c0048a2703ba031c0398e2d1c2238ac133819c80e70214023850903fa042c00488370bde01cc17d8e150d3e367431d803304a101ce0398e3b0c0605f2042c10b00860024098806b010a3884711863b0d5904c60238009144e077428481fd018e04c470e85ef048a3842098c0090216010c0238a2703ba20dc098826705f61a7c70a81b102cd04c670b8e231b4e38ec0138605006610b431d827a8217010c09880468013011c063830f0012042c0b483930be6007c5dd8e031c0e382c31d82c682d3380c6ff82fb1c11042e0218047061e042c0358e008217010c02380c7061e380401388171c06091c36a810b1bfd00260238a2703ba14240fe80c7061e19f44ad80091c0504c628482130eaa13340cc828514f500263198e010be21a440b48dff1c0e17a4004863b089203fc1f78e0b0fc62fcc40c81ab04c204c2039ce411c761124039419d836220620bec63b08920b620b4ce07026a0962085c605072a2a541558e08809b18ec4924047808601340078047021604961cb90a28217226c00880151c220e4c2f98bbb1b4206ec701404d808608d40268169015a00e444d83970c2204a412987f3103a381c1ec85b90e760a22026c169008e02b444d804d203a00e41ec825320961fcc40e85b9209a049482483e9089232e2026c0431136011c0568039009a042c01f826109560d241a0821c82d305a428a8169015a011c1ca87f7113600e40264169815a00e40cd8e2082bf0014434842d08462e2c10e40ef8c76184a023c043008e003c07781158726428a077c0ad0a7a011c00a800101de087c70a40ef808e00540218063801e2aac7074047808e02b403180910a7a00e40778ca7049a21a40a885f307262eec1ec907e81df010c01c8a5709b203bc01389b2812303e40564063808e02b40318039194e21a40a88253103a1fcc3f38337095600fc0489055022a1e5a048c039194e21a40a88337096638ea031c047015a010c01c809100c60f6401c904120aa009c302863b02bd018e01c887302d2018c83480270c0a057a031c6110b0e109c216873b1c46369c4b3806282d318ec71d40918a7a19f4248803f0122042c25582eb15e5057e0028a308263133c202411585d607640ed81dd03fa26f2085c5f10cfa1d5404886b1060e1c2c266410984ce0f7a025c8171b51011e0218047002a226c011804a80d7009c05f4047815a010c011889b008e012e1c08dfe808f14f401c804b194e011c43484ab0966054401f90368097012c03540f5885a25ba035c33709663822025c53d0cfa18cc01f84ab1232109c2168a6f1d21011e48c8ca706320a6443e884b092a0f0c2014043808602b4023804b002205f2025c06b008602b4023804b01ea061408540f580221f646d0404b8096011c0008043015a03d408480111b4606bc0a38da481eb01ac0238043015a061407a810b8622142445b8ac517f903d600883810056367a035c06b008e004400a8043022a02b2035c06b008e000402180ad01ea042622583110a12289c0fe8bfd033a049c0fc40f5808e005434f404b808e08fc02180ad01ea042c02580110002042406381fe821317cc1c980c7021213c2025c8370be60e4c008844b00962eec6d4404b973245240254115906e031c750410b808e005402180ad106e1a7a07ac0f500d6011c0078043015a0c7c0638e1c81eb01ac023800f01ea0c7c04240f5847e011c008800f008602b407a831f1b3e))))) (q (q (q (ReplayFast.packedGroup 6 0x395c0878e5a810b369c0878daa80d701246f1803180620564042804900d636e2042c049010a002404e8159006200dc02481e3129e38ba0acc085044a0124004809d1b7205640248033102e3682112c0370092002404e8159887a384205fc0151c21021601880491bea00b405f82b880630c340248009013a08940c2839505ee38a4715820306fe36e40138085006200cc21689df0c120564717430d809237d43e882b9809237d415c8e1085f300cc21e42f79bea002471841b7826e06da15cc2b9009238ac228863b15521c1c6d042bf88a21c1a15cc60d0092110c6dc42b780a23d92076c03701d90ace01b81e383c603a214ac00700a20a52009c42d002616620ffc4d905d9072e14b84a882df18fc0ed415580a23dca0a9c53b085a0acc59085c2829700dc0198e50820b18344e240f58722083c15b40ed88a2054a075c01317d102ae1378013085a2272040c0810155027631e863b20ed020626c88c280a7004c07a40498296014c01384f900921a340e58b2d0a8a02041dc8104810313e40248b2d00a6009c1ca82f68093014c013816f030a01241ca808121f201da040c0390296020404c81550139026631e863b1c7d02060b7818501d60126029802703fe13e41ca813721461aac60782db057e0ddc1ab834f0102144c0248459013103ae48480eb00ee052c0298027072a080401c80ed0019080631e863b20b105be0a584f900a6009c1ca82b9073205bc0e58b2d04022f1417bc13707cd05be48482b9073205bc124814b00a6009c0ff84f9025e027401c82ed00ed0ae6029802707020ae2176c6ab181e0b6c5fc82be857305bc6f840eb81d6210c2ab416f93da014a0a5c053004e0e5487c814b001205bc1ca8053004e003400784f916f201dc01c88dd0139052e1ca8053004e43e427c8689069a05bc0a582638c7637da0b7c053004e0e5487c839500a6009c27c81ff0a2a1a241a684a5095605bc44d82ed04c60024006800f16f201dc0c58fc684c73fa47fc8ffd1ff63fdc31d826305710bb6029802709f21a242528ac30a8603ac25f854908b60f84245848514890b6600a80131cdd052e27c8b7900ee00e40298689094a05bc1a682490139048601c814a820f048408342b380260aca163c3c51c0d0b0e0198e70857343e47d34043804e010a159c42d1526108a0d8c02d0c1a06c419f42ab9f96004c73f4203840618e44e9428991de09fa0d8cca5036109ee7d380111d05050e2508015012e376c5148dea80a70e540a1805284cb37fc00a8ddc849325d46ed423f898e005431a42279b5e00546da41e3852e13720b5c02d12e9039e0a78782813b00ac27c82650bce1b9c13d84a4812b16341d34053849a0274029800901ce3bac31d80c701e60252073c0530f22014c073860907ed039e04e80530012039c0f1816b044e3f220f1c2271f6905ae04e829700a6039c0048037126a089c7e340e7813a014c00480370d12039c7ef88c50c760922073c0090d12031c04a8ddd006e0a5c49a897909f239e4252842d0956078a029c0e700a605ac13483b882d7014c34686ff0d1a13e401588c5165a04161008bc481cf0e54029860502d5033e0198e4680a7014c27c842080a7014c6d980e700a7014c3048605013a041414480cf05563bbc7758eed1de20a4c14b823e855744fc899809d035e05941338b831e690a267968ee91e561d4435641058c1204141448325052718ec31e8fe0851300dc0d7814701d218f484189612101041630287510649014e02986851105039e51c8324819f0f1413f863d1e65014e073809d030a0e5427c802b01d60ae4354876d0f1e118c60685bd0b5a44dc06782db057e0dcc1bb83d717c2193432780530e41039e0fc809d030a13e4015876d1366110408281410072039c51c82cb04ca150481240e7813a06143b684f90572118c2d6913710aa1e3c2de802b019e027c06f82bf069e039c1468289050200e4634826505e63c52144c039126a0c52140c63d14b109ee2558529059609dc22090ad0f0a0f82134c68d0dfd098e133850e8157150461682f310ca436c472858e813b098c04e80aa847f1d7c38140ab8c1a1db427c82b908c616b411f860d0155099613787950d521db41f48441074e0e3416542639b621dfc1bf8df684b33ffc43b8ff884a300dc357409d813a093600e8474813b184428a809c848b11b4272423f857220f2112c15d11f502f62f180bc8017181c005421d8bc6259a10bc60507f5082610782f88403167436841ff8d0a22220fcc60309ed07560198534838b182427740878d0e021a004c15d001106ee1338277106614b2055c4f90d4a06ec2ab40a9806e0f6204ec7c7013a02a430284f90056220c8d986a505722204342844107d204143c78463074616f42d684ab226e033c06f828d10aa027c15f834f01ce071477980ab1fe107160e28fb304ce406a0e2c1c503f23b7a0e2c03703a904be31e863b203102ae31e8fe91fda3fbc22880ab0e0e07f43498e808153244c0168605072e02a41d184f923661a9415c81c508820fa4097878f03fe44dc2de828d0ad212ac1008ee11de23bbc4738eea840307e478a8a590abe396a0ffc4f90d4a0fa48d98441057200e40168397025e1e3c89b85bd051a15a425581ff04023f2c4b28e7e840330b442f8869215a0e9c2858fb483ff07e470d83a7108e) (ReplayFast.packedGroup 6 0x4137914907920e74151407388920a4c778853b07623bb40fb8b110d262bac039821503ce08bc11983831dd101ce33d860b057a01cc49080510e0a2002023c399008e000408c82aa808f0a846d740418522010415080010231010609a8fe68007378c01780030082011c31d844907823efc270849f00a20c4428487cf147607f47d2854d01862fb2020c63b089203d47e0853b07623ef422b81e70cf601447dd86030e02010410c8ca28007000c052802f008f18ec2248457008e0142052c003052600bc22b8051026e047429384d9181e0a3415480a518d101060fa804103b6248418282a907210106109863f0552303c4e486ea800700bc001863b0892115c02883c1026e0c44284811d147618fc294854d16d60bdc26c82db0d55000e017829301b20104224853b16d613641768051000605a2020cfb31fce13840a7804081b308443e782eb18d209bc1469149218622e40a88050814b18fc532402f9bce377c01780a5113600bc6ee40a59bc6078c6ee8687056a431c0ad8687056a431c028895105d60364149801f089205a40a88039229e21842d38127213213641e480d107d2029443f417b8f9e084422180f102f60b7c0cb40f59f82291c7df40d581ae0ac437f8173191e00a412b85e70c85026e34086fe8103071c30380f480e71124040406388920352017c02f1bbd011e1888509026e28ec08e85290c7e2dac154809a805f011c1c9802f046a01cc0318fab11b6301a039c38b089204ac3418c59045a01440ea8072845b1a0c5138509049e08b4294821516d60d7c1ae82bb0472136437680d10eaa0bba017c2351bc600bc095c01b08760b540fb812b0d25035629d820513220b42017c2931bda365c2248daf005e14ec06a41d38b9a17142a841338c160af406d80830052074a023cddf0266230402380510476018c7d54047808e3f5c7d58235052e112431d824f1dce2cdc294803707b5011e6f58235049e14a402341ff801e269a099c1331f963f245238fc4826704cc1498329007207fa194cfd90f6e3f5a148c2911ddd04ce1c981330002003c14990a3001a00a40ff8fd91fae0ccc7d541ff81fe04647f3413380a204cc12181ff1fb23f5c7d580dd08923b9c03882ed1cea1364019823c83ff090c1948fe7089214ec1748b6b03fe3bba194c235067904ce149832900521e8c099432980521e8c19b823506520cf627082f505210cde14980e88667037477343299dde00bc73e40c3851a0bda04ac3eb012901d61cf8421018601d218ec03706a10256136909907962df404a40dd943a03740b5431b872e1de218cc42d06963f6a0dacaad03690c3625585291645061e25584b3030d0c0e0598c2083c7378c0f18dec85ef008c09b851f181d0bc627d883e85731a1414c82b3825a08f2148ca471de108a601c8076831f063c00f84c90bc60efc11491948517175443c82e105150a06146886283c7291c6f541a5899248020b5c453060505661858b1082630a3412b40898d1a13ec04486e6820b00b41c08105006e04c401680271b6104c60828033072a05640828033006e012c1ca856911d2364a082c10502d603a2082c395057203a2025c02b0702012a042c53d09021784098404b805602140358105034a00540048e430c7a14ec13790c30efe108c0258dc0834b00241ca81e30066039c0d241e3802a09520d2c5691b5504160428009034a417431e8105072a03a4019830c834b06943028085052e00240c2806b0486386c29d81e31c2a234417884d905da05020f1c0091c3618f41598db4834b021414b806b020a061449e80090402386c70a853b078a11f489f89f6820b00240008e1b1c3218f40f140138966004a042c02b034a04141248085052204bc302806b04860e541378481223e05043bf856905ee164c1408e8e85ef280478181531c910a460d281050492021413181790c0a01ac1ca826f10a215a41118e8c834b00ac082824304920214302806b009206947ff857d0c7a08941488ef485e30bcc2e442918c7a1814240826f0282447c140c1ff009d089601b81b78f860a620d2c24900d605e47fd8267034a18ec7fc41a58c0a120413f81412266308c51341598ad23662082c0850c0a01ac17b8015044a041431e863b08862aa4140815902820f44105820f03ea071c1c841598a16295c42584d905e20fa40758ec6820b08940358105005a0054302848104de0a440a089c104c212ac3bf8aa9036e09f4472826f223e00b430281590066396472a8e57034a396a0acc26f223e104c0ac41a58ebe069429d83e50e5a18ac359422580d604141128179037e1c5c00a802d072a09bc3bf856902b200cc72b41b786e208440db430d8ad23aa217bc0851c32385430282f7005a01ac1ca863b0816385c2f8916d1c3614ec31d826f034a430c0d5889f08fa08446da42f7805a0e5415cc5690941088e01984fc810b02141248df100d637dc1bf8223004e1dfc6d842238c7623546cc8033085a004c28e84ab096637f401f8df882b309bc016860d13be10b40ac408580d6088c0828085044b18ec31e8e3b021e38fa042c06b0446041401689ed072a09bc88f81b109b2013c2b48085006e00cc6c9408584de00b430689df085a0212111c2230c763852111c9ed1b6a00dc55484a1005a1834035840b1c2e06c470a84b1071e386c294822282b3)) (q (ReplayFast.packedGroup 6 0xe54084800509b221a419f84410ad214f40e6841f02864082020c0490082380a084c0350221010602082b71bba14241078a2703ba082c13281f507220a943c081ab02c644cc163404184ca00d40d884d90221004e0208de1072a00b43e881090ad2391c775863b021e3b8c0248ee700263bb2084c7d1009205ac1ca802d0ad21284016860d1b2e377c6f3885910be21948569117137e043c6f440ef830e3f1a048c5030331020e3038940808300a41c080ef0212056c70e8e0f002a00a404185690bd217ac0af80af015a010478d8f1d028a161a020c0af01220102057c0290ad217a417f80170a12289c08d820f0416190c15780ae808341a415382e9008202b20afc029002a099c25987a110fa232424c8b5f0a521d243a283110a7a02b2041c0151c9e1dfc3f382fb1d6603e40568a2703ba06640418bf2821304240adc6a30095042670780330212060478d41099c4218ec15f40ef8d1203bc00f864509921a843ee85e1104d03be084816902b61a24077860702be01247879043207e40f431d838f0a52044c25381e12081057e34480490c2618ec71040ef805200443448049072e22640bf815f01de3c6a0afc01100921dfc3f3881d02be1e7c0e7417f9e1e174c81f4109821205a6305868902fe05a20cace21071e36da0b4c60b02b61a240248e0f00920e5c00a83d91132388a084c169005204220b4c3970c0e00a42b480490d123ad47588e4f1d5e18ec1c7852903e6129c0f08eb282b7012401b8039018e3b42086c1d5064904261c48327019f0e5c2b4406786ca11ba02dc01500223aaa012c00300920094700805b004a033c1088003018e01dc01c81bf00ce1a4c084824704dd04263ca90c3021a2e6c6cd842d1bfd019e0b480ce804b033c08480030422075c0ee83970df6003c0ed82eb009200946f0806702b50426067805b00060e5c37d800f0422076c1758067032a042431d831482d323c44858002821b40cc74b810d2041050e2168e96821324740844101826e0402084c6fb001e084436f400393da000a083c5470602041a001c1ad0006050c108876502d21bec00780671c0608440eb81dd0f9e0bac0848e2c835b06b410881430eca05a40eb81dd0f9e0bac47486fb00ce003c0e1902d1fa6042483541c384221d940b486fb001e019c0eb81dd0f9e0bac47480791c16042472041ad8286070c16482110a1202b43b2869302d2075c0ee87cf05d6009437d800f00ce06b4700815b8212073c0ad41ad9f9e3f0c0d68e7283ab00446cf41cf8c7641a2033c2110f9e0c1c26680670886179c47881b48387050c27082110a1202b40b486fb001e14f402ec03900b906d61428286832f166c36540838356020a0cac211004a1f3c0eb82eb03ba056a0bec03902f9050e0bd80cf819e050a0c5c0511f39033e0b480250ad2033a0b5c06b1f71000e0018fcc82d317a4221415b84ee31a4875828d14a2058a0a7c59f0a21019e17382dd00cd050e108802503b6110c195860706260dd41bb81cf08cd04fe0288f88826718dc136412588a205a207ac5e70dfd039e3a484b8819f04dc06740db8a760892062c5790aa102261cb85690d1a0c2c86380c517f901e66f3805b1136000c02d80e701b601e407a868d072e02246f6812500ee15041138249038637aa092c00f0616431c00680c517fa128207ac68d056237b411590c706a603d403b40db81b6039e02d889b01cd03d639284d918f9039e0018ded01ce01dc19a838681cf000c134805a81b30e5c851830b026e06d203cc05b1136000c02d80738d1a243c3ee85fb0771016e6f3800300e6016c03c839904ca000c039805b0c7611240f38079073237940fc814280f3031c0c5805080b7000c1cb807300f22b3431d8449001e00046f6809701b207dc34982e3059e016a06cc0010732036411f40db801e0494001407980f218ec1928dae81b318ec22482a304da0d442168b4f1cde05ac73e40799bba03646f6844900e618ec0f3800300f207e46f24079800637ac01184490782239c03b82ed026e136427a884f03fa2d5c534807881b318ec039821108861a4c30380d901b5037601c8541043d036e18c8e7e81b3112447480cf026e01444738dea813f04fc1894073800601cc06c809f0c76036c1b38ee281b301cc00180d91f9618e40078001072e037406d83511dc50376851800d1dc63f2c7da8fc901ba00a47d340db801e049206cc0730006027e000818e80e701cc00180c700ee00e40944073813e01cc7e580030c76036418e8ee281b3000c04f80730c76112415c831b058501ce001863b08921a142648073094902ce3d281da813f02cc7e5809f0ba63b8a04fc09f1f69033e1d989010187120c22a409f88923f244738f3b0046000c31d8397013e15a4161409f847a0a6426c85290d5646ec04f84a2816708d4059819b006e3b847778ef101ce3b7a059c19b0e3e029601b80ce80e7136449c40418a522b2a017c18703d9000e6f38de3000600bc44d829300821a1c15a90c700e5010644d804105221124052832480830104039c45700a1010644d830b026e28ec08085290af20ec42a8859f00823f8c5238fe480831a0486386bd032a2d5c15682310165000e6f18003008200bc31d8daf054211c422b883700a1011e06d813304160202020cddd00061124149802f0082011c03982a1014b) (q (ReplayFast.packedGroup 6 0x30e225877a817b112c228903e81770da4243848903ad02c639880c30a2502be21689288157037c38e409d806602aa048ca3b0046040408f814f0aa1020631d808080bf112c07482a3073a017a039c0370121006e11a801a806304e45fe401b803600243a1800480371d0c00d80730061018e008810a806300c400d86a10992012400f80e5017a00ec0d2843110fe101c2e28c7101c2146c06a882501a202c40fa80fa8063026400d84c90ed616a41ff801f06da00c427a85db0b0602c40608380806313243b584270b520ffc2bd8871015e14a42a582290581006e3a181070036018c04e8b81084e0dbc1f4801f0726428c0848031076a09b443d9099017629e478b40319702109c05a803101da3c22084cb81084e0dbc1f480b5206200c408640639702109c00f83932146018c08487c10a7618ec1da851d10f600dc20e84491b6d04260318393003e428c5c0842706de0fa43e0863b076a09b443d9099017629e479040638726007c8518b81084e38fc28e80371b79006e00d8393003e428c0838e3100c606bc71582031b71018e04e8e291b7217cc18f81571c39006e08380630c22006c084410f80a2374a084c1af0726007c8518e3f028e370a031c393003e428c03187511c7214ec7198dbb02460ed2031c393003e428c08781110c7a17cc0318108822317cc00f8e3f1b8618ec0ab410f803e0c7c1c990a3021e0442091c87b113d043e29d8194803718f400d81250c7a09f4472827721d609fc29d8461227e064c0fe862d0246043a092c01f0726428c1378da3051e36ea091c1d703b60774175869902c1044600f831f1c4d043e0088da6821b417c1de8f2480870d6c0138609038a010c2ed410982ae36f2057c01f015d041e1c9801f21460012082c67d036903fe056818a80b7016c15540f985b209ea05ec67f0179012e0ae804a81df005c43c40db80f23f3a01ac15d00690096012800a8007000c00540d590de154a002cdaf005200146f140d38f823ea2052c01b1cdd00ee2fc80d2800b01e46f0803b000a02946f380d7015a18ec06a812481af254c0cc40a582f217f41b784d5114e182405240d580f61282002c0791bc200ec3e0803700f61284002887d10d2035405681cd1f8e264c7ee40d58016093c2948499113e03ba03dc017112100ee03d8ded0c7a00dc01d84a101d100ee01d807b1bda18f4137911f006e14743318445089e1184074804f0742159c2828cfb19ee4692069c43709a21dba03dc7c100f200dc0c18fd480bf01ec2c5401b8bf2006c21d8b1103ee0efc02f86550afe0cb41eb40af840e10042ed402980f201246f0400b8016035401482b101ae02bc2f383bb04b6036c0eb85dd034102be15880290352069c06982e501ae02ba06dc2b10052082417080d2817f07f40ee8b3a815f08243da400b801600d403c406782ae178c07140418cda04ca01ac041001e235c00580670082005401a80bf1c2a128400a8001023202bc70d4067872607fc020c0411b66010401b819b1c0d01060208035001623040338db51b7a370c31e892501b6364a048c0331c99019e6da8dbd089218ec38380af1b25010602080350016019c04840e3889600dc0dc812d059502a621081490225020e293812d043d019e03387c5006e0a7c84c829b215a112c33f82f509b21b9c29482990c7a080457f80831c71019e225803700cd024600580350082024401b819b01d218f471f4091806e0a7c3d6844b0a120c440fe806d024e02440548ab3053102a631d8e2a812300dc0cd82a101223852020c041015200d46df81bb0c7a18ec79980e3033902a60208dbf01523c9431d819b0a5a1e740a540a9801601046df8dbd04ce061431d82770ab614b4875833b02ce05941108317058a066c07f8033053a20ac40281e4808302a402040cf806e112c29d863d053101062e98e3a806b010401a86d50256099201ac0411b9201046d980cf0082002c1a28869006a00b470681291c0d033e0058041068a21a470181511c0d020622482a2808300a4020404784ce238a020c00b010200540208e1500160204020801102563692020c0f9002a0e042508041019e02fa020c63b089212840008151093e219470c87cb21b6445c023804105fe386a040c00b010203e60c280ad000e01dc028816d027e3b5c0b88f9c810300e4005808101f20d14434802c81f307646de40818102066c71f408183360202052c7550e1902061ec808103e638ea040c3d91c7603e4715402d889630b2009c39716e1002e0098de10026377400580db0102004c005802d0c1a01ac05282930a760e0425082251c8e054c77140818026002c6f64013802636dc009800b0102036c31e810c81b7005c52e81f716221ce409188668103004c0058e26802702040098db28103004c0248e030016004c0408aa90daa00b43068a3901b5020600580131c190106179853f183202043de40138016004c71f81850081004e0c2801281030a0407b40418c7a0412009c63b0209002e0098e0100261f440058f0d1e0a00b4306863b00923c24770848104de0adc2c988371c95002e0248041001640c4024901d0c1a0e54228863b006e0a8c3839169084e0874749400b8082002c0208179005a042415b8509144e0c44107820b038e1ccc04087750de2041c19c83610276176c3a085e3042d042601a8265005a) (ReplayFast.packedGroup 6 0xc3c3a1802501a5015e00d830f0bf21d0c012817b046a36c2009c30f0bf21d0c0128093046a03b46d8800502f6004c7f540319d0e3a0c1bd8e8e8007015c00b803100de01640018761050501be0fb849d090e0da434984890aba008c16b871c80b300c408d801701be016417e839103d2121c046841480b3037c0188b41116e0e42018c3050061015e00b811b16e6030426284c1017601bc02c8057027a10d202bc01702362dcc06084c5098202ec037805900ae2ff408183cf03a201fa05dc1f70175030600b8b7302b21e2c18d818701de03042104187802e0a2a050d0c3223e028409740e58072280a017c02f01c900fe017803e830700bc1114181805e07020bfc02f05f1030e01780c2813b00bc04e417d805e135a02fc02f00bd05ee0178190815300bc05440f3805e03ca0abc02f02ad038e01780e282f300bc0cb4085805e02120bbc02f036d05d601788aa82e300bc3a6408b805e022a0b7c02f048101a6017806882db00bc14c416b805e184a0b4c02f08450596017870682c700bc2eb4161805e22920afc02f0e25056e01785be82a700bc2474151805e12020a7c02f1465052e01783b0829300bc47e4147805e1e6a0a2c02f18d9050e017855a827f00bc296413b805e0b4209cc02f04f904ce0178270826300bc20e412f805e1092096c02f18d1019601780648257099c00a802f051104a6017827e80430e4c01090a2824b112c2289002824700d408fc0791f5104660fe8117805e3172088c02f08ad043601786e0821700bc1364109805e09da083c02f04dd0416346808281130e445828302801701246db802f049a09c443d8dbd0016370c3468387010601dc01980891b2503c600a80e8812f09340024095805e068a005c00b009236da005c0f100161f4c6da80f100160074320868901e236ec04b809481f700bc19140f181da36c204ac02f012903b61268009000903a601780e881b7036c11b830881b72d5c483830881af421c1308130815b006c707409981e2076c2ae825c805f0264126802f0c76035c0568fac81af000c3c88024805f002444d802f1bb902b644d8009006902ae012817b001501061268009005e035c6f0403f81ae09340048717003602ac7e6803f1fa20ec429e80ad106e088c739403f801209347e6800516d217dc01f81df02de01040cc403f807e12ac12680090622086c6e240d7849a00240028aab001e006c40b80d7058603a206bc24d00120014555800f102e01ac0fd80e9007200cc05680d71cf500be04c863b0036093400480051f8e036c1ca806b004e2a4401740e1801203561268078818f006c70d40ab849a3f0c0049044811f002470d40678c7a115a031c0091c4d00d6033804311d200d2021cdef007737dc0ae801300d6019c04780930076010c031408f80ce004c4ba895302ba1c5431d828880c736c42078dfc80831c1408240139bee019c047815d0c7601040098ff30bf21194800801f02fa014441b80631d09004e033808f008218ec38b80ab0026400425b84ab096603b2009c041002a18ec00940ab884e10b47428b1114de031a020c0410bf2112431d815d01c209bc8618a3300a220dc06a82350a52280410f404181561aec020815d089218ec136826f2132430c07d8051007205443d482a31fea346c68e900908520fac31382d3078d03ee31d826f218611240ae88370a12035407c81fd0a520a24099821f083a099c3368033084e0c9c5228e8c808317bc055863b02ba0104000803300720a24028826104ce20dc1358e8c808318ec13790c30892057415182cb084e14a402080d500a205447fa804d1d0d031e0bb900481571a0c0ae80c700ee00e404140138d0a0a241308267200a108426585f700261b6435a404183ee1a4c32881fd0081023e0479019200602ac7fc80fb2016160411a8efc81f717e42d88066815740640978067002a02ac80582f908c2115c1448e8b095617647aa40ab83f22c1c290900e811f019c097808f04de430c07d90070a76227c77b802301560e047f940fb9bfa09bc224911f04da426408c853b08c2013c0008033040a136c14483c90ace099c25d408f825e023c2fc80e10b624002070c393032216c400f90a31df1023e07090011fe60e5c34282f10c2614a4742838f011d03866fa82f10a52087c000828904ce13ec2108df880cf019c0ae80251bdd019e0ae802504c6012c0ae80251bf6057401280e11be60e4c00f80fb00ce428c77e40678482019c80540fb889203ec0008135031e37d207dc01f0726428c13791490efe06ec77f86a106de05d477c40e182ba009413780fb01c2402c7fc8397002a0be474587790efe3bf2070c26f02ba00940838ff3200200541cb80e11d0a1de43bf8ef681c30054019842d01c206ec802410782ba00946f8826f229209b45a7810716221a4c17581fd18d2112408b866a820f0574012804d1b3103ee0ae802501f6400c7fc853307a6115c259901901fe066480a40fb82ba009413790c3026a3fcc0558ef7071e103c0e68529200e093c07f40ab802a09bc3ca802305120984133900501f63a140fb8b110d261de4175820d0bd631a42d5828d065e1d540f780ab0ee503ee2168929096e12ac076d005007e401a047c7791ded01be037808f06f2040a072c1af0e5e22aa070c2c1061a166206ac3111476093a068c0331cd1)))) (q (q (ReplayFast.packedGroup 6 0xa4005801d002200c41cb8023003603643bc8121020900a6009868d01c600c2011c01d002600ec008801b00ea415200ec0130d1a00440148015003a01bc8638261051a04a4899913f00f50076248824d064205c40144013802600c405480410076385c248824d006200ec009844b008e010400e81290a160c840b280031b4d007601d80290033005470b4013802600ec0188dbf0d42006402f8067003a3c3200cc013002200640be8dc08033004c01d8dbf0d4200a400c80571b690066009803b1b7e0e5c02a8dba802700a4024831b00460044004806903fa004c09b811d003218fa009c029049a004c078401981be00640664049872e428c0078023008e004401480090082012433f84cb0842044c3bc8b0700d201c409b811d0c7e0a1406f80fd0e3a0a3403b40718022048412a807080d3075c0ed832b01b6027c0584049808200ec70b4047807600c4704842109b2149c703403b809200a40348491002209340238321007600c40048e0d020e430c0168db280d31a3401880e3001601260088491049a011c1908039072e428c0078152808f00c4023868d01c603640054047800600a4023803b02fe366a023c03b0022006c6ff80310d1a03640718db4807700c412684910076012434280e3008e020419040478076004400d80290272436c02380688103004400d83971b6a2c1c27d90a301461aaa024c02904ce012401d807f8022006c70c4049810a004201ecdc10ef236a201dc12b005100c6008801b0076012401880110052002401e810721861e5409c90db049a12446318c671c4e011c19080031b3e05ac0b280eb02d21a142978e25048a072c710403d8092388c2658031002200f414b807e807b132c01e807f8092204a01ec42109b205e400880290012012401e875f1c4d00c6018807f0022006c0248e1f010209840a6828d005205d40084081809204248758e0f0052004402487fb1c3d00c600881f900fe006c2488011049a0204190802900120124713810721861a3402485410b4630b421380832086388405e80cb0062002a041c0491c4a00a4346816b0272239402480890106077475880950752032a044c04916220d8c710408380920c9c75880e70ca9020634680290092000c01d816b1b3d00c6018827880ff0124700407b82ce02fc8434077802204640ed40718092410c050905680df1a3435e40698022023c014406780923c1c014801103f23c2c3188f0c80bf002c7824029849a00a202bc01500a70604008404180360042017c129226600ba01ec0491c4100ee0248e0e80630bac6444025981e28ec08084ff0189008619886eb124202ca00ec52709b2093433f808301c600e402880251b6500661468116802700e402880d080230934055824d012e004401e80110136004c0698df10076226c0338dfc802702d4008c0d31bf2004c00e83c10022047c01880211b62010400c805300be3d34300815680a700741e08011023e37e400980210082006403d8db1006214f40a78865222e264c3dd84ab00ae022a020c01d078201ec6d88df90026004408f803100a614f4020814f10ca445c3dd84ab00d2003c02bc60102c1014e00e8df900260f04008811f0062017c7a6860102f50086018801d0f16014c7aa8e5f00423d34216808080a714f43a1801d0083087c74580531ff100c6000803901ca09440fd80711e99004e00980110e86024a009c0130066093402b80e8802700446fc803100de1d0c00980a480630304513837b1bf900460188011017600c400a800f02ba007401d853d018636c408a8df0806305740188717008203cc07f4041802600c201dc0511ea900c66fe8df9003a00c40678db0806314ec0a582351be100766f9802b0039007e29e814a803b37cc00e804100620a5400f81710075007e0208031052a034c6f9801f00fd00d6340809906ea0e141be8c8904ea0c0c04482eb05ba1d2435a84ab0289007600e8df2806337cc00e80351be60e5403b830f061603d46fe83810076037421681590c3a00c46fc40dd81a614ec0b18cf31bf1034e03b8df4808301046f940b784c202da03bc077009237ca060c1f703e239ba05dc0031b31028622482b302d901de1268df7014202ec03b80dd113637f205dc68d01c603646d840a180920934091409d83d6025410a826117f2095a04bc0350127007408f40918006024203dc125036500fe070803e808701840024025804a0bb2020c15d003b025c555801d1bb500ee0248ff5072a01043048ff91ffa010c7a680f51fd200ec4658fa6808301ec0498fe9008224347d340938092024c7fa853d0afa0c3c7a6409380923fd474180330056028444d8258811b09340038dc50c12012a045c21f1ff1021614b814280ff00e4042406f80063a0a02bc00301f1010e02b80351f4e1aec02140578a7a19e46d8889b00463ffc5238ff302a2032c2f382eb04ba097c16b8098808745647fe8fe9007214f4045813309b2138409687c91fe60a3407b802b21e50106121803a8027010c00980570782010202bc01300120c3c5308ddc8027015c009404380ae0c3c0218df3049a00240208fb68087015c0708013800629841878013008639ba009c033002603e40744059813a369a02bca27061e07c4012401380360c3c3a180251bde015c00d801300b20c3c3a18025009637ca02cc01b00ae) (q (ReplayFast.packedGroup 5 0x3c0aa81491b6900b600580070082004444d810b2116041c88f85cf0b8e15542348015049a061422c80450936126426c850509561ecc242848b091a072449e807d15922b7c572856103fa196c1a38188802f002c008889b0b8e173c00a8551194a13640208395000e09340168155008a00bc00b805c805f235400a402d801a174405c80c90047029c12b401580160054014889b000e0104083819f2186008c82787bf1e2200b401b80c3003e14a42e8812715f601b2011c0070052010401180151b69008e005889b000e030c2c0816f008a26b482e401f800e09340aa40158486005200bc24d00361282003c007002d00560178022800f002c12680070d3a04a400a8dcf003e002c0038030805f021c3438098803f0d146dc401580160934003803d1bc5001e0038015061600441268005030a323c0ed81dd013900561268111021d001e1218011002a007c0038111030626b46ca401f849a0e6400a80270942041c861801f021e0c2c07a8cf310a2016200fc89b0a7a007c0b48da7006a36aa00ac817049a00a403c82430022001c3438015005e093400181110745005e0058011002e015470180af1b36000c0888dc8802f002c008824d008e001403c80291556378c00b8d97007e02bc6f64047808e005c00880470012041c8618015049a000c024810d009609340a3808d028220a2025c00b0642168c7184049808e000c0088009084e2932023c00b049a011c6d08e2b00d6013401440478022041c00a8009008e00a40bf81ed218645246d28dab089229e429d839b0261011e00a8011020e1dfc004804b0c12011c013885112a60162023cd93015e370a017c02f002100ee09c911708c21474331804f0ace164423585050fbe20e421780e88053004400d8029049a00ec00180511efd00ee7078171007500a60148e0e807b0044647817303ba07f40948095227e035a014c029007a04cc43d853b02d2367a01ec03b00c6004201dc24d1bc1008e00880078016001c701800b0046002c018c24d1bc6226c12680f100720c84005803c800f00c4003803b008e012402ac24d1bba00247064049948e381a023c89b07a6006c09a9058806b17dc01a403b815a00c6003803b008e38040188e270a76041c88f80031b9a264c3bc8e230bca00d2023c24d09c2044407d8003074500ee01d8006807b0c2c048403b8076367c0188033085a1474713403b89c200ec44d83d30a4e38fa01dc24d1bba00241e981831d3900c6126889b00123772003c24d00c2382c00d80311c3217a42f581110dfe001a018c01b1c32060c01e402980163872011c01b1c210076001805a8027000c250400b8026) (ReplayFast.packedGroup 4 0x340088005001204fc03282eb051a0092001c011000a00240038041020e093400f80190006160400e877e800732dc78a8cb3000601cc01d40198082007c00680050022006409f82eb00560a340048023004b002c012401980560a340088021000a002400380411eea416c00c8dbf181e136429d8b6b0892415200cc021000e010400c8011000a0024067905a8033010400c8004805700340ad80108043008c01580410cf6007c3808011001a001400486030022008414682a90576272c0fa81bc805700140038041049a384c6e5801300a50036020802a800b004400d824d0046001c79d800b002209340038fc5001a3ed4002800301aa00a401380130c120b0c01f81770a763f2a011c0110036008c015c007001a37fa011c01102fa001c03f4017806e36d2006c00b0082003400ac0071c2100360068017002a008c302802700820044003824d0252054489f815500560a3457d90868057095c43582730c7e05ca011c00b002a205c0138aab0082004444d8007049a061449e802b020e04a488f913f005a03d41f28409031a074c1468023017100b6083800700820054555800f0242094a015c0111136001c06340178082226c0038db51c2a103c70d400d802a00ac00b8011000e010444d80150c12093407a86050b8e0f740168395001a))) (q (ReplayFast.packedGroup 2 0x6c007800100220024002800d0006001c70d853f05e604a4083813b0f9a207c88f824b016e126a002c0110036002c00a4003801601040038e110006001c020824d003e004c00b80e88007008c00180290c12008400880050012001c0208aab004e003c00c905b0a7605dc01988171d4d00660118041003e) (q (ReplayFast.packedGroup 1 0x33ec67b800d000a041c88f90c302521f340218003007e00e429e8147025e223c3dd8fcb08d6159c2c8850505e617040af82cd01ed000600180f30022) (ReplayFast.packedGroup 0 0x8801b0016001c008824d0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36752 : (runProg 6 (evenMask 217) (s36752,get4 s36752 0) p36752).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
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
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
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
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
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
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3977 := (m.poolC true [7, 13] [16] 0 0 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 44] [16] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 44] [16] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4129 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4221 := (m.poolC true [14, 38] [16] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 44] [16] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4293 := (m.poolC true [19, 44] [16] 0 0 (by decide))
  have Z4301 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 44] [16] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 44] [16] 0 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4481 := (m.poolC true [26, 38] [16] 0 0 (by decide))
  have Z4493 := (m.poolC true [26, 44] [16] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [28, 44] [16] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4629 := (m.poolC true [38, 44] [16] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4645 := (m.poolC true [38, 62] [16] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [42, 44] [16] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4696 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4701 := (m.poolC true [44, 61] [16] 0 0 (by decide))
  have Z4705 := (m.poolC true [44, 62] [16] 0 0 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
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
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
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
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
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
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5882 := (m.poolC false [6] [15, 63] 0 1 (by decide))
  have Z5926 := (m.poolC false [40] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 6] [15] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 6] [63] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 12] [15] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 12] [63] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 24] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [15] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [63] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [63] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 51] [15] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 51] [63] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6129 := (m.poolC false [6, 33] [15] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [63] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6135 := (m.poolC false [6, 34] [63] 0 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6141 := (m.poolC false [6, 40] [15] 0 0 (by decide))
  have Z6143 := (m.poolC false [6, 40] [63] 0 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6325 := (m.poolC false [12, 51] [15] 0 0 (by decide))
  have Z6327 := (m.poolC false [12, 51] [63] 0 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6333 := (m.poolC false [12, 54] [15] 0 0 (by decide))
  have Z6335 := (m.poolC false [12, 54] [63] 0 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6337 := (m.poolC false [12, 57] [15] 0 0 (by decide))
  have Z6339 := (m.poolC false [12, 57] [63] 0 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6421 := (m.poolC false [18, 40] [15] 0 0 (by decide))
  have Z6423 := (m.poolC false [18, 40] [63] 0 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6499 := (m.poolC false [24, 34] [63] 0 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6505 := (m.poolC false [24, 40] [15] 0 0 (by decide))
  have Z6507 := (m.poolC false [24, 40] [63] 0 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 57] [63] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 40] [63] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 54] [63] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6629 := (m.poolC false [40, 51] [15] 0 0 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6663 := (m.poolC false [51, 57] [63] 0 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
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
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h3 h4 h9 h37 h50 h51 h57 h68 h69 h74 h75 h85 h117 h118 h119
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u37 := posOk (f:=f) (i:=37) ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mpr h37)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u73 := (R u75 (R u74 (R u65 Z434 65) 74) 75)
  have u10 := (R u74 Z459 74)
  have u11 := (R u75 Z512 75)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u101 := (R u37 Z1871 37)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u33 := (R u49 (R u37 (R u1 Z1678 1) 37) 49)
  have good : Claims4 f s36752 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3528,Z7598,(R u1 Z4 1)⟩,⟨Z1165,Z5097,Z1165,Z1165⟩,⟨Z1858,Z5833,Z1858,Z1858⟩,⟨(R u113 Z2558 113),(R (R Z6830 u4 4) u68 68),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z352 u69 69),Z3710,(R Z7850 u119 119),(R Z352 u69 69)⟩,⟨(R u74 Z1343 74),Z5304,(R u74 Z1343 74),(R u74 Z1343 74)⟩,⟨(R u112 Z2064 112),(R (R Z6028 u4 4) u68 68),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u113 Z2928 113),Z6960,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z3977,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨Z1502,Z5524,Z1502,Z1502⟩,⟨(R u75 Z2235 75),Z6376,(R u75 Z2235 75),(R u75 Z2235 75)⟩,⟨Z3080,Z7105,Z3080,Z3080⟩⟩,⟨⟨(R Z933 u81 81),Z4697,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R u96 Z1650 96),Z5704,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2388 112),Z6664,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7458,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3564,(R Z7693 u119 119),(R u65 Z71 65)⟩,⟨(R u32 Z1212 32),Z5146,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u37 (R Z1894 u33 33) 37),Z5861,(R u37 (R Z1894 u33 33) 37),(R u37 (R Z1894 u33 33) 37)⟩,⟨Z2659,(R (R (R Z6852 u4 4) u68 68) u119 119),Z2659,Z2659⟩⟩,⟨⟨(R u74 Z499 74),Z3773,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨(R u75 Z1389 75),Z5359,(R u75 Z1389 75),(R u75 Z1389 75)⟩,⟨Z2121,Z6080,Z2121,Z2121⟩,⟨Z2978,Z6994,Z2978,Z2978⟩⟩,⟨⟨Z707,Z4153,Z707,Z707⟩,⟨(R u32 Z1532 32),Z5571,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2279 112),Z6428,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3114,Z7144,Z3114,Z3114⟩⟩,⟨⟨(R Z983 u81 81),Z4779,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1730,Z5737,Z1730,Z1730⟩,⟨(R u112 Z2430 112),(R (R Z6724 u4 4) u68 68),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3333,Z7487,Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z262,Z3620,Z7738,Z262⟩,⟨Z1250,Z5203,Z1250,Z1250⟩,⟨Z1977,(R (R Z5955 u4 4) u68 68),Z1977,Z1977⟩,⟨(R u118 Z2774 118),(R (R Z6881 u4 4) u68 68),(R u118 Z2774 118),(R u118 Z2774 118)⟩⟩,⟨⟨(R u75 Z547 75),Z3832,(R u75 Z547 75),(R u75 Z547 75)⟩,⟨Z1413,Z5385,Z1413,Z1413⟩,⟨(R u74 Z2166 74),Z6143,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z3009,(R Z7023 u119 119),Z3009,Z3009⟩⟩,⟨⟨(R u75 Z768 75),Z4348,(R u75 Z768 75),(R u75 Z768 75)⟩,⟨(R u32 Z1576 32),Z5624,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u37 Z2315 37),Z6544,(R u37 Z2315 37),(R u37 Z2315 37)⟩,⟨(R Z3153 u117 117),Z7405,(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨Z1028,Z4916,Z1028,Z1028⟩,⟨Z1765,Z5760,Z1765,Z1765⟩,⟨(R u48 Z2471 48),(R (R Z6746 u4 4) u68 68),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3433,Z7521,Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z300,Z3663,Z7779,Z300⟩,⟨Z1307,Z5265,Z1307,Z1307⟩,⟨(R (R Z2026 u101 101) u119 119),(R (R Z5992 u4 4) u68 68),(R (R Z2026 u101 101) u119 119),(R (R Z2026 u101 101) u119 119)⟩,⟨Z2802,Z6935,Z2802,Z2802⟩⟩,⟨⟨(R u75 (R u74 Z595 74) 75),Z3868,(R u75 (R u74 Z595 74) 75),(R u75 (R u74 Z595 74) 75)⟩,⟨(R u96 Z1451 96),Z5409,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2203,Z6328,Z2203,Z2203⟩,⟨Z3042,Z7084,Z3042,Z3042⟩⟩,⟨⟨(R Z905 u50 50),Z4577,(R Z905 u50 50),(R Z905 u50 50)⟩,⟨(R u96 Z1608 96),Z5682,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2350 48),Z6596,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3234,Z7437,Z3234,Z3234⟩⟩,⟨⟨(R Z1116 u21 21),Z5062,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨Z1813,Z5788,Z1813,Z1813⟩,⟨(R u113 Z2506 113),(R (R Z6797 u4 4) u68 68),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3488,(R Z7563 u119 119),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3534,Z7612,(R u65 Z23 65)⟩,⟨(R Z1172 u21 21),Z5116,(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨(R Z1870 u68 68),Z5842,(R Z1870 u68 68),(R Z1870 u68 68)⟩,⟨(R u113 Z2615 113),(R (R Z6836 u4 4) u68 68),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z378 u4 4),Z3756,(R Z378 u4 4),(R Z378 u4 4)⟩,⟨(R u74 Z1353 74),Z5311,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u112 Z2071 112),Z6032,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u113 Z2936 113),Z6965,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z4013,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨Z1508,Z5529,Z1508,Z1508⟩,⟨(R u48 Z2248 48),Z6396,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3092,Z7121,Z3092,Z3092⟩⟩,⟨⟨(R Z958 u51 51),Z4717,(R Z958 u51 51),(R Z958 u51 51)⟩,⟨(R u96 Z1654 96),Z5712,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2402 48),(R Z6696 u119 119),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3318,(R Z7470 u119 119),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z3575,Z7699,(R u75 (R u65 Z128 65) 75)⟩,⟨(R u32 Z1219 32),Z5160,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u37 Z1925 37),Z5866,(R u37 Z1925 37),(R u37 Z1925 37)⟩,⟨Z2673,(R (R Z6863 u4 4) u68 68),Z2673,Z2673⟩⟩,⟨⟨(R u74 Z503 74),Z3799,(R u74 Z503 74),(R u74 Z503 74)⟩,⟨(R u75 Z1396 75),Z5365,(R u75 Z1396 75),(R u75 Z1396 75)⟩,⟨(R Z2135 u73 73),Z6112,(R Z2135 u73 73),(R Z2135 u73 73)⟩,⟨Z2989,Z6999,Z2989,Z2989⟩⟩,⟨⟨Z738,Z4172,Z738,Z738⟩,⟨(R u96 Z1546 96),Z5577,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2295,Z6448,Z2295,Z2295⟩,⟨Z3121,Z7156,Z3121,Z3121⟩⟩,⟨⟨(R Z988 u81 81),Z4854,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R (R Z1737 u33 33) u50 50),Z5742,(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u112 Z2434 112),(R (R Z6729 u4 4) u68 68),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3341,Z7492,Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z284,Z3639,(R Z7750 u119 119),Z284⟩,⟨(R (R Z1278 u9 9) u57 57),Z5225,(R (R Z1278 u9 9) u57 57),(R (R Z1278 u9 9) u57 57)⟩,⟨(R u37 Z1989 37),(R (R Z5959 u4 4) u68 68),(R u37 Z1989 37),(R u37 Z1989 37)⟩,⟨(R u118 Z2778 118),Z6888,(R u118 Z2778 118),(R u118 Z2778 118)⟩⟩,⟨⟨(R u75 Z557 75),Z3849,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨(R u32 Z1420 32),Z5392,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u74 Z2171 74),Z6160,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨(R (R Z3023 u51 51) u57 57),Z7068,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4401,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u32 Z1580 32),Z5637,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2333,Z6560,Z2333,Z2333⟩,⟨Z3158,Z7410,Z3158,Z3158⟩⟩,⟨⟨(R Z1038 u68 68),Z5001,(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5766,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2475 112),(R (R Z6782 u4 4) u68 68),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3445,Z7529,Z3445,Z3445⟩⟩⟩,⟨⟨⟨Z320,Z3670,(R Z7791 u119 119),Z320⟩,⟨Z1322,Z5269,Z1322,Z1322⟩,⟨Z2030,(R (R Z5996 u4 4) u68 68),Z2030,Z2030⟩,⟨(R Z2812 u51 51),(R Z6942 u119 119),(R Z2812 u51 51),(R Z2812 u51 51)⟩⟩,⟨⟨Z626,Z3873,Z626,Z626⟩,⟨(R u96 Z1458 96),Z5413,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R Z2214 u11 11),Z6337,(R Z2214 u11 11),(R Z2214 u11 11)⟩,⟨Z3046,Z7089,Z3046,Z3046⟩⟩,⟨⟨Z920,Z4628,Z920,Z920⟩,⟨(R u32 Z1632 32),Z5689,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2360 48),Z6630,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3250,Z7442,Z3250,Z3250⟩⟩,⟨⟨(R u85 Z1124 85),Z5066,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z1818,Z5815,Z1818,Z1818⟩,⟨(R u113 Z2513 113),(R (R Z6803 u4 4) u68 68),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3496,Z7578,Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3540,Z7621,(R u1 Z41 1)⟩,⟨(R u85 Z1186 85),Z5134,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u37 Z1879 37),Z5851,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2628,(R (R Z6841 u4 4) u68 68),Z2628,Z2628⟩⟩,⟨⟨(R Z400 u68 68),Z3761,(R Z400 u68 68),(R Z400 u68 68)⟩,⟨Z1364,Z5334,Z1364,Z1364⟩,⟨Z2083,Z6052,Z2083,Z2083⟩,⟨Z2946,Z6983,Z2946,Z2946⟩⟩,⟨⟨(R Z692 u10 10),Z4044,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R u85 Z1512 85),Z5547,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨(R u48 Z2255 48),Z6408,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3101,Z7130,Z3101,Z3101⟩⟩,⟨⟨Z967,Z4750,Z967,Z967⟩,⟨(R u96 Z1658 96),Z5716,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2406 48),Z6712,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3322,(R Z7475 u119 119),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3596,(R Z7714 u119 119),(R u1 Z199 1)⟩,⟨(R u96 Z1235 96),Z5183,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u118 Z1962 118),Z5870,(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨Z2677,(R (R Z6868 u4 4) u68 68),Z2677,Z2677⟩⟩,⟨⟨(R u74 (R Z507 u73 73) 74),Z3824,(R u74 (R Z507 u73 73) 74),(R u74 (R Z507 u73 73) 74)⟩,⟨(R u75 Z1400 75),Z5371,(R u75 Z1400 75),(R u75 Z1400 75)⟩,⟨Z2142,Z6128,Z2142,Z2142⟩,⟨Z2994,(R Z7005 u119 119),Z2994,Z2994⟩⟩,⟨⟨(R Z747 u11 11),Z4221,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨(R u96 Z1556 96),Z5581,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u37 Z2304 37),Z6505,(R u37 Z2304 37),(R u37 Z2304 37)⟩,⟨(R Z3130 u57 57),(R Z7168 u119 119),(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨(R Z1010 u4 4),Z4880,(R Z1010 u4 4),(R Z1010 u4 4)⟩,⟨Z1753,Z5746,Z1753,Z1753⟩,⟨(R u48 Z2456 48),(R (R Z6735 u4 4) u68 68),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3388,Z7499,Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z290,Z3645,(R Z7755 u119 119),Z290⟩,⟨Z1284,Z5247,Z1284,Z1284⟩,⟨(R u37 Z1993 37),(R (R Z5971 u4 4) u68 68),(R u37 Z1993 37),(R u37 Z1993 37)⟩,⟨(R u118 (R Z2783 u117 117) 118),Z6894,(R u118 (R Z2783 u117 117) 118),(R u118 (R Z2783 u117 117) 118)⟩⟩,⟨⟨(R u75 (R Z561 u73 73) 75),Z3856,(R u75 (R Z561 u73 73) 75),(R u75 (R Z561 u73 73) 75)⟩,⟨(R u32 Z1430 32),Z5396,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u74 Z2180 74),Z6300,(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨Z3029,Z7073,Z3029,Z3029⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4481,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1600 96),Z5651,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R Z2342 u101 101),Z6568,(R Z2342 u101 101),(R Z2342 u101 101)⟩,⟨(R Z3182 u54 54),Z7416,(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨(R u85 Z1070 85),Z5053,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1797,Z5779,Z1797,Z1797⟩,⟨(R u112 Z2479 112),(R (R Z6787 u4 4) u68 68),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3455,Z7536,Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z332,Z3686,Z7821,Z332⟩,⟨Z1335,Z5287,Z1335,Z1335⟩,⟨(R u48 Z2039 48),(R (R Z6008 u4 4) u68 68),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2865,Z6949,Z2865,Z2865⟩⟩,⟨⟨Z638,Z3877,Z638,Z638⟩,⟨Z1482,Z5417,Z1482,Z1482⟩,⟨(R u75 Z2224 75),Z6348,(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨Z3050,Z7094,Z3050,Z3050⟩⟩,⟨⟨Z924,Z4644,Z924,Z924⟩,⟨(R u32 Z1642 32),Z5695,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2364 48),Z6642,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R Z3261 u119 119),Z7447,(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩,⟨⟨(R u118 (R u85 Z1128 85) 118),Z5070,(R u118 (R u85 Z1128 85) 118),(R u118 (R u85 Z1128 85) 118)⟩,⟨(R Z1843 u4 4),Z5825,(R Z1843 u4 4),(R Z1843 u4 4)⟩,⟨(R u113 Z2550 113),(R (R Z6808 u4 4) u68 68),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3503,Z7587,Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3557,(R Z7629 u119 119),(R u65 Z67 65)⟩,⟨(R u32 Z1203 32),Z5140,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u37 Z1887 37),Z5856,(R u37 Z1887 37),(R u37 Z1887 37)⟩,⟨Z2648,(R (R Z6846 u4 4) u68 68),Z2648,Z2648⟩⟩,⟨⟨(R Z405 u68 68),Z3765,(R Z405 u68 68),(R Z405 u68 68)⟩,⟨(R Z1381 u11 11),Z5343,(R Z1381 u11 11),(R Z1381 u11 11)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z6074,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z2965,Z6989,Z2965,Z2965⟩⟩,⟨⟨(R Z697 u10 10),Z4129,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u32 Z1522 32),Z5562,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2269 112),Z6416,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3107,Z7139,Z3107,Z3107⟩⟩,⟨⟨Z972,Z4763,Z972,Z972⟩,⟨Z1712,Z5729,Z1712,Z1712⟩,⟨(R u48 Z2410 48),(R (R Z6718 u4 4) u68 68),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3326,(R Z7483 u119 119),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3616,(R Z7729 u119 119),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u96 Z1242 96),Z5189,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z1968,Z5882,Z1968,Z1968⟩,⟨(R u49 Z2692 49),(R (R Z6873 u4 4) u68 68),(R u49 Z2692 49),(R u49 Z2692 49)⟩⟩,⟨⟨(R u75 Z543 75),Z3828,(R u75 Z543 75),(R u75 Z543 75)⟩,⟨Z1404,Z5377,Z1404,Z1404⟩,⟨(R Z2159 u10 10),Z6132,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z2998,Z7016,Z2998,Z2998⟩⟩,⟨⟨(R u75 Z762 75),Z4249,(R u75 Z762 75),(R u75 Z762 75)⟩,⟨(R u96 Z1560 96),Z5597,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2311,(R Z6520 u119 119),Z2311,Z2311⟩,⟨Z3141,Z7400,Z3141,Z3141⟩⟩,⟨⟨Z1017,Z4902,Z1017,Z1017⟩,⟨Z1760,Z5751,Z1760,Z1760⟩,⟨(R u48 Z2462 48),(R (R Z6741 u4 4) u68 68),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3394,Z7515,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3654,(R Z7765 u119 119),(R Z295 u69 69)⟩,⟨(R Z1302 u81 81),Z5259,(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨Z2010,(R (R Z5980 u4 4) u68 68),Z2010,Z2010⟩,⟨Z2791,Z6899,Z2791,Z2791⟩⟩,⟨⟨(R (R Z588 u10 10) u11 11),Z3863,(R (R Z588 u10 10) u11 11),(R (R Z588 u10 10) u11 11)⟩,⟨(R u96 Z1444 96),Z5404,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2189,Z6322,Z2189,Z2189⟩,⟨Z3033,Z7079,Z3033,Z3033⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4512,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u96 Z1604 96),Z5668,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R Z2346 u101 101),Z6580,(R Z2346 u101 101),(R Z2346 u101 101)⟩,⟨(R u118 Z3193 118),Z7421,(R u118 Z3193 118),(R u118 Z3193 118)⟩⟩,⟨⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z5058,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨Z1808,Z5784,Z1808,Z1808⟩,⟨(R u112 Z2484 112),(R (R Z6792 u4 4) u68 68),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3462,Z7551,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R Z347 u69 69),Z3703,(R Z7837 u119 119),(R Z347 u69 69)⟩,⟨(R u74 Z1339 74),Z5293,(R u74 Z1339 74),(R u74 Z1339 74)⟩,⟨(R u48 Z2048 48),(R (R Z6020 u4 4) u68 68),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R Z2891 u119 119),(R Z6955 u119 119),(R Z2891 u119 119),(R Z2891 u119 119)⟩⟩,⟨⟨Z647,Z3881,Z647,Z647⟩,⟨(R u85 Z1497 85),Z5509,(R u85 Z1497 85),(R u85 Z1497 85)⟩,⟨(R u75 Z2230 75),Z6362,(R u75 Z2230 75),(R u75 Z2230 75)⟩,⟨Z3068,Z7100,Z3068,Z3068⟩⟩,⟨⟨Z929,Z4676,Z929,Z929⟩,⟨(R u96 Z1646 96),Z5700,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2378 112),Z6650,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7452,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R u118 Z1140 118),Z5083,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨Z1847,Z5829,Z1847,Z1847⟩,⟨(R u118 (R u113 Z2554 113) 118),(R (R Z6815 u4 4) u68 68),(R u118 (R u113 Z2554 113) 118),(R u118 (R u113 Z2554 113) 118)⟩,⟨Z3510,(R Z7593 u119 119),Z3510,Z3510⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3530,(R Z7601 u119 119),(R u1 Z6 1)⟩,⟨Z1167,Z5100,Z1167,Z1167⟩,⟨Z1865,Z5834,Z1865,Z1865⟩,⟨(R u113 Z2603 113),(R (R Z6832 u4 4) u68 68),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z356,Z3716,(R Z7851 u119 119),Z356⟩,⟨(R u74 Z1347 74),Z5305,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u112 Z2065 112),Z6029,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u113 Z2930 113),Z6961,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z3981,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R u85 Z1503 85),Z5525,(R u85 Z1503 85),(R u85 Z1503 85)⟩,⟨Z2236,Z6380,Z2236,Z2236⟩,⟨Z3081,Z7106,Z3081,Z3081⟩⟩,⟨⟨(R Z934 u81 81),Z4701,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u96 Z1651 96),Z5705,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2389 112),Z6668,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7459,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z125 65) 75),Z3566,Z7694,(R u75 (R u65 Z125 65) 75)⟩,⟨(R u32 Z1215 32),Z5147,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u37 (R Z1896 u33 33) 37),Z5863,(R u37 (R Z1896 u33 33) 37),(R u37 (R Z1896 u33 33) 37)⟩,⟨Z2661,(R (R Z6853 u4 4) u68 68),Z2661,Z2661⟩⟩,⟨⟨(R u74 Z500 74),Z3774,(R u74 Z500 74),(R u74 Z500 74)⟩,⟨Z1390,Z5360,Z1390,Z1390⟩,⟨(R Z2131 u73 73),Z6092,(R Z2131 u73 73),(R Z2131 u73 73)⟩,⟨Z2984,Z6995,Z2984,Z2984⟩⟩,⟨⟨(R u74 Z714 74),Z4164,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u32 Z1533 32),Z5573,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2280 112),(R Z6436 u119 119),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3115,Z7152,Z3115,Z3115⟩⟩,⟨⟨(R Z984 u81 81),Z4803,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R (R Z1733 u33 33) u50 50),Z5738,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2431 112),(R (R Z6725 u4 4) u68 68),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3335,Z7488,Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z263,Z3632,Z7739,Z263⟩,⟨Z1254,Z5211,Z1254,Z1254⟩,⟨(R u37 Z1978 37),(R (R Z5956 u4 4) u68 68),(R u37 Z1978 37),(R u37 Z1978 37)⟩,⟨(R u118 Z2775 118),(R (R Z6883 u4 4) u68 68),(R u118 Z2775 118),(R u118 Z2775 118)⟩⟩,⟨⟨(R u75 Z548 75),Z3842,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R u32 Z1414 32),Z5387,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2167,Z6144,Z2167,Z2167⟩,⟨Z3018,(R Z7031 u119 119),Z3018,Z3018⟩⟩,⟨⟨Z774,Z4349,Z774,Z774⟩,⟨(R u32 Z1577 32),Z5627,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2327,Z6548,Z2327,Z2327⟩,⟨(R Z3155 u117 117),(R Z7407 u119 119),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨Z1030,Z4920,Z1030,Z1030⟩,⟨Z1770,Z5762,Z1770,Z1770⟩,⟨(R u112 Z2472 112),(R (R Z6747 u4 4) u68 68),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3434,Z7522,Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z308,Z3665,Z7781,Z308⟩,⟨Z1309,Z5266,Z1309,Z1309⟩,⟨(R (R Z2027 u101 101) u119 119),(R (R Z5993 u4 4) u68 68),(R (R Z2027 u101 101) u119 119),(R (R Z2027 u101 101) u119 119)⟩,⟨Z2807,Z6936,Z2807,Z2807⟩⟩,⟨⟨Z618,Z3869,Z618,Z618⟩,⟨(R u96 Z1452 96),Z5410,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2206,(R Z6333 u119 119),Z2206,Z2206⟩,⟨Z3043,Z7085,Z3043,Z3043⟩⟩,⟨⟨(R Z906 u50 50),Z4601,(R Z906 u50 50),(R Z906 u50 50)⟩,⟨(R u32 Z1627 32),Z5683,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2351 48),Z6598,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3235,Z7438,Z3235,Z3235⟩⟩,⟨⟨(R (R Z1117 u21 21) u54 54),Z5063,(R (R Z1117 u21 21) u54 54),(R (R Z1117 u21 21) u54 54)⟩,⟨Z1814,Z5791,Z1814,Z1814⟩,⟨(R u113 Z2508 113),(R (R Z6799 u4 4) u68 68),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3489,Z7564,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3536,(R Z7614 u119 119),(R u65 Z27 65)⟩,⟨(R u85 Z1175 85),Z5122,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u37 Z1873 37),Z5844,(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨(R u113 Z2616 113),(R (R Z6837 u4 4) u68 68),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z379 u4 4),Z3758,(R Z379 u4 4),(R Z379 u4 4)⟩,⟨Z1355,Z5312,Z1355,Z1355⟩,⟨(R u112 Z2073 112),Z6044,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u113 Z2937 113),(R Z6967 u119 119),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z671,Z4017,Z671,Z671⟩,⟨(R u85 Z1509 85),Z5530,(R u85 Z1509 85),(R u85 Z1509 85)⟩,⟨(R u48 Z2249 48),Z6398,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3093,Z7122,Z3093,Z3093⟩⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z4720,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨(R u96 Z1655 96),Z5713,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2403 48),(R Z6700 u119 119),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3319,Z7471,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z3577,(R Z7701 u119 119),(R u75 (R u65 Z129 65) 75)⟩,⟨(R u32 Z1221 32),Z5167,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u37 Z1929 37),Z5867,(R u37 Z1929 37),(R u37 Z1929 37)⟩,⟨Z2674,(R (R (R Z6865 u4 4) u68 68) u119 119),Z2674,Z2674⟩⟩,⟨⟨(R u74 Z504 74),Z3820,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨Z1397,Z5368,Z1397,Z1397⟩,⟨Z2136,Z6116,Z2136,Z2136⟩,⟨Z2990,Z7000,Z2990,Z2990⟩⟩,⟨⟨Z739,Z4184,Z739,Z739⟩,⟨(R u96 Z1547 96),Z5578,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u37 Z2300 37),Z6496,(R u37 Z2300 37),(R u37 Z2300 37)⟩,⟨Z3125,Z7160,Z3125,Z3125⟩⟩,⟨⟨Z989,Z4859,Z989,Z989⟩,⟨Z1749,Z5743,Z1749,Z1749⟩,⟨(R u112 Z2435 112),(R (R Z6730 u4 4) u68 68),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3372,Z7494,Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z285,Z3641,Z7751,Z285⟩,⟨(R (R Z1279 u9 9) u57 57),Z5227,(R (R Z1279 u9 9) u57 57),(R (R Z1279 u9 9) u57 57)⟩,⟨(R u37 Z1990 37),(R (R Z5960 u4 4) u68 68),(R u37 Z1990 37),(R u37 Z1990 37)⟩,⟨(R u118 Z2780 118),Z6890,(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨(R u75 Z558 75),Z3852,(R u75 Z558 75),(R u75 Z558 75)⟩,⟨(R u32 Z1424 32),Z5393,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u74 Z2172 74),Z6164,(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨(R (R Z3025 u51 51) u57 57),Z7069,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4405,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u32 Z1581 32),Z5644,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2334,Z6561,Z2334,Z2334⟩,⟨(R Z3179 u54 54),Z7412,(R Z3179 u54 54),(R Z3179 u54 54)⟩⟩,⟨⟨(R Z1039 u68 68),Z5007,(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5767,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2476 112),(R (R Z6783 u4 4) u68 68),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3446,Z7530,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R Z323 u3 3),Z3672,Z7794,(R Z323 u3 3)⟩,⟨Z1325,Z5271,Z1325,Z1325⟩,⟨(R u48 Z2032 48),(R (R Z6002 u4 4) u68 68),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R Z2813 u51 51),Z6943,(R Z2813 u51 51),(R Z2813 u51 51)⟩⟩,⟨⟨Z628,Z3874,Z628,Z628⟩,⟨Z1466,Z5414,Z1466,Z1466⟩,⟨Z2217,Z6339,Z2217,Z2217⟩,⟨Z3047,(R Z7091 u119 119),Z3047,Z3047⟩⟩,⟨⟨Z921,Z4629,Z921,Z921⟩,⟨(R u32 Z1633 32),Z5690,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2361 48),Z6632,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R Z3258 u119 119),Z7443,(R Z3258 u119 119),(R Z3258 u119 119)⟩⟩,⟨⟨(R u118 (R u85 Z1125 85) 118),Z5067,(R u118 (R u85 Z1125 85) 118),(R u118 (R u85 Z1125 85) 118)⟩,⟨Z1821,Z5816,Z1821,Z1821⟩,⟨(R u113 Z2518 113),(R (R Z6804 u4 4) u68 68),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3498,Z7579,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3542,Z7622,(R u1 Z42 1)⟩,⟨(R u85 Z1188 85),Z5137,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u37 Z1880 37),Z5852,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2645,(R (R Z6842 u4 4) u68 68),Z2645,Z2645⟩⟩,⟨⟨(R Z401 u68 68),Z3762,(R Z401 u68 68),(R Z401 u68 68)⟩,⟨Z1371,Z5336,Z1371,Z1371⟩,⟨Z2084,Z6058,Z2084,Z2084⟩,⟨Z2958,Z6985,Z2958,Z2958⟩⟩,⟨⟨(R Z693 u10 10),Z4045,(R Z693 u10 10),(R Z693 u10 10)⟩,⟨Z1515,Z5548,Z1515,Z1515⟩,⟨(R u48 Z2259 48),Z6410,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3103,Z7131,Z3103,Z3103⟩⟩,⟨⟨Z968,Z4751,Z968,Z968⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5720,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2407 48),(R (R Z6713 u4 4) u68 68),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3323,Z7476,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3613,(R Z7719 u119 119),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u96 Z1236 96),Z5184,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z1963,Z5871,Z1963,Z1963⟩,⟨Z2678,(R (R (R Z6870 u4 4) u68 68) u119 119),Z2678,Z2678⟩⟩,⟨⟨(R u74 (R Z508 u73 73) 74),Z3825,(R u74 (R Z508 u73 73) 74),(R u74 (R Z508 u73 73) 74)⟩,⟨Z1401,Z5372,Z1401,Z1401⟩,⟨Z2144,Z6129,Z2144,Z2144⟩,⟨Z2995,Z7006,Z2995,Z2995⟩⟩,⟨⟨Z748,Z4233,Z748,Z748⟩,⟨(R u96 Z1557 96),Z5585,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2305,Z6507,Z2305,Z2305⟩,⟨(R Z3131 u57 57),(R Z7169 u119 119),(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨Z1011,Z4882,Z1011,Z1011⟩,⟨Z1754,Z5747,Z1754,Z1754⟩,⟨(R u48 Z2457 48),(R (R Z6737 u4 4) u68 68),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3390,Z7500,Z3390,Z3390⟩⟩⟩,⟨⟨⟨Z292,Z3647,Z7756,Z292⟩,⟨Z1287,Z5253,Z1287,Z1287⟩,⟨Z1996,(R (R Z5974 u4 4) u68 68),Z1996,Z1996⟩,⟨(R u118 (R Z2784 u117 117) 118),Z6895,(R u118 (R Z2784 u117 117) 118),(R u118 (R Z2784 u117 117) 118)⟩⟩,⟨⟨(R u75 (R Z562 u73 73) 75),Z3859,(R u75 (R Z562 u73 73) 75),(R u75 (R Z562 u73 73) 75)⟩,⟨(R u32 Z1431 32),Z5398,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u74 Z2181 74),Z6308,(R u74 Z2181 74),(R u74 Z2181 74)⟩,⟨Z3030,Z7075,Z3030,Z3030⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4493,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1601 96),Z5652,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R Z2343 u101 101),Z6574,(R Z2343 u101 101),(R Z2343 u101 101)⟩,⟨(R Z3184 u54 54),Z7417,(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩,⟨⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z5055,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨Z1798,Z5780,Z1798,Z1798⟩,⟨(R u112 Z2480 112),(R (R (R Z6789 u4 4) u68 68) u119 119),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3456,Z7537,Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z333,Z3697,(R Z7827 u119 119),Z333⟩,⟨(R u74 Z1336 74),Z5288,(R u74 Z1336 74),(R u74 Z1336 74)⟩,⟨(R u48 Z2041 48),(R (R (R Z6014 u4 4) u68 68) u119 119),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R Z2866 u54 54),Z6950,(R Z2866 u54 54),(R Z2866 u54 54)⟩⟩,⟨⟨(R Z640 u9 9),Z3878,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨Z1485,Z5459,Z1485,Z1485⟩,⟨Z2226,Z6352,Z2226,Z2226⟩,⟨Z3051,Z7096,Z3051,Z3051⟩⟩,⟨⟨Z925,Z4645,Z925,Z925⟩,⟨(R u96 Z1643 96),Z5696,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2375 112),Z6644,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨(R Z3262 u119 119),(R Z7449 u119 119),(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩,⟨⟨(R u85 Z1129 85),Z5071,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R Z1844 u4 4),Z5826,(R Z1844 u4 4),(R Z1844 u4 4)⟩,⟨(R u113 Z2551 113),(R (R Z6809 u4 4) u68 68),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3505,Z7588,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3559,Z7631,(R u65 Z68 65)⟩,⟨(R u32 Z1206 32),Z5143,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u37 Z1891 37),Z5857,(R u37 Z1891 37),(R u37 Z1891 37)⟩,⟨(R (R Z2650 u50 50) u51 51),(R (R Z6847 u4 4) u68 68),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩⟩,⟨⟨(R u74 Z496 74),Z3767,(R u74 Z496 74),(R u74 Z496 74)⟩,⟨Z1382,Z5353,Z1382,Z1382⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z6076,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R (R Z2968 u50 50) u57 57),Z6990,(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨(R u74 Z702 74),Z4132,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u32 Z1523 32),Z5563,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2273 112),Z6421,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3108,(R Z7141 u119 119),Z3108,Z3108⟩⟩,⟨⟨Z979,Z4767,Z979,Z979⟩,⟨Z1723,Z5730,Z1723,Z1723⟩,⟨(R u48 Z2411 48),(R (R Z6720 u4 4) u68 68),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3327,(R Z7484 u119 119),Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z247,Z3617,Z7734,Z247⟩,⟨(R u96 Z1244 96),Z5191,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u118 Z1969 118),Z5926,(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨(R u49 (R u37 Z2693 37) 49),(R (R (R Z6878 u4 4) u68 68) u119 119),(R u49 (R u37 Z2693 37) 49),(R u49 (R u37 Z2693 37) 49)⟩⟩,⟨⟨(R u75 Z544 75),Z3829,(R u75 Z544 75),(R u75 Z544 75)⟩,⟨(R u75 Z1405 75),Z5379,(R u75 Z1405 75),(R u75 Z1405 75)⟩,⟨(R Z2162 u10 10),Z6135,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z2999,(R Z7018 u119 119),Z2999,Z2999⟩⟩,⟨⟨(R u75 Z763 75),Z4293,(R u75 Z763 75),(R u75 Z763 75)⟩,⟨(R u32 Z1573 32),Z5603,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u37 Z2312 37),Z6524,(R u37 Z2312 37),(R u37 Z2312 37)⟩,⟨Z3147,Z7401,Z3147,Z3147⟩⟩,⟨⟨Z1019,Z4903,Z1019,Z1019⟩,⟨Z1761,Z5752,Z1761,Z1761⟩,⟨(R u48 Z2465 48),(R (R Z6742 u4 4) u68 68),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3395,Z7516,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3656,Z7767,(R Z296 u69 69)⟩,⟨(R (R Z1304 u73 73) u81 81),Z5260,(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,⟨Z2021,(R (R Z5986 u4 4) u68 68),Z2021,Z2021⟩,⟨Z2795,Z6900,Z2795,Z2795⟩⟩,⟨⟨(R (R Z590 u4 4) u11 11),Z3864,(R (R Z590 u4 4) u11 11),(R (R Z590 u4 4) u11 11)⟩,⟨(R u96 Z1445 96),Z5405,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2191,Z6324,Z2191,Z2191⟩,⟨Z3034,Z7080,Z3034,Z3034⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4533,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u96 Z1605 96),Z5669,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R Z2347 u101 101),(R Z6587 u119 119),(R Z2347 u101 101),(R Z2347 u101 101)⟩,⟨Z3207,Z7422,Z3207,Z3207⟩⟩,⟨⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z5059,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨Z1810,Z5785,Z1810,Z1810⟩,⟨(R u112 Z2485 112),(R (R Z6793 u4 4) u68 68),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3463,Z7556,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R Z348 u69 69),Z3704,(R Z7839 u119 119),(R Z348 u69 69)⟩,⟨Z1340,Z5297,Z1340,Z1340⟩,⟨(R u48 Z2050 48),(R (R Z6022 u4 4) u68 68),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u113 Z2921 113),Z6956,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z648,Z3884,Z648,Z648⟩,⟨Z1499,Z5513,Z1499,Z1499⟩,⟨(R u75 Z2231 75),Z6363,(R u75 Z2231 75),(R u75 Z2231 75)⟩,⟨Z3074,Z7101,Z3074,Z3074⟩⟩,⟨⟨(R Z930 u81 81),Z4688,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R u96 Z1647 96),Z5701,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2385 112),Z6652,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7454,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R u118 Z1141 118),Z5085,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨Z1850,Z5830,Z1850,Z1850⟩,⟨(R u118 (R u113 Z2555 113) 118),(R (R Z6816 u4 4) u68 68),(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩,⟨Z3512,Z7594,Z3512,Z3512⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u9 9) u33 33),Z3531,Z7602,(R (R (R (R u1 Z18 1) u3 3) u9 9) u33 33)⟩,⟨(R Z1169 u21 21),Z5104,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R Z1866 u68 68),Z5836,(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨(R u113 Z2604 113),(R (R Z6833 u4 4) u68 68),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z357,Z3719,Z357,Z357⟩,⟨(R u74 Z1349 74),Z5306,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R u112 Z2067 112),Z6030,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u113 Z2933 113),Z6962,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z668 u69 69),Z3989,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u85 Z1506 85),Z5526,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨(R u48 Z2243 48),(R Z6388 u119 119),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3082,Z7118,Z3082,Z3082⟩⟩,⟨⟨Z936,Z4705,Z936,Z936⟩,⟨(R u96 Z1652 96),Z5706,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2390 112),Z6672,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7460,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3572,Z7696,(R u65 Z126 65)⟩,⟨(R u32 Z1216 32),Z5151,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u37 (R Z1897 u33 33) 37),Z5864,(R u37 (R Z1897 u33 33) 37),(R u37 (R Z1897 u33 33) 37)⟩,⟨Z2671,(R (R Z6854 u4 4) u68 68),Z2671,Z2671⟩⟩,⟨⟨(R u74 Z501 74),Z3793,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u75 Z1394 75),Z5362,(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨(R Z2133 u73 73),Z6096,(R Z2133 u73 73),(R Z2133 u73 73)⟩,⟨Z2985,(R Z6997 u119 119),Z2985,Z2985⟩⟩,⟨⟨Z721,Z4168,Z721,Z721⟩,⟨(R u32 Z1534 32),Z5574,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2285 112),Z6440,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3119,(R Z7154 u119 119),Z3119,Z3119⟩⟩,⟨⟨(R Z985 u81 81),Z4816,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R (R Z1735 u33 33) u50 50),Z5740,(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R u112 Z2432 112),(R (R (R Z6727 u4 4) u68 68) u119 119),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3337,Z7490,Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z267,Z3633,Z7740,Z267⟩,⟨Z1255,Z5217,Z1255,Z1255⟩,⟨(R u37 Z1981 37),(R (R Z5957 u4 4) u68 68),(R u37 Z1981 37),(R u37 Z1981 37)⟩,⟨(R u118 Z2776 118),Z6886,(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨(R u75 Z555 75),Z3847,(R u75 Z555 75),(R u75 Z555 75)⟩,⟨(R u32 Z1418 32),Z5388,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u74 Z2169 74),Z6148,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨(R (R Z3020 u51 51) u57 57),(R Z7032 u119 119),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨Z777,Z4364,Z777,Z777⟩,⟨(R u32 Z1578 32),Z5629,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2328,(R Z6556 u119 119),Z2328,Z2328⟩,⟨(R Z3156 u117 117),Z7408,(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨(R Z1036 u68 68),Z4926,(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨(R (R Z1786 u33 33) u51 51),Z5764,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u112 Z2473 112),(R (R Z6779 u4 4) u68 68),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3437,Z7524,Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z309,Z3666,(R Z7783 u119 119),Z309⟩,⟨Z1312,Z5267,Z1312,Z1312⟩,⟨(R Z2028 u119 119),(R (R Z5994 u4 4) u68 68),(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨(R Z2808 u51 51),Z6939,(R Z2808 u51 51),(R Z2808 u51 51)⟩⟩,⟨⟨Z621,Z3870,Z621,Z621⟩,⟨(R u96 Z1456 96),Z5411,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R Z2211 u11 11),(R Z6335 u119 119),(R Z2211 u11 11),(R Z2211 u11 11)⟩,⟨Z3044,Z7086,Z3044,Z3044⟩⟩,⟨⟨(R Z907 u50 50),Z4617,(R Z907 u50 50),(R Z907 u50 50)⟩,⟨(R u32 Z1628 32),Z5684,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2352 48),Z6600,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3236,(R Z7440 u119 119),Z3236,Z3236⟩⟩,⟨⟨(R (R Z1119 u21 21) u54 54),Z5064,(R (R Z1119 u21 21) u54 54),(R (R Z1119 u21 21) u54 54)⟩,⟨Z1815,Z5801,Z1815,Z1815⟩,⟨(R u113 Z2509 113),(R (R Z6800 u4 4) u68 68),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3493,Z7565,Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81),Z3538,Z7617,(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81)⟩,⟨(R u85 Z1177 85),Z5127,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u37 Z1874 37),Z5846,(R u37 Z1874 37),(R u37 Z1874 37)⟩,⟨(R u113 Z2617 113),(R (R Z6838 u4 4) u68 68),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z382,Z3759,Z382,Z382⟩,⟨Z1360,Z5330,Z1360,Z1360⟩,⟨(R u112 Z2074 112),Z6046,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u113 Z2939 113),Z6968,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z679,Z4028,Z679,Z679⟩,⟨(R u85 Z1510 85),Z5541,(R u85 Z1510 85),(R u85 Z1510 85)⟩,⟨(R u48 Z2253 48),Z6400,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3099,(R Z7124 u119 119),Z3099,Z3099⟩⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z4725,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨(R u96 Z1656 96),Z5714,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2404 48),Z6704,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3320,Z7472,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3591,Z7703,(R u65 Z130 65)⟩,⟨(R u96 Z1229 96),Z5173,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u37 Z1931 37),Z5868,(R u37 Z1931 37),(R u37 Z1931 37)⟩,⟨Z2675,(R (R Z6866 u4 4) u68 68),Z2675,Z2675⟩⟩,⟨⟨(R u74 Z505 74),Z3821,(R u74 Z505 74),(R u74 Z505 74)⟩,⟨(R u75 Z1398 75),Z5369,(R u75 Z1398 75),(R u75 Z1398 75)⟩,⟨Z2138,Z6119,Z2138,Z2138⟩,⟨Z2991,Z7002,Z2991,Z2991⟩⟩,⟨⟨Z740,Z4197,Z740,Z740⟩,⟨(R u96 Z1548 96),Z5579,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2302,Z6499,Z2302,Z2302⟩,⟨(R Z3126 u57 57),Z7161,(R Z3126 u57 57),(R Z3126 u57 57)⟩⟩,⟨⟨Z990,Z4860,Z990,Z990⟩,⟨Z1751,Z5744,Z1751,Z1751⟩,⟨(R u112 Z2436 112),(R (R Z6733 u4 4) u68 68),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3384,(R Z7497 u119 119),Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z288,Z3642,Z7752,Z288⟩,⟨(R (R Z1280 u9 9) u57 57),Z5236,(R (R Z1280 u9 9) u57 57),(R (R Z1280 u9 9) u57 57)⟩,⟨(R u37 Z1991 37),(R (R Z5969 u4 4) u68 68),(R u37 Z1991 37),(R u37 Z1991 37)⟩,⟨(R u118 (R Z2781 u117 117) 118),Z6891,(R u118 (R Z2781 u117 117) 118),(R u118 (R Z2781 u117 117) 118)⟩⟩,⟨⟨(R u75 (R Z559 u73 73) 75),Z3854,(R u75 (R Z559 u73 73) 75),(R u75 (R Z559 u73 73) 75)⟩,⟨(R u32 Z1425 32),Z5394,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u74 Z2177 74),Z6168,(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨Z3026,Z7071,Z3026,Z3026⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4417,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u32 Z1582 32),Z5647,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2337,Z6562,Z2337,Z2337⟩,⟨(R Z3180 u54 54),Z7413,(R Z3180 u54 54),(R Z3180 u54 54)⟩⟩,⟨⟨(R Z1040 u68 68),Z5020,(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5775,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2477 112),(R (R Z6784 u4 4) u68 68),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3449,Z7532,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R Z326 u3 3),Z3674,(R Z7819 u119 119),(R Z326 u3 3)⟩,⟨(R Z1328 u10 10),Z5272,(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨(R u48 Z2035 48),(R (R Z6004 u4 4) u68 68),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2840,Z6944,Z2840,Z2840⟩⟩,⟨⟨Z633,Z3875,Z633,Z633⟩,⟨Z1473,Z5415,Z1473,Z1473⟩,⟨(R u75 Z2219 75),Z6340,(R u75 Z2219 75),(R u75 Z2219 75)⟩,⟨Z3048,Z7092,Z3048,Z3048⟩⟩,⟨⟨Z922,Z4632,Z922,Z922⟩,⟨(R u32 Z1636 32),Z5692,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2362 48),(R Z6638 u119 119),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R Z3259 u119 119),Z7444,(R Z3259 u119 119),(R Z3259 u119 119)⟩⟩,⟨⟨(R u85 Z1126 85),Z5068,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z1830,Z5823,Z1830,Z1830⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u117 117),(R (R Z6805 u4 4) u68 68),(R (R u113 (R Z2521 u81 81) 113) u117 117),(R (R u113 (R Z2521 u81 81) 113) u117 117)⟩,⟨Z3500,(R Z7584 u119 119),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3553,(R Z7627 u119 119),(R u1 Z45 1)⟩,⟨(R Z1199 u119 119),Z5138,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R u37 Z1881 37),Z5854,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2646,(R (R (R Z6844 u4 4) u68 68) u119 119),Z2646,Z2646⟩⟩,⟨⟨Z403,Z3763,Z403,Z403⟩,⟨Z1373,Z5337,Z1373,Z1373⟩,⟨(R (R Z2105 u9 9) u33 33),Z6060,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z2959,Z6986,Z2959,Z2959⟩⟩,⟨⟨(R Z694 u10 10),Z4101,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u32 Z1520 32),Z5560,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2260 48),Z6412,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3104,Z7136,Z3104,Z3104⟩⟩,⟨⟨Z969,Z4757,Z969,Z969⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5726,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2408 48),(R (R Z6716 u4 4) u68 68),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3324,Z7477,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3614,Z7720,(R u1 Z205 1)⟩,⟨(R u96 Z1238 96),Z5185,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u118 Z1966 118),Z5872,(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨Z2679,(R (R Z6871 u4 4) u68 68),Z2679,Z2679⟩⟩,⟨⟨(R u74 (R Z509 u73 73) 74),Z3826,(R u74 (R Z509 u73 73) 74),(R u74 (R Z509 u73 73) 74)⟩,⟨(R u75 Z1402 75),Z5374,(R u75 Z1402 75),(R u75 Z1402 75)⟩,⟨Z2153,Z6130,Z2153,Z2153⟩,⟨Z2996,Z7007,Z2996,Z2996⟩⟩,⟨⟨(R Z749 u11 11),Z4236,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨(R u96 Z1558 96),Z5586,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u37 Z2306 37),Z6508,(R u37 Z2306 37),(R u37 Z2306 37)⟩,⟨Z3132,Z7170,Z3132,Z3132⟩⟩,⟨⟨(R Z1014 u4 4),Z4888,(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨Z1756,Z5748,Z1756,Z1756⟩,⟨(R u48 Z2458 48),(R (R Z6738 u4 4) u68 68),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3392,Z7512,Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z293,Z3649,(R Z7763 u119 119),Z293⟩,⟨Z1293,Z5254,Z1293,Z1293⟩,⟨Z1997,(R (R Z5976 u4 4) u68 68),Z1997,Z1997⟩,⟨(R u118 (R Z2785 u117 117) 118),(R Z6897 u119 119),(R u118 (R Z2785 u117 117) 118),(R u118 (R Z2785 u117 117) 118)⟩⟩,⟨⟨(R u75 (R Z564 u73 73) 75),Z3860,(R u75 (R Z564 u73 73) 75),(R u75 (R Z564 u73 73) 75)⟩,⟨(R u32 Z1432 32),Z5400,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u74 Z2182 74),Z6312,(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨Z3031,Z7076,Z3031,Z3031⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4496,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1602 96),Z5658,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2344,Z6575,Z2344,Z2344⟩,⟨(R u118 Z3189 118),(R Z7419 u119 119),(R u118 Z3189 118),(R u118 Z3189 118)⟩⟩,⟨⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),Z5056,(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,⟨Z1799,Z5781,Z1799,Z1799⟩,⟨(R u112 Z2482 112),(R (R Z6790 u4 4) u68 68),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3458,Z7538,Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z344,Z3699,(R Z7828 u119 119),Z344⟩,⟨Z1337,Z5289,Z1337,Z1337⟩,⟨(R u48 Z2045 48),(R (R (R Z6016 u4 4) u68 68) u119 119),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u118 Z2878 118),Z6952,(R u118 Z2878 118),(R u118 Z2878 118)⟩⟩,⟨⟨(R Z643 u9 9),Z3879,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R Z1487 u21 21),Z5505,(R Z1487 u21 21),(R Z1487 u21 21)⟩,⟨(R u75 Z2228 75),Z6360,(R u75 Z2228 75),(R u75 Z2228 75)⟩,⟨Z3052,Z7097,Z3052,Z3052⟩⟩,⟨⟨Z926,Z4648,Z926,Z926⟩,⟨(R u96 Z1644 96),Z5698,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2376 112),Z6646,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3264,Z7450,Z3264,Z3264⟩⟩,⟨⟨(R u118 (R u85 Z1130 85) 118),Z5072,(R u118 (R u85 Z1130 85) 118),(R u118 (R u85 Z1130 85) 118)⟩,⟨Z1845,Z5827,Z1845,Z1845⟩,⟨(R u113 Z2552 113),(R (R Z6811 u4 4) u68 68),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3506,Z7590,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3560,Z7690,(R u74 (R u65 Z69 65) 74)⟩,⟨(R u32 Z1209 32),Z5144,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u37 (R Z1892 u33 33) 37),Z5859,(R u37 (R Z1892 u33 33) 37),(R u37 (R Z1892 u33 33) 37)⟩,⟨(R (R Z2651 u50 50) u51 51),(R (R Z6849 u4 4) u68 68),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨(R u74 Z497 74),Z3769,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R Z1385 u11 11),Z5357,(R Z1385 u11 11),(R Z1385 u11 11)⟩,⟨Z2110,Z6077,Z2110,Z2110⟩,⟨(R (R Z2970 u50 50) u57 57),Z6991,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨(R u74 Z703 74),Z4148,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u32 Z1530 32),Z5564,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2274 112),Z6423,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3109,Z7142,Z3109,Z3109⟩⟩,⟨⟨Z980,Z4773,Z980,Z980⟩,⟨Z1725,Z5731,Z1725,Z1725⟩,⟨(R u112 Z2428 112),(R (R Z6721 u4 4) u68 68),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3328,(R Z7485 u119 119),Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z258,Z3618,Z7735,Z258⟩,⟨(R u96 Z1245 96),Z5192,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u118 Z1970 118),Z5951,(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨(R u49 (R u37 Z2698 37) 49),(R (R (R Z6879 u4 4) u68 68) u119 119),(R u49 (R u37 Z2698 37) 49),(R u49 (R u37 Z2698 37) 49)⟩⟩,⟨⟨(R u75 Z545 75),Z3830,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨(R u75 Z1406 75),Z5381,(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨Z2164,Z6136,Z2164,Z2164⟩,⟨Z3005,Z7019,Z3005,Z3005⟩⟩,⟨⟨Z765,Z4301,Z765,Z765⟩,⟨(R u32 Z1574 32),Z5614,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u37 Z2313 37),Z6528,(R u37 Z2313 37),(R u37 Z2313 37)⟩,⟨Z3150,Z7402,Z3150,Z3150⟩⟩,⟨⟨Z1022,Z4904,Z1022,Z1022⟩,⟨Z1762,Z5753,Z1762,Z1762⟩,⟨(R u48 Z2466 48),(R (R (R Z6744 u4 4) u68 68) u119 119),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3397,Z7519,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R Z297 u69 69),Z3658,Z7768,(R Z297 u69 69)⟩,⟨(R (R Z1305 u73 73) u81 81),Z5263,(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,⟨(R (R Z2024 u101 101) u119 119),(R (R Z5988 u4 4) u68 68),(R (R Z2024 u101 101) u119 119),(R (R Z2024 u101 101) u119 119)⟩,⟨Z2796,Z6932,Z2796,Z2796⟩⟩,⟨⟨(R (R Z591 u4 4) u10 10),Z3866,(R (R Z591 u4 4) u10 10),(R (R Z591 u4 4) u10 10)⟩,⟨(R u96 Z1446 96),Z5407,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2197,Z6325,Z2197,Z2197⟩,⟨Z3035,Z7081,Z3035,Z3035⟩⟩,⟨⟨Z883,Z4536,Z883,Z883⟩,⟨(R u96 Z1606 96),Z5671,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2348,(R Z6588 u119 119),Z2348,Z2348⟩,⟨Z3211,Z7434,Z3211,Z3211⟩⟩,⟨⟨Z1095,Z5060,Z1095,Z1095⟩,⟨Z1811,Z5786,Z1811,Z1811⟩,⟨(R u112 Z2487 112),(R (R Z6795 u4 4) u68 68),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3465,(R Z7561 u119 119),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R Z349 u69 69),Z3706,Z7840,(R Z349 u69 69)⟩,⟨(R u74 Z1341 74),Z5298,(R u74 Z1341 74),(R u74 Z1341 74)⟩,⟨(R u112 Z2058 112),(R (R Z6024 u4 4) u68 68),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u113 Z2924 113),Z6957,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z654,Z3886,Z654,Z654⟩,⟨(R u85 Z1500 85),Z5520,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨Z2232,Z6364,Z2232,Z2232⟩,⟨Z3075,(R Z7103 u119 119),Z3075,Z3075⟩⟩,⟨⟨(R Z931 u81 81),Z4693,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R u96 Z1648 96),Z5702,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2386 112),(R Z6660 u119 119),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7455,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z1148,Z5091,Z1148,Z1148⟩,⟨Z1852,Z5831,Z1852,Z1852⟩,⟨(R u113 Z2556 113),(R (R Z6817 u4 4) u68 68),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3514,Z7595,Z3514,Z3514⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3533,Z7604,(R u65 Z19 65)⟩,⟨(R Z1170 u21 21),Z5110,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R Z1869 u68 68),Z5837,(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨(R u113 Z2605 113),(R (R (R Z6835 u4 4) u68 68) u119 119),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z377,Z3724,Z377,Z377⟩,⟨(R u74 Z1350 74),Z5309,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u112 Z2070 112),Z6031,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u113 Z2934 113),Z6964,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z3993,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R u85 Z1507 85),Z5528,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨(R u48 Z2247 48),Z6392,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3086,Z7119,Z3086,Z3086⟩⟩,⟨⟨Z941,Z4708,Z941,Z941⟩,⟨(R u96 Z1653 96),Z5707,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2401,(R Z6692 u119 119),Z2401,Z2401⟩,⟨Z3317,Z7468,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3574,Z7698,(R u65 Z127 65)⟩,⟨(R u32 Z1218 32),Z5156,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z1924,Z5865,Z1924,Z1924⟩,⟨Z2672,(R (R Z6855 u4 4) u68 68),Z2672,Z2672⟩⟩,⟨⟨(R u74 Z502 74),Z3794,(R u74 Z502 74),(R u74 Z502 74)⟩,⟨Z1395,Z5363,Z1395,Z1395⟩,⟨(R Z2134 u73 73),Z6100,(R Z2134 u73 73),(R Z2134 u73 73)⟩,⟨Z2988,Z6998,Z2988,Z2988⟩⟩,⟨⟨Z724,Z4169,Z724,Z724⟩,⟨(R u32 Z1535 32),Z5576,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2287 112),Z6444,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3120,Z7155,Z3120,Z3120⟩⟩,⟨⟨(R Z986 u81 81),Z4848,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R (R Z1736 u33 33) u50 50),Z5741,(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R u112 Z2433 112),(R (R Z6728 u4 4) u68 68),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3339,Z7491,Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z272,Z3635,Z7748,Z272⟩,⟨(R Z1275 u9 9),Z5224,(R Z1275 u9 9),(R Z1275 u9 9)⟩,⟨(R u37 Z1988 37),(R (R Z5958 u4 4) u68 68),(R u37 Z1988 37),(R u37 Z1988 37)⟩,⟨(R u118 Z2777 118),Z6887,(R u118 Z2777 118),(R u118 Z2777 118)⟩⟩,⟨⟨(R u75 Z556 75),Z3848,(R u75 Z556 75),(R u75 Z556 75)⟩,⟨(R u32 Z1419 32),Z5391,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2170,(R Z6156 u119 119),Z2170,Z2170⟩,⟨(R (R Z3021 u51 51) u57 57),(R Z7033 u119 119),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4389,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u32 Z1579 32),Z5631,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2331,Z6559,Z2331,Z2331⟩,⟨(R Z3157 u117 117),Z7409,(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨Z1037,Z4932,Z1037,Z1037⟩,⟨(R (R Z1787 u3 3) u33 33),Z5765,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u112 Z2474 112),(R (R Z6780 u4 4) u68 68),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3439,(R Z7527 u119 119),Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z310,Z3668,Z7784,Z310⟩,⟨Z1316,Z5268,Z1316,Z1316⟩,⟨(R (R Z2029 u101 101) u119 119),(R (R Z5995 u4 4) u68 68),(R (R Z2029 u101 101) u119 119),(R (R Z2029 u101 101) u119 119)⟩,⟨(R Z2810 u51 51),Z6940,(R Z2810 u51 51),(R Z2810 u51 51)⟩⟩,⟨⟨Z622,Z3871,Z622,Z622⟩,⟨(R u96 Z1457 96),Z5412,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R Z2212 u11 11),(R Z6336 u119 119),(R Z2212 u11 11),(R Z2212 u11 11)⟩,⟨Z3045,Z7088,Z3045,Z3045⟩⟩,⟨⟨(R Z908 u50 50),Z4625,(R Z908 u50 50),(R Z908 u50 50)⟩,⟨(R u32 Z1629 32),Z5685,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2359 48),Z6629,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3249,Z7441,Z3249,Z3249⟩⟩,⟨⟨(R u85 Z1122 85),Z5065,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z1817,Z5813,Z1817,Z1817⟩,⟨(R u113 Z2512 113),(R (R (R Z6802 u4 4) u68 68) u119 119),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3495,Z7566,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3539,(R Z7619 u119 119),Z35⟩,⟨(R u85 Z1185 85),Z5133,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨(R u37 Z1875 37),Z5849,(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨(R Z2626 u119 119),(R (R Z6839 u4 4) u68 68),(R Z2626 u119 119),(R Z2626 u119 119)⟩⟩,⟨⟨Z383,Z3760,Z383,Z383⟩,⟨Z1362,Z5332,Z1362,Z1362⟩,⟨(R u112 Z2076 112),Z6048,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2942,Z6970,Z2942,Z2942⟩⟩,⟨⟨Z680,Z4029,Z680,Z680⟩,⟨Z1511,Z5543,Z1511,Z1511⟩,⟨(R u48 Z2254 48),Z6406,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3100,Z7128,Z3100,Z3100⟩⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z4732,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨(R u96 Z1657 96),Z5715,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2405 48),Z6708,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3321,Z7473,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3594,Z7712,(R u1 Z195 1)⟩,⟨(R u96 Z1232 96),Z5177,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R Z1950 u54 54),Z5869,(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨Z2676,(R (R Z6867 u4 4) u68 68),Z2676,Z2676⟩⟩,⟨⟨(R u74 (R Z506 u73 73) 74),Z3823,(R u74 (R Z506 u73 73) 74),(R u74 (R Z506 u73 73) 74)⟩,⟨Z1399,Z5370,Z1399,Z1399⟩,⟨Z2141,Z6120,Z2141,Z2141⟩,⟨Z2993,Z7003,Z2993,Z2993⟩⟩,⟨⟨(R Z746 u11 11),Z4212,(R Z746 u11 11),(R Z746 u11 11)⟩,⟨(R u96 Z1549 96),Z5580,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u37 Z2303 37),Z6500,(R u37 Z2303 37),(R u37 Z2303 37)⟩,⟨(R Z3127 u57 57),(R Z7167 u119 119),(R Z3127 u57 57),(R Z3127 u57 57)⟩⟩,⟨⟨Z993,Z4862,Z993,Z993⟩,⟨Z1752,Z5745,Z1752,Z1752⟩,⟨(R u112 Z2437 112),(R (R Z6734 u4 4) u68 68),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3385,Z7498,Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z289,Z3644,Z7753,Z289⟩,⟨Z1281,Z5242,Z1281,Z1281⟩,⟨(R u37 Z1992 37),(R (R Z5970 u4 4) u68 68),(R u37 Z1992 37),(R u37 Z1992 37)⟩,⟨(R u118 (R Z2782 u117 117) 118),Z6892,(R u118 (R Z2782 u117 117) 118),(R u118 (R Z2782 u117 117) 118)⟩⟩,⟨⟨(R u75 (R Z560 u73 73) 75),Z3855,(R u75 (R Z560 u73 73) 75),(R u75 (R Z560 u73 73) 75)⟩,⟨(R u32 Z1426 32),Z5395,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u74 Z2178 74),Z6296,(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨Z3028,Z7072,Z3028,Z3028⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4449,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1599 96),Z5649,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2340,Z6564,Z2340,Z2340⟩,⟨Z3181,Z7414,Z3181,Z3181⟩⟩,⟨⟨(R Z1041 u68 68),Z5041,(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨Z1796,Z5776,Z1796,Z1796⟩,⟨(R u112 Z2478 112),(R (R Z6786 u4 4) u68 68),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3452,(R Z7535 u119 119),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z331,Z3675,Z7820,Z331⟩,⟨(R Z1330 u10 10),Z5280,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u48 Z2038 48),(R (R Z6006 u4 4) u68 68),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R Z2864 u54 54),Z6946,(R Z2864 u54 54),(R Z2864 u54 54)⟩⟩,⟨⟨Z634,Z3876,Z634,Z634⟩,⟨Z1476,Z5416,Z1476,Z1476⟩,⟨Z2223,Z6344,Z2223,Z2223⟩,⟨Z3049,Z7093,Z3049,Z3049⟩⟩,⟨⟨Z923,Z4633,Z923,Z923⟩,⟨(R u32 Z1638 32),Z5694,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2363 48),(R Z6640 u119 119),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3260,Z7446,Z3260,Z3260⟩⟩,⟨⟨(R u85 Z1127 85),Z5069,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z1832,Z5824,Z1832,Z1832⟩,⟨(R u118 (R u113 Z2549 113) 118),(R (R Z6807 u4 4) u68 68),(R u118 (R u113 Z2549 113) 118),(R u118 (R u113 Z2549 113) 118)⟩,⟨Z3501,Z7586,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3555,(R Z7628 u119 119),(R u74 (R u65 Z66 65) 74)⟩,⟨Z1201,Z5139,Z1201,Z1201⟩,⟨(R u37 Z1885 37),Z5855,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2647,(R (R Z6845 u4 4) u68 68),Z2647,Z2647⟩⟩,⟨⟨(R Z404 u68 68),Z3764,(R Z404 u68 68),(R Z404 u68 68)⟩,⟨Z1375,Z5339,Z1375,Z1375⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z6068,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z2962,(R Z6988 u119 119),Z2962,Z2962⟩⟩,⟨⟨Z695,Z4124,Z695,Z695⟩,⟨(R u32 Z1521 32),Z5561,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2261 48),Z6414,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3105,Z7138,Z3105,Z3105⟩⟩,⟨⟨Z971,Z4758,Z971,Z971⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5727,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2409 48),(R (R Z6717 u4 4) u68 68),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3325,Z7478,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3615,(R Z7727 u119 119),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u96 Z1241 96),Z5186,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u118 Z1967 118),Z5879,(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨Z2680,(R (R Z6872 u4 4) u68 68),Z2680,Z2680⟩⟩,⟨⟨(R u74 (R Z510 u73 73) 74),Z3827,(R u74 (R Z510 u73 73) 74),(R u74 (R Z510 u73 73) 74)⟩,⟨(R u75 Z1403 75),Z5376,(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨(R Z2158 u10 10),Z6131,(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨Z2997,Z7008,Z2997,Z2997⟩⟩,⟨⟨(R u75 Z761 75),Z4237,(R u75 Z761 75),(R u75 Z761 75)⟩,⟨(R u96 Z1559 96),Z5588,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u37 Z2310 37),Z6512,(R u37 Z2310 37),(R u37 Z2310 37)⟩,⟨Z3138,Z7398,Z3138,Z3138⟩⟩,⟨⟨Z1016,Z4900,Z1016,Z1016⟩,⟨Z1759,Z5750,Z1759,Z1759⟩,⟨(R u48 Z2461 48),(R (R Z6739 u4 4) u68 68),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3393,Z7513,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R Z294 u69 69),Z3651,(R Z7764 u119 119),(R Z294 u69 69)⟩,⟨(R (R Z1301 u73 73) u81 81),Z5258,(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨Z2002,(R (R Z5978 u4 4) u68 68),Z2002,Z2002⟩,⟨Z2789,Z6898,Z2789,Z2789⟩⟩,⟨⟨(R (R (R Z586 u4 4) u10 10) u11 11),Z3861,(R (R (R Z586 u4 4) u10 10) u11 11),(R (R (R Z586 u4 4) u10 10) u11 11)⟩,⟨(R u96 Z1440 96),Z5403,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2183,Z6316,Z2183,Z2183⟩,⟨Z3032,(R Z7078 u119 119),Z3032,Z3032⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4509,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u96 Z1603 96),Z5661,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R Z2345 u101 101),Z6576,(R Z2345 u101 101),(R Z2345 u101 101)⟩,⟨Z3190,Z7420,Z3190,Z3190⟩⟩,⟨⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z5057,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨Z1801,Z5782,Z1801,Z1801⟩,⟨(R u112 Z2483 112),(R (R Z6791 u4 4) u68 68),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3460,Z7550,Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z346,Z3701,(R Z7829 u119 119),Z346⟩,⟨Z1338,Z5291,Z1338,Z1338⟩,⟨(R u48 Z2047 48),(R (R Z6018 u4 4) u68 68),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u118 Z2879 118),Z6953,(R u118 Z2879 118),(R u118 Z2879 118)⟩⟩,⟨⟨(R Z644 u9 9),Z3880,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R Z1490 u21 21),Z5507,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨Z2229,Z6361,Z2229,Z2229⟩,⟨Z3054,Z7098,Z3054,Z3054⟩⟩,⟨⟨Z927,Z4673,Z927,Z927⟩,⟨(R u96 Z1645 96),Z5699,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2377 112),Z6648,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7451,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R u118 (R u85 Z1131 85) 118),Z5077,(R u118 (R u85 Z1131 85) 118),(R u118 (R u85 Z1131 85) 118)⟩,⟨Z1846,Z5828,Z1846,Z1846⟩,⟨(R u118 (R u113 Z2553 113) 118),(R (R (R Z6814 u4 4) u68 68) u119 119),(R u118 (R u113 Z2553 113) 118),(R u118 (R u113 Z2553 113) 118)⟩,⟨Z3508,Z7591,Z3508,Z3508⟩⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3561,Z7691,(R u74 (R u65 Z70 65) 74)⟩,⟨(R u32 Z1210 32),Z5145,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u37 (R Z1893 u33 33) 37),Z5860,(R u37 (R Z1893 u33 33) 37),(R u37 (R Z1893 u33 33) 37)⟩,⟨(R (R Z2652 u50 50) u51 51),(R (R Z6850 u4 4) u68 68),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨(R u74 Z498 74),Z3771,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨Z1388,Z5358,Z1388,Z1388⟩,⟨Z2115,Z6079,Z2115,Z2115⟩,⟨(R (R Z2971 u50 50) u57 57),Z6992,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨(R u74 Z704 74),Z4152,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u32 Z1531 32),Z5565,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2275 112),Z6424,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3113,Z7143,Z3113,Z3113⟩⟩,⟨⟨Z981,Z4774,Z981,Z981⟩,⟨Z1727,Z5733,Z1727,Z1727⟩,⟨(R u112 Z2429 112),(R (R Z6722 u4 4) u68 68),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3331,Z7486,Z3331,Z3331⟩⟩⟩,⟨⟨⟨Z261,Z3619,(R Z7737 u119 119),Z261⟩,⟨(R u96 Z1247 96),Z5197,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R Z1972 u101 101),(R (R Z5954 u4 4) u68 68),(R Z1972 u101 101),(R Z1972 u101 101)⟩,⟨(R u118 Z2771 118),(R (R (R Z6880 u4 4) u68 68) u119 119),(R u118 Z2771 118),(R u118 Z2771 118)⟩⟩,⟨⟨(R u75 Z546 75),Z3831,(R u75 Z546 75),(R u75 Z546 75)⟩,⟨Z1408,Z5383,Z1408,Z1408⟩,⟨Z2165,Z6141,Z2165,Z2165⟩,⟨Z3006,Z7020,Z3006,Z3006⟩⟩,⟨⟨(R u75 Z767 75),Z4333,(R u75 Z767 75),(R u75 Z767 75)⟩,⟨(R u32 Z1575 32),Z5616,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2314,Z6532,Z2314,Z2314⟩,⟨(R Z3152 u117 117),Z7404,(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨Z1024,Z4910,Z1024,Z1024⟩,⟨Z1763,Z5758,Z1763,Z1763⟩,⟨(R u48 Z2468 48),(R (R Z6745 u4 4) u68 68),(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3399,Z7520,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3661,(R Z7778 u119 119),(R Z298 u69 69)⟩,⟨(R (R Z1306 u73 73) u81 81),Z5264,(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,⟨(R Z2025 u101 101),(R (R Z5990 u4 4) u68 68),(R Z2025 u101 101),(R Z2025 u101 101)⟩,⟨Z2797,Z6933,Z2797,Z2797⟩⟩,⟨⟨(R u75 (R u74 Z594 74) 75),Z3867,(R u75 (R u74 Z594 74) 75),(R u75 (R u74 Z594 74) 75)⟩,⟨(R u96 Z1450 96),Z5408,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2200,Z6327,Z2200,Z2200⟩,⟨Z3041,Z7082,Z3041,Z3041⟩⟩,⟨⟨Z897,Z4572,Z897,Z897⟩,⟨(R u96 Z1607 96),Z5681,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2349 48),Z6592,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3222,Z7435,Z3222,Z3222⟩⟩,⟨⟨Z1107,Z5061,Z1107,Z1107⟩,⟨Z1812,Z5787,Z1812,Z1812⟩,⟨(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57),(R (R Z6796 u4 4) u68 68),(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57)⟩,⟨Z3467,(R Z7562 u119 119),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R Z350 u69 69),Z3708,(R Z7849 u119 119),(R Z350 u69 69)⟩,⟨Z1342,Z5303,Z1342,Z1342⟩,⟨(R u112 Z2061 112),(R (R Z6026 u4 4) u68 68),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u113 Z2927 113),Z6958,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z660,Z3954,Z660,Z660⟩,⟨(R u85 Z1501 85),Z5522,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨(R u75 Z2234 75),Z6368,(R u75 Z2234 75),(R u75 Z2234 75)⟩,⟨Z3078,Z7104,Z3078,Z3078⟩⟩,⟨⟨(R Z932 u81 81),Z4696,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R u96 Z1649 96),Z5703,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2387 112),Z6663,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7457 u119 119),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z1154,Z5092,Z1154,Z1154⟩,⟨Z1856,Z5832,Z1856,Z1856⟩,⟨(R u113 Z2557 113),(R (R Z6829 u4 4) u68 68),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3527,Z7596,Z3527,Z3527⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36752 ok36752)
