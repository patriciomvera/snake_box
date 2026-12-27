import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1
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
private def s39915 : Store4 := (node (node (node (node (node (node (lf 2113542) (lf 3162371) (lf 135250937036836) (lf 2113542)) (node (lf 1319065) (lf 8855121781696298680336) (lf 1319065) (lf 1319065)) (node (lf 12819325103) (lf 9372026952319524274228) (lf 12819325103) (lf 12819325103)) (node (lf 6241869909) (lf 13557309514) (lf 6241869909) (lf 6241869909))) (node (node (lf 86321394720907) (lf 3424553) (lf 16509747308) (lf 86321394720907)) (node (lf 102815948431499) (lf 6420178589958019465240) (lf 102815948431499) (lf 102815948431499)) (node (lf 119310502109321) (lf 10805641224) (lf 119310502109321) (lf 119310502109321)) (node (lf 2105553) (lf 7453367386077380771848) (lf 2105553) (lf 2105553))) (node (node (lf 114908697059469) (lf 3391835) (lf 114908697059469) (lf 114908697059469)) (node (lf 7583703057) (lf 7822194192156302082076) (lf 7583703057) (lf 7583703057)) (node (lf 7583965257) (lf 1125988427059118094) (lf 7583965257) (lf 7583965257)) (node (lf 1974481) (lf 882783596853755918) (lf 1974481) (lf 1974481))) (node (node (lf 120407194837147) (lf 878287699444989976) (lf 120407194837147) (lf 120407194837147)) (node (lf 8120639513) (lf 9297996769550045495326) (lf 8120639513) (lf 8120639513)) (node (lf 135804653068439) (lf 765702107411333156) (lf 135804653068439) (lf 135804653068439)) (node (lf 13872528070710125068344) (lf 13153894420) (lf 13872528070710125068344) (lf 13872528070710125068344)))) (node (node (node (lf 2617368583) (lf 3178761) (lf 115459861659686) (lf 2617368583)) (node (lf 1026919682362613892) (lf 6641539514444890226704) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 466977) (lf 8043735281518988918842) (lf 466977) (lf 466977)) (node (lf 14832803997) (lf 16778535034) (lf 14832803997) (lf 14832803997))) (node (node (lf 6346382602072256233604) (lf 3424565) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 59926403915789) (lf 6641602569237720039448) (lf 59926403915789) (lf 59926403915789)) (node (lf 8043708269824413548682) (lf 738678858970333196) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 974887) (lf 738667307118788620) (lf 974887) (lf 974887))) (node (node (lf 1243039678521868309) (lf 3408241) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 12483739828) (lf 8043618171436002656284) (lf 12483739828) (lf 12483739828)) (node (lf 185823237144659) (lf 115454224113684) (lf 185823237144659) (lf 185823237144659)) (node (lf 66528305913909) (lf 747675610717143054) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 51129237069845) (lf 954870333855924252) (lf 51129237069845) (lf 51129237069845)) (node (lf 67623924883483) (lf 9372080983420424912926) (lf 67623924883483) (lf 67623924883483)) (node (lf 5973286937) (lf 1125990077601628196) (lf 5973286937) (lf 5973286937)) (node (lf 139105067032763) (lf 90170020102166) (lf 139105067032763) (lf 139105067032763)))) (node (node (node (lf 92919001325701) (lf 3227925) (lf 11409391658) (lf 92919001325701)) (node (lf 1384489) (lf 7527046280379342618640) (lf 1384489) (lf 1384489)) (node (lf 2105521) (lf 9298276018015710412876) (lf 2105521) (lf 2105521)) (node (lf 17114587355) (lf 134148204101665) (lf 17114587355) (lf 17114587355))) (node (node (lf 9961448981879765196806) (lf 3375433) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 1433647) (lf 7527109335172172431384) (lf 1433647) (lf 1433647)) (node (lf 114912724082885) (lf 76973061971980) (lf 114912724082885) (lf 114912724082885)) (node (lf 1925323) (lf 6272631652368769122316) (lf 1925323) (lf 1925323))) (node (node (lf 118209782161559) (lf 3449251) (lf 118209782161559) (lf 118209782161559)) (node (lf 134702591025317) (lf 9372026939125384740892) (lf 134702591025317) (lf 134702591025317)) (node (lf 64327672045589) (lf 88520753250326) (lf 64327672045589) (lf 64327672045589)) (node (lf 134705544077493) (lf 137448483930126) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 17044242358287) (lf 963877534318641198) (lf 17044242358287) (lf 17044242358287)) (node (lf 16845856939) (lf 9371765739143089799212) (lf 16845856939) (lf 16845856939)) (node (lf 52232909905995) (lf 1157559255793827878) (lf 52232909905995) (lf 52232909905995)) (node (lf 68727329366077) (lf 7748371185964799000602) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 10403045515) (lf 3375389) (lf 135253084520516) (lf 10403045515)) (node (lf 11879653541) (lf 8043699229632225706000) (lf 11879653541) (lf 11879653541)) (node (lf 117111747289221) (lf 88520216551438) (lf 117111747289221) (lf 117111747289221)) (node (lf 1056857) (lf 909801896485748744) (lf 1056857) (lf 1056857))) (node (node (lf 927837191354318991) (lf 3490127) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 12819226795) (lf 6641539521041959993372) (lf 12819226795) (lf 12819226795)) (node (lf 12322848423588720623630) (lf 1157516373229092878) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 17114734799) (lf 9224137725765430362124) (lf 17114734799) (lf 17114734799))) (node (node (lf 119309428007049) (lf 3506557) (lf 119309428007049) (lf 119309428007049)) (node (lf 12282290327) (lf 7822203200455068467230) (lf 12282290327) (lf 12282290327)) (node (lf 1098999269854716100) (lf 10335821850) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 140204444672215) (lf 882795691481792532) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 122608365592731) (lf 1117009268907638868) (lf 122608365592731) (lf 122608365592731)) (node (lf 12685058221) (lf 9372080991117006307372) (lf 12685058221) (lf 12685058221)) (node (lf 122610245066955) (lf 1157562554597195818) (lf 122610245066955) (lf 122610245066955)) (node (lf 17114816735) (lf 137449289236506) (lf 17114816735) (lf 17114816735))))) (node (node (node (node (lf 13020250244) (lf 3252619) (lf 9224281854147646013476) (lf 13020250244)) (node (lf 160531650773029) (lf 6420169578360718196752) (lf 160531650773029) (lf 160531650773029)) (node (lf 12819292319) (lf 9371864823832450269238) (lf 12819292319) (lf 12819292319)) (node (lf 6241820749) (lf 14094180434) (lf 6241820749) (lf 6241820749))) (node (node (lf 112710479093899) (lf 3162411) (lf 137455463252086) (lf 112710479093899)) (node (lf 1053937981860438154) (lf 7526983234382605828120) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 972891882211803272) (lf 88519813726216) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 1990885) (lf 115457848393736) (lf 1990885) (lf 1990885))) (node (node (lf 97316510998665) (lf 3408225) (lf 97316510998665) (lf 97316510998665)) (node (lf 16174686383) (lf 6715398554930970476572) (lf 16174686383) (lf 16174686383)) (node (lf 14027448521) (lf 141297579147284) (lf 14027448521) (lf 14027448521)) (node (lf 16846332147) (lf 1098956382188765198) (lf 16846332147) (lf 16846332147))) (node (node (lf 102815008776331) (lf 878297595049787416) (lf 102815008776331) (lf 102815008776331)) (node (lf 16711622839) (lf 7822338308443889827870) (lf 16711622839) (lf 16711622839)) (node (lf 1108004270019068054) (lf 1157532867380150308) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 16712114361) (lf 14093533204) (lf 16712114361) (lf 16712114361)))) (node (node (node (lf 22541129293831) (lf 3293453) (lf 137450094542886) (lf 22541129293831)) (node (lf 3154452519) (lf 7600770206279531741200) (lf 3154452519) (lf 3154452519)) (node (lf 1564857) (lf 9298140900131284402234) (lf 1564857) (lf 1564857)) (node (lf 6376087639) (lf 111057922768929) (lf 6376087639) (lf 6376087639))) (node (node (lf 7527046286980775231620) (lf 3375425) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 97318390292621) (lf 7822194189957278826520) (lf 97318390292621) (lf 97318390292621)) (node (lf 1679437) (lf 765700456734605324) (lf 1679437) (lf 1679437)) (node (lf 15369576617) (lf 945832893064839180) (lf 15369576617) (lf 15369576617))) (node (node (lf 17044108140551) (lf 3506545) (lf 17044108140551) (lf 17044108140551)) (node (lf 16241868982) (lf 9371783744745506291740) (lf 16241868982) (lf 16241868982)) (node (lf 8929206034056162730178) (lf 134148203487252) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 1675405039931916340) (lf 7453250295785603809294) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 85837127663781805736280076) (lf 878304192522305566) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12685107355) (lf 8043618178033072422952) (lf 12685107355) (lf 12685107355)) (node (lf 16711885015) (lf 882796790993436705) (lf 16711885015) (lf 16711885015)) (node (lf 138004481663163) (lf 93468555034646) (lf 138004481663163) (lf 138004481663163)))) (node (node (node (lf 110511187435657) (lf 3211543) (lf 7748542331546732412970) (lf 110511187435657)) (node (lf 10920724719606218145800) (lf 8043555114444149587984) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 1663171) (lf 9372081009808703979598) (lf 1663171) (lf 1663171)) (node (lf 14967038111) (lf 137449758998636) (lf 14967038111) (lf 14967038111))) (node (node (lf 96216999387275) (lf 3539273) (lf 96216999387275) (lf 96216999387275)) (node (lf 11142112670088899674126) (lf 7822338305145354944536) (lf 11142112670088899674126) (lf 11142112670088899674126)) (node (lf 121509793849485) (lf 1098966829160628236) (lf 121509793849485) (lf 121509793849485)) (node (lf 15772246187) (lf 738667311950757900) (lf 15772246187) (lf 15772246187))) (node (node (lf 117659959230615) (lf 3162491) (lf 117659959230615) (lf 117659959230615)) (node (lf 65424767508503) (lf 6420241643651337650206) (lf 65424767508503) (lf 65424767508503)) (node (lf 119311307530437) (lf 1125988427595989014) (lf 119311307530437) (lf 119311307530437)) (node (lf 9150688575524852891828) (lf 945833994321805326) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 52228882915343) (lf 963877534855512118) (lf 52228882915343) (lf 52228882915343)) (node (lf 4094124085) (lf 8043699245025388494892) (lf 4094124085) (lf 4094124085)) (node (lf 67626072694859) (lf 882798996258062378) (lf 67626072694859) (lf 67626072694859)) (node (lf 139105067245757) (lf 7453232287984164061210) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 13624369291) (lf 3359007) (lf 9002920942854914785348) (lf 13624369291)) (node (lf 11879653513) (lf 9371864802941729341456) (lf 11879653513) (lf 11879653513)) (node (lf 8412634141899923931268) (lf 17247862817) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1827037) (lf 82472499068936) (lf 1827037) (lf 1827037))) (node (node (lf 26939175854093) (lf 3227987) (lf 26939175854093) (lf 26939175854093)) (node (lf 11745419407) (lf 7600770212876601507868) (lf 11745419407) (lf 11745419407)) (node (lf 14966972619) (lf 9529729038) (lf 14966972619) (lf 14966972619)) (node (lf 15772278959) (lf 882782500026875916) (lf 15772278959) (lf 15772278959))) (node (node (lf 972878685320454280) (lf 3441023) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 135802505322663) (lf 8043591150937750011934) (lf 135802505322663) (lf 135802505322663)) (node (lf 52232641470487) (lf 1157536165243994138) (lf 52232641470487) (lf 52232641470487)) (node (lf 135805995245751) (lf 1125990074983677972) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 7010483411371519295630) (lf 1144052856904466556) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 16980091053) (lf 9297996778346138517550) (lf 16980091053) (lf 16980091053)) (node (lf 122610245001371) (lf 17248583748) (lf 122610245001371) (lf 122610245001371)) (node (lf 140204310257855) (lf 93469494558756) (lf 140204310257855) (lf 140204310257855))))) (node (node (node (node (lf 11074117765) (lf 3326211) (lf 1125990074984267812) (lf 11074117765)) (node (lf 125905692598437) (lf 7600761199080276983824) (lf 125905692598437) (lf 125905692598437)) (node (lf 17114325151) (lf 9372080996614564446262) (lf 17114325151) (lf 17114325151)) (node (lf 6241755165) (lf 1319020) (lf 6241755165) (lf 6241755165))) (node (node (lf 112709673787525) (lf 3326251) (lf 112709673787525) (lf 112709673787525)) (node (lf 26941055131685) (lf 8043492068447412797464) (lf 26941055131685) (lf 26941055131685)) (node (lf 181425459003467) (lf 725157614727577612) (lf 181425459003467) (lf 181425459003467)) (node (lf 1990851) (lf 137448081276936) (lf 1990851) (lf 1990851))) (node (node (lf 7674638256168252850316) (lf 3514795) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 11879653521) (lf 8043564128240474112028) (lf 11879653521) (lf 11879653521)) (node (lf 16174948557) (lf 107756703195156) (lf 16174948557) (lf 16174948557)) (node (lf 16577880275) (lf 6272586617472006963214) (lf 16577880275) (lf 16577880275))) (node (node (lf 837756402579759242) (lf 927848735823216664) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 12416524441) (lf 7896161313535881281566) (lf 12416524441) (lf 12416524441)) (node (lf 5973401685) (lf 17248321572) (lf 5973401685) (lf 5973401685)) (node (lf 69827377979451) (lf 16778215444) (lf 69827377979451) (lf 69827377979451)))) (node (node (node (lf 40134926016521) (lf 3260687) (lf 9002956955159259398182) (lf 40134926016521)) (node (lf 3154436103) (lf 8855148803294062952464) (lf 3154436103) (lf 3154436103)) (node (lf 1548473) (lf 9298077857433082495048) (lf 1548473) (lf 1548473)) (node (lf 6376054863) (lf 1126010968322555978) (lf 6376054863) (lf 6376054863))) (node (node (lf 43431850270727) (lf 3506497) (lf 43431850270727) (lf 43431850270727)) (node (lf 97318390243469) (lf 9297933715856727310360) (lf 97318390243469) (lf 97318390243469)) (node (lf 42336231399437) (lf 1157532865769537548) (lf 42336231399437) (lf 42336231399437)) (node (lf 16711753897) (lf 6124994649384040972300) (lf 16711753897) (lf 16711753897))) (node (node (lf 47832447000599) (lf 3277173) (lf 47832447000599) (lf 47832447000599)) (node (lf 11363716799950966136868) (lf 9371864809538799108124) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 1089990970954113218) (lf 738672804677034006) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 139104664576181) (lf 7453367389375915655182) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 121508719730843) (lf 963877533244899358) (lf 121508719730843) (lf 121508719730843)) (node (lf 138001394393243) (lf 9298077839840896450600) (lf 138001394393243) (lf 138001394393243)) (node (lf 14564368537) (lf 11141390374) (lf 14564368537) (lf 14564368537)) (node (lf 9298289549712696230074) (lf 111060741341206) (lf 9298289549712696230074) (lf 9298289549712696230074)))) (node (node (node (lf 900803498022609028) (lf 3473689) (lf 945849387484594218) (lf 900803498022609028)) (node (lf 92919941079177) (lf 7527091316375616405520) (lf 92919941079177) (lf 92919941079177)) (node (lf 1459212463857270853) (lf 9372081014206750490710) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 778333) (lf 76974940848136) (lf 778333) (lf 778333))) (node (node (lf 113811198713999) (lf 3293515) (lf 113811198713999) (lf 113811198713999)) (node (lf 11879702699) (lf 9371864807339775852568) (lf 11879702699) (lf 11879702699)) (node (lf 8117504253868195217548) (lf 1157562552583929868) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 68726792233005) (lf 91268860657676) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 13745439023113) (lf 3277179) (lf 13745439023113) (lf 13745439023113)) (node (lf 12416639143) (lf 7822194193255813709854) (lf 12416639143) (lf 12416639143)) (node (lf 134704470319301) (lf 747686059164614682) (lf 134704470319301) (lf 134704470319301)) (node (lf 8523817079) (lf 1125977980356362254) (lf 8523817079) (lf 8523817079))) (node (node (lf 86441664234464075638292494) (lf 963880284506996808) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 8389107765) (lf 9371864818334892130348) (lf 8389107765) (lf 8389107765)) (node (lf 104576584825608357357961290) (lf 17248370730) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1153060609606779068) (lf 765696606296424474) (lf 1153060609606779068) (lf 1153060609606779068)))) (node (node (node (lf 24740957921293) (lf 3195173) (lf 134153975529546) (lf 24740957921293)) (node (lf 1342104577880981547) (lf 6346382606463792283672) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 44535120437257) (lf 725157614459142152) (lf 44535120437257) (lf 44535120437257)) (node (lf 1826977) (lf 9224110701968642834440) (lf 1826977) (lf 1826977))) (node (node (lf 44533509398537) (lf 3391829) (lf 44533509398537) (lf 44533509398537)) (node (lf 3288719401) (lf 8855148809891132719132) (lf 3288719401) (lf 3288719401)) (node (lf 999913480378728590) (lf 909815644944941070) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 131957100495022) (lf 134149814779916) (lf 131957100495022) (lf 131957100495022))) (node (node (lf 50031738724379) (lf 878285499884830736) (lf 50031738724379) (lf 50031738724379)) (node (lf 1515577) (lf 7379535385880762466334) (lf 1515577) (lf 1515577)) (node (lf 103367511432038939215151126) (lf 88521021685786) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1117028513516011702) (lf 945847186716147732) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 8191210140627843072142) (lf 6346364587667236257808) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 4228341791) (lf 9372026949020989390894) (lf 4228341791) (lf 4228341791)) (node (lf 138003407855771) (lf 107759387836449) (lf 138003407855771) (lf 138003407855771)) (node (lf 1056895) (lf 107763145932836) (lf 1056895) (lf 1056895))))) (node (node (node (node (lf 1006706695) (lf 3482023) (lf 107763280150566) (lf 1006706695)) (node (lf 125906229436549) (lf 9371648630159615164432) (lf 125906229436549) (lf 125906229436549)) (node (lf 499769) (lf 9298077849736501100602) (lf 499769) (lf 499769)) (node (lf 16980353243) (lf 17248977012) (lf 16980353243) (lf 16980353243))) (node (node (lf 95118293049477) (lf 3506477) (lf 95118293049477) (lf 95118293049477)) (node (lf 59926403964965) (lf 9371657641756916432920) (lf 59926403964965) (lf 59926403964965)) (node (lf 129207314784459) (lf 693631310643806220) (lf 129207314784459) (lf 129207314784459)) (node (lf 1876133) (lf 5682236762817187397644) (lf 1876133) (lf 1876133))) (node (node (lf 46731190542357) (lf 3309933) (lf 46731190542357) (lf 46731190542357)) (node (lf 12550856885) (lf 7527109337371195686940) (lf 12550856885) (lf 12550856885)) (node (lf 16174948497) (lf 1318932) (lf 16174948497) (lf 16174948497)) (node (lf 1990867) (lf 7748371179367729233934) (lf 1990867) (lf 1990867))) (node (node (lf 981886983952621706) (lf 1135014318682636312) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 67624059232299) (lf 9150566932148176764958) (lf 67624059232299) (lf 67624059232299)) (node (lf 5973385289) (lf 90170758889508) (lf 5973385289) (lf 5973385289)) (node (lf 1702429936701104186) (lf 1126015363751493652) (lf 1702429936701104186) (lf 1702429936701104186)))) (node (node (node (lf 9740205152083657170950) (lf 3457297) (lf 882798992701292586) (lf 9740205152083657170950)) (node (lf 100067236446375) (lf 7822176171160722800656) (lf 100067236446375) (lf 100067236446375)) (node (lf 1515697) (lf 8855419052257054507084) (lf 1515697) (lf 1515697)) (node (lf 6375989279) (lf 1098993765584617505) (lf 6375989279) (lf 6375989279))) (node (node (lf 25840603750407) (lf 3227973) (lf 25840603750407) (lf 25840603750407)) (node (lf 792728653582860428) (lf 7822203197156533583896) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 59928551661581) (lf 1157536164304470028) (lf 59928551661581) (lf 59928551661581)) (node (lf 136354744303784) (lf 7748308127873434304524) (lf 136354744303784) (lf 136354744303784))) (node (node (lf 10256777044238889312262) (lf 3277175) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 16443187381) (lf 8855419025868775440412) (lf 16443187381) (lf 16443187381)) (node (lf 46734814781461) (lf 882794047717539862) (lf 46734814781461) (lf 46734814781461)) (node (lf 136905641074869) (lf 115458251046926) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 990895282853224602) (lf 918841537910636588) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 105015911211163) (lf 7527055302971760164908) (lf 105015911211163) (lf 105015911211163)) (node (lf 1794139) (lf 909818394999078950) (lf 1794139) (lf 1794139)) (node (lf 68727732084829) (lf 135249997512726) (lf 68727732084829) (lf 68727732084829)))) (node (node (node (lf 9597722763) (lf 3244315) (lf 111063828348996) (lf 9597722763)) (node (lf 101716168335497) (lf 7822320286348798918672) (lf 101716168335497) (lf 101716168335497)) (node (lf 117111747322053) (lf 9372063014101892137072) (lf 117111747322053) (lf 117111747322053)) (node (lf 761945) (lf 78074452492296) (lf 761945) (lf 761945))) (node (node (lf 113811198828687) (lf 3490125) (lf 113811198828687) (lf 113811198828687)) (node (lf 105015105904807) (lf 9372080980121890029592) (lf 105015105904807) (lf 105015105904807)) (node (lf 990906280989720716) (lf 725164211931660302) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 1639378441399271468) (lf 7453250294686092181516) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 84628054252200188107210760) (lf 3391869) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 135802102669479) (lf 9297933719155262193694) (lf 135802102669479) (lf 135802102669479)) (node (lf 990910679573217476) (lf 882790193923629082) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 8523800663) (lf 10334978068) (lf 8523800663) (lf 8523800663))) (node (node (lf 87421577519247) (lf 963883583041880142) (lf 87421577519247) (lf 87421577519247)) (node (lf 12685107381) (lf 9298140892434703007788) (lf 12685107381) (lf 12685107381)) (node (lf 138003542139091) (lf 93469293772842) (lf 138003542139091) (lf 138003542139091)) (node (lf 115457138711704186634616894) (lf 115459056353306) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 1206988891270283277) (lf 3326245) (lf 134154512400466) (lf 1206988891270283277)) (node (lf 163831125229611) (lf 7600761203478323494936) (lf 163831125229611) (lf 163831125229611)) (node (lf 12101460473106039078920) (lf 765700456466169864) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 1810593) (lf 93467615510536) (lf 1810593) (lf 1810593))) (node (node (lf 82209907429036952849072136) (lf 3424599) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 3288702993) (lf 6862945485923151052828) (lf 3288702993) (lf 3288702993)) (node (lf 5436465169) (lf 141296774512654) (lf 5436465169) (lf 5436465169)) (node (lf 1657395039200706640) (lf 9224281840953506480140) (lf 1657395039200706640) (lf 1657395039200706640))) (node (node (lf 1270064576834273307) (lf 878297594512916496) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 3825639449) (lf 7896044219945569435678) (lf 3825639449) (lf 3825639449)) (node (lf 135804250415255) (lf 1125988427864424474) (lf 135804250415255) (lf 135804250415255)) (node (lf 66528440393817) (lf 909820588183601172) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 270361) (lf 7526956208386795044880) (lf 270361) (lf 270361)) (node (lf 4228243487) (lf 9371864822732938641460) (lf 4228243487) (lf 4228243487)) (node (lf 9224371956933029675162) (lf 1157559257807093828) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2105599) (lf 111061680865316) (lf 2105599) (lf 2105599)))))) (node (node (node (node (node (lf 1138821) (lf 3187075) (lf 137449960325156) (lf 1138821)) (node (lf 1319057) (lf 9297843639466133225488) (lf 1319057) (lf 1319057)) (node (lf 12819325087) (lf 9372080995515052818484) (lf 12819325087) (lf 12819325087)) (node (lf 6241869901) (lf 13557047370) (lf 6241869901) (lf 6241869901))) (node (node (lf 95117487743115) (lf 3457321) (lf 16778215532) (lf 95117487743115)) (node (lf 129205167038635) (lf 6641539518842936737816) (lf 129205167038635) (lf 129205167038635)) (node (lf 13490495625) (lf 909815644542287880) (lf 13490495625) (lf 13490495625)) (node (lf 1712289) (lf 7748515291257270468616) (lf 1712289) (lf 1712289))) (node (node (lf 97316511015049) (lf 3490139) (lf 97316511015049) (lf 97316511015049)) (node (lf 11879702701) (lf 8043555121041219354652) (lf 11879702701) (lf 11879702701)) (node (lf 5436416017) (lf 1157562552718147598) (lf 5436416017) (lf 5436416017)) (node (lf 1974449) (lf 9529622542) (lf 1974449) (lf 1974449))) (node (node (lf 102814874558603) (lf 878288798956634136) (lf 102814874558603) (lf 102814874558603)) (node (lf 12416639157) (lf 9371783745845017919518) (lf 12416639157) (lf 12416639157)) (node (lf 1108007568621101266) (lf 1157518573728776228) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 16712130805) (lf 945863679390810132) (lf 16712130805) (lf 16712130805)))) (node (node (node (lf 2617434119) (lf 3211529) (lf 11140956198) (lf 2617434119)) (node (lf 1026919682631049348) (lf 6862900443329807499280) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 401441) (lf 8043744288718243676218) (lf 401441) (lf 401441)) (node (lf 16980353229) (lf 17249026170) (lf 16980353229) (lf 16980353229))) (node (node (lf 7526974222789667537028) (lf 3359031) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 59927477723149) (lf 7379472332187444281368) (lf 59927477723149) (lf 59927477723149)) (node (lf 8634004080183119200394) (lf 1157515273583230988) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16175112393) (lf 765688905285664780) (lf 16175112393) (lf 16175112393))) (node (node (lf 1243039680132481045) (lf 3441009) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 133053390700724) (lf 8855274910680699322396) (lf 133053390700724) (lf 133053390700724)) (node (lf 185823505580115) (lf 115459526115348) (lf 185823505580115) (lf 185823505580115)) (node (lf 68727329169461) (lf 9002758783581515202574) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 33537051025421) (lf 981891931620196380) (lf 33537051025421) (lf 33537051025421)) (node (lf 11585104751533025091626) (lf 7822239234749645635624) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 8120901657) (lf 1157562554194542628) (lf 8120901657) (lf 8120901657)) (node (lf 140204578791611) (lf 6272640665065582018582) (lf 140204578791611) (lf 140204578791611)))) (node (node (node (lf 110511187370117) (lf 3277077) (lf 134151828045866) (lf 110511187370117)) (node (lf 31338833174565) (lf 7600833256674315042832) (lf 31338833174565) (lf 31338833174565)) (node (lf 2105505) (lf 9372062994310682837068) (lf 2105505) (lf 2105505)) (node (lf 14967070879) (lf 134151224066156) (lf 14967070879) (lf 14967070879))) (node (node (lf 9961593105863934074886) (lf 3424585) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 26941189349391) (lf 7822257240352062128152) (lf 26941189349391) (lf 26941189349391)) (node (lf 114912724082829) (lf 88520082161676) (lf 114912724082829) (lf 114912724082829)) (node (lf 1925291) (lf 7231862344203410636812) (lf 1925291) (lf 1925291))) (node (node (lf 118209782210711) (lf 3473785) (lf 118209782210711) (lf 118209782210711)) (node (lf 134702859460773) (lf 9372080982320913285148) (lf 134702859460773) (lf 134702859460773)) (node (lf 64327135043605) (lf 141297311383574) (lf 64327135043605) (lf 64327135043605)) (node (lf 9298276040563618513108) (lf 7748542316153569624078) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 34636696870935) (lf 981891932828155950) (lf 34636696870935) (lf 34636696870935)) (node (lf 16845856923) (lf 7527109346167288709164) (lf 16845856923) (lf 16845856923)) (node (lf 52232909905947) (lf 1157560355305472038) (lf 52232909905947) (lf 52232909905947)) (node (lf 114852675792889672658288700) (lf 9224110711864247484442) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 11476787339) (lf 3391773) (lf 137452107808836) (lf 11476787339)) (node (lf 101716168319113) (lf 8855355968876922372112) (lf 101716168319113) (lf 101716168319113)) (node (lf 125908377182341) (lf 93469293944874) (lf 125908377182341) (lf 125908377182341)) (node (lf 729121) (lf 945830694041583624) (lf 729121) (lf 729121))) (node (node (lf 927837191354310794) (lf 3539279) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 11745452175) (lf 6862900449926877265948) (lf 11745452175) (lf 11745452175)) (node (lf 1504253957957607438) (lf 765700456868823054) (lf 1504253957957607438) (lf 1504253957957607438)) (node (lf 17114734767) (lf 107761535320076) (lf 17114734767) (lf 17114734767))) (node (node (lf 828750302635278472) (lf 3539325) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 16577388711) (lf 8043564129339985739806) (lf 16577388711) (lf 16577388711)) (node (lf 1761367) (lf 17248239642) (lf 1761367) (lf 1761367)) (node (lf 140204444672183) (lf 11006148628) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 105014031999119) (lf 1135023667417153620) (lf 105014031999119) (lf 105014031999119)) (node (lf 12685058205) (lf 8043600166933097791534) (lf 12685058205) (lf 12685058205)) (node (lf 138003676356819) (lf 13153894433) (lf 138003676356819) (lf 138003676356819)) (node (lf 17114816703) (lf 1107970178648211482) (lf 17114816703) (lf 17114816703))))) (node (node (node (node (lf 9463472261) (lf 3260675) (lf 945846088949710884) (lf 9463472261)) (node (lf 160532187643941) (lf 6715317483540607893520) (lf 160532187643941) (lf 160532187643941)) (node (lf 17114325175) (lf 9371900852629469298742) (lf 17114325175) (lf 17114325175)) (node (lf 8389369941) (lf 14093918290) (lf 8389369941) (lf 8389369941))) (node (node (lf 112711552835723) (lf 3244331) (lf 945866979670638666) (lf 112711552835723)) (node (lf 1053944578930204810) (lf 7600770210677578252312) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 1663051) (lf 141296371859464) (lf 1663051) (lf 1663051)) (node (lf 1876163) (lf 9127690248) (lf 1876163) (lf 1876163))) (node (node (lf 114908697043081) (lf 3440993) (lf 114908697043081) (lf 114908697043081)) (node (lf 11879686313) (lf 6862972507520915324956) (lf 11879686313) (lf 11879686313)) (node (lf 16174948559) (lf 90170758299668) (lf 16174948559) (lf 16174948559)) (node (lf 16443662547) (lf 82472901722126) (lf 16443662547) (lf 16443662547))) (node (node (lf 120407194820747) (lf 878300893584719896) (lf 120407194820747) (lf 120407194820747)) (node (lf 12416622761) (lf 8043699237328807100446) (lf 12416622761) (lf 12416622761)) (node (lf 1108007568621101206) (lf 11006148641) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 9445854497302812229816) (lf 884756) (lf 9445854497302812229816) (lf 9445854497302812229816)))) (node (node (node (lf 40133315338247) (lf 3326221) (lf 7748542329347709157414) (lf 40133315338247)) (node (lf 3691323431) (lf 7822131135164449013776) (lf 3691323431) (lf 3691323431)) (node (lf 1564849) (lf 9371927876426256826426) (lf 1564849) (lf 1564849)) (node (lf 6376087631) (lf 111061479817290) (lf 6376087631) (lf 6376087631))) (node (node (lf 7527046286980976582788) (lf 3408193) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 103915460059301) (lf 8043555118842196099096) (lf 103915460059301) (lf 103915460059301)) (node (lf 44535388921925) (lf 1157518572118163468) (lf 44535388921925) (lf 44535388921925)) (node (lf 16712081609) (lf 76973061865484) (lf 16712081609) (lf 16712081609))) (node (node (lf 30238650343447) (lf 3539313) (lf 30238650343447) (lf 30238650343447)) (node (lf 1482805) (lf 8043681221830785957916) (lf 1482805) (lf 1482805)) (node (lf 981902380739748034) (lf 141303619682324) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 1675407238955171892) (lf 9002776797980024717326) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 85837127663781805736230924) (lf 900827138461597726) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 16845873339) (lf 7822320299542938452008) (lf 16845873339) (lf 16845873339)) (node (lf 14564384921) (lf 882796797234806822) (lf 14564384921) (lf 14564384921)) (node (lf 9372081034555501134042) (lf 765694407273168918) (lf 9372081034555501134042) (lf 9372081034555501134042)))) (node (node (node (lf 110512261177481) (lf 3277079) (lf 909820590465564714) (lf 110512261177481)) (node (lf 10920724719606218129416) (lf 9150359758868735950864) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 1728707) (lf 9372026969911710318676) (lf 1728707) (lf 1728707)) (node (lf 17114587343) (lf 141304022384748) (lf 17114587343) (lf 17114587343))) (node (node (lf 113809185431691) (lf 3162443) (lf 113809185431691) (lf 113809185431691)) (node (lf 11142112670088899641358) (lf 8043699234030272217112) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 114912724033677) (lf 1157559254048997388) (lf 114912724033677) (lf 114912724033677)) (node (lf 68727060930637) (lf 9224110704167666089996) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 963870386419859607) (lf 3187075) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 65425170161687) (lf 6862963501421172195358) (lf 65425170161687) (lf 65425170161687)) (node (lf 134704738771155) (lf 738675003700289562) (lf 134704738771155) (lf 134704738771155)) (node (lf 9298262528114529304756) (lf 9002956941965119864846) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 52231030431771) (lf 981891933365026870) (lf 52231030431771) (lf 52231030431771)) (node (lf 4094124061) (lf 8855355984270085161004) (lf 4094124061) (lf 4094124061)) (node (lf 50033349713947) (lf 1157532867782803498) (lf 50033349713947) (lf 50033349713947)) (node (lf 1153060609606975708) (lf 7748380193164053757978) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 13624500363) (lf 3408159) (lf 945863681135755332) (lf 13624500363)) (node (lf 6789194545579406164104) (lf 9372026932528314974224) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 8412670170696942895236) (lf 137449759055994) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1827033) (lf 84671522357256) (lf 1827033) (lf 1827033))) (node (node (lf 26939175854089) (lf 3277139) (lf 26939175854089) (lf 26939175854089)) (node (lf 12819226767) (lf 7822131141761518780444) (lf 12819226767) (lf 12819226767)) (node (lf 122609439694991) (lf 10805690382) (lf 122609439694991) (lf 122609439694991)) (node (lf 17114456239) (lf 111060070252556) (lf 17114456239) (lf 17114456239))) (node (node (lf 1269787) (lf 3473791) (lf 1269787) (lf 1269787)) (node (lf 135802505322647) (lf 6863008537417445982238) (lf 135802505322647) (lf 135802505322647)) (node (lf 65426781003799) (lf 945844442769276954) (lf 65426781003799) (lf 65426781003799)) (node (lf 140204310192311) (lf 765703198936973332) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 8191075032088930599054) (lf 5756068777307456864272) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 16980091037) (lf 9371783754641110941742) (lf 16980091037) (lf 16980091037)) (node (lf 138003676356763) (lf 909834881834975265) (lf 138003676356763) (lf 138003676356763)) (node (lf 17114587327) (lf 7453250307880231714852) (lf 17114587327) (lf 17114587327))))) (node (node (node (node (lf 13221601413) (lf 3350935) (lf 7231889380094826070054) (lf 13221601413)) (node (lf 99517145063557) (lf 7822122127965194256400) (lf 99517145063557) (lf 99517145063557)) (node (lf 516153) (lf 8043681238323460374586) (lf 516153) (lf 516153)) (node (lf 8389369885) (lf 1056876) (lf 8389369885) (lf 8389369885))) (node (node (lf 95118293082253) (lf 3375405) (lf 95118293082253) (lf 95118293082253)) (node (lf 26941055131661) (lf 8855148807692109463576) (lf 26941055131661) (lf 26941055131661)) (node (lf 181425459019851) (lf 88520081440780) (lf 181425459019851) (lf 181425459019851)) (node (lf 133056612303042) (lf 909801898767892488) (lf 133056612303042) (lf 133056612303042))) (node (node (lf 7674638256168252850312) (lf 3539297) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 16174686377) (lf 6863008536317934354460) (lf 16174686377) (lf 16174686377)) (node (lf 14027432081) (lf 107762944606228) (lf 14027432081) (lf 14027432081)) (node (lf 2023667) (lf 84671925010446) (lf 2023667) (lf 2023667))) (node (node (lf 981871590655615114) (lf 954870333587488792) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 16711622825) (lf 8043735266125826129950) (lf 16711622825) (lf 16711622825)) (node (lf 5973401673) (lf 909817295487451172) (lf 5973401673) (lf 5973401673)) (node (lf 68727731871803) (lf 111057922768916) (lf 68727731871803) (lf 68727731871803)))) (node (node (node (lf 40134926082057) (lf 3375377) (lf 9224317884044176670758) (lf 40134926082057)) (node (lf 3691307015) (lf 9297870661063897497616) (lf 3691307015) (lf 3691307015)) (node (lf 1548465) (lf 9371864833728054919240) (lf 1548465) (lf 1548465)) (node (lf 8523604055) (lf 1157562556744679498) (lf 8523604055) (lf 8523604055))) (node (node (lf 25840603766799) (lf 3522881) (lf 25840603766799) (lf 25840603766799)) (node (lf 103915460010125) (lf 6862972505321892069400) (lf 103915460010125) (lf 103915460010125)) (node (lf 59928551710733) (lf 9395511308) (lf 59928551710733) (lf 59928551710733)) (node (lf 136355549839560) (lf 6272568601973985820684) (lf 136355549839560) (lf 136355549839560))) (node (node (lf 47832447049751) (lf 3309941) (lf 47832447049751) (lf 47832447049751)) (node (lf 11363716799950966136852) (lf 8043708243428550230044) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 1744981) (lf 1157515274254319638) (lf 1744981) (lf 1744981)) (node (lf 139104933028053) (lf 7748515294555805351950) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 121508719730829) (lf 981891931754414110) (lf 121508719730829) (lf 121508719730829)) (node (lf 12819325099) (lf 9371864816135868874792) (lf 12819325099) (lf 12819325099)) (node (lf 16711885001) (lf 11141128230) (lf 16711885001) (lf 16711885001)) (node (lf 9372076526007534436538) (lf 115458787917846) (lf 9372076526007534436538) (lf 9372076526007534436538)))) (node (node (node (lf 900812294115631236) (lf 3490073) (lf 9002956957358282653738) (lf 900812294115631236)) (node (lf 11342766245) (lf 9371765723749927010320) (lf 11342766245) (lf 11342766245)) (node (lf 178125984563269) (lf 9298239996915272777818) (lf 178125984563269) (lf 178125984563269)) (node (lf 778329) (lf 7453115184498247565320) (lf 778329) (lf 778329))) (node (node (lf 96217938911371) (lf 3342667) (lf 96217938911371) (lf 96217938911371)) (node (lf 97318524477583) (lf 7896134288639582126104) (lf 97318524477583) (lf 97318524477583)) (node (lf 936861435992506508) (lf 88520215658510) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1639378441600868428) (lf 747674511205515276) (lf 1639378441600868428) (lf 1639378441600868428))) (node (node (lf 31337759301653) (lf 3309947) (lf 31337759301653) (lf 31337759301653)) (node (lf 12416639127) (lf 7895981169550786134046) (lf 12416639127) (lf 12416639127)) (node (lf 134704738771141) (lf 1157516374034399258) (lf 134704738771141) (lf 134704738771141)) (node (lf 8121147479) (lf 10066509844) (lf 8121147479) (lf 8121147479))) (node (node (lf 86441664369572614550798358) (lf 963882483530252364) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 4094009373) (lf 7896161321232462676012) (lf 4094009373) (lf 4094009373)) (node (lf 104576584825608357357961242) (lf 909820594022334506) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1153060609204125884) (lf 9224137733462011756570) (lf 1153060609204125884) (lf 1153060609204125884)))) (node (node (node (lf 42333143965709) (lf 3227941) (lf 135253487173706) (lf 42333143965709)) (node (lf 1342104577880981547) (lf 6420169582758764707864) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 48933166948361) (lf 88519813005320) (lf 48933166948361) (lf 48933166948361)) (node (lf 1810649) (lf 6272640657369000624136) (lf 1810649) (lf 1810649))) (node (node (lf 82208726765350394861289480) (lf 3424597) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 3288719377) (lf 9150296715071022415900) (lf 3288719377) (lf 3288719377)) (node (lf 5436465229) (lf 945844441963970574) (lf 5436465229) (lf 5436465229)) (node (lf 139654084542638) (lf 135249326424076) (lf 139654084542638) (lf 139654084542638))) (node (node (lf 50031738740763) (lf 878287698908119056) (lf 50031738740763) (lf 50031738740763)) (node (lf 3825655833) (lf 7527109338470707314718) (lf 3825655833) (lf 3825655833)) (node (lf 12618104422856315822102) (lf 141297579819034) (lf 12618104422856315822102) (lf 12618104422856315822102)) (node (lf 1144050661371592886) (lf 1098969576328445972) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 1318945) (lf 6420151563962208682000) (lf 1318945) (lf 1318945)) (node (lf 8523341883) (lf 9372080992216517935150) (lf 8523341883) (lf 8523341883)) (node (lf 138003407790235) (lf 107762944933956) (lf 138003407790235) (lf 138003407790235)) (node (lf 1056893) (lf 7748515306650433257508) (lf 1056893) (lf 1056893))))) (node (node (node (node (lf 1543577607) (lf 3514795) (lf 7748515307749944885286) (lf 1543577607)) (node (lf 810742502202318980) (lf 6198817656675055681552) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 499761) (lf 9371864826031473524794) (lf 499761) (lf 499761)) (node (lf 14832853149) (lf 16510099574) (lf 14832853149) (lf 14832853149))) (node (node (lf 112710479093893) (lf 3359023) (lf 112710479093893) (lf 112710479093893)) (node (lf 33538124898317) (lf 6862945483724127797272) (lf 33538124898317) (lf 33538124898317)) (node (lf 129207314800843) (lf 725164211797442572) (lf 129207314800843) (lf 129207314800843)) (node (lf 16443547845) (lf 6272532573176966791180) (lf 16443547845) (lf 16443547845))) (node (node (lf 46732801155093) (lf 3342701) (lf 46732801155093) (lf 46732801155093)) (node (lf 16308953269) (lf 7600896313666168111132) (lf 16308953269) (lf 16308953269)) (node (lf 1728595) (lf 2105364) (lf 1728595) (lf 1728595)) (node (lf 2007157) (lf 6272640660667535507470) (lf 2007157) (lf 2007157))) (node (node (lf 1286173) (lf 878288799225069596) (lf 1286173) (lf 1286173)) (node (lf 67624059232283) (lf 9298140884738121613342) (lf 67624059232283) (lf 67624059232283)) (node (lf 8120901717) (lf 141298250907684) (lf 8120901717) (lf 8120901717)) (node (lf 1702428837122097210) (lf 84672461881366) (lf 1702428837122097210) (lf 1702428837122097210)))) (node (node (node (lf 84122371432581) (lf 3490065) (lf 9002893906963499352106) (lf 84122371432581)) (node (lf 11678318759) (lf 6420241635954756255760) (lf 11678318759) (lf 11678318759)) (node (lf 1515681) (lf 9298140910026889052236) (lf 1515681) (lf 1515681)) (node (lf 8523603999) (lf 1098993768604794962) (lf 8523603999) (lf 8523603999))) (node (node (lf 43432789794823) (lf 3260741) (lf 43432789794823) (lf 43432789794823)) (node (lf 846773498580123788) (lf 6862999526919656341528) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 100344827939109294114947140) (lf 945832893064945676) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 136355549610152) (lf 6272586616372495335436) (lf 136355549610152) (lf 136355549610152))) (node (node (lf 10256777044239291965446) (lf 3375481) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 12685058213) (lf 9150566931048665137180) (lf 12685058213) (lf 12685058213)) (node (lf 64327135158293) (lf 10066599958) (lf 64327135158293) (lf 64327135158293)) (node (lf 139104664461525) (lf 9530343438) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 8117414157133615939724) (lf 981891932693938220) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 138001528610987) (lf 7822230229749414133804) (lf 138001528610987) (lf 138001528610987)) (node (lf 51133398278219) (lf 91266713174049) (lf 51133398278219) (lf 51133398278219)) (node (lf 68727732019293) (lf 137449020801046) (lf 68727732019293) (lf 68727732019293)))) (node (node (node (lf 10403029131) (lf 3277083) (lf 115461874925636) (lf 10403029131)) (node (lf 12416524455) (lf 7600977371862391160848) (lf 12416524455) (lf 12416524455)) (node (lf 112713432342661) (lf 9372081028500401651824) (lf 112713432342661) (lf 112713432342661)) (node (lf 761937) (lf 765686706262409224) (lf 761937) (lf 761937))) (node (node (lf 783713206245908618) (lf 3359055) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 96218744414351) (lf 6198817663272125448220) (lf 96218744414351) (lf 96218744414351)) (node (lf 1695823) (lf 738678859104550926) (lf 1695823) (lf 1695823)) (node (lf 17114734827) (lf 7748398199865981878284) (lf 17114734827) (lf 17114734827))) (node (node (lf 84628054252200188107194376) (lf 3416479) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12819292327) (lf 6862972508620426952734) (lf 12819292327) (lf 12819292327)) (node (lf 1098999269854716114) (lf 882794047985975322) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 7986667575) (lf 945840589646282772) (lf 7986667575) (lf 7986667575))) (node (node (lf 105014032031895) (lf 981897981551394894) (lf 105014032031895) (lf 105014032031895)) (node (lf 12685107373) (lf 9372026947921477763116) (lf 12685107373) (lf 12685107373)) (node (lf 121510733439131) (lf 141298653560874) (lf 121510733439131) (lf 121510733439131)) (node (lf 14093889002893577273406) (lf 10335649818) (lf 14093889002893577273406) (lf 14093889002893577273406)))) (node (node (node (lf 1207006483456327693) (lf 3211559) (lf 135254024044626) (lf 1207006483456327693)) (node (lf 102816082665643) (lf 8043483061248158040088) (lf 102816082665643) (lf 102816082665643)) (node (lf 14027399365) (lf 1157518571849728008) (lf 14027399365) (lf 14027399365)) (node (lf 1777873) (lf 7748398197666958622728) (lf 1777873) (lf 1777873))) (node (node (lf 82209907429036952849055752) (lf 3473751) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 7583703085) (lf 8043537106642709839900) (lf 7583703085) (lf 7583703085)) (node (lf 5436448841) (lf 1098966829294845966) (lf 5436448841) (lf 5436448841)) (node (lf 13577380161132188794928) (lf 945832894810177548) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 1270064576834289691) (lf 878304191582781456) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 8120639541) (lf 8043618172535514284062) (lf 8120639541) (lf 8120639541)) (node (lf 135804653068499) (lf 1157562553523453978) (lf 135804653068499) (lf 135804653068499)) (node (lf 66528440393785) (lf 945849385739436052) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 270353) (lf 7822104113566684741648) (lf 270353) (lf 270353)) (node (lf 8523341871) (lf 8855392017465150701620) (lf 8523341871) (lf 8523341871)) (node (lf 9224371956933029609626) (lf 1126007669787672644) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2105597) (lf 115459727441956) (lf 2105597) (lf 2105597)))))) (node (node (node (node (node (lf 1597573) (lf 3195139) (lf 7748542328248197529636) (lf 1597573)) (node (lf 1351717) (lf 5829873768000938803216) (lf 1351717) (lf 1351717)) (node (lf 17114325179) (lf 8043618185729653817398) (lf 17114325179) (lf 17114325179)) (node (lf 8389369947) (lf 17248632906) (lf 8389369947) (lf 8389369947))) (node (node (lf 112709673787531) (lf 3506473) (lf 135256305746036) (lf 112709673787531)) (node (lf 837765199746654346) (lf 6862900447727854010392) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 14027399305) (lf 945844441561317384) (lf 14027399305) (lf 14027399305)) (node (lf 9445732885817342951584) (lf 882780301003620360) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 114908697059465) (lf 3318163) (lf 114908697059465) (lf 114908697059465)) (node (lf 11879702697) (lf 9297933718055750565916) (lf 11879702697) (lf 11879702697)) (node (lf 7583965201) (lf 141297310679060) (lf 7583965201) (lf 7583965201)) (node (lf 16174948529) (lf 909805195020632078) (lf 16174948529) (lf 16174948529))) (node (node (lf 120407060603019) (lf 878294296514854936) (lf 120407060603019) (lf 120407060603019)) (node (lf 12416639145) (lf 8043681222930297585694) (lf 12416639145) (lf 12416639145)) (node (lf 999917878962176150) (lf 882795691481792545) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 16712130777) (lf 1126007667169984532) (lf 16712130777) (lf 16712130777)))) (node (node (node (lf 1122313) (lf 3178765) (lf 134151559610406) (lf 1122313)) (node (lf 1368103) (lf 7379409277394614468624) (lf 1368103) (lf 1368103)) (node (lf 96718788214909369626001440) (lf 8855419042361449857082) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14832738461) (lf 945866977925742625) (lf 14832738461) (lf 14832738461))) (node (node (lf 7527046280383705464964) (lf 3359035) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 90673421238059478307602444) (lf 7527046284777389129752) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 8634058123378647646346) (lf 747686058225090572) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16175112361) (lf 9395404812) (lf 16175112361) (lf 16175112361))) (node (node (lf 1243039680132513813) (lf 3457393) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 16241836212) (lf 9150422815860589019164) (lf 16241836212) (lf 16241836212)) (node (lf 185823505596499) (lf 10805411860) (lf 185823505596499) (lf 185823505596499)) (node (lf 1675407239156768852) (lf 9224119712466432475150) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 51129237069837) (lf 878296495940796446) (lf 51129237069837) (lf 51129237069837)) (node (lf 11585104751533025091610) (lf 8043600163634562908200) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 14564384981) (lf 765703206922960934) (lf 14564384981) (lf 14564384981)) (node (lf 140204578660539) (lf 91269531746326) (lf 140204578660539) (lf 140204578660539)))) (node (node (node (lf 110512261111941) (lf 3293461) (lf 135251339690026) (lf 110512261111941)) (node (lf 22542605918217) (lf 7822194185559232315408) (lf 22542605918217) (lf 22542605918217)) (node (lf 9445588753034933305504) (lf 9372081008709192351820) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 14967038159) (lf 141303619682412) (lf 14967038159) (lf 14967038159))) (node (node (lf 9961593105864873598982) (lf 3457353) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 34637770743847) (lf 8043618169236979400728) (lf 34637770743847) (lf 34637770743847)) (node (lf 121509793849541) (lf 141296640294924) (lf 121509793849541) (lf 121509793849541)) (node (lf 16846250187) (lf 90169349013516) (lf 16846250187) (lf 16846250187))) (node (node (lf 100066162573463) (lf 3506553) (lf 100066162573463) (lf 100066162573463)) (node (lf 1098981675520925860) (lf 6862945487022662680606) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 102762974726248130400632852) (lf 1098966829831716886) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 9298276040563618513076) (lf 909805197302775822) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 52228882915351) (lf 981891933230809140) (lf 52228882915351) (lf 52228882915351)) (node (lf 138001260044443) (lf 8043618180232095678508) (lf 138001260044443) (lf 138001260044443)) (node (lf 52232909840411) (lf 1125991177113255974) (lf 52232909840411) (lf 52232909840411)) (node (lf 114852675792889672121417788) (lf 7231871359099246788634) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 13624270987) (lf 3440925) (lf 7748542345840383574084) (lf 13624270987)) (node (lf 12416524453) (lf 9150503874056812068880) (lf 12416524453) (lf 12416524453)) (node (lf 8412670172896167502018) (lf 1319041) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 663585) (lf 1125974681820758024) (lf 663585) (lf 663585))) (node (node (lf 1187857) (lf 3162451) (lf 1187857) (lf 1187857)) (node (lf 105015105872015) (lf 7379409283991684235292) (lf 105015105872015) (lf 105015105872015)) (node (lf 14027448523) (lf 882783596853862414) (lf 14027448523) (lf 14027448523)) (node (lf 16174932143) (lf 7453367388276404027404) (lf 16174932143) (lf 16174932143))) (node (node (lf 972878685320454294) (lf 3359103) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 16577388695) (lf 6862999530218191224862) (lf 16577388695) (lf 16577388695)) (node (lf 48934106587159) (lf 909811792090505242) (lf 48934106587159) (lf 48934106587159)) (node (lf 136905775308983) (lf 90167201529876) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 122606218043535) (lf 981902379597906006) (lf 122606218043535) (lf 122606218043535)) (node (lf 16980091061) (lf 9371765740242601426990) (lf 16980091061) (lf 16980091061)) (node (lf 122610245066907) (lf 13154656324) (lf 122610245066907) (lf 122610245066907)) (node (lf 17114783967) (lf 1125984577426128922) (lf 17114783967) (lf 17114783967))))) (node (node (node (node (lf 11074084997) (lf 3293443) (lf 9224317882944665042980) (lf 11074084997)) (node (lf 160532187676709) (lf 6862891436130552741904) (lf 160532187676709) (lf 160532187676709)) (node (lf 12819226783) (lf 9372026953419035902006) (lf 12819226783) (lf 12819226783)) (node (lf 6241820701) (lf 17248698450) (lf 6241820701) (lf 6241820701))) (node (node (lf 86321394720901) (lf 3260715) (lf 1107996566927278154) (lf 86321394720901)) (node (lf 1053944579064422538) (lf 7822131139562495524888) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 50033081294923) (lf 1157559253780561928) (lf 50033081294923) (lf 50033081294923)) (node (lf 1990891) (lf 134149546344456) (lf 1990891) (lf 1990891))) (node (node (lf 6493974569610265067656) (lf 3473761) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 11879686289) (lf 7527055294175667142684) (lf 11879686289) (lf 11879686289)) (node (lf 14027448465) (lf 93469293232148) (lf 14027448465) (lf 14027448465)) (node (lf 2007283) (lf 7453160223793056235534) (lf 2007283) (lf 2007283))) (node (node (lf 120409073901723) (lf 878304192119652376) (lf 120409073901723) (lf 120409073901723)) (node (lf 12416622745) (lf 9371864810638310735902) (lf 12416622745) (lf 12416622745)) (node (lf 1108007568553951382) (lf 11007172644) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2056315) (lf 16375513108) (lf 2056315) (lf 2056315)))) (node (node (node (lf 22541666230281) (lf 3211535) (lf 9224281855247157641254) (lf 22541666230281)) (node (lf 2751782919) (lf 7895918111459421437968) (lf 2751782919) (lf 2751782919)) (node (lf 1564833) (lf 9372026955618059157562) (lf 1564833) (lf 1564833)) (node (lf 8523604059) (lf 1098989367538040865) (lf 8523604059) (lf 8523604059))) (node (node (lf 1171471) (lf 3440961) (lf 1171471) (lf 1171471)) (node (lf 95119232770189) (lf 8855211858086892765208) (lf 95119232770189) (lf 95119232770189)) (node (lf 51132458688581) (lf 882782497342234636) (lf 51132458688581) (lf 51132458688581)) (node (lf 16712081577) (lf 1098955282677137420) (lf 16712081577) (lf 16712081577))) (node (node (lf 47830836387863) (lf 3178869) (lf 47830836387863) (lf 47830836387863)) (node (lf 64325524299813) (lf 7600977378459460927516) (lf 64325524299813) (lf 64325524299813)) (node (lf 1089988771796639938) (lf 137449758998548) (lf 1089988771796639938) (lf 1089988771796639938)) (node (lf 136905641320629) (lf 9224137726864941989902) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 103914386186381) (lf 918841536971112478) (lf 103914386186381) (lf 103914386186381)) (node (lf 103916399583387) (lf 7822338313941447966760) (lf 103916399583387) (lf 103916399583387)) (node (lf 14564368585) (lf 1157532867514368038) (lf 14564368585) (lf 14564368585)) (node (lf 9372081034555501134010) (lf 107762206408726) (lf 9372081034555501134010) (lf 9372081034555501134010)))) (node (node (node (lf 110512261243017) (lf 3408153) (lf 9076707904856236048426) (lf 110512261243017)) (node (lf 97318121824421) (lf 9371720687753653223440) (lf 97318121824421) (lf 97318121824421)) (node (lf 1613893) (lf 9372081013107238862932) (lf 1613893) (lf 1613893)) (node (lf 14966972575) (lf 1126034055449444385) (lf 14966972575) (lf 14966972575))) (node (node (lf 96217938927759) (lf 3244363) (lf 96217938927759) (lf 96217938927759)) (node (lf 97318524510375) (lf 8855355973274968883224) (lf 97318524510375) (lf 97318524510375)) (node (lf 121509793800333) (lf 1107974028415385612) (lf 121509793800333) (lf 121509793800333)) (node (lf 68727060930605) (lf 6272640659568023879692) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 117659959279767) (lf 3219847) (lf 117659959279767) (lf 117659959279767)) (node (lf 11437260579666835849238) (lf 7379472335485979164702) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 121510330785989) (lf 738678859909857306) (lf 121510330785989) (lf 121510330785989)) (node (lf 9298276040562678857908) (lf 9224317870850037137422) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 34636696838159) (lf 1144021519950659638) (lf 34636696838159) (lf 34636696838159)) (node (lf 8389107771) (lf 9150503889449974857772) (lf 8389107771) (lf 8389107771)) (node (lf 67626072694811) (lf 11408850977) (lf 67626072694811) (lf 67626072694811)) (node (lf 1153060609606975676) (lf 9224119719063502241818) (lf 1153060609606975676) (lf 1153060609606975676)))) (node (node (node (lf 7453250302387237781643) (lf 3490079) (lf 115462277578826) (lf 7453250302387237781643)) (node (lf 1400875) (lf 9372080975723843518480) (lf 1400875) (lf 1400875)) (node (lf 8412670172895966150788) (lf 725156514947497992) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1827025) (lf 9224065665972369047560) (lf 1827025) (lf 1827025))) (node (node (lf 26939175837705) (lf 3293523) (lf 26939175837705) (lf 26939175837705)) (node (lf 7010555477762724118670) (lf 7895918118056491204636) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 13893197967) (lf 17248141326) (lf 13893197967) (lf 13893197967)) (node (lf 139654084772046) (lf 115458116829196) (lf 139654084772046) (lf 139654084772046))) (node (node (lf 32437673631771) (lf 3506559) (lf 32437673631771) (lf 32437673631771)) (node (lf 135801968320663) (lf 8043600158137004769310) (lf 135801968320663) (lf 135801968320663)) (node (lf 65427317907479) (lf 1157540563290570778) (lf 65427317907479) (lf 65427317907479)) (node (lf 1144050661371822294) (lf 882796790993436692) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 8191210140627843104918) (lf 5829855753602429288464) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 4228341815) (lf 9298077843139431333934) (lf 4228341815) (lf 4228341815)) (node (lf 138003407855819) (lf 909834887673495620) (lf 138003407855819) (lf 138003407855819)) (node (lf 9445881521099733975230) (lf 7748398213060121411620) (lf 9445881521099733975230) (lf 9445881521099733975230))))) (node (node (node (node (lf 13221798021) (lf 3416479) (lf 93469628776486) (lf 13221798021)) (node (lf 99517413499013) (lf 7895909104260166680592) (lf 99517413499013) (lf 99517413499013)) (node (lf 516145) (lf 8043699252721969889338) (lf 516145) (lf 516145)) (node (lf 14832853205) (lf 2105452) (lf 14832853205) (lf 14832853205))) (node (node (lf 112710479126669) (lf 3391789) (lf 112710479126669) (lf 112710479126669)) (node (lf 33538124898341) (lf 9150296712871999160344) (lf 33538124898341) (lf 33538124898341)) (node (lf 120410416455883) (lf 141296639574028) (lf 120410416455883) (lf 120410416455883)) (node (lf 2007269) (lf 9224281838754483224584) (lf 2007269) (lf 2007269))) (node (node (lf 7674638256168252833928) (lf 3178861) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 16174686353) (lf 8043600157037493141532) (lf 16174686353) (lf 16174686353)) (node (lf 16174948553) (lf 141300398063636) (lf 16174948553) (lf 16174948553)) (node (lf 16846315731) (lf 693632415188598798) (lf 16846315731) (lf 16846315731))) (node (node (lf 981886983952629915) (lf 963877532842246168) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 16711622809) (lf 8043744273325080887326) (lf 16711622809) (lf 16711622809)) (node (lf 8120901719) (lf 945846087204503585) (lf 8120901719) (lf 8120901719)) (node (lf 69827243499579) (lf 1098989367538040852) (lf 69827243499579) (lf 69827243499579)))) (node (node (node (lf 9740061028098951421958) (lf 3408145) (lf 107763548586026) (lf 9740061028098951421958)) (node (lf 10846928735012546469894) (lf 6346436645261274316816) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 1548449) (lf 9372026963314640552008) (lf 1548449) (lf 1548449)) (node (lf 6376054815) (lf 115455969345569) (lf 6376054815) (lf 6376054815))) (node (node (lf 43432789811215) (lf 3547567) (lf 43432789811215) (lf 43432789811215)) (node (lf 6936768500368374268044) (lf 7379481339386699038744) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 44535388872717) (lf 10805673996) (lf 44535388872717) (lf 44535388872717)) (node (lf 136355549839528) (lf 7231799293808627335180) (lf 136355549839528) (lf 136355549839528))) (node (node (lf 10256632915856673923078) (lf 3342709) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 93091568025198314593222676) (lf 7896161312436369653788) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 48933972369429) (lf 765700457405693974) (lf 48933972369429) (lf 48933972369429)) (node (lf 139104933028021) (lf 882783599538503694) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 846764701413228684) (lf 954870334661230632) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 12819325083) (lf 9372026945722454507560) (lf 12819325083) (lf 12819325083)) (node (lf 14564270233) (lf 17248337958) (lf 14564270233) (lf 14564270233)) (node (lf 2072701) (lf 10067214358) (lf 2072701) (lf 2072701)))) (node (node (node (lf 900812294652502148) (lf 3522841) (lf 9076743933653255077930) (lf 900812294652502148)) (node (lf 97318121824393) (lf 7527109330774125920272) (lf 97318121824393) (lf 97318121824393)) (node (lf 178126521434181) (lf 9372026973210245202010) (lf 178126521434181) (lf 178126521434181)) (node (lf 778321) (lf 630578721870413832) (lf 778321) (lf 778321))) (node (node (lf 113810124955787) (lf 3391821) (lf 113810124955787) (lf 113810124955787)) (node (lf 11879702695) (lf 8043744270026546003992) (lf 11879702695) (lf 11879702695)) (node (lf 990906280989769868) (lf 141296773791758) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 1639378441600868396) (lf 7231889365801174908940) (lf 1639378441600868396) (lf 1639378441600868396))) (node (node (lf 31337759285257) (lf 3342715) (lf 31337759285257) (lf 31337759285257)) (node (lf 16577405111) (lf 8043555122140730982430) (lf 16577405111) (lf 16577405111)) (node (lf 134705007206597) (lf 765700457674129434) (lf 134705007206597) (lf 134705007206597)) (node (lf 8121147447) (lf 747682203089190932) (lf 8121147447) (lf 8121147447))) (node (node (lf 86441664369572614550798350) (lf 981896882039767116) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 8389107757) (lf 8855401020266358947884) (lf 8389107757) (lf 8389107757)) (node (lf 104576584825608357357895706) (lf 945849391041364010) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2089087) (lf 107762474844186) (lf 2089087) (lf 2089087)))) (node (node (node (lf 42334217707533) (lf 3260709) (lf 137452510462026) (lf 42334217707533)) (node (lf 163830319906859) (lf 6862891440528599253016) (lf 163830319906859) (lf 163830319906859)) (node (lf 1477229061658452036) (lf 141296371138568) (lf 1477229061658452036) (lf 1477229061658452036)) (node (lf 1810641) (lf 91268592222216) (lf 1810641) (lf 1810641))) (node (node (lf 82209907356971112272592904) (lf 3539285) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 7583703087) (lf 9297870667660967264284) (lf 7583703087) (lf 7583703087)) (node (lf 5436465225) (lf 78072573599758) (lf 5436465225) (lf 5436465225)) (node (lf 139653681889454) (lf 137448349712396) (lf 139653681889454) (lf 139653681889454))) (node (node (lf 1270046982769180699) (lf 878288798419763216) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 8120639543) (lf 7600896314765679738910) (lf 8120639543) (lf 8120639543)) (node (lf 135804250415315) (lf 1098966830100152346) (lf 135804250415315) (lf 135804250415315)) (node (lf 1144050111280234678) (lf 882798990016725012) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 270367) (lf 6641512492847125954576) (lf 270367) (lf 270367)) (node (lf 4228309039) (lf 9371765743541136310324) (lf 4228309039) (lf 4228309039)) (node (lf 9224371956933029675210) (lf 141300398391364) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1056889) (lf 882795694166409252) (lf 1056889) (lf 1056889))))) (node (node (node (node (lf 2617319431) (lf 3547567) (lf 9002893904764476096550) (lf 2617319431)) (node (lf 1026919682631073957) (lf 6346391609265000529936) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 499745) (lf 8043708259921224646714) (lf 499745) (lf 499745)) (node (lf 14832804045) (lf 17248993398) (lf 14832804045) (lf 14832804045))) (node (node (lf 112711552835717) (lf 3506479) (lf 112711552835717) (lf 112711552835717)) (node (lf 59927477723179) (lf 7822176175558769311768) (lf 59927477723179) (lf 59927477723179)) (node (lf 120410416439435) (lf 1157509776025010188) (lf 120410416439435) (lf 120410416439435)) (node (lf 16443547813) (lf 78074720927756) (lf 16443547813) (lf 16443547813))) (node (node (lf 46732801187861) (lf 3285391) (lf 46732801187861) (lf 46732801187861)) (node (lf 16308986037) (lf 7822257242551085383708) (lf 16308986037) (lf 16308986037)) (node (lf 50033618231379) (lf 111055640731668) (lf 50033618231379) (lf 50033618231379)) (node (lf 68727597867093) (lf 91268994875406) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 15944730714125) (lf 878304192388087836) (lf 15944730714125) (lf 15944730714125)) (node (lf 67624193450027) (lf 9371927861033094037534) (lf 67624193450027) (lf 67624193450027)) (node (lf 5973385241) (lf 1157559255659610148) (lf 5973385241) (lf 5973385241)) (node (lf 1702429936633724986) (lf 693636813235109910) (lf 1702429936633724986) (lf 1702429936633724986)))) (node (node (node (lf 92918464454789) (lf 3522833) (lf 111062083518506) (lf 92918464454789)) (node (lf 12215189671) (lf 6641602564839673528336) (lf 12215189671) (lf 12215189671)) (node (lf 2105529) (lf 9298239989218691383372) (lf 2105529) (lf 2105529)) (node (lf 14967070935) (lf 1126015363751493665) (lf 14967070935) (lf 14967070935))) (node (node (lf 43433863536647) (lf 3293509) (lf 43433863536647) (lf 43433863536647)) (node (lf 846771849111306380) (lf 9371765728147973521432) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 100344237589254090412032012) (lf 945844441829752844) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1117024664285675688) (lf 84671790792716) (lf 1117024664285675688) (lf 1117024664285675688))) (node (node (lf 100615985504407) (lf 3408249) (lf 100615985504407) (lf 100615985504407)) (node (lf 16443220149) (lf 9298140883638609985564) (lf 16443220149) (lf 16443220149)) (node (lf 48933972254741) (lf 10805755926) (lf 48933972254741) (lf 48933972254741)) (node (lf 139104664461493) (lf 134149948997646) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 990895282853224588) (lf 918841538044854318) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 138001528610971) (lf 7896017206044386557996) (lf 138001528610971) (lf 138001528610971)) (node (lf 51133398278171) (lf 91270270517286) (lf 51133398278171) (lf 51133398278171)) (node (lf 68727732019261) (lf 90170288537626) (lf 68727732019261) (lf 68727732019261)))) (node (node (node (lf 11476770955) (lf 3293467) (lf 13154222148) (lf 11476770955)) (node (lf 11342766217) (lf 7822338300747308433424) (lf 11342766217) (lf 11342766217)) (node (lf 117111478853765) (lf 9372081032898448162936) (lf 117111478853765) (lf 117111478853765)) (node (lf 761889) (lf 882780298318872584) (lf 761889) (lf 761889))) (node (node (lf 927828394321764490) (lf 3440975) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 11745452199) (lf 6346391615862070296604) (lf 11745452199) (lf 11745452199)) (node (lf 44535523139599) (lf 1157515273717448718) (lf 44535523139599) (lf 44535523139599)) (node (lf 16175161551) (lf 765688909715030028) (lf 16175161551) (lf 16175161551))) (node (node (lf 101715094462601) (lf 3441021) (lf 101715094462601) (lf 101715094462601)) (node (lf 12819292311) (lf 7379481342685233922078) (lf 12819292311) (lf 12819292311)) (node (lf 1098997070630109380) (lf 10335035418) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 13798732086666477617206) (lf 84669643309076) (lf 13798732086666477617206) (lf 13798732086666477617206))) (node (node (lf 105014032031887) (lf 963886881576763476) (lf 105014032031887) (lf 105014032031887)) (node (lf 12685107357) (lf 9298276000423524368428) (lf 12685107357) (lf 12685107357)) (node (lf 121510733373595) (lf 1157559256062263338) (lf 121510733373595) (lf 121510733373595)) (node (lf 14093889002893308837950) (lf 134150754304026) (lf 14093889002893308837950) (lf 14093889002893308837950)))) (node (node (node (lf 1207006484530069517) (lf 3309863) (lf 137453047332946) (lf 1207006484530069517)) (node (lf 96218878664843) (lf 6198817661073102192664) (lf 96218878664843) (lf 96218878664843)) (node (lf 114912455598217) (lf 882794046778015752) (lf 114912455598217) (lf 114912455598217)) (node (lf 2105561) (lf 9224137723566407106568) (lf 2105561) (lf 2105561))) (node (node (lf 79724190736521) (lf 3539287) (lf 79724190736521) (lf 79724190736521)) (node (lf 3288670225) (lf 7527046286976412385308) (lf 3288670225) (lf 3288670225)) (node (lf 7583965261) (lf 1157559254183215118) (lf 7583965261) (lf 7583965261)) (node (lf 1657395039200477232) (lf 1098955282677858316) (lf 1657395039200477232) (lf 1657395039200477232))) (node (node (lf 87421711769739) (lf 963877532305375248) (lf 87421711769739) (lf 87421711769739)) (node (lf 3825541145) (lf 8855274911780210950174) (lf 3825541145) (lf 3825541145)) (node (lf 122609976631447) (lf 747687700647411745) (lf 122609976631447) (lf 122609976631447)) (node (lf 113643749955258445950812216) (lf 1098971775351734292) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1319071) (lf 7895891089861657165840) (lf 1319071) (lf 1319071)) (node (lf 8523341855) (lf 9298113875234985246772) (lf 8523341855) (lf 8523341855)) (node (lf 9224362949183415074970) (lf 1157562556342026308) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 2105593) (lf 11006738468) (lf 2105593) (lf 2105593)))))) (node (node (node (node (node (lf 1597579) (lf 3227907) (lf 9002920925262728740900) (lf 1597579)) (node (lf 29140078370853) (lf 6346382602065745772560) (lf 29140078370853) (lf 29140078370853)) (node (lf 12819292335) (lf 9371846809433940754486) (lf 12819292335) (lf 12819292335)) (node (lf 6241869853) (lf 14093533217) (lf 6241869853) (lf 6241869853))) (node (node (lf 95118293049483) (lf 3522857) (lf 137455329034356) (lf 95118293049483)) (node (lf 1053944579064430763) (lf 7379409281792660979736) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 14564270217) (lf 1157540562082611208) (lf 14564270217) (lf 14564270217)) (node (lf 1925349) (lf 111059801817096) (lf 1925349) (lf 1925349))) (node (node (lf 114910844559503) (lf 3375457) (lf 114910844559503) (lf 114910844559503)) (node (lf 11879702673) (lf 9371720694350722990108) (lf 11879702673) (lf 11879702673)) (node (lf 14027448525) (lf 88521021014036) (lf 14027448525) (lf 14027448525)) (node (lf 16577896691) (lf 945833992576466958) (lf 16577896691) (lf 16577896691))) (node (node (lf 120409073885339) (lf 878296495538143256) (lf 120409073885339) (lf 120409073885339)) (node (lf 12416639129) (lf 7600977379558972555294) (lf 12416639129) (lf 12416639129)) (node (lf 9076798002144061571222) (lf 882795697723179044) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16712130745) (lf 13556596756) (lf 16712130745) (lf 16712130745)))) (node (node (node (lf 13745036271623) (lf 3244301) (lf 135251071254566) (lf 13745036271623)) (node (lf 25841275035655) (lf 7526983229984559317008) (lf 25841275035655) (lf 25841275035655)) (node (lf 1564861) (lf 9150566947541339553850) (lf 1564861) (lf 1564861)) (node (lf 16980353181) (lf 945866983227408458) (lf 16980353181) (lf 16980353181))) (node (node (lf 7527046286980976582794) (lf 3350935) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 97318390292645) (lf 7600833261072361553944) (lf 97318390292645) (lf 97318390292645)) (node (lf 8634058124478159274122) (lf 1157516373094875148) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16711983273) (lf 909804095509004300) (lf 16711983273) (lf 16711983273))) (node (node (lf 1237015) (lf 3482023) (lf 1237015) (lf 1237015)) (node (lf 16241868980) (lf 9297996768450533867548) (lf 16241868980) (lf 16241868980)) (node (lf 120410953392339) (lf 17247862804) (lf 120410953392339) (lf 120410953392339)) (node (lf 1675407239156768820) (lf 93468018163726) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 85837127663781805736280084) (lf 878297595452440606) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12685107371) (lf 9371765736944066543656) (lf 12685107371) (lf 12685107371)) (node (lf 14564384969) (lf 1157518573862993958) (lf 14564384969) (lf 14564384969)) (node (lf 138005018534075) (lf 747680008763654166) (lf 138005018534075) (lf 138005018534075)))) (node (node (node (lf 92919001391241) (lf 3326229) (lf 137450362978346) (lf 92919001391241)) (node (lf 89462576903014139050622984) (lf 7895981161854204739600) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 1614019) (lf 9372026966613175435342) (lf 1614019) (lf 1614019)) (node (lf 17114587351) (lf 137447141638177) (lf 17114587351) (lf 17114587351))) (node (node (lf 87420906365067) (lf 3490121) (lf 87420906365067) (lf 87420906365067)) (node (lf 25841409253391) (lf 7822320290746845429784) (lf 25841409253391) (lf 25841409253391)) (node (lf 112713566560397) (lf 1098955282677243916) (lf 112713566560397) (lf 112713566560397)) (node (lf 16846250155) (lf 7748371178268217606156) (lf 16846250155) (lf 16846250155))) (node (node (lf 117658348617879) (lf 3539321) (lf 117658348617879) (lf 117658348617879)) (node (lf 1499191) (lf 8043537107742221467678) (lf 1499191) (lf 1499191)) (node (lf 102762974726248130400518164) (lf 1157560354231730198) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 9298276040563618382004) (lf 9002920913168100835342) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 34636696870927) (lf 954870335600754742) (lf 34636696870927) (lf 34636696870927)) (node (lf 9224227824150619963546) (lf 7600977387255553949740) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 67626341195803) (lf 1157562554328760358) (lf 67626341195803) (lf 67626341195803)) (node (lf 114852675792886373586534460) (lf 91269800181786) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 11476885643) (lf 3490077) (lf 909834884116725828) (lf 11476885643)) (node (lf 11342749833) (lf 9298077826646756917264) (lf 11342749833) (lf 11342749833)) (node (lf 7822338331541218279556) (lf 111061479989322) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 106390194915959185433296928) (lf 7231799291609604079624) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 9346855575561) (lf 3195219) (lf 9346855575561) (lf 9346855575561)) (node (lf 12819226791) (lf 7526983236581629083676) (lf 12819226791) (lf 12819226791)) (node (lf 14027448463) (lf 882794047180668942) (lf 14027448463) (lf 14027448463)) (node (lf 17114685615) (lf 7748515293456293724172) (lf 17114685615) (lf 17114685615))) (node (node (lf 7969822190145161576584) (lf 3383707) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 105015642742935) (lf 7896017198347805163550) (lf 105015642742935) (lf 105015642742935)) (node (lf 65426915254295) (lf 909815645750247450) (lf 65426915254295) (lf 65426915254295)) (node (lf 140204310421687) (lf 1098968476816801812) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 122608365592727) (lf 1144046259834699888) (lf 122608365592727) (lf 122608365592727)) (node (lf 12684992669) (lf 8043618181331607306286) (lf 12684992669) (lf 12684992669)) (node (lf 138003676356811) (lf 13154394180) (lf 138003676356811) (lf 138003676356811)) (node (lf 17114783935) (lf 91270471270436) (lf 17114783935) (lf 17114783935))))) (node (node (node (node (lf 13221568645) (lf 3318163) (lf 1098968476817391652) (lf 13221568645)) (node (lf 99517413531813) (lf 7526974222785304559632) (lf 99517413531813) (lf 99517413531813)) (node (lf 17114325167) (lf 9372062982216054931510) (lf 17114325167) (lf 17114325167)) (node (lf 8389369933) (lf 884769) (lf 8389369933) (lf 8389369933))) (node (node (lf 95117487743109) (lf 3309867) (lf 9224480033421971603530) (lf 95117487743109)) (node (lf 1417261) (lf 7895918115857467949080) (lf 1417261) (lf 1417261)) (node (lf 181424653697099) (lf 1125988426656464904) (lf 181424653697099) (lf 181424653697099)) (node (lf 1925315) (lf 135249057988616) (lf 1925315) (lf 1925315))) (node (node (lf 7674566190327676371080) (lf 3490145) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 16174686381) (lf 7600842270470639566876) (lf 16174686381) (lf 16174686381)) (node (lf 14027432137) (lf 141298653020180) (lf 14027432137) (lf 14027432137)) (node (lf 16846348531) (lf 675618016679084046) (lf 16846348531) (lf 16846348531))) (node (node (lf 120409073868939) (lf 918841536568459288) (lf 120409073868939) (lf 120409073868939)) (node (lf 16711622837) (lf 8043708244528061857822) (lf 16711622837) (lf 16711622837)) (node (lf 1777753) (lf 11006910500) (lf 1777753) (lf 1777753)) (node (lf 69827377979483) (lf 16509747220) (lf 69827377979483) (lf 69827377979483)))) (node (node (node (lf 40133852274697) (lf 3244303) (lf 945847188461338662) (lf 40133852274697)) (node (lf 3691372583) (lf 8043492064049366286352) (lf 3691372583) (lf 3691372583)) (node (lf 2105535) (lf 8855355999663247949896) (lf 2105535) (lf 2105535)) (node (lf 6376087583) (lf 1098989370558283850) (lf 6376087583) (lf 6376087583))) (node (node (lf 17043571204103) (lf 3473729) (lf 17043571204103) (lf 17043571204103)) (node (lf 103915460059277) (lf 9150359763266782461976) (lf 103915460059277) (lf 103915460059277)) (node (lf 59928551710789) (lf 882794047046451212) (lf 59928551710789) (lf 59928551710789)) (node (lf 16174882985) (lf 1125976880844013580) (lf 16174882985) (lf 16174882985))) (node (node (lf 47830433718279) (lf 3228021) (lf 47830433718279) (lf 47830433718279)) (node (lf 64324987297813) (lf 8043699236229295472668) (lf 64324987297813) (lf 64324987297813)) (node (lf 1089990970819895490) (lf 141304022384660) (lf 1089990970819895490) (lf 1089990970819895490)) (node (lf 139104664576213) (lf 107761669537806) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 121506572230797) (lf 954870333990141982) (lf 121506572230797) (lf 121506572230797)) (node (lf 138001394393259) (lf 8855355982071061905448) (lf 138001394393259) (lf 138001394393259)) (node (lf 16711885013) (lf 11140382753) (lf 16711885013) (lf 16711885013)) (node (lf 9372081034554964132026) (lf 882787997585014806) (lf 9372081034554964132026) (lf 9372081034554964132026)))) (node (node (node (lf 756688309946753156) (lf 3424537) (lf 9224281857446180896810) (lf 756688309946753156)) (node (lf 101716168335525) (lf 7527055287578597376016) (lf 101716168335525) (lf 101716168335525)) (node (lf 46734412161093) (lf 9372026971011221946454) (lf 46734412161093) (lf 46734412161093)) (node (lf 17114587295) (lf 1157562559563251828) (lf 17114587295) (lf 17114587295))) (node (node (lf 113810124972175) (lf 3260747) (lf 113810124972175) (lf 113810124972175)) (node (lf 97318524510351) (lf 9298077831044803428376) (lf 97318524510351) (lf 97318524510351)) (node (lf 990906280989769924) (lf 1125988426924900364) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 62129722466349) (lf 7231871351402665394188) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1253401) (lf 3244411) (lf 1253401) (lf 1253401)) (node (lf 11437512784544570728470) (lf 7527046288075924013086) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 134705007206611) (lf 1157515274522755098) (lf 134705007206611) (lf 134705007206611)) (node (lf 2023543) (lf 1098956382189486094) (lf 2023543) (lf 2023543))) (node (node (lf 52228882882575) (lf 981891933633462330) (lf 52228882882575) (lf 52228882882575)) (node (lf 4094074909) (lf 9298077842039919706156) (lf 4094074909) (lf 4094074909)) (node (lf 67626072629275) (lf 11409825834) (lf 67626072629275) (lf 67626072629275)) (node (lf 9445872513900345000124) (lf 93468823470106) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 1155085) (lf 3178789) (lf 13556875338) (lf 1155085)) (node (lf 32438747504683) (lf 5829873772398985314328) (lf 32438747504683) (lf 32438747504683)) (node (lf 1646665) (lf 1157502079175065608) (lf 1646665) (lf 1646665)) (node (lf 2105567) (lf 90169080578056) (lf 2105567) (lf 2105567))) (node (node (lf 44531361882121) (lf 3342675) (lf 44531361882121) (lf 44531361882121)) (node (lf 3288719405) (lf 8043492070646436053020) (lf 3288719405) (lf 3288719405)) (node (lf 14966972559) (lf 909805195020738574) (lf 14966972559) (lf 14966972559)) (node (lf 139654084772014) (lf 9396125708) (lf 139654084772014) (lf 139654084772014))) (node (node (lf 50029859676187) (lf 3539327) (lf 50029859676187) (lf 50029859676187)) (node (lf 9076653869361651826838) (lf 9371765731446508404766) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12618104422856315822162) (lf 84669643366426) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 1144050661371822262) (lf 11140382740) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 8191210140627843104910) (lf 6198790635077291409424) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 4228341807) (lf 9371864819434403758126) (lf 4228341807) (lf 4228341807)) (node (lf 120410684874907) (lf 945863679390810145) (lf 120410684874907) (lf 120410684874907)) (node (lf 2105473) (lf 9224137738959569895460) (lf 2105473) (lf 2105473))))) (node (node (node (node (lf 882795696314450053) (lf 3449251) (lf 765703203366191142) (lf 882795696314450053)) (node (lf 125906229502117) (lf 8043483056850111528976) (lf 125906229502117) (lf 125906229502117)) (node (lf 516129) (lf 8855355991966666555450) (lf 516129) (lf 516129)) (node (lf 14832853197) (lf 16375881844) (lf 14832853197) (lf 14832853197))) (node (node (lf 112711552868493) (lf 3457325) (lf 112711552868493) (lf 112711552868493)) (node (lf 24741897609229) (lf 9297870665461944008728) (lf 24741897609229) (lf 24741897609229)) (node (lf 113813212455051) (lf 1157507577001721868) (lf 113813212455051) (lf 113813212455051)) (node (lf 1876165) (lf 1125974681821478920) (lf 1876165) (lf 1876165))) (node (node (lf 29139004497941) (lf 3244397) (lf 29139004497941) (lf 29139004497941)) (node (lf 8855234388183685070992) (lf 9371765730346996776988) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 14027399313) (lf 270356) (lf 14027399313) (lf 14027399313)) (node (lf 2056435) (lf 90169483231246) (lf 2056435) (lf 2056435))) (node (node (lf 981886983818403978) (lf 981891931351760920) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 1531963) (lf 8855419026968287068190) (lf 1531963) (lf 1531963)) (node (lf 5973401625) (lf 90167201529889) (lf 5973401625) (lf 5973401625)) (node (lf 1702429936701104218) (lf 115455969345556) (lf 1702429936701104218) (lf 1702429936701104218)))) (node (node (node (lf 9740205143287027277830) (lf 3440913) (lf 7748515309948968140842) (lf 9740205143287027277830)) (node (lf 100617059377319) (lf 7527028265980833103888) (lf 100617059377319) (lf 100617059377319)) (node (lf 2105533) (lf 9372081006510169096264) (lf 2105533) (lf 2105533)) (node (lf 8523604047) (lf 115459526328402) (lf 8523604047) (lf 8523604047))) (node (node (lf 43433863553039) (lf 3178821) (lf 43433863553039) (lf 43433863553039)) (node (lf 846773498580123812) (lf 7527055291976643887128) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 51132458639373) (lf 909815644810723340) (lf 51132458639373) (lf 51132458639373)) (node (lf 131956697792680) (lf 82472767504396) (lf 131956697792680) (lf 131956697792680))) (node (node (lf 10256777031044749778950) (lf 3252619) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 12416622757) (lf 8043744272225569259548) (lf 12416622757) (lf 12416622757)) (node (lf 64327135158341) (lf 1157518572789252118) (lf 64327135158341) (lf 64327135158341)) (node (lf 136905641205941) (lf 111060204470286) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 990879889489084556) (lf 981891932425502760) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 16845889723) (lf 9372080988917983051816) (lf 16845889723) (lf 16845889723)) (node (lf 16711884953) (lf 909818389160312865) (lf 16711884953) (lf 16711884953)) (node (lf 68727732084845) (lf 134150485868566) (lf 68727732084845) (lf 68727732084845)))) (node (node (node (lf 900812294652559497) (lf 3162395) (lf 9224317886243199926314) (lf 900812294652559497)) (node (lf 11879653543) (lf 8043618164838932889616) (lf 11879653543) (lf 11879653543)) (node (lf 178126521466949) (lf 9372081016405773746266) (lf 178126521466949) (lf 178126521466949)) (node (lf 778273) (lf 9224002615577585745928) (lf 778273) (lf 778273))) (node (node (lf 113811198697611) (lf 3457357) (lf 113811198697611) (lf 113811198697611)) (node (lf 11879702671) (lf 9372026936926361485336) (lf 11879702671) (lf 11879702671)) (node (lf 990904631520952460) (lf 725162012908371982) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1639371844329504812) (lf 93467883945996) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 84628054252200188107210772) (lf 3375485) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 101717107859607) (lf 8855211861385427648542) (lf 101717107859607) (lf 101717107859607)) (node (lf 9003002018649834406084) (lf 1157518573057687578) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 66528440148023) (lf 765696601867108372) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 86441664369572614550765582) (lf 1144026468625399884) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 8389107741) (lf 9298122878036193493036) (lf 8389107741) (lf 8389107741)) (node (lf 121510733439179) (lf 1157540564364312618) (lf 121510733439179) (lf 121510733439179)) (node (lf 14093889002893577470014) (lf 111061009776666) (lf 14093889002893577470014) (lf 14093889002893577470014)))) (node (node (node (lf 42334217805837) (lf 3309861) (lf 14093746258) (lf 42334217805837)) (node (lf 163831125213227) (lf 7526974227183351070744) (lf 163831125213227) (lf 163831125213227)) (node (lf 1477229061658451976) (lf 738678858701897736) (lf 1477229061658451976) (lf 1477229061658451976)) (node (lf 2105565) (lf 747672312182259720) (lf 2105565) (lf 2105565))) (node (node (lf 82209907429036952849072140) (lf 3359063) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 3288703017) (lf 9371657643955939688476) (lf 3288703017) (lf 3288703017)) (node (lf 7583965263) (lf 88520216379406) (lf 7583965263) (lf 7583965263)) (node (lf 1974385) (lf 7748542315054057996300) (lf 1974385) (lf 1974385))) (node (node (lf 1270064574955225115) (lf 878296495001272336) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 3825639465) (lf 7822257243650597011486) (lf 3825639465) (lf 3825639465)) (node (lf 119311441748119) (lf 1157559254988521498) (lf 119311441748119) (lf 119311441748119)) (node (lf 2039929) (lf 11408850964) (lf 2039929) (lf 2039929))) (node (node (lf 270365) (lf 6862873421732043227152) (lf 270365) (lf 270365)) (node (lf 4228309023) (lf 8043618184630142189620) (lf 4228309023) (lf 4228309023)) (node (lf 8191345281055680184474) (lf 1098986069003108385) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1056881) (lf 9002893903664964468772) (lf 1056881) (lf 1056881))))) (node (node (node (node (lf 1543626759) (lf 3383707) (lf 111061815083046) (lf 1543626759)) (node (lf 1026915284316102788) (lf 6420178585559972954128) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 466993) (lf 7896161328929044070458) (lf 466993) (lf 466993)) (node (lf 16980353237) (lf 16778215457) (lf 16980353237) (lf 16980353237))) (node (node (lf 112711552966797) (lf 3391797) (lf 112711552966797) (lf 112711552966797)) (node (lf 59926403964941) (lf 6420241640352802766872) (lf 59926403964941) (lf 59926403964941)) (node (lf 8634058124478226456770) (lf 738667307118895116) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 15369543845) (lf 675616911396077580) (lf 15369543845) (lf 15369543845))) (node (node (lf 1243022086335823893) (lf 3375473) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 16308986039) (lf 7896044218846057807900) (lf 16308986039) (lf 16308986039)) (node (lf 1522266157846528083) (lf 111061479538708) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 68727597867061) (lf 7453232281387094294542) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 33537051025429) (lf 918841536836894748) (lf 33537051025429) (lf 33537051025429)) (node (lf 67624193450011) (lf 9372026940224896368670) (lf 67624193450011) (lf 67624193450011)) (node (lf 8120901705) (lf 1107975676205760545) (lf 8120901705) (lf 8120901705)) (node (lf 140204713140459) (lf 9224065673668950442006) (lf 140204713140459) (lf 140204713140459)))) (node (node (node (lf 110510650499205) (lf 3178773) (lf 115460130095146) (lf 110510650499205)) (node (lf 12215238823) (lf 6715389541134645952528) (lf 12215238823) (lf 12215238823)) (node (lf 1450145) (lf 9372026965513663807564) (lf 1450145) (lf 1450145)) (node (lf 14967070927) (lf 1126015366369067090) (lf 14967070927) (lf 14967070927))) (node (node (lf 43433863667727) (lf 3342661) (lf 43433863667727) (lf 43433863667727)) (node (lf 846773498580074636) (lf 7379535382582227583000) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 100344827939109294114897932) (lf 1157540562351046668) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 2056427) (lf 9224065668171392303116) (lf 2056427) (lf 2056427))) (node (node (lf 118208171548823) (lf 3424633) (lf 118208171548823) (lf 118208171548823)) (node (lf 16443154597) (lf 9371927859933582409756) (lf 16443154597) (lf 16443154597)) (node (lf 51132995510293) (lf 17248206870) (lf 51132995510293) (lf 51132995510293)) (node (lf 139104664330421) (lf 135249460641806) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1302559) (lf 954870335063883822) (lf 1302559) (lf 1302559)) (node (lf 12550758555) (lf 9297969755648862617644) (lf 12550758555) (lf 12550758555)) (node (lf 67626206978075) (lf 141298385125414) (lf 67626206978075) (lf 67626206978075)) (node (lf 68727329366109) (lf 7453223280784909303834) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 13624254603) (lf 3326235) (lf 134153572876356) (lf 13624254603)) (node (lf 97318121808009) (lf 7896125277042280857616) (lf 97318121808009) (lf 97318121808009)) (node (lf 125908377247941) (lf 141296371245064) (lf 125908377247941) (lf 125908377247941)) (node (lf 729169) (lf 9126969352) (lf 729169) (lf 729169))) (node (node (lf 927837190414786698) (lf 3457359) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 105015105904783) (lf 6420178592157042720796) (lf 105015105904783) (lf 105015105904783)) (node (lf 52232104534031) (lf 747686058359308302) (lf 52232104534031) (lf 52232104534031)) (node (lf 16175161519) (lf 9076563773175485513740) (lf 16175161519) (lf 16175161519))) (node (node (lf 119307280507017) (lf 3473789) (lf 119307280507017) (lf 119307280507017)) (node (lf 16577454263) (lf 7527055295275178770462) (lf 16577454263) (lf 16577454263)) (node (lf 1098999269653364932) (lf 10805788698) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 140204444672243) (lf 1125984577425457172) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 122606218076303) (lf 981901280086278228) (lf 122606218076303) (lf 122606218076303)) (node (lf 16980091067) (lf 9372062976718496792620) (lf 16980091067) (lf 16980091067)) (node (lf 138003542139035) (lf 1125993376136511530) (lf 138003542139035) (lf 138003542139035)) (node (lf 17114816759) (lf 135250265948186) (lf 17114816759) (lf 17114816759)))) (node (node (node (lf 1207006484530167821) (lf 3408169) (lf 16375513196) (lf 1207006484530167821)) (node (lf 129204361732267) (lf 6346391613663047041048) (lf 129204361732267) (lf 129204361732267)) (node (lf 14564270277) (lf 1157532865501102088) (lf 14564270277) (lf 14564270277)) (node (lf 1777825) (lf 107761266884616) (lf 1777825) (lf 1777825))) (node (node (lf 97316511015053) (lf 3359067) (lf 97316511015053) (lf 97316511015053)) (node (lf 7583703081) (lf 7600833263271384809500) (lf 7583703081) (lf 7583703081)) (node (lf 5436448785) (lf 1107974028549603342) (lf 5436448785) (lf 5436448785)) (node (lf 13577380161132188794928) (lf 1125976880844734476) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 102815008792731) (lf 981891930814890000) (lf 102815008792731) (lf 102815008792731)) (node (lf 8120639529) (lf 9150422816960100646942) (lf 8120639529) (lf 8120639529)) (node (lf 135804116164759) (lf 1157516374705487908) (lf 135804116164759) (lf 135804116164759)) (node (lf 13872528070710259286072) (lf 1125993373518610452) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 1319069) (lf 8043465042451602014224) (lf 1319069) (lf 1319069)) (node (lf 12819325111) (lf 9371900851529957670964) (lf 12819325111) (lf 12819325111)) (node (lf 9224371956382669815962) (lf 13556596769) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2105585) (lf 134151425392676) (lf 2105585) (lf 2105585)))))))
set_option maxRecDepth 524288 in
private def p39915 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x303c3ff8c0d0ff630444e686810cee385436686cb178230248ef91d923aa133c26c805f00de025c04f8a53162e07ec180861307ae473c41a881510c606a40d591d30b462af487291d6a3bf1fe43fe8c0f0cfa110c21e838123be47860b48abca3b31fe43fe8c0f1816166c3fd8c110e3a1ffc6068e150d9630243668bc10fde110421b8781127e205c41b91d923823234529869506021d348e782bf041e1ad28ecc7f90ffa303c605859b0ff6304438e87ef0f0224fc40b88370ffe303470a86cb18121b345e086810cee47648e7848309b1473e037809714a607ec8e751df86fe0e045d3804d157947763c091db8e3615828ecc2ff06022e9c0258a52a3af19f4221843d02d147563fc87ff181a1fec608845918121b2c2418c8aa3a705ac3fc87fd181e1ffc60687fb18221fbc340867d0cee110c21b856103721c6c58b8781238e067449f86cd0d96205c5e08c09106e136404b8a5323a30c048e7c50501f547361e887c6a3972c5c04f81bca3931fe43fe8c0f0ff6304433e86770e361c742ad8c0aa38f0f5c30987810f8e471649e91c392b625628e0c6810886110404b8114a37b46f422b51bf8ffa1ffc35a51bd917e46ee43c820ca37321dc8dbc905117946d63858692a35f207442a4dc19bb6331414b8d9a9aef19dc221843703792f965f28d7719961fe433b8437088606ec58b819d1a552f963fc89cd0cee110c21e84371a5606f458b8be5001246bc1a28dc123670efc19051af8ff219f4221843d21760034605816902322af26e0cddd19961fe422084371b8236725f2cccb0ff21a042218441086e2f940338061022246bc11e8a5304a201c415a8bc0a3631afc3d74dc1856a0a5c5e04be59b821fe4220842f00ce01846ee8cfd05da0b1c5f251af99fa1fe434084430882323408980e714a546b638b83c3065146ae3448328a3531a74859c70d2165469e0308198a34b1494475c00111d6247440551a3878606428d0c1d90325467e84c88e89043252c410519d80c200228cdc32f041946662e485228313100c0c481eea32f0c2c107826aa32b1fd42ca86290ccd45ee287917aa2c719bc3fc9162a3271424004844709114646217866f03dd060e0c18008a31f1a6410f518d80b602928c5c1ff0371462633387d912ca241a8bbc1ff22ed461e2258584a2ef186c8bb5185a2a21f728c1c1ff07ba0ffc2225181a2ce17da8bfc699044145f618182baa2f71164244517980b600228bbc63f0d0945d622385090c7e45c48b48685092a16b42364cb1995e32c422251738cde19c422251718c2a185c236516f8e1e43fa8b6c8ab084945ae19387190e1a156a8b4c50909e1459e295852d0e2a17ea8b2c44708d545468a88424a2c713c436086eea2c3095c1b7515f86de45763898326a2b7016c0505159903a244a8abc817127d4556333886312b624228a9c95b11e1243e40d890f0ccd236633584f09133183c36882a5097e226448888d8a2a322a44b2c96712c921264a68848a29f40342e59008a29b148c8a5c17b229323a442cc93710b1451e02e8008a28b1a5c2355143876e1c5c1ad8322a2830edc1ad913f8e2e0ca254aca970e3e2a5289ecca31942111289dc30b07c2083c15a4da19b42368c22251398402449433e8444914306ac19a88651282228289bc70f0d2544d61f0830b0889058e100816283d307f40f451338c461f4a6d3cda51b4e1112898c691001144be42d891d1119343e6868d0f088944b624790afa15e09da895c6970d2544a638b8692a24f08042da8166a24b08040b35123888e0022890c1fd080607a288fc7b7222d4476291911b8922446644588e8a22f05ec3cd885d222b24144a951138d8e1a4a888c6c90d25443e3618692a21b24dc417510b88921b2425351098d7e441e34c8692a20b111c881c71721fd22964b388a4a2031b0c1e0828ca1ff1afc34950fd8fbe1dd287dc7df0d7e1bb23eec7f10c6e1f7287cc7f10fb943de4ad8862a1eb1fdc37e8425124a249c45750f392b62482878c8e9129f24dc4a750ef80ba0ab40504ead9d420cfc75650ed8d3a1a4a875c7130d2523de4b388f691b7247c4b388da91db148c476872b101e24ca874c889122b252c48a50e79112200c48a86d89097247442550e58d0219dc004800f21c7002c26c50e1888210dc00a8013057d437e86d8278a1bb0b1c13c50c1a16a2162448c0592181204e4098890a1b7223c406c001101e203286cc6bf0ff61fe438b87ad07820e5c3d585b9044a1ffc220842f0dda1bbc26d82c105da13b47028dd121af124c86ad0af04f120b64a6882ca1a71a0433785ed09e143462e590b7a16e124a403c807000123360078008911724dc466480991160824404887290f3204c43c50cf8892004c263846ca19b21bc44450cba14e2392850c00121420832864c857107f252c41f50c7833a05e2862c90511d9430e48e88eaa183004c00450bf833a049285ec11b1a5542ee33e8677002a1582437c94b10dd20964a58824a173124485bc001119a42d649b8806a1671ff43fd833f0e8942c68548452a15f223c856c90511a142ae2578490a153232c853c94b116d429610590a380024286437894b1001427e15084b3213b067403f509b80b2002284cc9371115425e14f84b3179142563b683650b0921ee4a6887aa1271ffc3fc82dd0ddd424628082ff0df9) (ReplayFast.packedGroup 6 0x8143fc87fb188a1ffc61f81d1004a012c53481fb0602141407d8835102a225419a8bf9041e2f4436683d505490cd63fc81d1009a2b440258a690ffa310c3fd8c450e3e0cd20e8cc8d00221fe44eb87fd18861fec6228677088610dc0e8871f17f2083c3289179037119463408443088202ac054805902250746646801100de08143fe87f918861fec62286810cfa110c220843d23de29a4089805903a22cc4054861307ae083c5fc837b0ca2045c8f4465183ee22820e8c6810882110c08980ad191a01bc10287f90ff631143ff8c3f0fde19f433b843d086e024c5e882fb0d9a0f546348c8b054a224c44b881f103221a44af81691a4e06e43e38ad102a205ac3288d4303a207645c651ef991a004433b8443086e03948f7820f015602948f8c05b037147be3fc867d088610f45fc91e9066b1fe464680110cee110c21b8335022e2cc40dc805b23dd0cc640a889f066147be3fc91ed93ae002219ac7fd0ff2310c2d1837b0ff631141e887ff187e141418081fb191a01bc10287ef0cde110c2178335113e205441a884d115603dc0ab8425015a049c0e681f11719424e3619092a3d71a04221844100960452646c7f90d321ff43ff8677088610dc0de8b31191a1ad28f4c16915a1479e4a18780991b1fe46468bf90ff631143ff8c3f0d02110c220820f0426099c5e88115181629a267ec6990ffe1ff412986b4991b1ff43fc8c430ff6311438f8c8d23523912646d1a9086e11043fc87ff187e1fec62286cd17a20aec3fe8c430e3e332c34c87ff0ffa1fe4340844308821ad41338115191a29a40738cfd0d860b8c37751e5842e1ad28efc453237208228ecc7fd0ff2310c3fd8c45087a10dc38d871f23ab0d145fc51cb90c6256c42651c990322492870c441086e438410a91c180160afa870c6810886110421b8009181a083c02980830222018c15d4c0d888210dc15f805d056d302e0cd828f0d9a01c40558cc498131ffc3fe86b5009a1aca603c7ff0ffa367413386ba97eb1ffc3fe86b297831e0423c8b6f92861d3649388c48e8f1d343448746957b1c4c3b74a53802200224e6c00b00111af646189411245183e006800888371ffc3fe87fb0ff21fbc33e867718223034607841b180e14042cf860f16de1af45e082fb0d9a1bfc4918817118627346048478939b2fd403787f9139a2af420d8c070d02110c2208025005e04545294bf58ff21ffc606841b180e14043fe8c0f0ff6304435e8bc10d9a1fbc17d86ff1242205444a8b6f1c8a1c7c5fa83d5087a10dc1528b17840a0d1235ec7f916de1ff4607841b0ff6304421e8437162e1c7c5fa83450ffe1ff410b820f0d793026226856097cb20744434b178ff21ff460789cd157a0e045b787ff181a106c603859f0a021fec60887ef0d0219dc72287810d96250c6048819118a2f9423c8b17089a13625f2c7f9139a2af420d8c07004a00bc8e08a52939b1fe43ff8c0d0ff630445b791c91c8a1b2c6048c0b0c1e273433e86770ac24384004808b17c947266058b6f0c1e106c3fc87fd181e1fec60889cd0cfa19dc220843d086e1c7c5fa856123920d1487087190d3e0024194846901160a0415d4c0b96de183c3fc87ff181a1ff460787fb182219f433b8443087a10dc5e086cd1c8a1c7c5fa8561068a05a434b800f174f099c10f4b6f8ffe1ff420d91ca962f01bc3fc87ff181a1ff4607841b180e167c28087ef07021e0449f881716de07e441b8b170126294c18080fa96df01bc3fc87ff181a1ff4607841b180e167c3fd8c110fde471c5b786cb14a6025c604460f8ff21ff4607841b0ff630444e68c0b0e3a183c8a28013239e2f92307c7fb0ff230443fe8c0f18161c743ff8c0d0836301c3408677087a10dc3078c0909b201bc8e78e450d9a2f0404b809f14a62c5c8ec837f06f647545d351cf8ffe1ff48e5c6950d65183e365844f1be912fe3fe87fb0d36479220dd1df089a1fe43ff8c0d2396302427e87fb18221b2c30787fd181e1fbc21e8437239e01bc25f88d511ae205440c892112be1bfc20d82fb05fe1f1c5e08ba70e361c7c8eacbf5041e0d128e7c7f9239630248e780250d02110c220811523aa294a8efd1cf004a19f43408488a3971ffc3fe867d0cee472c8ef84590d6a478634a8560a3bf1fe43ff8c0d23962e9c8e780250ff6304433e8443087a477c3668bc12382294c01691e0a3c7027400451df8ff61fe460887fd181e302c38e8e450d2a479a8e5d1cb23be391435491e323cf1ff43fd91e58e1a1d0a8f1d1cf004a19f48bd51df8ff21ff460787fb182219f433b871b0e3a302c22c8560a3b7017c00451cba39e00943fc87ff181a1fec60886810cfa19dc36691df1782470452991cb09b201bc04f8b1723b2302c8f191db16dd478e8e780250ff21ff4607867d088610f42d191e096df1fec3fc8c1107ae184c3ff8c0d0a0a0c040fd87fd181e1fbc2218b6ea3b31fec3fc8c1107ae184c3ff8c0d0a0a0c040fd87fd181e1fbc221871d0b362dbe3c0893d127e205440b8863106e242c0d480f70cce05ac0e480ad23222dba8e5c7f90ffe30343fd8c110d9a2f048ef91cf004a1ff460787ef0cfa19dc221843d086e113422c8c0b0e3a166c3058781127a2054478854702d22af408c91caa3ab1fe43ff8c0d0ff630443658cc500e635dc58b51d380d200228e7c7f90ffa)) (q (ReplayFast.packedGroup 6 0x33f41a28ce119fa1ff43ff87fb0e361c3434a8743103a1acc5f784590ff21ffc17789e70d0219dc2218441086e0024448805d00b6044c0dc82b701552fbe6708cfd05de1fe43fe87ff18b2074c56b83810b461fec62d89e70fde1a0433b8443086e002402d805f03722d048e38bef099e0742441c9271105228e0fc8c1a91271ff43fd85510e161d0a40fc941109d0d3634084430882034408942ef8ff21ff43ff8c5903a62b5c008801304fe1c6c1c085a30fde224c3c0893f102e22b449d881f11461a5419a8bd1173e338411282ef083604ac1fb834c84ff1fec3fc87ff18b61ff462c867d0cee10f421b827e97a32f443fc87ff13ce0024009801103a62b5c3fd8c5b0ffa316433e8677087a10dc13f800b00261a5432842ef99c21fe43fe87ff18b2074c56b838103f21fec62d87ef063208dc6168bf1079a0fbc21282f305de29ac0478bdaa3cb2d04309811718d2472c0ab4d03915a10925e8c44300b22f42670c7ff0ff2279c6818ce10011473640a893d0f0133863ff87f908861104217805d00b2016c67082ed23222fc45cf80b314d6021404181d1112a376c8e68dbea3b306e45a051d5887a10dc1a24d038ff21ffc0e98ad70ff6316c3fe8c590cfa19dc220843d086e0044005801304d61ad434a827f8ac20d14625827f180133863fd87f90ffe316c33b866f086e10bc02e805900b6017c67090d9078e17ec6818c2d0f2631528e6c7ff0ff2110421780ad058e0bb45f851638ffe1fe434091630de545fe0fc815b01f6354e4278941106d21a62e78c5490c31a6435941d3a31e4554093806f0ffe1fe44f386770cde110c220842f0012017402c805b00be45fc8c88b41173e354c8e6841b0282313c31a81d302de05b462a8c2d0bf61ea41b082ed0ddd074e3fd87f90ffe316c1eb861303ee1fbc21b842f03522184433881f103621a44b081d30f860fc43c683c7185947363fd87f90ffe316c1eb861303ee1fbc33b866f07ee47340d4886110ce207c40d886912c2074c3e1862f0f1a17ec62a51cd87ee1fe43fe87ff18b20dd43fd8c5b07ae184c3f786770cde05bc62a85fb0f1a43643e1834d12ae46fe4b388a29aa71fe43ff844323222e7c3fd8c5b13ce1ff462c867d0cee19bc38d871d0e3e312c600855b0e3246fc0a6853106c20c642fd8c2d21b205b46a951bf8ff21ffc2219191173e149c62a816f1ac5463e33e8443087a002c0b4517f8cee110c21b91f0a2ab110c21e867d02c943ce0fb816f0c5e42f68aa81a89a87244442946ff85ea1bfa646c0650011322e3ff87f905d21bba634c3d70355317e38f91cc98871ffc3fe82410d7530fe61f89069073213c4a0890a9033206441c4c3f92ce21a2619c18b0011306e0ad91cb03552f4602d919096632f4444ac7ff0ff61fe444a8b3118b5303603582ba97f304545354bef8ffe1fec3fc8c5b112a2f46606800897671a741104b8d8b0a1db23abc7fd0ff61fe462e875718a12cc63678be095a31fec3fc87ff18b61a042218441086e045415f8a6d17c201d43678cc4912b1ffc3fc889493af1ffc3fe86ba912b1b2c3688bda8ca31ffc3fe86810cfa1224359427f8e3e42f20e8c1d10ff21ffc61f87fb188a19443668bd1181a09fc8f6465183a2366c13f87f913ae1ff43fd865123b2391434a870d0e8a1d0c1958533112a09044508df5117b120c23448a188ae225e8dc820a912b07448ec8e4511271a548df481d8ffe1ff412e86b48ca3203c13f81d10ff2275c33b8443086e0024606805b03721942407c27f03a21fe43fd8c450ffe30fc2208437057e2f444078a69181635dc598480f83a21ffc3fc8c3f0ff6311421b8441057e2f443668dc104fe275c340844302220f560318008854b0b6c11d427f83a21fe43fd8c450ffe30fc3fe86770886110421b827f054a0afc5e886cd198a322c0de8b3100e229a401e803f0d750a9613f81d10ffa1fe462187fb188a1ffc61f87ef0cfa110c21e806f001647646458c5f02d21b345688bd10b460e04047878114d2251c180850501f60a0e40e883c84ff07443fe87f918861fec62287ff187e1fbc33e8443087a10dc012889302d22b442d1838104fe29a4047808d17a22cc43668d27238e045c38d91d484ff1ff43fc8c43088610f4012867d112605a456883810b4607e4009806f07aa2ecc3fd8c450ffe30fc1808505005e30cc35482a517a2026459883d704fe2fe419a871f022e34aa13fc4370882074415b87f913ae1ff462187ef087a0d1438d870d0f021a4c49f827f0506205c5f78c1b115a0fbc21242a58fde1b3415286ff1bea248c2298817117a24fc407878110ee1c7c1054893804a10f422081d10ff20f545d9826b00061fec62287ff187e1a0433b8443086e0afc08a8bd114d21b346e08cc500e2039c5988cf903760b6c142817f01b50f5601287f90d0219f42218441087a0f5408a8a69005a47a21eac7fd0ff2310c1bf8241004a07443fd8c450ffe30fc3f7867d088610f421b816915a21ad42d1802d0d2a29a41a2808f011a2fe45e88b310e3e1b348e341d1991a00440e8918f07aa07443fe87ff23c90f560e88c8d042300448bf41d1991a01bc10287f90ffa1fec62287ff187e1fbc0e88c330a020a945e882110d650cd63fe87fb0cfa19dc3a287470e161562152c2fb0d9a0f5415286ff21e622520e8cc8d00de) (q (ReplayFast.packedGroup 6 0x1ffc0768375189609fe08c8d0881db1fe43ff842f0cde03ac093844303da2e7c4f38437038a05b4616881b189620d456b811904fe1e341e3806b01da002241ac0eb024e455240dc7f90ffe10bc33780eb024e110c0f68b9f02da30b433e843d092f0dd422dc16515ad0dd63fc87ff085e19bc0758127088607b45cf87fb18b61ff462c87ef0cfa19dc2d18381025a04ac627841b0a4e161c2fc874f0f1a0dd438f831918010dd61eb86130f8647143be427f8ff61fe43ff8c5b07ae184c0fb81d30ffa31643f786810886110438e859b0f8625644ae8961102a205c40d884d121223cc43386670a8e31a425a880f092a311c27c84f514d630d408a91eb009200945da8ad706fe056a076c7f90ffe10bc33780eb024e110c0f68b9f02da30b40e187fb0ffa19f421e837508b6312c0b280ed15ae003c095827f08360c643a3445b8ff21ffc217866f024e110c0f68b9f0cfa19dc21e816515ae04b46278527078217e21bac0eb024e1ffc3fc867d0cee110c21e800d002a059456b812d189e03b462585270ab103b63fc87fd0ffe3164221843d01d6049c33e816515ae0e04340844103a6045453587fb18b60f5c0fb87ef0b2a0dd440a8c9518ea22ac0768424827f1ffc3fc800f08b6118461a8c4b06ea20d2075c869027e03ac40a81d30ffe1fe44f386810cee110421e8437085e0afc26c84d517b623c45f7913d053232ac03590e50b2a125c625845918692fbe47887f90ffe074c21b8441027e0afc5ed86770d0221a426a89e7088601c414f82a114d6360c08a806b21c923c63fc87ff027e03ac40a89590ff6316c1eb86130ffa31643f78c5f0f8e300438d91d490d304fc0e987ff0ff2110421b81d1057e2f6c44a8077198904fe434813f001a03ac40a88f10ff61fe43ff8c5b0c26074c4f387fd18b21a0433b8441086e2fbc26c84d5089a116434f8c4b0e3a166c2a3811915ae01348728c0d043d2fbe09f800d03a2275c5f7813f03a200343fc87ff03a6279c220843d086e10bc6588cc5095e225465c82bb186701ac00449d783a61ffc3fc89e70d02110c220843700e601dc4eb4bef827e120c43449d794d62f6c08883d505752266429881b128a1e02235c69f08d521a609f826713ad04fe3ff87f901d620542ca8c4b10c621a409f87f90ffe110c21e867d02d22b5c08b8c010d0211040e9811514d630d44eb8497041e01c45ed48698ff21ffc34084410886074c08a8a6b0ff6316c30981f70cee31a4039880f09b2116461a88358ff21ffc34084410886074c08a8a6b0cfa10f40b48c75005e2b5a2cac7f90ffe1a04220844303a6045453588f110c61fec62d861303ee1ff462c86770e3a166c1ba8c690a8e01cc22684d9101d0dd63ff87f90cfa110c21e811906e9125e3fc87ff0d02110422181d3022a29ac33e843d18de00bc1bac16915ad04fe67e87f90ffe1a04220844303a6045453580eb102a235443187fb18b60f5c30981f70cee19bc09f844d08b2074403984ff0352329c25e816b21b2122c66885fb10d104fe33e867723521582075c7fb0ff21ffc62d83d703ee074c3fe8c590fde1a0433e867708861104426893d01d6300409f8ad70b460e040ac8157004a046408a8c4b14d600b40178bb5186a0dd4102820f17b601c48ee82f9089a11640e884ff11310dd63f7843d086e2fba09fc67d088610f40b281d30ff21ff43ff86810886110409f8a6b022a011c02486ba827f1fe43fe87ff18b204fc62780eb18020dd424b837f106a2ed224bc7f90ffe03ac600813f189e22ac0fb87fb0ff21ffc62d83d70fde24f43fe8c590b2a0dd421289090cfa110c21e843702d2125c0068bef868a1c6c3c044978ff21ffc4f380090ff21ff43ff8c590b2a1fec62d861303ee074c3f786810cde2fbc5cf863507f2199c5f884ff09f2203c62380d7092e13c25f7c7ff0ff219bc221813d08360fb41fa8c2d17e2034c0c44835888610f433e8169004a1fe43fe87ff18b2165448488350ff6316c30981f713ce1fbc0268041186a140c333919501f218d462a80ad173e30cc8c8437583a61ffc3fc89e70cfa110c21e82fd05f20bcc5da8bdb17e244ec13e81690082002209fc7f90ffe22ac3fd8c5b07ae07dc3fe8c590fde04fc0a08b9f08360dd41fb84250ff21ffc0758c010ffa19f4221843d02d22fbc64b8a6b008e1aea64bc1d30ffe1fe44f382fd05f20bcc5da8bdb17e2010489d827d00112fbe3ff87f90092013453582fd176903ae455886b109a1fec3fc87ff18b60f5c0fb81d30ffa31643f78681088611041bd82ef15ae2fbc32985950b3e313c61a9155027e05045cf841b07ee10940eb80ad022229ac07587ff0ff219f421e841505fa03a45da81d7009a2e7c09f912481d71fe43ff87fd18b22fbc2cf8c350b2a313c329884d05de2b5c1bd88ab10d61fec62d83d703ee074c3f78c97027e05045cf841b07ee10940eb82fd01d62ed40268c6e97df1fe43ff87fd18b20dec3fd8c5b0e3e24f45e8c7ef0f010bbe1bd81f70b46045c0ab41d38ff61fe43ff8c5b0ffa316403781d315ae07e42d1838117de30045e891e50cee110c21b81b90ff21ffc17789e722f1306e0fc8613022e31a25e8c7ff0ff2074c56b8bd1173e2fbc60082ef13ce19dc22184370012016402d91d9022e34240e08cd4957b1ff43fc836315792fbe670843d086e) (ReplayFast.packedGroup 6 0x244441d41b98602141407b40ef8d2a1c6c3fd87f90ffa31743ff87ef088619dc21b80ef05de473c19a81bd168612f456c83810b461e0449f8941106e06e48f586b4837307dc01280eb0ff61fe4220843714da013c180850504ce06e225ec0ef0d2a302219ac0ef0d2a1fec3fc833518122b6219ac06f01de009438d87fb0ff21ff462e80eb0fde07e41c085a30f0224fc4a08837066a474453643358ffa03bc8e786950ffe012c35a42ef81de009434a871b0ff61fe43fe8c5d13d203ac3ff87ef088619dc21b800f00160cd40de8b4303ee0bbc61b86bb0a02167c020803d15b229b41c083010f0224fc4a0883701f601c48708be085df1fec3fc84370cee110c00581bd168607dc00680250e361ff462e80eb0fde1104021803f15b229b41c085a3060214143c0893f128220dc0dcc0fb00e20afc5f040ef8d0219f48e784890ff61fe43fe8c5d088610f433e816915b2168c1c0871b0fde1e044a2891110a607e42a2812702b2473c49f8941121624f44ad88d50d0219dc2208437089a1d5c25f86ff08b231140dc81bd022a2d0c53682ef005a01cc6018bb701de04fa0dcc0eb09fa1fec3fc89e90fde110c33b866f086e01bc8bc81b91686184433384bd091617dc62b85c10b8a35b237fc7fb0ff227a48e784bf0fde1c6c221843d0cfa05a456c87fd18ba151409387690d2a19dc21b8c4d08da04645a181bd01121eba2a2d1cf0d0219f42a28489097f117425f4545a39e1fec3fc87fd18ba1c6c221843d0cfa05a456c83810fde168c3c0893f1282248c34a89e901d61ffc340866f085e12243ab858521661c343a18459188a13f441a854518220dbc35a823717e62cc437f48358ffa1fe43b6481b86fe0e045db804d15b1205e280859f17812056383880f8d2a1a4a401c9290df904fe09f81d08f5f1a6c3fe87fb0e1a1d0c23080088efb19dc26c47578d36224a2a2c7fb0ff21d5c2a28c508ed307e41c085a31132055a2cdc91110cd165638386928a8b04c46a344978e1a1a4a22dc69b0d250dd61ba8b3f165205cc57b437586ea2e0c0b78c2a8837116426c41d383a222540e9437582e205b45ce4333874209da18ec7ff0ff21bb20e9c7f9088210dc66282bb01db03b450c8077149903b60398075160d03ae3ff87f90cee110c21b81d301d606f45a040eb83a61fe43ff86810886110421e8437085e03ac09380ed022a44e45358ad706ea07440398c6f02a2325209fc895198903be2208437041e0afa076c0ed03a61a0433b8333083607dc3fd87f90ffe316c30983d7004a03bc625813f063a06a40e98441086e01dc5ed91a9057d106e0fb87fb0ff21ffc62d861307ae00940778c4b027e0c740d4867d0cee1584007837513ae07421bac67701da074c34084d4863b03b40e986810cee0c74199c4d5101d0c763fc87ff004a03bc625867d0cee0c7438d8561001e074c19989d719890cce3fc87ff0ff6316c01280ef189604fc33e86770e36158421b800f0ab603b40e984410f6e22540d389d70576334436383bf0be21eba18ec863102a24f43fc87ff106a2b5c3fe8c590b460e045e841a79ad212cc64e413f81d6049c3ff87f90cfa19bc221843d085e05ac0f68b9f02da05bc616849718a903be07680eb024e1fec3fc87ff18b60f5c30987fd18b21fbc33e86770cde110c21e842f0e3a166c077816b03da2e7c0b78c550bf617dc3c6851b0f86257440b88f30a8a046422d40ef8ff21ff43ff8c590ff6316c075812707ae184c33e8443087a069a076c0eb024e1fec3fc87ff18b60f5c30987fd18b219f4221843d01da05ac09f802501de312c0d3c45b0b3607dc1c0811902b6472c0d340ef827e03b43ff87f901de31542f780690cfa19dc2ac87ff0ff2279c466427f816a33e209fc7ff0ff209fc09f8c4a84ff1fe43fe87ff18b211042178437087a03ac093913915ae0e042d187fb18b61fbc38e91cd0b2904fe3fc87ff01da01a44f380090a661fe43ff8441085e10dc21e80eb024e44e456b86810886074c08a8a6b01da03bc62a85ef04fe30d40178c6f190e01cc291880f11ca04fc4018c7f116e115a13fc67d0cee11742ac40ef81da01a407581270ff61fe43ff8c5b07ae066c4f387fd18b21fbc33e866f0886110421e8437085e16e407786530caa18ac3178629188e2e7c62781f1015a033c06c8a6b17e216142c582f30e221d3c0cb80090a5e09fc89c8ad707021dfc3b7893d06322054600889f0e3e045c199427f81d6049c0fb87f90ffa1ffc62c87ef0cfa19dc221843d004a003c07c81650ac220dc56b871b102e0e0449f877c81df16e407680690336065c076816b01d6049c3ff87f90cfa110c21e816501de2b5c08b8c0106320c7420d8131189e1ff43fc867d0cde1dbc2c540ef81d6049c0e987ff0ff219f4221843d02ca32540778ad681db03ac09381d30ffe1fec3fc866f088610bc0f68b9f01da31540b7862f193a20d456b812b083603bc08b8c0104fe35ec36283190f5d09fe3fd87f90ffe316c3c98319185903be3fc87fd0ffe31641c085a30ff6316c1eb861303ee074c3f78681088611040d38863102a2134484815b0cce00940778bf881db03ac09387f90ffe19f4221843d08b603b43fc87ff085e19bc0758127088607b45cf87fb0cfa19dc096812b189e106c1ba827f1896149c2fc85870d8a1da43d643758ff2)))) (q (q (ReplayFast.packedGroup 6 0x1fec1c787350f15205e0ff81bc900709ec8be47c7861a0aea3bec445066e0ad23abc3d70f891bfe0078697117905060a083870239197e334866d09a9182e2d386450a121a122e2c6ab0d5a014a25ec667187e075a0d5c1fb00e618440d5437f8fe6182c39187c684fb0004860817482cf0e042d186671072055a09fc05f094104762d5816481df10dc21e86770cfa110c3fc87fb13d203bc13e881b027e018c0b385610cbe0dfc62681bd16860474601860f06890dfe13e8167027e018c40d80ef0ff61fe44f48d2b0012003437f4167903603bc3fd87f90ffa317422186810cfa19dc22084370cbe045453681fb02ce049c8eb8ad90702168c1bf8941109e055c2b081bd0ead059e3fc87fb088610f433e816715b20dfc4a0884f0d02110432f811514da1ff462e85a3070207ec3ff85c5176e1ad40168699097a056a2e2c7f90ff6110c32f843d0cfa059c56c827d0ffa31743f785a307020dfc4a0893f0f0204fc03189e90efa1714004477d8d021104221811500c619bc21e8437085e09ac16d80db03da0efc15f82848b8b03bc3fd87f90ffa317410990bb0b890dfe3fc87fb0d021104221865f022a29b440d80eb03f609f4056883706fe06e209fc13f0cbf1fe43fd865f04fa0164401413f903603bc3fd87f9088210dc3be813f001a0ad437f8be11b3a332c14b8ddc827f19dc340881b027e134413e8065102d04fe3fd87f9088210dc62282bb17c204fc03b8d7716851df63fd87f908861a042208437022a29b43be82bb0ff21fec6228be100ea04fa3bec6810efa206e13e87ff0ffa110c3408677088210dc40d881700b201840318065037620d408a883b8d0219dc2208437057613540e948358d2e120c359481b81de1fec3fc87fd18ba110c340867d0cee110421e8437001e004c00a81bd022a0d140b48b4314da300c56c81171a5631d4390802f189a117461b48178ff61fe4401c9e900111da616d828c8eaf313408c8b4286ff01bc3fd87f90d0219dc6bb84d9168601cc622433586fe092a13fc26700a509f63fd87f913d2110c340867d0cee110421e8437066a044c536827f0eae05a40de8ad916861da408c84bd189a200c8bd8c4500e6002409f916304fa45f2401c8030d3e2fd2401c27f0d020cd43ff87fd0cfa122443086810ff61fe433b84d915a231123abc27f0ff21fec340844108860cd40898a6d0cfa19dc21e843702d206f456c8b430eae005425e8769992a31d40738cd48cb7131c02f80a284ff1fec3fc827f168601bc340844108860cd40898a6d0ffa3174075867d087a05a456c865f0eae11343b48c37100600b45db865b1a35200e19a87f90ff61a042208443022629b413f8b430eae19f407587fd18ba01bc21e816915b211343b48c370d2e197c3ff8c750cb61ad23b4c5a30a0a0c040fd802f01f611e441e88b511911d5e3fc87fb088610f433e816915b203bc34086770912158461b8c4d005e046463a465f81de004c00886ff1c3109fe3fd87f913d21d5c5d0827f0cbe00223abc7fb0ff227a4221866f085e07bc8bc865f8026026c04c875717c109fe3fc87fb0d0211042218335022629b4075866f00be021c04484f117c2311462486cf04fd196e07787fb0ff210f421b8b430232045c6268c0308b20d1410780aa897b03bc3fd87f9088619dc21e8437037a0d145a1811718050cd63fd87f90ffa317425e881b097a1da4241865b0ff21fec19a8a6d03f6009432f8911107603ec40b892b116a221c492892712861ff462e87ef10062edc026826715b2168c37f8780902f03ac3f786fc900701bc3fd87f90d0219dc22084370496081426c82bf188a01d45f0465f897a120c32d876901d61fbc4014335897a120c3b4802501de1fec3fc87fd18ba110c34084410222012c024806f176e2b641bf81f90b460cd440b8c4d0eae2f840498b430232197c0ad83cf10a6300c48891d5110a081412547578ff21fec62280ef01d61b3c7228df50eae349a40bc0ef0f5f19f433b8560866b1fec3fc87fd18ba168c03780ef0cfa19dc04b809517c22d0c1e983350cbf046430688a28cb7009407787fb0ff21ff462e80eb08861a0433e86770882197c32d850509fa29b462281110096012404b809500de2edc56c8be116860dfc1e988a302320cd23b4c0eb0ff61fe417f8301176e012c536475781de1fec3fc867d0cee11342a18334897b1fe43fd84bd15b21ff462e8c370b3e03ac28080ef0ffe1fbc21e84370d76099c023834514da300c180837b0dfa1acc4928697124e1bfc8f344bd897a049c3fd87f90ffa317461b859f01d6140401287ff0fde07e41c0815910a6215448888b5128a23243c08479089a1aec13386ff81de1fec3fc87fd18ba19f433b843d086e0d142b085c598061c8462644bd8ff21fec8aa8ad9186e00943ff87fd0d76099c25e87fb0ff21ff462e838101de03ac3f7867d0cee10f421b83451806171440b8d2b089a046c19a44bd8ff21fec8aa8ad90cde10bc22181f1174230dc01280ef180e34cc25e8cdc8b8b1fec3fc866f085e110c0f88ba1065e341466a84bd839e12f22a2ce451b360cbc693454189e20bb437944bd83ea1fec3fc87fd18ba167c075850101de1fbc33e86770cde0e040968c510b161d3c3bf893f128625144a089271222242c46288530cce11e40ad8541089a0cd62b08c4c85df) (q (ReplayFast.packedGroup 6 0x31fe1a0824f17651d36483874d08ed0ef61de844498eb141487a4c6f8c4e31a61f5881698bf204c62ec39704ed24f649e91c30f85316e16a8c59849a08ea266c4cd08d9315e20481f098ab039c03e4c518ad63e82627c4af0a72115a626c2410411312e1a3823e989312bc22b851d0921311e2499119124d256e2e5895a988b201c000909910de30fe13b8c39841a0e5c4964bdb91d2239484c886f17b530de00d880c986b431443b4c2d9052223a615c2e904752b4684c888b121609d424786d705822b4260cc3e90fa5302e11f823d058209046054c17a13230461608274981b09e4160823e9817202413a49398a7225323aec6f10dda0b043ea82750eba24e44464c078032039c403882700f9300e43b888f17b530061b0823e97f30e5c5fac71706c20ca25f9c36123592fc614c84af17da123a5f7c8b912161b625f6c8cb11a621bc5f0c81317b7082413a8bd984820b0411d4bd180b62f060099122976f111c384845a976b14dc2904ba1921e25b25cfc7b50dee1b4a5cec69f08d92e3645b8a4f05820e5c13c4b83867e279a5a1c69f002a11b25a0c29f09661b624f3c71707860c9a4b3c0150445256e88d8926929b14844a5d0cb08ad250638490ec926f12cc24749318dee1b5a496c32b064d249e2e58524923b4724483483b84da20ea3bec3e10ef9059e0fc8166922f181c87949138896459a488c06913cd1cee2ce873a8eaf1fcc3ab490583ee31a2481c38b22691e063fa87808eff1fd43bf41a983ee06a23ecc7f10fb11f6e3f887da8faf1fc43eb40f383f603ca07ac1fb01e903ee0fd80fa81ef07ec07b46f98fee1be20adc1f902b5055e0fc815682b307e40ac47c38fe61f0a3e2c7f30f891bee3fb86fa91c3244448148c792222382453c911118d21b6488886c9023229c408485f914e217a423c8a7108d20ae453882a90bb241442e4845920a2112414c9051051237e49388de91af249c46b48f9928223e2461c941118524064ad890091ff259c47f490d923a24c242dc91d10b5210e48e8842921724dc48b4827926e209a411c94d104524264a5892c8ccf244c3334907921a199a458c90b0ccd22be48486669123241c333442591621092400c8af084900064008000902320440004867888e22420eac1f503a903e60fd80f883af07d40eb483d83fe20f204cc09910cd1f3e3fd87ce909b1fec42648638406218a41ac2031069196e009865a823b080408e446b802a11aa09fc449027d200e1ed880286ff0f441bf41b983f606e259fc44722e106260fe818896630e2c8cb4b29802243ba58cc44722892c1e3fd9132822b080c08a410f8406043a086c2030219044e101811288d3111c2344111840604420dbc1ff036d06d60ff81b4837707fc0dd44a38892128a0f8c1fd03e107b60fe81ec88cf111c233446d888e11b2296c44b0a5914ae225852a8a53112c2944af78fee4242232c44708c914be225852e8a63112c298449f8892127a253c449094d05a6100816882cb08040b244a188921282252c44909491f4e3fd87d28f171ff43c541eb83fa07aa0f7c1fd03dd1fb63fc87ec8fa31fec3e847cd8ff61f323e5c7fb0f95213e101884e8dff111c37f41418402050256cc06b22152b5e2218dd0915b092421288ad110325044404ad18dee136c37848b3884a199c8ac88b2915310941d288a5115129b64548424916b109445a88b294d7076406e4a5580b203f40524a4f83b2469a45bc061116d194640e86509137259c44d4a4d8ede0db45c6476980c61da24f4c6c713d1234688a88d09017202c0004a1980c6038a221c7ff0ff21a0433786c30dda1bbc17184f1149e28642218a4c8187039c0614855801645e2402c8050001110e0358443085e1c442f783bf06520d9442a4a4f8ff21ffc36186ed0dde0b8c16084db0ffa293438c8a190ede0d946768d63018a34fa526c7fd0ff219f43378a190e2642543b74a19a12638743508db493d31fec3fc8717127d23ee46f892711f5279e2f784a693af1fec3fc85ed0f5524e648e893892a324744a8495d92aa1e724acc437085e43641e3493f87821eb2047c08f057d24963ff87fb01d6314c3c88c2491e7173c24948f19c3a38342b58d3e91ab0d840a648c98f3a43c429248c583b2053245ec7910f1e435a45bc1d901c522ae3ca879301dd227e3fd81d118321e3c60a4899994e0a7c6df483b891619dc21b8443037620ec34084d50ffe1fec337842f078e17ec45b889f1132069c52a8b19182e302c60c41a78916069c2e7889291331ffc3fd8898913f22dc340848b0cee13543fd826f11562fb43c8889e916f122c33b866f0bf61fec45b81a71126173c44a48b7891619dc33785fb0d021354451889e9157122c0d383a11125228e5e187951791227e24586770cde17ec34084d519a235ec7259097053e2f0c0b98b4e913330945908c291816295a0d3c1a71ae522565e2879117b1224e66884b31c95221e5278a5b017e289a434c0b5016e2d8a417cc3b18721b345e440c58382007c0628001216a20ba39dc1f702320df40ad472f8e5e1cec349486787ce205a0dec67f0ce60f8c0de4863861a0442430c6470b05215622581990a6219240f8485386ba0ca42018144909f146418a8112909b0fac3e8483d801606da41cc50f0c2e1a1237ec7f70df920d628b81108f9f1cfc30f87ce9037) (ReplayFast.packedGroup 6 0x36c48fb90190e2e1a4c4de8d4704c2321c13284450fc60edc3d68327067e2c1a643c7170676321a6a3c21f051e351c7b751ff8002429c5b351fd8b6205928fdc01d102145468a887daa3e7222c24851e5867e0c928eec2c105fe2fb435082c120421afc8f98f1d23ee47947e385cb0922232c853909723ba40628f2c6a123c947e67688f6f053e351e6a38c4ea3cb408435f9097203247dc8f2848f09b622dc7d2856b12723dba8fbc4af212e40628fac5391edd47ce35086bf212e406425791e5091e02f48f8cf6f23df34fc62751ed84ca47a61a08bb2a3cf066c03f51e59196429c8eecc4f1edd47662dc8522a3af144c43150e18022426a6e8c54316cd2fe614f807c97db094c11d49b9895211b248ed0e111a522b62418dd08fc3115c299852e85ff247417f88ad17da1f82352c6a50de11f8622586bf0e9e3fc489284af17f214cc4dc87e1189246a62dc8e0b9c1612424dcc4af137243be44791b708ad382e46590a708ad2fe68aa87150a5e14b42dc85e30922234c44588131372162c7d0867b0b56459c2d38e6f04ba08ec02a805705d2002c08849b997f226e25f6d1c705fd2d9e257845681570b0413c40a78156000c05348ad85fe247422586bf224a1d3c4568bed16ce1f8635f87150a4e16942c586690fc2381e3d987ab07be1f4a5f6c29922712d9e62485330e2a0a6422586bf0d261a5c8928bed22aa16e42f885e3092212bc82f8de51bd23f547c0919b065e302c43b887310ea211484c890d024a09dc394835b06c20d440b6875303da11145b383e116a522b63a788ad0e2a0a645f6852d08961afc38a86930d2e0a6429785b90922124c25984af09b63b8c70385ab0aee3eb47058e7f04ba439e00580549c17006c6224e078e2a112c35f86930d2e37a46f285e3224a46a42c58701228a1bc43c586bb1ad308dc60548ad88961afc89287150d261a5c14c846f0d5222b411d905f058209d4444886f23363e025f8c3e50fa52b461c4878a915b0a646b442ff923a0bfc45682ff1ff522b68598bf10d7e089414c8e0b1c0e416c2578d6915a221cc45c820d0412115c456872321cd2fc685986bf053208943c68e0b1c0e41e482d8695095e2fc45688bed1ad221cc45c849108de13d4106820908ae18ac12088ad0c02166448786b71112258437b891521dd4746439909904ed2476350891d1fcd473e2dc852f0a66472e69f8456a1cb007c408491d8532472c25786a11b6636bc35f8ad11ad221cc45c820d0412115c2cc88ad111e22248568915091e124436b84f50c56180448e8af6915b16641bb84af053209dc13a83c907de439417888cb115a123c24884710c56180445951cd8d7e366a8e5c6a105fe471480c91c78d2e43fe38a844b21fd47163509020a35317642f18684a32f007c40651718aa214b2624c7150a61177e12d823a85ff0bfc2ef8c4922e224e47b15195a23614928c8cd3f08a545ee35f9124a2e342cc17f8ff0a2cf006c403514584b60d5c11e4b8d835a06423c4c01b1015177e62490b305fe1e2462885df0b962fe424888d3102626e613c82c11801177e8aa86bf1fe2122c1368fbd171a01bc14f82b90bbe351c22b45df9fe2147429b8fff224a26e44dd85df09ad2e367de91551fe236446c68ec500b64514247849109b616e428e8b8d1cde097411d823d05ce0d5c22283b1035a065a5c6c457117222fc84c8811171a456600c8f16a28b3fc446590a708ae14e47b14c4985fe42cc2578ff097b7124c88c8522976f1afc5db42ff8f120a648598c4918162f6c5f682ff124e12cc2578ee31faa016c6f48de522aa1afc29285b907860d443e49144a2ab0b54848c25704751d767c0853b20bd0bfe24885bb05322fb424784db18160d1c3c686bf15a221cc104820d048208ec16082751112245436b86d90dee0bfc27b83d10eba1bf438f9090a28b1c5c4f383c3068a065c1f587b0a277007c622513986c2302a89ac19303fe06bc34251338f161aea895c53b0a414496384880e988f172c6234c498ad6449414c86bf15a221cc45c8bed041231241208fad06c208f2892c4af0ad63eb46f28de917ea0d848a083ab047e08f416a825b088944560078052a217120c58c50f391d61482877c6d70da60a743e150ed905622fa872c3ef10de429c48a820d0412114c36b83c906ee0bc428090f4a1c3204c13a50c1848a08226e8c00f16311e26350878890db21b42124d779de20cbc7524ced89c6237c48347899ba23f9c8598d7705321afc6da8db1203212bc5688873117223a4106820908ae249c19582410a6614dc7e390250e121a543a486b70f12149438185b919d935de35f846f21660a646bb50bb8d2e004c58c84690b4a187434243938d6e1acc1c990b58b521e2a859c6bf212f1c5c6cd5095841a433413a509385323112848c7c3238624826e8c6bf1fce1c5c14c8d9b203212bc568887311720834624832b11a6317e62f83269b37111c8954d77a03235a625784531a8f2b4445c4d3fa14e0002699c39721b934ae2dc84909a370b1c13a4d0981fa014a682c015218a42b42e584910a4612a42998b9c99f3094410d4ced87621f22670c1510036337609c8cd59096202a65cc29f0966301a653c0191019325e40888d3091d32560ec80da990f0eac19343bda3921bf21d8c3b107791f2638486bf0f661ec43f187c90889))) (q (ReplayFast.packedGroup 6 0x372c34f869b00260adc6ee80a91bc21edc4f485fb078e355c2e78c530d9e22524f4c43708821a7c15b80130d0e1ffc3fc86ef0dda0864340866f231a034427840a98d121a1c3fd87f90f561eb4417805b030e02a23a0c6870ff21ffc37684db0d121bbc160874124be1fec3d683c3105f1fe43fd86870d121eac3ff86ed043219dc3378441087a10dc21790d90bee27a46d38c8b21a51d0634c8c430cee19bc10c87410bf610dc0dd868109aa1a1c3ff87f90dde110421e842f057e29844178c9d1b4235ec66891df05420b8c57e81ef198b05bc5a74c9d886e110415f81d10ff6173c3c78d4f179e0a8464e482f8ffe1fec4174a61886e110415f8c430cee19bc10c87410bf606ec34084d50d0e1ffc3fc86ef198a35cc72585cf17922cbc651807105c6044453047418e82310e34b8cb08e8310dc2208699057e0864340867709aa1fe434387ff0dda136c3fe87fb087a10bc6218d9d1c96368466882a1091e2f3c5e687411195367610c86810cee13540e886870ffe1fe437782c10dda136c6ce87b7117a110c6ed4d9d84321a0433b84d5086e110415f86870ff62f3c6518ccb80ce0efc1454c438d321fe434387ff0dda136c34b86951c8a36746fc8ccb0542123c465886f214e0824229846f1885477e34387ff0ff21bbc16086ed09b6392c6f08cd1053e2472658c441087a10dc21791df096632c425791df9bea12c46625163895e477a857c3610289387602e80a494ab002c52a4e19891e42b443b4e0d8b96148a6f4d15711612f7e237845497a714dc22a49d7a15e124210cc44313ae086456b4a4d8952029a3a0c71f0aaf21bc106421984da086434486870ffe1ff43fc86ef24aa293470e85570e821d643a98bde8e83385414c86991b21155e337867d04321a24343826d0ffe1fe43779255149a160c70a87410cee1a5c34a86991bd2155c70c8d910a6e0a645e94a4d8ffa1fe433e866f1499275e22084370d320ada3a0c2191c19118e035828b094a0e5c2dc879a81df242c36b40eb81d61b2c0774219a4ca458c24e868723c249ac23189d70d161a2433e866f087a10dc2178443078e499c193858b0a5a00243a082190689458e34391e108c61a2433e866f094a0194035853122c649a42c5526b80d217bc25252678ffe1fe455e9266a3c34784343844324ca13b48b19269957a49528f0c4630cde499424a86890cfa19dc2c5852908be47825b5cb7916d604c454252658d0e0c72929c06b051547561368cab074235cc14c8d4ea35701ac14644638d0e118c18e47af80be131c2514463a3561a2c34485310a5a127400484630d2a1a243d7852ca357494c932925308861a1c4eb86890ffe1fe421b842f23aa1d0429785ef078e46ac1b09267a4aa1bba929c4430d0e275c3458689086e10bc1938325078e050c03485ef24a6064c004809b0949475634586890cfa19dc8ea82190ac2002424e852ea4cb10f421b869f0d360d1292ec7c1116530c61749234985f1ffc3fd8c2f0d9a30c26e0c2ad0022087a655c441087a10dc2178e4b1b420a646f04ca39b8232ac6c1829f194532ae14c82a1195542f603990bc9c67003492e4dfd9c6612bc6fe526383ee0f4c03b90bca4c3003c234525f8ff61fe43d587ad0b720e5c86b525d84a2087a92dc32f041549668538888a4af477c6c1491d923a123a92ac7ff0ff2110421782ed09da1bb24ebc71513ad494e33b84370bde205c0c9495184820a3c104488d92a22232928c3970f59493e14782748a3f14dc28f524d901209da91ec20910ee48f4439524ba15a1242924c215064d491e0258112a48b470c457524380c2064404680daa48312a42998b42a47f1724292523da15a426424988ab04ed48ee03383c5051948e61df828ca32b17248ca5237852e21bc104523584a208ea919c30702222154089441f83f6241c4588819103e03e420f815a821f000c088810f062201528c0c6730cd616c42d59180a46318841ee81baa45f18542fd522d802a11a2915c3e7057548a620681eea44f1c542f8852ea44b038c06e9223860e0452910c01d1d11487e00e80231cd148762b58ce0a43720ac4695219828a16ac0b45217a38645b290ac56b0a41484e84c9166a42312bc22b84910a6616e4297520fa1b609da906c253047944260ce807f104e201a4dec9bd0e2a112c88482fea41717c46245209849e0d4411e52078c9a07ba902c44b22f1480635f844b12814716225919c9adb202c42d81769a8f01840cb4cb987c20c0c22249bd8d4226f46b682ff24020bfc34c86bf091609b48e2915519fa2fb417482e71a8e00440068eed1d1232e479c520381ce2fe25f8c7b30f5a18645f84d6d937a0bfc6b6920184a647126b6ce091c1a48048104cbf997e32f42224d6b9ada35ac222520198b6005434f821f044208ec11e83e105ce0e0c22251f98e121cfc3d851f7a1b609d28eec5370e5526f635089bc9a8f088410f833723b926f617f86990d7e42cc4de8d47000a44a2767c4b3095e3b3a6a3c2ff0d321afc245826d1a8e45541298cfd05ce08f4110821f070647761f0917d088a19e434181ff0406133c0518717000e1a4a6a3c2ff0d321afc6da8db123ee406438b8d4704ca09846438445076e3dce2038328960f14dc7b949bda1660bfc5f689bd00221afc8fb91f9203126f617f8bed21661a6435f91dd1b6a) (q (ReplayFast.packedGroup 6 0xd6612d8359047901160228cb88efb01143e44685808a42ea340c04522690ec602283b08ca3011441c460b808a182a222c0450ef9110e0229174888301148bb4437808a240a18ec045230509ce022868481531114022c04504e61b1422480a9225109ce56b8809088610dc2208045159a1a343ff87f90dde495467e82b7063a13b405487fd0d661ad4340865104e647546518069098e004c0524809959a1ffc022868d08861fe4377925519fa3644566868d0ffe1fe43778045088649543fe80a91ad21ad2139ce1515ae2b3434687ff0ff21bbc16080a90ffa1ad41208baf053220241394baf8ffe0114566868d08861fe4377925519fa3642231c6d50da60a3c2548462965f15145cd46818d0211049234acf82de2c9a566c045089202a455ec6c10d25299e5f48beb0f1e2f9a531d1b712652986862893292b330d42914897912e1152492c4c70dfd2476147828891e3135445ec013099d228e14f8274913318ec1fe9188912b1e244258134912714dc4a6483b8e2a444a40ec70f22251fee5978b8b02da30523f7c5f103251d065e18afd02da2d3a33eccc515f919de56e8b5502e22d2a337c5270bed150607e805088bb1b1c1e2828a887b054c459442f8702168c3bf86fd2392250a0e9c015043d07464a7909904ee1b443cd40eb80164812022c1d1008a117407584431c0a19dc33781d312b217ec21782c1087912fe1d08278887b1fec70a8ad71c46358c1d085cf185209e4492888f0d96492a217c7ff0ff210bc26d86f2885f10f42178e14887b1174711442f9c0a03ac22e81d1008a074c56b86770cde17ec22189590ff6358c1d085cf1852249436686cb22590746075822508861ffc3fc86810cde11042178540808b1174702804501521ffc3fe86b50482385456b8d911c460a6491e404581d60894220844301521ffc3fe87f9087a136c376868f03a212fc4ac806100121ad4359804504d5074622e80eb044a110c05487ff0ffa19dc3378441087a1ad4359826b008a47144ac85fb03a112fe22e86770cde17d40e8c443086e110415b80eb044a381405487ff0ffa1fec3f786810cee10f435a86b3097e09ac6048483099e29546588ca314822a945e481d117862f345e78bcb03f613e418085a3070218ac30283f3079a22ca25fc0a90ffe1ff4220843d0d6a1acc025826a88bb436407541d380c202a43ff87fd0d0219f435a86b304ce122422381a7802a0022075c4431c0a1ffc3fc86810cde110421e8437085e22f426d84f101d61afc64586ef1b4e0b0492f869114c103ae07588990ffa1ffc05486b504821a0433788bd09e2136c7028dc719fa19446d188671126386410440eb913202a43ff87fd0d661ad4340866f117a13c426d84431c0a1fec33e8441087a10dc217878d1076207467e865119160ba43a082b7088e219c34681a700c2002406d845d097e07640b480eb1a1e377469b8ddb18f61edc0a88ab081d710dc21e83450886110415b87ff0ff619f433781d3072e06348968abd0a5e162c4788bbd17ae03ac5ea41d3886e10f41a28326834f1a0433b84d50f1a38143fd866f086e10bc1e385fb0376074c45181a7112920ee05487ff0ffa1acc35a86810cde22f427884431c0a19f4220843d086e10bc6d3891d04ce1d04244844710ce005400482bb01aa035c030883a94c338146df80a90d7e1a4c38789bd1b85226605487ff0ffa1acc35a86810cde22f427884431c0a19f4220843d086e10bc5308da711322474008805904ce464a530c443015233f43288867194522f645e8db4923b36fc05487ff0ffa1acc23786b50482110421e8d7f04d60a6424191631b5922f605487ff0ffa1ad43fc8cfd0de608dc56b88bd1b220a6470a48bd98163642455c2991815227e0308a6a905f1b1c91d47418d0219f402591eb10ce12222a2cc2902da2cf21a6c80d12a508660338198815308647028443015103ae365854481530864340867714c202a434387f90ffe1bb426d86890dde0b0492f87410ffa1fec34c80eb123a123c0e88cab11a622f44098c3d188209e417d8399073a227c417800b231e0d345678a6703f20e0463a40eb8d3202a434387f90ffe1bb426d86890dde0b0492f8219088210f421b842f01d6368465588ab04ea1a6c4448e4f10de466c69740eb8d2a1fe434387ff0dda136c37782c101521a643fd867d0cee10f421b869701d637d472285450ac2349c1a2854317fa22f45ff40eb8ff21a1c3ff86ed09b61bbc16080a9086e110415b87fb087a12bc0758d891bf222f414c8d15068a0cbc5df49e98b9e0e8486b48ab9bfa392a44fc3971156227a417c2190d1619dc33791790bf502a634c8741105e27a46e58681043219dc26780a91bb61a1c3ff87f90dde1bb45fd800b231e0d3463d8c3b17621b345668a63005e00b461786a9175d2ec63fc86870ffe1bb4377834d0d02086433b84cf0ff62b3c533802f005a30bc3548bb0987731ec21b8441056e2904552802f005a495a5fdc741105e016c5ddc68b001127a621e8437088210bc6878ddb0ffe1fec34f869b002627a46c182b71bba0d14902845f065e375c29d8bfb17fa1b345dd482f8152086434086770cde10dc217882f1aae37842fd83c70b9e227c530c697099d227e3fd81d118761e4444f40a99bb61d0410c87ff0ff619dc3378441086e10bc25484af01d6) (ReplayFast.packedGroup 6 0x1ac437e8c131252168448740f981f22064400479583fa07fc3ca8791165d1e3e0fe81ff0f1e2b3e5678b808d4f0d8c38983250e260d8c3ef876f071e08f41b187130fbe1dbc35f92e9076e49b46d686a70d5a095c34986ed015245cc224868309e14ba61b192e78e260ca2936c3ab24da0f9419152e587060dba7fbc303057d3d9e30d918a9ec33d847b385391fed4b8e30d8bce9ec314dc29d8f60a5c30ea419352df874e0c9a96ec29704114b6e0fb81fb03ea28140248ae480f307dc0fd8078a5b30e3496bc5b102d14b5636186f098d3187c63452d383024b4630d81baa59f45ec3f652cd828619240f652cb8b2618c433350e78222439c08944d78d92135a04fc09f1be94b2618681148aab154c2aa8272a58f0a6413b52c58d860b8c14652c384ee4b06866820ca29749a42e6914aa57f129428384a6a57b003c23348bd814e028430b88bca5770a7c25989d6a57310cc215818d078d468600191a0977f2efc09052b788aa4ad645d90c325454ace1df8cb8a563193c3f652af867e4ab6386874aa55700341ea4911889224442f7868d0a614aa616f82cf0151133600984cca54f0c9c1c18328a54b131c2504d2f8936125424e8b9c98930ffc1118d2f176530be28387150f921c546248c2f0a5d2c662a48b18a54714e429152a18d82129a235c44708d54a7e1db835f06514a7614b90bf041a4a6e4218874a533002c84d50f18a4643c43cd523b8d8e0b8c91d529784a61ada94ac20303fe10d43418679087e133c54ec0a7153a0ada949c2a104112a7610181ff0022028a51cca39005e2a72948c2dd0de14a3e29c8c40a51b1edc476528b840607f406e5289840607f417184ed01c14a1e2378050a50b1edc2a1832f0e554a0e35186eca5030b8c06d527f8f061d1293ecdb9190643046c9527b887610d421f842d197e14e46575279903e340a93bc3d70f8549d638683248237429c43784550236082a939c4db01b949c63b786db0d6549be4118804a4db1c5c1d587ac81a31434068526b87160e0c11e466f8c2a18f433752698b9a1492933c3a90151499603081d9149e497e0c892578c36205a396c6b50d6e16cc1c7872d0e261e2a15ec04f00aa145c43142b9857210cc15e5255887210c41c182bb0435494e02a804f0b4e145c13947fd860a0c243fe4d538602141437e458d8702168c0ac8d5301f116262c6866b0b11492e22584490c8a13c433d8582a2d311248b45247895612b445852458c9e07c291ec021003239d2890c719248a0ca4890840303de15f491e52458e32102468a81ef247b190c298522d8b9a148a8f5c68d056708fc11e832506521004182838b067a02a2158c2b1056602a23e7c3e50f9d47868e1887ea3bf1b1489b51d58d8213b4251436786ce08fa8c7c847117d4636128800d0d322fb41108e33231308f420383830089460e34f8220a2f30e1c11e517780ba0ab414551758822193c0f751638c321f4289ac213047537061568dc0903b1a6440e4dc185120a2c3fc8dc0977b188c5de40d1860e034408850d98a6e3102869c2ad09b1432e32087a50fd942ee364840707fe46aa857d1b10f661c243e94bbd977a1f441ef828a9c9f102c3f64e4b880a1fb2722c60b0c8a11ac2d28272973b005434f8b9d094a48b42d6863f0c2a142413946518c7a1942711c4b108a537e632492289b8300441568dc11b8e37e41114e198f6e1caa5edc5c917b5385692287c29bf30f646fc4e058d860a226fec6c919720a242008df9860a02a26fac625102d378631088169bbb088c1c5821e9bb70034131821e9baf20ac48d4dcb801a098c1104dc7855a00446e0838b0445370e2d2858a9b7f19240f7485f90be234a6dac00d04a236826d6c2e9047d368e30e82729b43087c1f0822089af01ac25144d389ae19d42694cf9801a33e26cec391028936460a880389aaf17246ab4d4f80c60b6c3618d4f0ed136262f68c489b070a341ed82889aff0b34189823a9af70b741444d738d860a2a6b4c25d0475358e36186f48ca3169c3284d578926446429243af875e0a2a69bc23b1a6e0a326a7c23b1a6f0a241ff8d2f870a32aa693c28d19560a2268ac409028619240f84cfd80ba0afa662c6c305ba33446628403031207c4144823f04760d5c6554cc58d860b746688c3b051a10246624cd18c9a193c37a4cc580ce07ba65cc6c924a532c626d80e501bd32ae18583db0151328e2a18454993b094c35c4c8b8a46211c4774c53840608040068c5298f707f410090ae98eb07f40ff83bf0321314e128804e9887080c0fe8ad298832a3c22b4ad385b6036a547d0cb0a4527f610181fd04022b4c4fe80b5151d30f638c852c98770b7411f41eb8c9207aa617c5a5182b19141394c098fbe1db25ffc5ed09492ff638b832697f712bc2474beb8806190c0c681ec811f0c340474be98e2e0c925eac05901fa002c52a80a3179f0f9c8c54bcd8eca2b4217dc6cd05f52f2e2bf87110a591bee09e816485f70bec37d4bc98c8e102c3b587ec97871b24146828907b60c3415f4bbf804e01ea5dec3e90fa12ec62db839502d12ebe18a81148ee716dc2d5877295af16dc0b246a98d521a4a566c7d10d7e240e89287d29073002c40b4809853e2fe461682748fff1a6410e47318e620f9434986bf0fa11ff634586b48ff30174144840105151f2630b861d0a5d))))) (q (q (q (ReplayFast.packedGroup 6 0x2d1c01682fd06fa104c1ba80f9172e1fdc282834f07da2db42a38b9902b645fc07d8117106e2da48ab88810f020cd438d8b1682b70df417e802d03fa07fc21a843f00de01c40ce867702b60afc428820511060cd21a7c37d05fa00b4212834f05de1d7a07cc20303fa28bc0f986e10dc62e3c0708b6309f221a41f78c6101f1104e3ca837d040607f40b68a2f05fa00b41e581f30fe20fcc1a788b5084a06744b782ef01f619543ed43a383fa03d40b68203145e26cc3ca80f103e607fc21a86790ae20e8c209837307020de45b68b9916d21ab45cb85050a8e0dd42cd874f0eca2e5431987d912da243c40c86a98e6a1f4a2cdc1fd02da080c51783cb0cfe206c568881917361c6c3e1859b12bd151e33f8671085a1d8c9678ad0874703d40b6857103fa26cc3ca81ff074610541f783ed07e62d8c5b68375046e1b8c5cb873f0dce1efc40c85470d522e123dfc671085a1fb43b3c7170f611aa60fe89b30ece1aa239fc4350cf21f4436fc1330fa518de36387b08a8f080c0fe8a2f0dd62e3c2a388510b3747246a94547840607f45178503005e10ec0f9842d0f7a0564141812725960dbc3b58b94874703d40b68571040607f451780f103e607fc21a867907460bcc1808b63172e1b7c35786e50dc62e145c78375215e140c31b87d10fb620645d043a381ea05b42b8820303fa28bc1e5879503e6340c212881f05de1ef45c283a30d622e621f8c7c317350e8e07a816d03fa0fc45b48795040628bc0f985710796340c40f842505de1ef45c286af172e166c53688a5116a23d44b184350cf20e8c3e9871b0e7e2e4c30681ab8232056c0d58547004e46421d1c0f5079605b407881fd03fe10d421f881917361d5c3e1871f0d9a2da433b820f056e09b41d147bd805e140c3c7c15b0ebf067407d457183fa1fdc3fa8b970d5a2e621f8c0f50f2a045c68c434f805a0bf493c815a81eb07fc07a8b3d03fe19e421a87d10fa6268c8bd41338ce210b43cf8815259d03d60fe81ff15de0fc41018a170f2a1ed41e680f516760e042d1813323620d3c179830116221b8c59c434f8f6a46c41c087f303fe080c50b81fd15de07cc45a88e31256299c87a8b390dc22ccc31c80b509c504ce0ff81fd01e219c42168e4902661fb41ba81fd03fe2bbc31d87f30406285c0f9834f16720c0428288b51166251c3df8780869f07f40ff8aef0c761fcc1018a1703e61f6c4b4896d12de455c45a878105e61efc588890f0dca13e459941338fe607fc1018a1701e207f40f9874f0efe24ec4a38965116a0bcc1808b1116721b8c3eb837481eb1ed43ca80f5236203c472481ff0406285c0fe813316721b2c36687fb16060d3c647802f005a2cac3588afa869f080c341867904020d3c358848321c6013a1a7c203086a10fc100805700a2099c8e0413383fe080c50b82010d5a1aac57d813180ae00b464740f58f6a19fc338843b085a03d43f6878b0d7e1c243d840f583fa07fc577879501e208043b18761162a052c09587df1a9103c633881fd03fe10d433c842d04021e343e880f50fda0d3c3af87630ec2052c078857107421e54098816d0a8a268c59b8b1502661e3a098c1fd0402052c33c84350f1a1f444d98b9b16da2e54098878f9a8234d43db83230d86351439b86928ae307f4100814b0cf210d43c687d116f630a46118c05026635043db87831a8903c63c68671085a1fb43a78679086a1f440fe81f3040216fc2e685c70f1e1eec56787f301e205bc4a18b6b16f2165c45888f90ae103c63f981fd0402052c10181f303fe2b8c5068b13163e04ac1b983f70b2e15c46a088fd11ee1ef48d78a6d112203c40ac478f83fa07fc597434f81ea19e421a878d0fa207f40ff834f0f1e2cbe0b981710f262bd23c7c78d0ce210b43f6874f040607fc584878f128605bc506850509f22c8c3708b1a8f1f1e3c3dd4b25840607f4511830116f92c260fe81ff16fe05bc5924acf83fa07fc5674943840607f4511850509f22df43708b748f7707f40ff820114ea05bc542478f8b8e16fc0f9878e883f06e40ce8156869f1e34338842d01ea1fb43a78679086a1f440fe81ff083e0e6c1cf87bb069e2cec0b68b98869f1e543a7820303e607fc3fa83810b461dfc49d8943128e46fc8e488b5165e1e3c6f4816d0c7218d40e28a1716662cdc1a782f30dd61dac5844de9840607f45178d5305e62e5c3718b62965f080c0fe8a6702da28bc6a984f9172e1b845c74a67840607fc50b8d5309f22ce43708b328f770e8433c84350f1a1f440fe81ff1032268c59e87b90f76390c6ec86c3102920660b6861317351e560fe81ff04022a440b68a7a8f1f1fd41c085a31bd21dfa20fc20303fa07cc0ff820116f6295c6148b21158a309c3f986130702168c3bf8943128a47246a98c250dc2307431c84f9121d03d633c84350f1a1f4410181fd03e607fc10083750fe21e543c78b7b14ae30a45908ac50c76184c597830105fa0bcc6128ba914ce1ab435786e5184e304c60e85a3005e140c05a8907083e20640ce80f4965f07fc5908679086a1e343e88c290c260f5c0fe8b7b0c760ff41008ac50406295c3f881f3165e22d44b790f922e630943a88c270d56304c28185a1116545ce0f988b51256080c6a98a56965f07f45bd863b04022b141018a570fe207cc1be83811752309c3568c250a0a) (ReplayFast.packedGroup 6 0x2ba457286e10dca1aac1ba8adf15e60fcc179838122a1009e07a80f1040607f40f981ff086a19e43dd802713522b8c51180fb01f22c241c080f70caa141427c8b7d16ea1b843728acd06ea2d6c56783fb05e60f5c8a840f781ea1eec07c8b090b460e0407d81fd03fe009c57186070406288c07881f301ee0dd4316890f0cce25b414191af022e1f6c20a87bd02de2dc401686af168903de07d80f50f7603e458485a303fa07fc0138ae30c0e07cc0b38667235e0a0c48789450702080c51189a902622dd40d086e302ae2d6c3c08acf05e602dc38e87bd01ee2ddc0cf8b70834307f401380fb01ea1eec07c8b090b4607fc571860703e6059c487892916fa2c9437e416fa35e0a0c3c74167804e07f407a862b16ea04c63708117804e2c940fe8b7d01ea1eec07c8b090b460e040ff8ae30c0e080c51189a901e2055c6a98acf125224841eb82ef2386059c3ab871b0e3a1c7c36586cd16ee2d945b9816f0ced03e607d81fd004e26a407a81ff026203e408b86290c5a2de41a7837481f707f401389a901e207fc21a86790fe21fcc63583750dbe2e0207cc1fd004e03d43dd859d0b422ddc5b8819f0d562c940fe8b7d0262080c51186b1168a00b407d82ef01f1067e0fe8203144607fc57186830cf201bc039841b16e504c60fe8203144614142818b7d0d562dc208bc0f503fa07fc0138ae30c0e080c51187bb03e6243c457866712c2221487b9153050646bc08b8b7d0d5a1aac5a28b7105fa0df43de411781ea07f40ff802715c6181c1018a230f7603c421a86830cf21bdc18081170e361f4c56787570d961b345b9867702622ddc0b78b6506f2306c3de806f08362dc20b7c1fd0406288c21d843502de01bc07d802d068a083c5a2416f886a1a0c33c843f057e136434c820f08b21ada098c1fd0406288c0ff8ae3086a10fc08c8723120a2d9403782bf040a083c5a2802d06fa092a08bc1fd0406288c0ff8ae3086a19e493b8b810fa61ccc39a8b7716ca0de41e787bd0355009e10181ff01ea05bc50681311646141418081fd022e0dd4013862f01e204ce3ed83bd12d504c60fe81ff022e0dd43f88027040603d40b78a0d133a18bc3dd80f10402055c3ed8acf236225a44b6896f0c0a39248ab813316121ab4355813115f104ce10181ff141a07cc1c085a30f02243c3e084f9116a2c6c17986e51615045e013820303fe03d40b78a0d133a18bc078867f087607f40f9811716461b8c37086db02ae2c2c58d80e102662b3c17980b309f233dc68087f30fbe45ec67f878b19f62c243bc877b24b9045e0ff80f502de26743dd80f10cfe19c421d81fd085a080408b8b090a8e0d3c589814b025635243ef815a822f080c0ff816f141a141418087f70c5e1eec0f985a3022e07fc21a86790c0a2c9c3e8879f026707fc4ce84350cf218143008b27163a1cbc3e94117921e03e649486fc804f080c0ff80f502de28344ce87bb01e207f420a83fd038e070c1fc83f706ea2c2c58986e30a8e2c8c58485050b1a009c016880d15f221f439f8237046a371437387df0f7d03d60fe81ff01ea2dec0998c2501f20ff41fc83750dc62f9a07cc1ff01ea2c840fe8b7b139e04cc61281570a8a0f5c3098201158a03e461385a30702045c1018a5701e207cc0cf83750c761f6c4b6896f121e22d427c82f3183a1b945f3419f8406295c0fe8b7b03e61b8c3708be7183a0bcc31c84f91165059e49e878082af10d433c8acc8267080407a8ac501f2309c2d18381022e273c0ff8b210406295c0fe8b7b03e610d433c843f060214140b385450fa21f4c384813302ae0f3c1e9819f03462fdc5e2917f0e7a00b45d4820f22260ada099c9cf03fa2dec0ff83fd02660dd20abc1c90a0a0c044598425034206941778d43037207040ab41c9860207220b3c3010b460e041eb81670393072c0e481c5084a0bbc6a1841e82cf0f5c30985050602168c1c088b30cce071c0e18283037206740b340f9822e03d44e78201158a07fc590820314ae07f45bd80f10cfe10ec0f984350cf20fc407c837d06e60de45d48c0517ee1ab42a38c2506ea141431d83a30fa61e2c35885450e9e304c30985a111310e8e1008ac503fe2c840fe8b7b03e61c6c39c873518421514306859d1c29045e07a89cf03fa2dec07881ff086a19e43f887f318d60dd42a2879f120503e607a841307e203e41008ac503fe2c841018a5703fa2dec07881f3086a19e421f842522da340c1778d430746470c4408c1307da2ea4016873b1842045c3e985450d56184c3ab824b184a081428286cd01f62f1403782be87db03d420983f101f20fb2209c9cf03fa2dec0ff83fd07ee0dd42a38c0487e307fc07a8b2103fa2dec21a8679079e0f5c5fb86a90a890fb61008ac503fe2c841018a5703e610941d186b118250e8e6a182ef0b421ef208bc71b0e66151430987c281f3080c52b82fd06022ea43568c2481eb03c410181fd03e607fc3ca80f502da0f2c4d98a2f01f2194c33086590b3a165c2d085a317262e545c28b99022e0d3c1ba83a307da22d417e8301168e1abc5cb43ed83fa0df43588b46874719fc21d81fd12de258c3ec874f0f161c6c39983f0869f19fc338843b085a1d840add2cf0f15045e0fe89b303fe0fb41f98b6d0a8e0dd207cc1fd01ea05b41018a2f13660f2c3ca80f1087607cc0ff84350746)) (q (ReplayFast.packedGroup 6 0x1a2420a832506a20d6c6758f031e7625ac4b283ab049612a422b88bf117621e44868963233525ae3448ceb064a0d6c1a88415074e25968aa80a892c74a1414c8f2c928b0cbc0914943951e1152495c92b1e7124f62e5849092771a1c25481b90b72148c47688e50da2155a495c16f1e2e1a241e48f031e7a1a244958903127521f6853887d08ad24ee785856b1e7d24ae49c852111ca21f479d492186c20c92487c3970b9a24163db90f092070d8c19248fd8c2a187425248f98b96124a47accfb0a86334a0b7c16f11c73c74452c6a11e7d130e02f84e50986128a3bcc3c108291d9e34589cc8ca717b43298c2f094d05be3bc816f1e2e1e3c45287671e6e3cec45acb67117222fc84c887910a23c9a458c4910b721aa2452cf231e8e3d3c7958b67117222fc84c887910a30a6413a8229041105be3bc8f1702de1e3e79e85431e051df62e590b88abf234c248416f8abe3cf4428868700ba1d7c344816f11321e3c4528f4919ee1df2452c687095e2d9c3db88b91216253c36c828f05160e5c3cd85cf1e252146344830102de214444c88a516ce3c3c7a88f1500461e7a452c8bb2186148c69f85c90b96008c7cf4899877e0c9a0b7c68700ba1d7c0b7455f8d0e01743af868919e23c7c7a2855f0efa3d0a2afc3010abe008c786455f91323d1a2aec55f0ce6157244ccf051a7e115c000887d865e21bc484919b0da2477243ac7d50f3921a6191872a8ecf3c8478d82991e3e12bc5b3876711721f7c4858f250f6e1b620b7c81902dd1d9e3438f1b1e3e3c8414c8b671172426444582750ff62fea191c90d10e905be3ef86890d0e0f04191816f0f590c8e88083c105c21d9c19148518a6e3c7c7928f21109b172441bcb67095e47cc45c44638d0e3d042318f3a903f0a6496092c688c71edc3958933125e24d48db890b129e21e422b84630d9e083240dc7930e55206615783ae8ff7136c16086f48fe3298439447bd9e0e150c7a5424b88660f6c1ee805f0d161a1c251824b014d1de678e877906021ef43f88f168fef424c79d47f19e7a3c9c78187d99e761f5e406829910ee466a3e0c4a3094e12a42dc8c408f7f242c45c47bd80463c2a3ddc5370a723c223cfc81111de48b23cac5b9095212923c7cf4d1a021df23bccceb0d0e017c3af86890ef21a1c02f875f0d120a3465c832305c20abc3b347578d121a1c3ab477d882a1de619283b3074e1d9e1aa80a88ebf0aa416882888eaf1f7c1e087ad19721ecc30c8c188e7f23ac291473b87fe499a39ac61124c51a0602d86808e671a74624473180d637f238fc4471c891c760358bc28df734dc11f46e7973a128a36fc0270ef90ef628383bc8db71c2c8b846cd870a4952358c2cd18b1150600585408d571a7495746a98e3214c233bc6c3252111fe23f8b188ccf017c95246618e224a7a32cc3870df519566a78dac8ca71b145ff463380c6310a316c1fd1989184e0318ad28c1b1a6464e46078e1e43f2302c70f1811180616e8d628bff0efc10c45fd80ce48e21f8c6c907e1167620492cc813f0f9c04f459b80c64b122cbc4112561163620892448ae3314c8c6454780ce31d22a2c5a91799141628c8bae88bb019c22e4479872a2b5a212c4052195107e36491aa88371c6419444158e320c9a04cc6210131104e313884c87fb112488843fb8b72158c29843f78e1a47921f9c50d02210fc603584a487db0fa41ebc61f0fa10ebe36383ae87930d841e483cfa4d60c921e4c361064a0ca41ec8344877b19d433d850908d2119c34d855a874b0e9c95443a38bfe19a42fe437587b610ac1d982b4869f0b5411f433586da08fa180c71306ca0c9217ec30305d90bbe17a86fc85070c14203823705d9092e286811303972734088416f886a19e43e9402f805e140c0b78666839342fc0e3c83f000106e602f84a483571f7c3d941a58dd646c20d1c20303fe29240398b02834313b4950419f8d0619e42248447099d05ce45283a482cf03d413a415784ce013a099c06509da4a2a098c46f01f71a543c186b281f30b7411d40f78d2a1e0c35a402783fa07fc0ca80271abd03d616080da81e31afc3b34027840607f40ff80f101ea009c0b98171140a03dc57883010a0a03e407d837507e604ca07dc0f903fe03d40138173040607f40b88a0501ee2bc428287f7133607cc21a867901f6354c494890f0c0a180457a8aeb0fa21f4c3cf872e822f470c3e240fb83fe07f44cd820114de165c2d18aed069e2bca07cc1ff01ea009c0b8817303fa266c21a867901f20f341e48af515c21f4c39e873081f3009c07a817302e207f40ff862d06ea18ac57486eb15be0fbc1008a6f133618a4576834f15e60e041018a0501ee2bc4282830103e643d207bc0f5004e05c40b981fd03fe03dc316862b06ea1b8457440f781ea009c0b9817101f203dc0fe81ff1336055c57a83cd0c0a1fcc1018a05040229bc078867f087607cc48788b112c2221446187c30e3603ec572802f08f2113408b8af30d5a1e2c02b8c8f0fbe46c208bc71b03fa07fc33f86790e3a158457540fb8e3607f40ff899b02ae2bd41018a05040229bc21d84350d561abc5798adb0e3e00b417e8335162e2b8207cc1fd040207fc53785a10b462b943558af281ef009c0fe80f502e605c40ff899b02ae2bd41e687f3040628141008a6f01e207cc32a84f90a06) (q (ReplayFast.packedGroup 6 0x43f62e69074a1f31a847c750f78382452a82ac6a120a943b68a490c6929714e425184a7095216e44a592a28273006c0a88138a1cf12c476950e38bee009a865c253043d42ae0e0817aa15312c414b89d6a05b23dc2b949438b9a250a80bc5cb20592cce5998208a01f08241138274a00f0cbc9464ff5874243727cfc32b21493df600f81c1027704ec4054f518eb21e727a7c01f038231ac4054b6986562da27a6c7b524a104ee425813a9e971e0c3b74f49803e3d1e2b591a49b6b314c6da46fb85ba1b0c37d4f43989e172495a4f2d8e0e1e0c3a44f2b8e26443a792c2ad04453c8e38387830ed93c86363828c9e3f173c2484f1b8d860a3270cc5431c310fb63a483ed0e893c5636291289c671c5c8894db59b6a48d41288e33047a0884181840724d602a2787cbed04a608848c4821e9e1349ac0224f058d8e2502722c6c31b81364600d8d909c871ed43554e1580422e12614c699185120de2e588369bfb0a645adc02116b537a686d90dc875f0aac1d74dd7804220425b7c77f16de11da6ced0e90dad360e34c8ffa9af742649274d63865e150c58d4d3582a234d43c44d4f858e352614c8274980b0a3c6024b1b89622c6a6a2cbfb21522d9a6a0c543217d34fe2a18f7a9a6f054409148659186219269ac8430245346e0118b229a07066c0924cff8be6129266bc5391f15334634a907e975f0a845d7479591de472c3ca92a2975f12e40ce8baf08ad33166eb807e96b720345ad473d8e7a1eb264ec023239503be0778456991f0fa43d64c7581fa028a635c85b02f5316634a8f8c9893101c1764c4388ae1e542914c2f8d2a41c2614c6951ffd309e34a904294332fac50c4c258972308e1508c06984333440f64c1d8b9642aa60dc53b0a4530662578b1697ff12bc5ff4c158966427c90d84909827100c0f64c0987760a32602c4a914a9300e44d82ca979f1a645e74bff8b96446c5fbc5371c192c6e58d90be97cf20a443b4bcf8d2a401a5e6cff50d36403a5e2c29f00fd2f0e14f8276975f43b403f4ba9852e42825cec64d03d92e6e15090a0973311bc02a4b8f8a862e3a5cbc625036d2e4e14b919a971f0cbc0e44b858972472a5c0c2a123352dfe0da83dd16fb0f9c1454b7b809e20d402a4b75897246424b0c53916e92386470896096f3405c1508ecc96eb14dc7be4b6d926a4a125b5c5f3094d2da63da8ac496cb0a646014b63911e09da5adc88f1a351e9634384ed0b360b8c25387a50de92d1e19790a0968b03f40504b3d8f6e477259dc8eb25452ce629c91ca966f053c09146a58d0e0ba43528c2a928714dc4a14b33951e1b5a597c36d04792c9e197853b164d2cae61a925a964f048c94d925a838f054400d832f0a86071c0914b2587820a2a591c5cb0e7d2c8629d873e963f1a5483c4b1d865e150c0918b1ba31e115a58ccb03009d2c5e2a191ca81df03bc45c4b158742483a589c30701512c4629b85391f192c2e20681ec96130d8c61d4b0382c605942da805295f716942ac4af98d124b7a57ac6690ce61612579c0a1014a18948c54aef85520a2a576c63f245d2b968db90ad24212b8e344868707660ca4203828c8eaf0e9c1f0828a88c70f8415b411382261d5c3c7846294af07fc10180a088c70cac343846314ad2b5e1b188aa95a70f6420d493b86a208e2231c46306561a1c02f8f171e7a33ac49d4acf8b4a15823dec4a30c7e17e2231c7bd08c529b612d823888c7118c195868714af3c5c79b8f3b16ce22fc43c820d051e0a64793805d1af522d62e5911c90fb0d8c11c48198b924a32231cf3d06563c5c79c8f3b08c63c5c02f832b0d1229b440c834507820d44194475782261d5c45a853314ae3c5c78e8f371e761a2429785b9065612bc24888cb11a621bc43e820a959b1edc3cd4ac5841a1b64547c90b10e5295e34485330a5a14bc31e86870bae3c7467586a114ae3cfa45ac1130eae0cac78b8f1d1e7a2a3c79b8f171e7a1a1c79d8b67117e22ec43c890d116a0834395805d051e1edc14583c11e812a3e675832b0d0e017c49dc65308c73d0479d87b708c61cac7938935053246ea3abc7bd0ead24e61b291ac90fb08b44084851880e01123abc1130eae3c5c79c8f3d06563c0c78e8f3b1e6e21f462788e5111222fc95188790b96172410688511e263d04147845d1e4d1d5e79e81131e2e0cac49c8f39151e1d5c79d893b08ae22ec48687290ea63cfa547cf3b14db3c9c49d829923791d5e3ab846292733c0c79c8f3b127624e2089c78f0225299e207876e94c30ffc0544a578aea130c1394a4984ba08f250bc0a3179e02923dec7bb0f7925b61ff896c941b0f748c5499d894e4afc60a496f86ae367411e496d880208fa4b5c6690cd615824b2c6750cf615823d5c7df0f55258e1c38164909f14b44278530925710340f8484f8c2a1582125ccd718e23384669416f858208e2089cf3d049605bc089892a8f9706b4054411382263c5a3e4c05d10311a8e30c87ca884b0b746c141138d1210541e48325120633ac781832f06b60d44344868722aa1cec18e80a907560f6c3e480a70226002c12e810b109e1094354811d17924a0c02a44258d161a1c21286ed0d46439c8c08164909f13c431f86450d511f2622684a90f92228426782410cf61c04287913282271a1c089884f0cda14343f686ec84973cf40b7892b1e2e) (ReplayFast.packedGroup 6 0x2bbe3108aef00ba04240498009063a1a3c1454aef836e205c03383dd00121a3c5be4aeb83ee07ec0fa8975140a0024310806700ba06da10cc1fb03ea003c006800b008200ec6458a1b013231a43108a1d146620e497883dd144232e42698207144e1b446cb4187828207ec0fa82190006003c00580430076322c5158a2d144a2bbc5758bb30a5a14ac3469257030e2df2575c1fb03ea28ac645800f15d6186c9528d1095d7002c001883925e20f9c1ee83eb15d60a2a688c1fb03ea189430d8a27145e2eee227851d1bdd2bbe0db8d21036a2dfc3138bb307c62bae343868d0e9508660fb81fb03ea08645dd8a2b15d626bc0248d110012019c0318d2115dd34460fa8bbb135e451a5ddc1411776017410c9123187a2eca5ddcbbb043234440338d5917664594236804925f5356622580089a232eec10c8d11176634a60a08c3c9a4305040db861b0a5534468b2846d08de2e5c96d4bbb843205040fd81f50d121a2c1ea852d1776019c02e8aef08de012496d8a2b036a06dc1f183dd07d6186c5108a230c6e28cc51787230f263932577c1f703f607d45778675036e2814575851308ce2eca577caef22162ece5d98def1a42150c71c4bb39766344429d8df6976714dc29c8d2895df07dc0fd81f514562bac0888281886606d210cc69525fa07dc0fa92ff0432266c00481f703ea2bac57392db089e01ac02e8deb195a12cc6f8421984320f8c1f592ac84334bfc97e821915de0a0440b81b50c4e019c570d1310e950a060fb81fb03ea28144cd92db15d62b9c5708047089e00245d98adb1b0a081c56e828123052bbe0fb81f500ba2bbc4cd800895df0e1c97f8d59063a2bba6acc2a902123872577d183043307cc97f92fd02820e1c195870d063230f46ac821900ba3f24209874308f20d7400480a90d1e2bba6acc1f903ee07d44cd92db15d62b9c2278c33256234446f58d591bde172c08f90c902ed4c0e02e82ad050908660da925704314c06153825f043d4bfe97e81f703f607d497f805d0012266c04a8974a5ff30cc26952fb83ee07ec0fa8975140a002431292faa5fb111c34d916508da11bc96d86250012022497dc067036d4aa6386833f25514be6010880c99ab0f9c054830b19a94bde185922aa5eb0c34188821a99ab0c3402746bd99aa1af28c7c699231d4bce1f3808703692a560fc81f5152a2a0a978c3e3102d4bbe1f18de0a17f153c9524c8b83f207dc0fd81f514de00ec5024a6187062982159c70d05652c9629d8c8b217d21461c18b2510a244027e4c6c7078201743e48aef1f92440257cc68700ba1d5c57c436785ce0d9a94dc691064a0c9c1c2831c9b3b367413a51838e1a0c9a7e1c71919c21e241a38843064a0cac69b42e18d2e11ec35b42d185c20b427dfd14f1f863f042e48fbea29f453c2e785cd200940ce6289000a02f1b2403583b305b20a32567cacf16853f3600a91829f971a241934fc9880e02a2697cd2f20663f2c2e7902a9a5f34bc2e685c91f9134be80b8fcc96871c6429748fd91fa4a6a24ac4951a5e48bc5a144958c2e12542fd52ed80d61b2414452eb866e0d5496052e98c2e17ea972c33f0d3a0872818c57f06ca053280ec38f0edd3dc620d92e508292df60338b7d03213db6583901b203a14ec7b64b07a0622c1c7b850318a8614e481852cf86a60e340a252cd861a024c15f52cb83224b1e2048328a58b0aac19d828b0d1a0c9a5cec0db173a037a960c71906494afe310918aa56b18940dd52b180ce0022957c31502214aa6399832682372084122811b00714a96385852ea53f101c18480a8a53b1a5c8b7529b8b4a26723d5c6bf0f552bee30a852715f54a4630a85a50c7a09ca328c65122c94a362588490a50711bc35c527f872e1e6a328c46d0ca214ba6d1d16508d216946d152798fca1dba93bc4c708d134fe29b8d3ea4db17347a740c3a21a030a24bc695092d499e3899106a4c70a5c5ad525d89da1f0204dc09b1be90da600883688e5b1a24396425b80c6096a8efc44923bd3c562248f149c8b017472246538d8a194a621c69918851e5634a8794a2a31a548a8483b889620ea577c05d15dd10963618424a4ab1c444814b258d8e2c92177c4f705dd1d7e02e875e99ff01a467f4b6b80d22daa261c6c1098534260058d08805f07ec01752518d424002927c6a11de549163508fdea47316e40cc495192a22952790c5391eb130ce2248c3285a30b44054465585823c82319c6330ca947ce26c84a0a3cb0b7420f51dd9ec6003472f51c990860482610c06505d213b461080e28f4b01ac3d251c18b723d3a787c6991e1d096e363825a9b8301746e051bfa14643028ddc6a1202946c634c8abca35f1a648d5c4491579463e133918d801a08827cac0630515310e0028f0e983f23bc45f8c42972314e429b8f94966b112464647958e0e49fa1ddc8110f290b6e19590a082db307c59a816d17210a960108f0a84b718cc16d8769054a0a241dd825b1955462647788bf0a6e310a67fc6c519fd2dae3628b6aa3030cac94e517f8d4241ca8b9c80d16c91be60fb81f902410da61108223049e0ac2172c36905ca08fa35ec1f503f204d2280c50108ee1af437c51718b9212bc4eb516d84a608828a9c6c10b29454638387830e85452638983fca2671b0440a511b91d649a2889c713157944462e685cb20e9)))) (q (q (ReplayFast.packedGroup 6 0x21e64c8d65096635ba026c08d009a00ec043810f0112020408481b3070e0c740fa86cf04de26a400446cf83ea16d20d9c04d01120424040808d007614041f181b28b6b269400441b3809a0224046803b010204240d98501870e07cc0fa80a9080e16d20d9c08d009a00ec0448095010201241f581b30a0116d64d380088a0314042d88767001211a422585588a0307d423385011a522ecc2cec9af001114063b38ae0811306d40db84330cea0442026c08d070e07ec0fa804d028206d40db8a2d08660f741f583e30c42186c5118a33144228ac6908a2f0e4614743c98e3d0dbe38e2026c1fb03ea0134513808900160bee4ba8008809b002c0fd81f5010e28740468387021e140451183dd063a0c645108141141a28b417d86210c36287c515852b145e013428e8a1b0436081c6ca404d83f607d451584a9009a09545128467089e33941638da88a03021c00581fb03ea2874046810f04da09bc50f828300a616d40fa81fb04da28741378a1f080e0e1c0a0816505f610cc1eac36105d90bee0fa81fb145a28740f9929f231628c4310861b0d9e28ac2958a2f0503147471a408783f607d41f3828112ea06d4005808700110af66dd82c719e902360fc81fb03ea27b4046828187ce024c1408675037502360fd81f503f227b4087826d0cca108c21084170cae07cc0128a7f011a2a141378a810506101c18382ed14fa08941a880a907d60f8c54b8a83040e091c4408cf91a9625a449183a10fb60bec3718a98811b07d40fc81fb13da260c1ee81b5011a020400442818126218a10cc26f1501061e04a92b4821f07e40fd81f51b9a061c10c806b00ce017403183d50a0227b4087828107e5043e0fa81f903f627b46348a9300062a2c15e810f0cea144c0dd8a8907ce29fc3678e0e857b07d40fc81fb13da31a4549804b106a0af42198a7f25a206ec5488625151212343678e288a030f546e6821900c60174033840903de138633481b687ab373410c806300ba019c0c381f903ee07ec0fa8a6f13d610248ba81ef18d219b432682c996fa044210cc1871b9a199421184170cae07e40fb81fb0e6608644c089eb10ae140405680fd019a033c95583d514e61c7453c800f09a629dc164889d118e13842468a7b031a166a280c85703ee07e40fd8187043227ac4c087331b9a2154004800f001a16745e685130a1a29dc26b85008b3b07dc0fc81fb13d606341d6808f0b3a0344702459d83ee07e456c859c979b044443183070509215e0fb81f903f6061c10c89eb13021ccc42b81cb81fa04240e548578e6607dc0fc81fb030e08644f589810812373442b917503de31a40e5864d16fb0c1c379485783ee07e40fd89eb1302033495583d50e3a003c2cec4d314ee14066598e0f096637fa10cc733081237340f985010b3a2f3410c8b7d036a03341ee8856843316742808733030e37340f98bcd043237ae1ee81b4979b1ccc2ce85010812061c0fc80fd021202540f781cb0c861934224898f132e2644577c48d1bfd16762808733030e37340f9817f0b3a08640498d728433102442b8307019a20d400480550d1e0e1410c459d8e6614040f98dcd081205fc42b80cd060e002c0888675107210c436182188a031ccc0c38dcd03f207ec4b88501179a33044ff859d07aa4a640078aee8b3b3734399818703f207ec4b88cc10b3a37ac007800b107a06d45bf86210c4e0f8c343868d13f614ac3a58bb29bd7061c0fc81fb198f25c40044cc18302186c41e8008979b37340c38733081214040fc81fb12e20024007800b16fa060457789fe96fb07bc334883c95df07e40fd89f108ba05fc20989f71972280c269879313f21b4472345018e6610240c381f30a02002c50045018e6610240c38dcd03e61404500c04f070a3352280c1f903f60f9c96989ff001a20e47fb82bf036a027c313882f061e05fc4fc8a03140214044fb47698e8e14ac5d989fa839710240f7866d03951cce0fc818703ee07d4537876907ba3734399862708260f148c5473383f2061c0fb81f514de1da41ee8a971bd61ccc6fa8a888e67061c3b481f503f22a5c6f581f714de0f740fd89ed03e62bbc53f830d259a0c74530800d1b960e2454a87330d3e390466384b91bed2bbe25481870ed207d40fc8a971bd62df40fb8a6f07ba07ec4f689831b9a07cc14786d10512330418380d1063a298426b8389070a2a0c54a8e2914fa390457784b1040e1a745e64deb83f207dc0fa8a6f07ba07ec4f681f3011a042404a8093063a29845448a7f070a2a0c10d86d11b2f29f468bc2071b2d2df63618dcc95df33042588df1001e11b40c192308ed33734361818703ea07e40fb8a6f1b9a1da40fd89ed03e60a2c10c83e7259a0e0c34c8dca8dc71b8c5494aeb8c4e1f4a42bc28d050a1a1c18683e7259a02a41c18dca8ed3101c1ff8f1a830f061c6e645018d961e4c7234219851a0a2c18383e70151061e1c381f3030e102432c813d0cd607c40f686c300c608641df876884330dbc1df85fd22ba01141454187870e07dc0fa8025030e14cc10c8c3315d62bbc4cd92db07aa0024033805d0a021b0c5be839710ad31a628c92ae90af07dc0fa8d171aba05d442b883f0df1140602e81f703ea198c43185130a322b9c5788dff196612cc2804b7d83ee07d43318add050e0c1c08885130a322b9c57886cf0a01) (q (ReplayFast.packedGroup 6 0x13840f6413f827a0e1c2048047027e07a408180cd01520c741f186de827f011c09e8387081205fc09f80a901a2040c36f81f10cd24bc209fc17f027a0e1c204843307c61b7c32c80cd0cf60442040c04d081207cc0408387027a04fc07e81090f9607a209fc04d010204f41c3800b0812043c0f981fb027e07b40f8817f035a4a644bd80a916060c2c182897704de25e209fc04d0102025609e866b12c5020600581f903f6020407e8059198d0206026840903e606c404980810212025410d80a9035a0fac0f786430c9a04fc0e581f9131e265c4c3899913221b442468e28843706c40408093001607e41c18385043600244c38985057a262a10cc98704de26220d9c98d001106c6005804d0812043c13681f903e607ec500804f13e20e1414189f304de27dc0bf831d22ea07bc18981858c9a1bca0c1c1f915562a9c5778aa4810f07e41378a9b057a2aea026c1f9010e07d40c1804d00b6002c4c18008830707ec0fa81f9010e27b44c1804d021e09b40d8800d0d9a060c53f830d063a06cc5cc8a87030a20d20d9c2670361060e0d8800d03ea07e40438983009a043c13681b303062a14233821883670a3c0d8800d021e09b436681fb03ea07e404389ed130601340f9821b07c60344540826f03062a120d8c1f503f2021c4c1804d021e09b40d882fb14fe035c0d9837f07ba0f8c5428a8304de2a046cb8467850606160c291a686ff043c026808703ea07e413681b105f629fc0d989830306043c04381f503f209b40d882fb14fe035c0fd89ed03e62a141378a8101a20e0c1c28d9715050bee1f382b4836707d40fc81fb13da00f453e800f0e6606cc1f18a83057b081c6c541b383f207d40fd89ed007e2a1c41c8df5036506c60fd81f503f2021c4f6810f08660c341838a7f150209bc54281b1001e00fc41c87331bea2a1c0d9c6211512113c54641b1809a07d40fc80871306060a068c4071625021e0438c6f01a2011c01d8087009a043c13681b3057a0bec0d892f52456086a17dc1f50c42205c21983e70b6a2d64030811118d2144c5ab8b4f0d96383a0d8c1b301a2012401d8087009a043c136910b028207d40d8881707ce26940c28c3d05f6144c26c41b18282189430d81b10a560bec18682b485f707d45a98b4d169e2d545dd8b50857b06cc0688087070e013408781f303ea0f8c0de8df502ca0d7418c8361015249941868307062a2d645a78b4916ae06de36582bc8367034402480470076021c0a08387009a043c0fa828f036e0f8c97881bd1bea495c33a862102ca4af429581b3043e1a2c34e919d03062ecc91986e2836707cc0fa873306ba0c640548307036506de14780d1008e00ec043810f0436061a0d9c7670366113c371417382e6255a0c3ccb3052e362a068c08702820e1c026810f03f607d451680d1143e061c0d883e707ba0fac1f18a1d144606dc2d8916a8503091c8f087c4836f07d40fd8a21146625d40b5865d083a28ac3918281030a28bc3c981b711c21f0a0c2c18500110a060fa81fb1442003402080d71a2e286a0dbc65d0cae1e4c28e85d2830f07d40fd8a2d03e6205c6fa9257253e18843138a27145e28c45158c3d14661b2c14040d1810e0504026810f03f607d40db8187144a010c0684187902e18846fa846f257a061a0dbc3e707ba28741378a22830f07d40fd8a2d102e495c3108a2b0a563442068c1f503f60504516897502d6197420e86570306288c13780d1143a01a40c283e7013e28bc40b8a270c42189c515852b146614743c98cbb1c4a174c25988ff12ae1f12046c6950d7102261ff836e810f013402d800b01a201341c38087011206b408781f303ea042418e80a9080e21544d4826f134d022602d800b0d9d021e02681fb03ea024c4ba8854809b07ec0fa804d010e02340448187001603f406d8a1d05820c0c1f38500830f021c046808903f607d40da83e7143a269401d8008811302340fc81fb03ea27b453f809301110236026828f011a0f8c8c581b50c4a2952046c087009a023400580fd01a1023604681b681a307ec0fa82fa811b1894310808d010e043c0fd81f5028234840688975145628b4004800f0086344451240d1851e07d401d80470092086c233873301a2167422789ad001103464d58008811b021c026810f03f207ec0fa89ed1506040c6f58a8504de2a0420380d1011a06dc3108625151a2a240fa81f907d62a5c368837f12ae257c47f88d7036e12a40fa81f907d62a5c54586650cba195c30d84a1152212343c98d1d0ba214e425d408d83ea07e454581fb13da07cc0c392d1037602a454484a1152218843138389091a1d1c54a8e2c810f013408781f903f607d402c8087011a27b40648a8104de37ac542408d810e0a3c02680590006043c0fa8387011a040c064804700920c745cb81b3036a06dc1f186210436119c3718733089e1d9e5b8826f16b91cce65682971b091b8e5bb826f16c11b7e8ae823b06dd06ce5af826f16e5035e14c829f193d0236026805903f607d40468b97144d02360fa81fb009a021c0878059036a0f74511826f143e035c5148065028206dc51686210c3628ac6908a2f0a3a12347124087809a01640fd81f5010e2874044c3e70369021e979804d020601640fc81f514fe0e1c18e8b9703ea2d2c026806500b2043c5a78087074206d41f18bfd1c3d) (ReplayFast.packedGroup 6 0x1f343e985d90c3e2d0a08bc25505a608ea087c7cd22c642fc3e840d7871a4b02069c5ab0b6214b2066c3110229031e34c8ba6812b169430f8272811b016c02f85fa810f101c2008429084e0d14386832881070eac5fe4081809a3f5c87e906c809b012c83e85cf1fb1012e2e585c91fc1010e22491d2808322bc48085d4807f0204025813d007e0d1c69d821b1b5d00fe0fd81f7007e012c02680810106089409e80870012003c02080430076050432c84790b62284c61e808d1765021e05686650846105c32b81f703f6034c06a80c714122844165889d118e138a041c973008e033411d408183ea07dc01f804d191607ec502899b01022ba406580088103020446e804d015a199432b84e2810300fc012804b25b6199433188c308ed0136025803f03ee07ec0fa80250102013450292db008e31a456d8af10cca198c57b8929114e11da040c04b007e043c13681f703f607d40268a05008e0424674808115be3124041801f06c234ea041c10f009607ec01f81f503ee28140238081068e0304418884b06c207e40fa81351a75020616082c7047636ba026c04b081204f404a81f0809707e401f81f703ea29bc0408409009607a4087804d0b1a07c4336864d0106016c4c08008810707dc0fc81fb13d631a4164404b821e00fc04081f703f207d4537804d081207ec4f589810012012c538830d010604441f9866d0a2629e40f78a7700d2062c6ff848d14f5012e0fc81f7007e26040fa8a6f021e0204026800903f627ac0438517009631a4088830714e609bc53a81890c9e0612025c1f703f207ec01f89eb010e012c4c081f514de043c040804d00121024136810910aa021402f81ef14ee190c3268a7b14f2123467780d707aa29ca06bc2c1058e08ec6db408783f207dc01f898103ea29bc0878081009a00240fd89eb04da0154188828314e609bc53a81890cda190c326811114f629e4042805f15de29da026c1f703f209b4006800b009902060fb81f9007e07ec4f581f514de2604087826d01fa031c004800d009b32cc6c58297057229c201fc13f01020134204810f03f207cc01f838307c602a418c8087061a040c06b817d03660134204803f07c607cc1c180a9010e0c5408180d1061a04fc040810f03f2003441c8df50cd2189c0f88361036d035e0f786690375021e043813f009a0f8c0fc81fb021e0c6420481f3070602a425d8cd50379021e09f804d01020f8c96981f903f627fc1c1865d083a105c006883906320d140da862713ee1c6c0b58a030f2605cc3e1403f827e0204026810f0cba108c210841d03f207ec01281b10306089467c803f07ba0fac0c381cb010e25c44fa89f113ee06f44f78a0301ae034c1038cc1048e27fc43f8793022d021e0e58187007e0f74218804d0812033436f81d9010d072e0c3803f07ba060c0d8813f009a043c0fc81fb046e06f4063803d06fd061e01f83eb07ba10cc0d8818319f2089409f8081009a1024087826d03f207ec0c38283037a044401e866d06fe05f40f74187809a04fc040810f0cba108c210841d03f207ec0128b7b00060014660818713ea27c44fb89ff13de280c06b82070f260a0201fc1b1030633e409f8081009a102408781f903e60bec0da817d049234540e580a904aa06cc41c84670cd219cc0f8836d04321e2c18a803f0d2a1ada0e5c40908720e141ab81ca849302040da804d05f6060c20481f303b209241c28c2a849302a412a82d30dbd060e040804d08120924270818305f606d40ec915e8307138412481b1027e02040268409021e07e40fd83dd22be07640438971037a034c004800d0431021e0d8813f0102013408781f9019a033c063837f000a003c006803d107a00fc3108625010e33042508182810f07e404382bd156513860d8813f01020134204810f04da07e40fd84e108660f7462481bd022219b40f7817d0302061c006837e830f04441f985130942061c0c144e1809a09240d8813f0102102408781f903e60bec0da80a902fa06cc00688391bea189c10c80d1062a06de0c38a9f154a2ac40db8aac843307e40fd818713e106ce0d98219060e12ee182804e88cf0134040813f05f64b4c0d8810f03f207cc0fd800f001a20e46fa86210c4e14ac3a38bb313f62aa456180d1007e0af2124c1b1027e0204026810f03f207ec1a3843908620e241c292d3049234545bd800f107219d4310862702221da2124c1b505f6076412442fb82fe06d2124d2d30492033406780c703f20bec1bfc1b30433086400442fb83f2003c0068839007e37d4310862709421d1c17d8733057a2afc560844f15850bee5558aa1154e2abc5518aa515521234390844f20d10af60fc873304de2adc55a844f157109260fc81fb13ea27bc4f8804f040e00346be8d310437008c35e41cb83e219a433688390222013a0dec9f313e209bc4fb41b1827e02040268409021e09b40f983e703623354087826d0102003415c41b188720ad400686cc827f0204026840903e60e1c09e81b102fe06f48af813f07ce02a412a83030dbd04fe0268409070e04f40d8817f010206f48af822502fa07cc09f8663084610840fd8025039628f44bb80090082196423c8a350b62292c52287210f0209245f289468397043c040804d037a10241c3813d036205fc8af8cf9030d06f60de8658836301340408409027a))) (q (ReplayFast.packedGroup 6 0x19c4136809d0cf202340e58c810d022d8a28ec6df003e203444786c104ee11246618299220e3282164c491095e330a15ad211198505de36f867f0ce2080c33c8201072e009c2508719082a106c1a381770006023428e82b50e421c8c2ab85d10f223284648833f1926213c66485630a86439467088bf059231b23c8c397004e128420a841b0ce219e40bb808d0006147415a87210e4616e42ab85d102ae1e44258928d11a620e466d833f11ea382a41cd0e50dbd1e461cb84a1082a0cac20d87190dbe19fc10181ff1c6233c46c9801f067e347c4278e2f17922c5c2a190e501da24d43c8872a8ba3055c1a387190dbe19fc21f8caf1b0e339c6f6833f1a26213c2b190e519c2234c63e85d118a631222abc397004e16e42508177000619c433c808d0a3a0ad43908723093a105441c8caf1bda0a5c2ab8491096637ca2abc32b0aae232a41cc6710cf20234195883919221b7c00f832b2142220614c8cc290731c8438c85b90dbe0a5c1068877215a4a3489d8cf0893b1b7c6e4883919510ad61cb802702ee000c28e86710cf202342dc86df087610d421f842d0bf62204032849d056a35546548ce3110e067468742b5872e128420a80270b721b7c15a83a1199e3404443819d1a590ad619586df1936336400f82b51a9a0cfc6838d75162e12e46b842b5886a10fc1028297056a08340dd8c1710e522066ad8dfb0742372243fc6df004636c20bbc6710cf20e5c01381fd03fe12840c885fb082a1c642258421087610d421681770d9232e48f28f710012492440a834482ef0e5c0ff84a1082a080c21f887f072e07f40ff819102ee22046af839703fa009c2dc86df0406373c1d08d2d199e067444381b51a01221e00f81c11ad922066d28d51074237120bbc397094205dc20a820303fe10fc43fc0a70116118a0bbc397004e07f40ff81910ce219e42fd8e210dbe008c4038859072e009c2dc86df087610d421f842d0d82128c2768d5f0742343c6548ce3033a07040bb44a1804e19c40fe81ff0cf217e425085f490c720448c448578252203241ec4db216d030e06188069073374c67184b1106343942af47db8d3646aa3e5c4d909451eae16e8e048f530a5c13a4769840607fc3b441cb8016072c32c472183fa07fc390478180ea2c023b4c0a30397072c52b408b8022022a3b3c7b715891c8e0fe81ff0e451d1e5c9829723a11cce0ab915a8e4701840c847218bde1ba603481928dc711bc23546df884234f2367c4211ab6339c7a78d388d9b1c5c1e083288d970f0420d46bd8782166a340c421186e34f2332c6710cf2112422585f68b6b0f04013442198f636c421085b48cc714cc61e465d8d86366a32cc20303fe002c0514657840607f403192808c4f00846f4441783fa07fc20b41bd801e120c0de45d99abe34640ce8cb48bab202c42d90c68ba72854523807714bd06ee10181fd03fe06ec44385d3177201c458645d3816602dc5c345d18b72124424984db037516d63508e1a8117080c0ff8a570116028a2cec6c7086a10fc16e828d19fa0a1a295c69921951476338867900ce30cc2fd450182ae029a230c4610a5d13861cb8acc8977091485244a180d20642233c4b1162d10860fe820108410fce2598c96841f38bc68f8b171bd906ee10181fd0376083c1f98077143a02fc51d43f3840607f40ff8a09017e2812107c1fd03fe01d405a807315b906ee0b3807307e5059e10181ff148601dc508415782ae059c0dd871306c608f4107890282cf059c0ab8435087e06dc02c82ba884719c40fe81ff0cf20db42fa841780c2064a0b3c15718f634f40dd815718f6059c33f86710b161a0c2788c53190233ac70d8d191c1205442b589fc831f320c0a88d1e82cf06ec33f867902ae31ec338858b187a1aa420b818f0ac21a7c38c844b02ce00220c7c719089606ec34e833f23061a4c0c78008882f10d421f801105750d5e129823882cf001c20b869282af06ec0b380030402080c0ab8db106ae059c14786710cf2373c640801d101a2d6c4478ceb04ee01841cb90e288430d940a2441d8952275a0c7c18f0f520db21abc16706ae105e33884350cf210fc35f82bb011a02721abc7190376059c003910682cf19fc338820303fa080420b816701b64a2c3748145028e0d942c1844b06ad059e6d88417051e080c0fe8dcf1a7a008c406816686af1c641ab44179b9e33ac1478b5b1b610fce0fe81ff161e02cc574436d8ce210d433c842d06d90f568fd88d286ff018406d436d878e17ec0134357837610d421f869305761a7c94a42fb800a1a4a164cbdf00a10af612e804e82cf223c0b342838ce207f40ff8679032606441e285f48503334c67d919b0a8646e422b4249840608048c8800108de21bc6268056843700748df41cb83961134341867921a6086c21a843f057d086e10d81cb00d611248f1421b889a08663418679099d07e638787aa839710d421f808b057500ce01989fa837b080c1008050833f2d0c4a08560813b009c33f867103fa10d4341842d0379022e045809d033e00220dec681078d06ee21a843f056d06de10181fd036b0ba406d41b38b720e5c01341b18e260c920c5c405078d062630e855a830f1a5c35c41858962382a0c1c71908064b1a0bec0d302c905ce00a8fcd1956088a0a0c36315a6495209fc6a916861694322858a827b) (q (ReplayFast.packedGroup 6 0x34125419f82ae1b7c00088251022234c0fe81f303fe08046318dd31a1a3764258819d170a2bf4573807b14ee14f429f848f05f20a8c0e281c309f210f20bbc1570156027433f86790ac205dc33f86790ac2080c0ff8d1f1c5e083c0ce85430f02284a0bbc81111a612c494685b90b962d0c6918b171c7504be25891ca8157027421d820303fe10d421f842d015604bc0ab81a3014e201c65b909904ee05dc440913c82ef201c84c827905822044469820303fe029c01781fd02ee324407084db17f6330a0bbc6df0cfe19e47a785b90b961afc65e844b033d04be055809d0dbe00bc10181ff0cae04bc5948cb7192220447a788d3117e172c65e8715056904be017865701561b7c0bb812f192105de01786570d8e02ac10181ff014e01743b4828f000a05dc6788cdb19ee12bc892828082ef1b7c017812f9e9e16e42da40ab813a00bc1cb80ab034604bc013800110de204445f88d30ce219e40b585f70e2a080c0ff8177196a029c02e828f0cb206d4908927c836b32246cc90c11b7905de013816b0cca080c0ff8b29194a1a8440e8ccc825f068c1cb8027102222fc46986710cf205ac2fb8715040607fc0978b29056a32da097c1a3072e1672055c09d072e009c40888d30b72080c0ff826d02ae029c1648cb6813b080c0ff808d0cae055c05380ab013a32d41cb86570dbe006c011843b03fa07fc21a843f085a12c43a0812f1b4e31e46298d8105423762097c39703fa07fc25887410dbe006c14b829f02ee04bc64441778dbe008c6de412f98a63632055c20303fe055c05386df0036008c1008dd3196e320c6dc8c531b260a5c1bf81290c71027610181ff011a195c0ab80a70dbe008c04e8ca51b4a12c40da81d4813b02340db808d0cae055c001852b040607fc046865702ae029c36f801b013a31b463c8c7709620a5c0ea409d8006080c10082bc811b1b7c00f8cea805f1b7c338820303fa07fc33c8177011a0274017836d02d602ac0d185fb004e1274053805d039609ec06d812f031f006c00f8c70825f19c433c816b0bf61b7c28085bf038204bc40287190a622d0c42485630a6604dc8e5818f095e173c72445bf99e2173c68045018dbe3d3c6788cf7095e42e224ec6df040607f46678cb70b9e3d3c648861300c63294011881111a649cc479442381ea32421b9c01b19010db6017808d040607fc21a843f06da357c2a38069153a32a21b6c02f011a068c2a38d5e8347080c0ff8501195103a62e790b8805f05dc04e80ab03460db432b86df005e12c46b38cf1003e070413e819d1a3d00be33886790bf61b7c21d8435087e10b401780e91ace35e466c8d6b0b9220c2074c201025e33c468080e90b9e2b2a097c6df025e389c2e88e3e825f1b7c7a7926d0b9638c2074c6df19e233cc4ad812f0ef900be33886790bf61b7c10181fd04021c642988b430ac614cc2118c671c62359c67881c11e9e439400f8f7d04fa2a2451385c70b7e22fc1b980e908a2168401744238ce219e42fd8b430a661b7c0fe82010846127466c85cf17162b2c09490b88ba3173c7a744238dbe108c68041a3811a01bc05581a30a8e374c04e84b10ba216e424888d30d0201840db887f10211a0604680ab0a8e374c04e84b10922234c36f90e519c517462a386811686338c299849d8dbe108e00f91ca8347151c6e98ddf084637542e4849c8157023405581338a8e373a055c0ab01eb01948ea40ab815619c433c808d1aaa0fc444e85f8815702340bb86df086a10b405583c719c6470401340ab8dbe05dc1f885b91e9e33aa04ec08d02ee37242a380ab195e03d41f885b90a8e027207acd5b0dbe37ec338820303fa19e46f685fb0b9e009c36786131b56008c408880711a62164249849102f2136c03b80e104f6068a055c08d1b92151c6ad8dfb02ee19c410181fd03fe19e4053805d015637b42fd85cf004e1b3c13d80da81570fc42dc809da5121b3a046c1770dbe19c410181ff0cf209b405580f5195e029c04e808d051e196413b921318f903d6055826d02ee080c0fe813306da37b407a85d119cd18e646e89f08aaf080c0fe881121be234c160849309b6038220bc5c91e8d03d6055817701e90dfe10181fd03fe2d3c56e80731439054e05f90de826702ac0bb813319ce03d636f801f100e426413b829f1be502ae0bb855701ea235c700826d06da055c25881d502a6123c47088d306fe204c0554153896205ac10181fd09b6054c20b80e10b720b0486a928c82a70a5c36f815319b609e44478c3718e2437c629802319bd075636f81fd040209dc5528b4f10ae223a0a9cc610dbe080c0fe81f304020a4c14d8cd303aa01c44fc8153144d075636f81fd03e607fc1008ae714ee054e1fc863903aa054c43648e1840607fc52d8bc700e22cb21bfc26d06da080c0fe84db225a0a7c1bf8cf691af03d413681570aae05dc36f801f11ae0b0416381bb09b623842588c9691c336e411d824111c22fb46c948e1852e474496e48dd83fe080453880731549235e36f88c7803e437a461ce09113b1c846af40f582ee155c36f80f5003e2034447879184ee0a7c70841b5853e36f207acceb02ee080c0fe806501ea019410181fd04f2223c40681b510fd1a0621a842d004e105c1e3455782ee155c65a45d180c2105c06e80db0b72136c16090d68aaf080c0ff80a7051e) (ReplayFast.packedGroup 6 0x1840ef9224805f0e1c0b44027804e00bc0ff820300e2196c02d80130142151c0ab4071804e01cc034867900e21a0c26a4075888e1a6c2ca4073813a16e40ba40718252059c6758cb502ce023401384210cfe19c421a843f00e21c840c785850b720aec01786df02ee02ac0738075025a1bfc09940718dbe108433f8671040607cc0ff8683087e10b40ab84f102ee01cc0dd81cf039a02d41768071025602ac2c5874f018a29045038a3f09e618443b2876b149603b43fa85a317421f72062c74f015605dc36f80710256080c0f981ff018a283c52883d3046e1d943b58a3714ca29a41be82f70fea4612062c20303fe01dc1b18a0a81571b7c0bb8071025a080c0ff85d280e3080c1008071018a02aa0c7c1a3004d059e013806103fa07fc0c7819280eb01c403a88dc80e707fc470816700ea01cc57f418f8b7202720bac18f004d02760d98027005e080c0fe81ff100e42642a38dcf013a196c0348cb503220e5c3c8409d813a06cc70086df02ea15a42b2881111a606f4632802702d6080c0ff82010386055c24984a9014e13cc65a80ab0e6a01cc4f841758366027440588431022234c0de8563004e05ac10181ff040238244618e011a3212442548547187a055c29980a7024205d465a41bd804e151c013802f040607fc0de865b00261cca0dec09d0366373c36f812d086a10fc65a81bd100e426415d80270e4207f4708829f04ee2d541cb85f3094106f636f809d025a06cc0ab8e0102ee2044254855e836f1a7c0e9409d8366009c0b5809d234a230a0a9c81111a6054c2494133a34a321204ec6df040607fc04e8e0119d6007c40888d3092212a40948157014e32d42598e108253151c013409d804e1c8c1cb80611c0206dc43f85570265009e36f84210cfe19c433c820103aa162c0e2809d0bf6009c1cb86a91c36357c71080811c1215ac8a591a502522b5204ec1d51c3600bc0ff82030cb6108421686a11b621b04610809c836700bc0de81b28433003c59a41c5838a4414017409d9abe176404e8cea83ab075435f802f041f1c4c6cd41d5838a00bc2238435085a07540138f2b078d07560178447038a19c433c91130bf5072e2e48490838b1a5c01741c3892238020d9c3730dbd022e2248496805f06cc0178de50d0619e426c805f0396022c6f281b3089200bc25486df084219fc3388d191902363400d81c3239614cc29c8e090e164a942968499102a162a08fc1510f12210c08f40c7801a031a0e1cde5005e12a436f8151163a385a0dac5c9251d06ce10c802e834707f40ff86e8833f0e5c1958414831f07f40ff819282eb01cc062c07713e102ae10181ff040201c4538807513d500be0178de4813b1b7c00f880b10b605d2017c0ab031e10fc21a80c500de1b7c01781c1057605da017c02f013a33fc6af418f813a03d467540ab805e027467f83f109ae195c2dc85ed09b633ac36f806b003e02ac40888ef085a10d421d843f1ad64a8c68340c5805e027467f86df018a326c0c783f100d6135c32b85b909b602ac648418f884632a436f843b086a10fc21690e511de063c2dc85ed197e4a8c649418f804e0e5c38b851c818b02740178cff0d8a080c0ff8435087e029c02f81b90116196425185b9056e0a3c36f8657031e195c26d805f0116112436f800110de357c8bd80ab19a633ec8cd8d8c81573d3c06283970ca9027604e8d5f005e067c055867f0876080c0ff84350cf210fc2168157014e32dc64981a3197e156493d8cc30dbe07f410084af23de2b240948b8883471b7c10181ff014e00bc0fe87ef244e01842998c91003e47fc661419f83fa07fc03387ef050502ae05584b1097238aa055c09d005e1b7c10181fd0156195c0ab807102ee04a4408880711a642640cf8d551ace123c26d8d71036603820cfc1fd03fe01848d14177833e0dfa038c1ff040201c453b40ab813a00bc05581a31a0e05dc68f86df003e055c686883911a607120d1c6df005e0274055801f1022201c4699099034606d40ab86df003e201c84c8001104a070c6e98e2b053e09d45fc80b306fd070e0ab86df003e204446981c31bb20716247849109b616e40dd802705820e5c86f41c38dbe007c40888bf16ce47bc29992271c1106d60ab8d551ace123c26d8d71037606ce14f8c1083471b7c017809d0156007c40888d302ee16d46958d6682ef07f40ff81a2815707f40ff8cd9015605dc0d1c067078a06420bbccf10dbe055c67181770046006c66f8c7118a601c466d8129052e0dfa038c20304022a9403889f882ef204446984910b7233dc013829f072e0752055c6df03fa07fc1008ae714ee04a4000882500fe0a3c22e8ce3053e33da04ec02f03fe0274055880710b205dc32b81b30962068c0da8cd3033a2c5c4cf8f0519f506d625886df040607f40ff82010382067c5738c07033a34946398b75001a4a1a0d9c6df1a3e33c40ce8175838205d40d988868347000441281a319b6334c678909f19ed068e36f81fd03fe07040cf8ae7180e067463982491a15067e10181fd03fe067c5738071144d067e10181fd03fe01dc03a8a0482ef0274055817702ae07fc0cf81a31a3e38ac0ce84b9053e2bf20d1c81111a6108410181fd03fe12c4946848f0b72172c33e84db004e0a5c14f83971b3238dc86f86a90d3a0cfc1fb82c10ac6088c1a381bb01c2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x261629c8f76912340b4448498389ce03124c0c7b10c821eb22dbc40100891346339867b09a111e62db8479029a190c06240fba2a22e7c07d497b8e32234c40988cb10de0a6461f489da4aa0d8c44e49798e321dd24bbc7df031525d631e858b0ce617ea3abc6c307060c643ab82b105191b2e36582730ef125ce03383bf0bfa15a4145497186720cf405449698be2489c4f383c30d7e47e24b3c7110a6125862e690ed245905e619983a102f125664ac919a92bf1bfc4568483018e463c133809700ae255e1c691fc928f0a3c0634941895e02aa491c4b10155244649b84b301ce232c4128bf892071c4c1df865680e70b8c031828900e6037a480c05901fa2e7247fc30f01ed23f638b83c1064d16ce2d984888f4f02343d3859a91eb037458580de91c3000c17cc69b05f1026622580670132002246ec2a1096631521e9c63f0de900ce20480a8805b00b40198a58805b00c40168ac687630f4c1d890528c47188c3e847a18f42458a04dc3e30135236e38c8361113a0c9246cc66d0cf6161246bc69921fd2346099846882fb1b143d79277219e14240be43138f061a1c07d86b9062609aa461d2c1113b202420d48818bc219b433486a90c8a47ca43fc551254920261ec896d069e2022436c4b905422fbc22b485d80ca073a42bc54d0189214629d832f11d920e625790b1092120c629d9006903b028c97180a4901349ac05447ef86c646b23f0c5090a2e03723eed16501f614440e64791868e3df239bc6890ee21cdc19247818c9a036449541678026059a230c69b0aa21c2c232846122c904de42581368ed71a1c25147698a02293c1ee88168ecb17942224761802a07f20bac05f02e91d06389814917621dc239ec61d018900de93780368e77368415d47358d7e43ec37a830918911cce1d08acc8e630d3c0544723892223445664721a4124504643871f98b602a237dc44923b51ba646281450af205a2373c0a90386098410f46e384c202a236fd041207a40fc7e7904317fe40d2367c33700891a1633d88d8810b097404246658c8619942fc83a300ca036430b84a28ccb190c91441578e2e199207fc05903b203fc0548157171903fe02c82d701fe036a101c3d9040513fe27f90bc8d0718fc28380c48d0316cc3c541a3860a10e421586c7034519fe3c187071e5a187c3a242018d320804349467d80be073a2f3c3ff044608841c2818e8b631a7c6da4459898e03d20bec6c5039a11642f384a4810b08ec2238483001e1bfc029851300120324042811081af05f42d8896301ad19e6213843305d919c625c829f0db119961e08657864e195c194465b802a1a7c4b3821f0656090469b8d910a661b8a32cc7110a5e14b42eb8575018913162f784c7098213140348549018a1964324864d122119660cc819307ba37d232bc383083e32e485d80448cab0d741d9832088d701548fe846a8ca7039c25988088ca348a40a6464f9fae017c75e464780d6073a31cc6f10c27156437643b9851e0ee424e460b8b721f8204cc067244e17c422e83c50132065a1dcc06705160a241dc83ad0c15176634485ef0bb214c2305c2cd0151176634486870bde01a4140852e8ba717b429745bf8d121a1c18c873c8b6b1aa41408b428b3b063489090308b2b0ca4190868d01da0a2a2b4c327254e01122b2c71700ce46b413988988a3b104428e41ef8946127c03481ee89ef1f7c35f86ee89eb012489344d789ea135a177c4f705de236c271455f876e1ecc205832882230c1c0884559881e1fb22abc54d1685155614f820d10ee21cc8569099121610dc24845478b4e031229fc00714d5009e01383f68a7b3fdc41782b8862b0c545be452b8d2e11920f7c64303dd147632781ec8a0346848ce40738a2601ca27cc00b00b229541f380a2872b16dc1ca878a89af18c427144a18ec242d20adc7610b52191c0ad449d893a125482082a11dad12767fe8ec5053e3fa224ac299052e3bba222c7110af614c2221c3d9080202a221fc361056510f603381f28877152406241a596d620bc2f983c503490e4e3438392886f0a7c5a0879304ed05d636084c702e910d60ec8144885b191432386f488470a5c8fb44219eca0a7c75043d39a7e40dc29d8f748763258481d4179911e21740bc43a5852e3b4a0a3c40b0ed900be0a3814d0b6200ba0c6d0310afe02740c686a886ff0a5c10643738c8619243544259877e0ca212ac25504b202a20d5c70f0d7e06aa1b6c47b08d10da62968aed0a610be638585510579059e34b84690996059a15ec2bd0a590b46284851521f50b26194832512da0f640544027804e4aa2159c02705650af60138650856b009c78440d1804e0342158c02705a10a8e0138da2812b009c04a4283804e4a7a140c02711f909ee013899c84e7009c428424b804e1252124c0272521080e0138a6082e7009c0b94201804e310a0ffc02706d107f60138f0e83e7009c37d41d5804e39120e9c0271b81073e0138652839b009c2aa41c5804e0e920e1c027056106f6013873a8377009c92941b3804e47aa0d1c0271a4d06860138730831f009c6554177804e1c7a0bac0270dcd0116013804482cf009c3424157804e0ec2099c0270c1504b601384448253009c22140ed804e10da062c02704e502a601380a8815714dc88e409d86ca4b9a046c065034101ce04b92c880e3) (ReplayFast.packedGroup 6 0x3f5482e8a0920b51dae25485330922199e88c91988cb30dcc917449f8e2219642f0852e87af1b0424f84e5144109ee1ef83d68267017c2a688d102662a7440e85170a1a1dac23441338a921534354827b0cce04cc343846891a317bc2ec86a911a2199a554c47b08c907962be81e5005d16b62d685a71879156e334866b0ab5155e2eb855689471b0425184a509ca27fa553cd03032d10ee30e843a954b1aa461e85e508752a8e00791c4922703142d485af12252a861888513012200f408a4a9f8e32195a54ec54913fd2a6e1f082ba953306740bc4a97a0fa0e847ec48c1935641ea2b7c56f11812a56007912284730b7411c48578b4a215a540ca811df60a5c8054a81853e2a04763418f8e32063a0d0c0110df5063e32b8a2f074e0ecc0c781a09527405c054447d801e11f408280509523031434b854d0999041e08380e0951b11f4062417d8d36004c0be4a8b911e20a484e4a89874212fc89790aa950f11f42344a3d979615fc29991a912cd17764698a3c894f01a42ee84a6950b0e849364a8386520f64192408b8d82022a540c2a105323b6a4ffc5e113fd29fe28884d885fb031426c863d093d0ad615a82fc86870914105424fa46e2222126c24d049e02a20ffc24d049e1a740ff8343015128ae8518a2a94fb0a5c43c8be083670d840d944f981fa13e253dc299095e2b1453b832b18be246a53cc8a916d2454253bc4af0db129d67db85371f65114e22b91bd11720cac84c8c5d082900c64478889105246dc437807d08a600c41044a73841a46f443b8533215a34ac5a14a718f160e542d48148831345940c4846894df003410f4a5f876602a2528c06501ea02342768617116e038c0f285f88b7f1b0424b42df8d0e1c5c20d85bf17e10b3e16782df008a110c7ca48c786e6304a3f6c6870dde4b5432587ec8a63493c76843fb8d123df41fd8f4e819303246b4423785324932064c2c9046e30ac06482c90a623a7452880c91d6e1a2419383970582231a166c2cd074e02a2298c689064e0e5c1b1834714a2297c1e089e71dbe3acc74d8ebb1e9e3df42dc85630ad614c252fc39706a20d6c1a38a510d120b5405481bd074e3aec7598e9b1dc23d3c7be926d0b72158c298c5311db50326064868705920d6c1a8804506320a2c19582c10c1e3b1476b8eef12c70a6484a47f18a6e1fc45da43078b5e30f2088c64501b90326164823706a22944183800312c62c0c33d80c90221183e164835114a21a24307923504a2003452f8a6f067603445814a6f99f2200c1934a6b803e14dc534c56b21e5198e2b1866294cb01ac2da4a618582437a307c68b0c1d297e91a8251060d20d64b88a24860f000c02a804f01920c1c41a4a5b96ce12bc5f748af80423a7209ec13d07ca020a3e2c1ab03f20eac09e409b80060f0c4f38cff0be6026c0cb477f968610549778196883317644d543d180d607ca1bdc92d0956491c457915723860f443bf841906f61f1439543d18e521c941e887c4925b1fcc3fa8724823f1a2440690df10ee029e1cb892d041500de00d84a9214234d408f828f089e066c01b80e5014d296600586fa94af14e460f4a5186c20b22523c5390b963102522c6890d0e019c571897294871a24520c8071022222c51ec8bf242128ee2b5889293f727ec1924a378716110a51ac09723ad28ce1f48ff6946301840714a2f870a0e2c96049f5870a27d2516c847033a2efc408425584aa08ea20ec69d2369028605080a3051e1072515c42317b24b72514c6991ff90f3e34486871c0d0b261a78689079e0b22513c4b3033a2f12512c08317d20d4405447b18e2e0ca43d8832707ca0e0c05445298a9615d42944917922e048209bc1c102a204dc3c44a2387420ccc4468798944313a406248518b9614ec4ac88510da222d250fd25b186a44aa50ec39122f10fae1f58aea91ef131c67f456f91ee15ba50dc94f0f3128567d6921d20c1284e0118a0e94232cac60d4a0f89661df2506c5b90119282e2e58c1a941314ec19782992336256443b8873108a4264092817104ed281e2e490b6940b16e40d54a038806036a500c4a9116927fe2eb80c493fb12bc5b384530a6611bc07d49fb90120ca24fcc7030d69035606a920693ef191427849f5860a08dc13549f386060c1c57949f1864e179c0d849ef8d721454244446b801e11aa4f6c68724e127ae223929c806f006c01b40738d8601ca0bec05f02f9035e38c80d680e319b403849d7824e40ca08dc01d0235256629d89588abf1c5c2af49af8892454a4d6c3b52595092e31f824a82e71a7c0b9467f8d2a19fa2d8c00f0b61174e38a85d29357112488949a9801a4c024d3c3a7258926960068db491531a5479647a187be1e82341c6170d051d7e361875e8c5b18cc31647c38f061c1c34a874307ca3cb22ddc0a9038609840db437786c2052201bc151006d0cb614c8877111e0824106827704ea0ddc178832d07de22a21e6c4af0532382c5b385bb117222fc84c890b10f209dc13a86d9041208341f782f1079a1f0c1bb921691b30904949424991b20922324c7750ede2bd446c8649133f16a4062499d8966266e2e490b893331034203814493231a84822498f8a161bd24c6c5a70a2e03122cfc59f16dd260e06e84ef1305262e2768b6a8843108414b82991d552626897817a930f3e94813856b2041)) (q (ReplayFast.packedGroup 6 0x366c24e8b53093a086c5ac874d0b7a22bc6228ed696b3410c5ad8f3c8b872ca40b5849d16a6170a5abc06516ab14dc92e4b5388921b14892851b1e2a425c468806516a6462443c8811045a08225a9c06509da252c62c45c388921b1489290971692170c3a6d03516b63cba2e1c21b044a14c42dec53716a623bc45f8935176a148c22b8bd3125a170c2de84b50972164c707874c96a721e44098811041200841138f2711463cea5a8c0231f592d3e00e8e7e969b1a848404b4b8d4241825a4c6a121092cce0108a591cb12cbe74e8f2f1e062ebc79d4b2996521b142248b2f1e722ccc3d2903e96672cbc79c808d01ea185c27684491e2a1a5c83b829916664a6410d8e889667136438090fb16592cbe5958157207d2cb6350907a965737f483b4b298d8a1c546cd85d30a66191c33e885d093a2ca474e8f271e5e3cec25c8452965319f432385d30a662ca48208ed71c2a40d2594c67d0c8e1e9e24e8b5a8f4b1e943d3869287af117c2a683d6963b018c1718e048d9b0d4c19242738d9a01741394b13852e09dc1068b0f872e0cac5fe4b0b852e12c42294aff801e0be23d5c045051919de14b8c4488c3118433b8b090f5529e66bf87ec8cef2bfc33b8461010a29e43d58fd716163f7c0268e6b1fb23c4c00c8f471f362c361b08c3a961719dc3d58b018e321972568c78b15a20e3c1924aff88c218cc3d54afd800607ca577c70f1b3529e633b87ab0d8e425a3d5cfcf1f7a1eac53c846095ab090443e4a7986c622ac7ed47ab94f21eac5778fdf1fae19dc2308fbd15aa0d8411e824100963d645088fdc95df29e43d58fdf0cee1c3423084470d361a4c0d98fd715ab3e6c2b5808500962bbc73547ab94f219dc23087ab1f7a3f6456a853311b602147ee8e6b1f363d64498c32f1a691eae53c867708c23f642a88ad48da7234c94646778cee2b1423042d385a6424233bc6d31fae3ef47ea86771fc23f6c790884c8cef118453c8fd704b63c4c7ed84af05ba35a47358019194e308c40889191d7a234c02e848f0f56136c14789310ced29e67ef8fd714f23f3a57bc5c915e315ac577c01b23491b4e7ec86d3113a1182570c70109e1202638b836110122fd256ac8db15a929e617f8fda929b03b414346d39fb23f5453c8fbd08c225347eb8fe10896236c56a85331fb612bc5b388b91116242c36184971fba123c3db84db0da61bdc33b4a7994f23f62524c361149129e67de8a791faa1c542308fd715c2096c7ed82dd1ad23c4c735801914812b8638a878d15c23f6a563c6f71665298e13b888d911a2b3252dc75f015111862308fc6947b2d9c531872a93ab09cc36647f9a59e0d12294c7110ce619ac2fd85288c0b007425d44618c0a1a5c2238ac71e562b1c30284611fae27ac7de8fcf00963f847ed8299043639ac3b5c8ad0ed61bfa33fc297043511863028ac71fb21a5c223916f0e2211847de865d1eb23f747ed8fcf0532466c32c887715d2203202ac48300a9118638886970aa211848a8847b0db614bc30c85468c0b3f5430287f9158e3ef428d83a31fae28f457787130d2a19fc2e48fdb221e1b0c257884d000e27542998bbd22a119fe7f28a5b051e0a8433f8ebe947b3f5c51e8aef9fc23f7429b884d1fb528f6389878315de17245788301013a0d9451e4af18e262bbc5788af700462bac7ce4af790223114477829925463d72578cfd11e863d5a577cfd315d63f92475c8eb233128f619e89770edd1fe67ea8a3d1fb119fe02e86950f061c4c361875f05161fe44b883a70e8a19fc3e84aed80ba1d7c57c8ae301512b9634a910e947b2b1c7eb8fdb095e1c4451e8a40929b3f5c7ed8acb1f9d24fe1cb8ae48c0b18147ea47fd80463112302cac7127e3ef47eb8aed0c0a3f6c7ee84af015616e41e081aa8c0b1b1c3878783224a001c7ed84af14b61f7c302828f0ede158c1458289129a1ff4299820311512bb63c68d611aba3f6c7e7829914b63f7429b8b67236e0cb2575c29914b525464a88d08947b28f4574c0231f3519662bf865895cb0cac8ae493f9fb229e45638fbd21fe3f6c57286870e1e1f7c49f4ae59fae3f54387878d15c335846ae8fdd1f9e2b94196493f827a24fa53ccadf1fb1296e2578a790a66296c8de87b506561e52569cad30d992b7e34a90fe95bb0a6410d44618aa2118436d84650c7a4ba23ccc79915b7253c4974ad5968625d461e49cd8896443a315c05d13990bbe36b862b05dd2b2e14c84af15952b4e38b8273000e38ca139c3c104e60c9a565c97b08a61244564c5330b722d0a563cfdf0d423f1a164c2c922510cd60a28df90291095e59783350602027412b8a36906b450441a4ac58e260d8c4fd4ac392e2460a560c1e301b52afe1cb809c80ab003c02a815f03112aee22387070f0620541898187070a27b255cc32b0a6622a255bc245003a3e7a55ac253067e009c97284150022200c5f646598d5230f41b290310c0e1962559c34724191e8e3b787a30d86062a546c96b245d179e96085e7082912062408a8c950f2a1c42b480990120c92557c3bf01391cf6283873c955b458405444d78b26135a4cfc63d133d2aae32087748a8f18f42a341df83be037247dce551d0a12c47494573852e483a26bc63109ae23ec2b94a9d9fbe42242e6907a9443142c37742818e2214bc140896691a340d482f8f811fe2) (q (ReplayFast.packedGroup 6 0xa6435083012119118e0d28e87034a11843d28f871dd6118c8388a0920dd118e0dc80fd001601640d2826d0d4241cc180833d15e6118c13488fe927f14e4408880d239622fc43b84a908aa24fc52a47a59f0e14e43d2496992d206940dc8461165e1af45954b2f8d7a3ddc29c88370d7a4102595d0b320692ca634b903495bf007485b4969834a06e435e903c8fa7412c5d78ed88f53108c11492dc8f1f08c4116824f849e1ea239ac04110ed180e7a9857f1f1d01068db90c508ae115429080410a4513ee0df9238808318a4301859309f601022f5c6bf0e1e1f7c64787d286f712b41bd41b98f1e25a411281a50372118445286bf078646b44f385650e2e02743ef81ab0e6a2fc42f5917b1e461a148c34969834a06e423089e7065604f42b28969207e0b1c4b1907692d306e40d2846113ce0f0c1958969058e258c38b86bf1b363e2c82e85391bae2d3447791d9035525a638b86bf1b3600840d281b908c215944b48f7723de40d24b4c565208104f62f88969078604f4078498f8fbe3d2a3c7c1a51e6e06940dc8461004215944f3832b207a428416dc29920dd06e60dc91c705b63cbc4c782db03722bbc79386cb00ba2b7c3c78b2e95df2b2c79d498f85b6069479b476d805e14b22d7c5af0ed91de635f87df131e13da16fc39723810b6e0dc91c7037206943bc82db05be008440388270d960174577905d213e3b8a577c71514823bbc6b18cd121fd0b7e3bc871500422044403909915de2ca482082c704f20e5c87f87df05be1052594c715004220444039099169a2bbe2ee8d4f20690b6e57781b900421b2c02e8ea51f160a8416d4aef834a06e43bc8f811eee2b2c7c5477995de0084365877900ba0cac7758b9b20dd2bbe010903d058e201c84c8d4920dd2b761b5860694030ac460480a893ab1a8474747c98dfe1f2445647d38fbe1c3c35f81ab04e71eb430c87d2837306e41398f38837309cc0dc89d520ee37f481f427384e606e40d28f371e762b74363805d15de3cf45ff8a0095df1c245778d9b1e5d2bbe2e58c1d095e20dc41c88cb0a6611bc350891501f63cfa56ecf3b1e4e0a6438b8c45004626f47858f3f060202741958397258528065e08f2e84e706e40d28021101a09cc22380130d2e2804519cb230a6611b4254877c9403223c8378d4f207a1b1c89b917e84e72804010881111a61c5c56e827314652b762e580211016430c406888f1a9e41749518f8a9467410460e903494030084406888f20de353c81e89d580ba262e38b89d485b71c5c1e082db064d06e685981b8905f2fc419347c98a6628020dcc1a503721f2477390651e6641ac0108001104a427c7c147c99dc61f247988f35096624f44658825213e3c023e4c0211022234c82c905d0b9612cc24846eb85620a1a369c32f1649132640886d2897712ec23b41b9834a06e401088af1e6e3ce478184b1148d06e60d28001104a06e437584c90f4f172c29c8eeb0f4b2ebc83746eb9f0e172c7c441b9837200844578f371e723c0c2f9c4b1251d16f63d48eec83732044469880b2186000441281b925461326776906d213e41da0dccf871f1230747c541a5834a17b40dc844922f61f1492841a5834a3fec0dcc1b9131613220dcc4c910ba06e40d28fd8899316f433e81a51e7206940dc85bd1fb22cac264903e8b7b026c0dc85bd037206947ec86471f9d069604d81a4899333fc26485f316d61b143e483c5105e1bac85741a5834a2b747de41a5834a1e9422c86c502511e9656e8fd5034a1e9402f8add0d8a11242768b5d16511e9656e81a51666017c7ea8f130d8a00841638dd7101a462444786a11a921e948ef8fe2834b28cc56e81a513163ef20d2c1a504da28cc3d38f16834b28cc57781a51fd12bbe56e8fbd146728cc56e8b530d8a1a845778fde96a72d4c519c98b14652d4e5198add0d8a11247ea8b571651026e034809a946728cc36290968b7b1a842de4b3382ae3f3a594d17b1fb9026e224809b001128ce56e8a3300d23f540348ebd1eb23c4c29c8e151fb528ce56e8a33165116f675e8f130b7a3f7a594c4490012026c7ea4a3395ba11240048a3301361b147ac8539183e21e44098dd716263a62519c09b146614e4599802116512cce0ab8f109653055c7e88b851d7528ce0ab8f56834b20bc22e8a33034901ce276807301e92b7628d8add166606e45944b3383723fec0dc86c500ca11248818b5518512b760dc8f1715ba06e47fd805f03722ca46eb86c50892440c34a91891ffd2b760ab81b9165206e456e844922f63c5c7628fff220614dc70a8a2896531b1484b8ff095bb3c647638fed058e4be444788a3201524fe237828f189a3422138c449253107be14c827081ab03540f74271860202741958397041a433413847af8a662d0a3d2c2c71a9233421ddc53907751d3600e8e588b7b0a5c01092f9058e4284447893f04e106e60ab8b2908921b148928b330e1e16f46cd8add03721e943a641b9a0fe410c14c8b588253004c26387af03721a5c09484688f4b017c8c487a510212cce59484490d8a44942de909716662b7694c8add00be05ac5a984ed16ba40d414c905c96bb14dc3e04adda0fe410c56e8e8c9667017c5a487a5102246243a6d03520ba0a643a647a5803a2cca2dec1570b79170e36284490f4916f622486c5224a2ca40b585c30e1e) (ReplayFast.packedGroup 6 0x2d5e2a1818493e348241ad89f096ab173c1d092ba96a7173c1d090c6966f0ce41924a73896214cc5398b43065616e420a839721512cce26c810511e92cbe0088f2494df0a3c32d425f84be29ba595c4b121624a32589d17503d210243ba4ac9a5de289255bc7250ea63f0a556c00d004d2a362f780690b690c8e19192849517496425f4a89858e29ea543c7110d252a0634086b494f70e8486f4a7794ee0ca2307c60f134929de68a819494cb0c945418a55868a10a41e34a4f8d522a3461e4a378b9e2a22512c22125ee088a4fbc699221d27ce3db8a7693e31ac4054833b074e10524f6c3bf00ce17fc4d3925e84ab02a416a8254933f0d441ad8c5b037a02a419d83268b43007c2d0498f865634d24b9c32b0bcd25a638c87fc816f24dc25988a3016e2fe247fc011004d225e2588f1e8f471a343d14611801e2a1a0fdc61103f5121e00d848687af15241eb47b1870a2ab2099c0130265157e2af87b090cb10cc4f9482f8e2627c22aac4b30aa9207634689ec812b19a404a42cd85b20b3209bc019026d1fee8a08a248cb3063432c47dd8d92299220ec44b0839092629382488f8b14244fb44ff8d324a5a25ec305146d00fe102803e83f707ec27f41f583ea12f23a0c3650e811ea634b87dc88f3267c23c47698b9e42da39ac7b7147918e603388990eae0962310c34507c235ca2e2c25912e6101c2fe45bd8e3229022d0c7192125025630c8095168515062ed90be87270e4c31c453f87421742280c0fd113d12ee38b882e890f054401a44859ca2219c73f447d88fa03120dcc3c508c101160308a94807f011401f923b037106a614b84b1237903fe28086210ed100fe022813d216603fc01f8045090e3a2207fc03f01fe01142438e7e81ff00fc24284bb008a06e429f853900c205ac4f391ad01fe0cac30281a9004639a41b289d48a7f121c72f44bb807e011473c8487956e279a242c03f008a06944f3832b02d61e347438f871c0637fc1a185390e6911063c78421901a21dc3d440ff852e0f0c2588486807f00fc02281b9090a10840dc903f008a03fc4f3832b09762154220853f1f6512ee75c802315024282210c1b9008a03fc4f3832b084212ec42a84410a7e3eb225dc7171d6a008c2de44218372011407f89e7065605ac21085390b8a06a40118eb710aa1104120820b112e21dc2378845166e15020d4c811101642848e588bf10860a5425684ab08aa048c09285a10352219425d45c581fe279c19585c510aa110429f8fa88b8b3acc01191ef1db910860dc804501fe279c1958f77084221542208f530a7f090401190a488433a7c0118421214103fe8d689e707060d7407f87c4890b121482d83c300c212c481f8297090f23fc2e285b91052479c0cb4485890a01bc3e28b5113ce0cac5d490a1054240e2242c06f0f8a279c19584b1090a14e48de8c9d052e0a847d54485890a008c7a9448597523dda01fc0450372069401f444181fa002c8d689e707060f0c0308d091632121c24281d9149e14fc22091a28f8b0f0c4f3806103b249941f191a2807f279c7c387c520b246b401f89e707060cac0b5878d20da380c7758539001603f43fd8b1904821cd410547fba35a279c1c1835d01fd1f16195905920da40f429c8297237a12e48374045a16601122e2c88f10ee2c4a2deced5023f424c77440a38e060afa022c0450b8a06e405186bd023e39fc81a801d0e2a24fa08fc44b22f643fc35f85bd15963a2c00e82450d4242043ef87c50b7242dc3fd811e8b7b1c5427bce79003a089e5209040814701142e280a30372416c74482270d8e13da113c0a31d12091481f87170d7e1a8483d87df20ee29ec7a68236808b01142e280a30372416c11386bd2069089e0dc844b25323b8c225917b20ba0bfc259897b20c212442dc87c4808b06e435e81a508c2171405181b912d20114225871521fe4a6424e82270b7a177440e8eee844f3b5c7bb8d63184d01164b48023207e3ecc7c4822700b203f40058045165916f643c8813201d089e77685bd09620a5c113909d17ce08222deceed0b7a12c414b8a8a92d325a4225871525322904777881d208125a681f891d8e2e20e68499076903b2c2c56488fe8ffb204446984b1239e4a323d3d09320dd17160dc86bd0146069481e86a120da41cc83787170cb20a643fe8fb089ef018c171891d0435118e38184f681f70b5c05440458fbe1c5c180809d06ca0edc1d5876f15e617143c3804509ed028e4b480fb034a1184051871708c61e9c35f8d9b103a20e249fd09320b920e67d78e67003a424a3d3c7170d7e366c3d3881da0ba008c84947a78f923eb2231c0fb014625a435f87171b3609b428d88d120ba26f48308365131d03ee05181a521664162051c96901f6069423084630146207429c88371a363ed2051c1a508c2118c2e588ff0372028c38b81b91ea63a940118a5488c706942318e8705b6086a231c1a51f0e06e40d28fb10046204449f88ef0f4e4a8a07dc1a508c225a40dc846301f6207429c88370d4242047458ab70601207672f821b05323e2a07dc5cb11fe03ec051c539106e31042548eef00b2002c07e929917aa2074051862113bd03ee2e58f8b183a20dc4de84af1072232c2998b111f1e11bc48a80fa94ab3114602877c91ff4a3446588d310de204c5894463834a118c302821b0656)))) (q (q (ReplayFast.packedGroup 6 0x21422383d10d8204a424b8bfb16e2007c5158d77092904ee00f813a96e339a45b88eb697f741147d490430ad6007c879853b1eed2fd62e6801f1e8e2a148224bef803e17448528a33072e0cac7e54be7a1123d247dd4be5a0e63d247d84be1872e0c824a6c3a10b9a20348d289531ea119461b0865082af1c5c0ab86a711fa473482c9061206a0bfc82e48fda2821afc16e83c101f2253447e41578e2e20240ab91cd0e2e40d47d6801f127d0f3e3ef8715079e14ba536c6810d6d236661980f92116236477b47c394da02a20b7c24102dd187e3c1870b0e861f0c08745d98bb246aa1e7c1f90c3e0f3a1b6c69706d92f7e2e78bd98742298a5eac44913d31a5455e482d8e161f6a328c23f066a28740b4866b0b561942246cbc3185a480a061c5b9003200044128805105a039c06180c1091a06fc03d819b0329262646e84b30f6e20a448c88e6817735a416089e9097e02ec4c44bcd8d8204a20a9c80b02a631aa5e3cb5f1d392ebe2238bae977f410c57f903496df41b47768e8916de41da5dec6c1183d104e209819697731b044074b658032218a554c5b9223929d65208ff0892b12548504a1f80260be24e7cbd108c125be258905c87af43fc2f683d70ba50cb65888c1e80830104196496d896212bc7644927948228a2468cd691cd1191e04c864708c1228600f801b1cb1203e225870b101d0ace7d8801b1d0d096e24c8aa913fd00ee01d825b056640fc11d82b320ee0acc01d906d158a0bfc83d42b38076202445082b31f51228601d8ac5101208ec29282b39856090401d88090d7e36b4562914111421c5c16991cd0f6220d43fd83ab0656157c10585b910ee431415988d10a4514967d88fb905fe3ed2159cac50a4a15ac1598c1b1f1d239e14c86d8914300ec7f48ac5200208ec7fc889585fe3ff2424ca111eed20f653a8fac89f30bfc80043c9a45a467c1994359810a39e2172cef5208e3eec5dc8e9080e318fc038423794fa3ada0e8c2e505a60d643e180a8807718cc01d41398036054444a40a1865e34da01dcac5047602847fd907d207e00ec23083a11856090411b9076807702847fd8f8900763ecc1748dad1856177c1ad824102723bb4433905b22aa2a040549079065e150c0e388a109f23a2209cd03f1f120d6c7d9806f052e04e45409079168e006c12e8e888273045c5de40a1847602848238fe91eee40f482285c9027211841d18dad06c23ea42c4856b15e248fc4f28e7911d24a644139041213e3b5a09cc5c9208a3fa401d8fa90ad648fc473884905d236b461585df068e0d6c1208139142239e44b79042814308ec1e482e91b5a20f423083a301020d840508f8f1f223e1c7a9856b03a102866d6835b06c211841a382e9124e0e845e089cf143e07442b5896d1de614e40508b2300363a3a0e8c3a1247e256c623914b11d2074426d81bf01c601645df4a1f9856090411b8fb4939f41cc7d88eeb243a24047434927a0ea42247dd856b124e43145b29082907b30ac1208dad05d2177c11d83c906c2273c41e8f8f1f0e3d4c2b5923f218a2d947c5483d9b5a0d6c1b080611856090417485df143e17245088bc71f724214540811706223a3c06f801b10792f1e6d6835b00c20ba42ef8bc70ad648fc6ab90c509b62d9451880df0b2e0c54540907e978f36b41ad836105d2177c5e38fb6943f36b41ad83611856090417485df20e63ec42b58a1f20e22f1e8aa8a80939f0d6c1b083471f2242247dd856b243a287c748908712df045c540496d9de6219c83043dd91d2426460642b3856642121e4d0011ec60ba46d6834706c23e8490e8d691cdd028694c805901fa002c4e780a112da0f72159c2d3154100ee030896f06c200ec8ce869105660f22550caa105652f1607e800b009d08ee11d8b3491a32c444684bbf892a2efa5e0c29715312efe7c590411dde3f6c841819d0b9a05e25ded03f1dda2ee47444bbb85320c8e191919a9773006c5154aa186b60d44540c1bd15851f2e54086b68aa71a6c2a9423b80ca13b4174823b01e9129e25387ca8aa7154c232486d8f6e21b211dc0df154208ea42fc199063a064a275c5f900ca19b4275922489f74afc5a1413b8ad604ec27d8f4685b3019c1df8361180208f416c85948fa3173c946885f218d133634d84cd22a21f0c3e840c38032030a5d4c81520012dde00d8b98916f2ddc45b466382a233743318d34952310a45d4462180ce0efc44c92a70c41259e03386c917650db63888013057a15240b389670bca2a44265836c82cf15ec5d08166976717bc1404baf8026451a5d4c43906a604425d3c70d0b8925765a18dc30d51227e1d0881112b903fe22580ff0a5d0f761ee83c6822325c493a403b83b205140a6815f007604442c146838a261a0c44f4ba188f6215a5cfc57f12cd25be1b081d9118a25bc90c44f9895213e25ccd0db17852e5e0348a94971b4a647384b8b8bde21fa5c4d0db11452e1e406829f111e0cca5bec3a112c12996532841a8e6f15fc1b28736966f0d5459b4b7ba13212fa374c30106ca076496786e896ef488c44f4b7586ca23125b9c35506724b024dcc5c90a6626e42484b71803228aa5b7c4b318452dae010880a96d317249464b63852e09da5b0c01f21ca465c00088d3111e209405b461b80b2185c30d8c7496bf01740f94b5d9d9e439a5acc02308cd) (q (ReplayFast.packedGroup 6 0xbfc79d4237958a02ec79f80e7017202ec0d88f270ad610f4230895b09622f1a0d8c0bb01723cda05dcac501ce02ec0d88257046e0ee48448a4b0a6e213484043b9803e165487288ef211217249518f8e846f2b1405d8257046e20247dc42378e2e007c849908106c608da12bc1b10176039c05c8257158a41145868fb884af2b14822801f100e222c21e8461183a42020d8c0bb01720ee412b90730e26007c0d89072877302ec05c832d865a2b14826432d961241ca0a9c153211e2c2482741538d4e23f482640bb8e9e039c05c83b90a4a109432780bb02a60d841b3834f047a08fc605811104820b0414c85ff218a0cb484185c90a3e158c3a987590eb60ddc46a83950b2e303a196c32d0b924a8c7c641539f76054c29b884d1f69054e3c88fb681771494327846101760d841b3834f047a08fc0888241058217fc862880d17ee28fa05dc46101021d3c5f38153129a0e8405d464f9f620d8416d8c0a8bff21dc4478988884b039c05c8425077214947d4903d208e0d841b3834f0b9208f408882411092410a292c01f0ad63d1c87985391f0e17247c843b9884a1d3c05c8809077214947d443b98d7e17fc8d683c313ce0d1c1a8832b003e04ec850805b077117fe404874f01ce02e421285890ad6007c8a086bf0e2e11842ff81e90382424c4d88984884b039c05c82dd161a10f423084251f62234400c8b230a723d4a212c56b18963df212bcfb104ae41ca05cc0b91e72109405c87c30c9e3eca3e1c3610eab302c14c90768c9f02e4212801f0c9e29645158eec8c9f02e407386c108923a2424b9079038e3e22212c0b90c9d0c7e16e841f00d6109480b8351063e02a453c91aa8c9f0f4481f42c990123eca11bd13f0f862fa206ac70d07f9032603488628173032436080e701723d041e88f2701aa3c2c1b08367069e08f408882411e7a0b647898069231221e492d8f0281ab0f4479386c101163cf429b82371e2601a48c48811114229f406a4237874248b447488ef213220445b188a101ab296474e40b98192039c16487f70d8202e406a864f003208dc1b0823f047a302c1608241052e1d54034918910f2204c4c4c20b04f20cac5f047559cd6296475e42379f3639a40348a59046e4622327c48b10c601a4515864e81ab035400c833506c20d9c1a78c0b02220a5c7468a591de10cd63608449092e3eda196cfbb087e421a06ac6c10892204424b898900d20cb205cc7f7158a1d5429b80b90f3e035484440b982d60cd41d085cd245a453447480b916f50cd67dd8361047e08f419a8241029e2c9c7c840d58a6e05ac360894d10c6472c8798fbb0952158c1b380d511a91d56562875514973ee421f90848eab1b042248755092e28fe00c8fb714923a323aac94d0ea91fde00f87f70b2a2a1400f86c10892125c51f8a6b10c601a47ef4a3fa1ca23bc8428b112429262624b8fdc8fef007c3aa8a6b158a42223aad0830eaa421a164c0c901ce0b241e88fa906c20d9c1a7823d0222090482190470d821fdc7e78069231221e492d8f768fef173442442c9958a0b248229089087a26247ef42c98d820f442248a6b092e410a064c0e71012450447e809b0e2e1b042248a3f1e263c9c78587f711420b2406483511e0629c412a4a3f9012450447e86a701361b0422485ff147e3e6c5258019059239a41a880c904aa3d4c538c0830a724602525c809147e1a9c47e85ff0e2e424c7da4a3f81361a9c47e88090bfe112438b86c1003e424c51f8985930a3f6a51fc6a711fa20242ff801f0e2e28768499080930b15ac3c0cf7d068e0b222ffd0451f52007c2b5898521e5165638981b186c606c21eec6c90bfa17fc3c08ad885b314dc1d083dd24590b361b0823d180201ac80b82d90b2a0cd450e82cc9313007c3cf85391f1d1f6e3648ba682530e8409441b18fb606c2455c32b072e207a3edc3290f870cac07c4791a2aa2a82172c70d0fb503e61cb80f882af0d1c90e41298ad643da064cf1514b20322073c0e71e5e04a45848f2715ae3cea094cf3902ae3c9c8598f4102523cdc2e48f3f010a39645788f0b06c222ac79d41298d8204a474e829705ca44e478542e5810a228451541579e7242cc7a08f3f05ba1b0c58685fd1e163c4c2b5926911de204404288a0821b01ac17240e782ae039c086905a8eab1c34849410da2aa41f4086903f20ee0214744801905322c547ec8aa120f212565a38f88821b02141e88b5f16dd039e56280e681f3437c85282c115a9039e0ab80e720c603e41b08b0d206a22ac82e40f9a0c23eb42b5915501f22fd48728fd511de2a8482f912b1f0103e621e8c3b0f223f52073c0f906c210fc8a28b0d14e227ec11e8241010a039c0868c0b05321a5c24e906f1d16004c5e8801914661182086d047207a410c2e4884881cf1a3411e8241047e0b048aa80850252043424e820910e6426413a90451cf23b5c073849d0572292c3aa8a3e85cb0b74361865d084a0a341d9831f069e1f0a07cc08522aa125407c826d05ca054c5508bd115ee39a475b8fb11f6e26247da4af7803e28ac7288eeb15ee3bca0a9c46101022a141d08be51cd200640a942e597ce0b945e8808081f302145b880f9208a40f47d48af71cf103e634b8085087a07cc07c84610102000c1208be517de39a400c8a3296e3411c8448fbb1d2210f40408af0892b) (ReplayFast.packedGroup 6 0x446c7de806910c6125c7ff409b81422024628809b0d8211247de87811f41043673781371ec502e60508f1701423fec05090010172021405090b31cde400c7fc91590b923d247d0843f1ec62c847ff40b9814202e42238069119a2f34086843d01423fa47fe8e6f1f423b148ac8361047e0b045c4410d887a42cc03482e5024e007c4eb858905723fa47fe8fff20063b1424e87b717322f5c1cb86a3082502e60508085017219447d040b9888e1a5c88180a1024e275c2c4810d08c23efc1d181c1172a18b405c410d888e1a5c88180a1021a02e67de8fe90252400a050c0b9113a02e4050818f028210f4793825703f71c642ec4141828207ec0c780a10172095e7978aef1e6d07ee05c814101420bda0a0c6c10172095c05081fb1e7e3c4c7a08f3b0282203c79e42578142122c16a80b883f708f405c418f814202e446d8f0b0172236c38c81fb01423cec14c818f1e82095c78985d9052a3cf4781808511422d1a12bc2990666223c61b80851cb1063e05c81fb014208f479b82571e7d05be47e843d02de063a0fdc0a103f610f479341fb83f6122c05080b905ef063c79341fb814202e438c81fb0bb210f479441fb817202840fd8f29031f23f40c742d59e6e3c9c11e816e852b150450f887f0db61794148c58b04df19ec2d684d50aa507ee07c80b8831f236c38c82dd0d86054c4ba8c3d06d248bc320860082a71aa4216895c826b21fc4ba86da81830e3c1a240a18172227405080b911b603047d481351f5a054c7d88acb1f69054e46d8fb90e32176411e8f9b1f760cd47da814187420a6453187b7066616e4511888916861d4448485330e4904d605c88db01423ee40608fa91f6a0a6407c8fb105fe3eec09a846102822f4475b414192f6050209ac5cf07424aec5318eb7143e3eda07cc71901cf1a5c8d540c191b61c6422588fd16120b74361843d1f7605bc13786931f363ec457685cf1d6e19747d6928d119635a44128fb511ba39a2050c0b9003e028406080f901cd03ae565908081cf007c07540c181ce028400f80b901822b142de908081cf02e405080e7003e2b14075c7191439039e44e871920c2197482240c181821e3419687190bb2039c584816e8183054c06086a71612411a060c23d2111028605c88db031e122c0508135046e2b2c060853f08c23bbc0758e8b1596384c7078f8b0e32007c622829505222014411880b1086054416a85332396048c7e18121040e15b42b381fb00690b5687288d30e9e007c5a18c3d0b7217942b190b70922162c67084dd09be12b42c78349069622ca060c1351596030484141358916030400f85bd210604d4230843d208104d600f81c10b9e43942e88769101a202c44388d312aa0e5c1cd839f09ba137c43b884b03ee3c7c20d8415095a0d1c1958f7d026a083410585670eb20df417b87970fe622ca050c18f0172028416a8719003e417404286971f163a2c0a8878910860bf47778013143e0af483f853312890bf638c867685ab02e40c785a1014108e696088ab0835050638c8555096624dc195849109b6105496092e10b720ed41a886a901522f2416a87030de5028624580c10472118421e9041206a1c6417e8ed70282004c50f9043003e202c34b8843057a3ddc29980a085fb40d42598c2306b108e6245816b21ca08e4469908311e6174426d839708360d1c7be8563187a1aa430a85fb0c8218048204239803e1c6487288d312aa08e42e785d11e3e0e5c20d8415068e0cac7be90a10eb21b443cb4239a0c61974823418f8172030400f8719031e08e417e871908960b74361869304de2bb4775906f184a35a4743426f945e24ea11cc7190bb208e47ed85a104dd08e611c826f8e9e05bc82390410e32439449a91ab184e4a147bb418f8172007c38c818f0bb210f41b1418f8172030400f8719031e4164837865d212640f20c7c7192356063c34b8fd4831f063c11cc6c10e32007c849908307423d3c2b985b91dde017c2da418f8e9e05bc38c8b29235505be0c7831f047103063a7801f027a43fc47e823d08c20ee40b78a43018241020b7c01f027a1d3c11e8461077243fc38c83d70183007c38c9093101a19dc622888f1dde03041a392c108360cac1cb90a502de09e2060c28f003e201c88690e511a607047be83fb0ac609bc35480c10b7203944438491033629321ebc8fd239a40d21dcc74f047a23f41b1c71905fb1e9c81e423d8d7e236c2f685d30cfa36241eb895d027e1694334866d05f908de585829714e507ce2ce8fba82833b5c0758e7881f349541b1832b01f2106a073c01f208a49540a083630656106c85283c70482100443e40bba0c216747d640b981763ce405d80b91f660d845868755207d02e611b80bb0172039c00f81f320fa08f481f853f1fb21e4481f907920ee0a6424a423da0fa0b74361843d08c2020487285d111a60e5c946828d00ba3bb20f9c01f017602e40f9823d20910b2648d8670847b45cc84541f383e62d7c001880d10ee236211bc0bb059202ec11b801f123908de47e903e836312bc82840bb817602e40d8823707723d0478585c906c20d3c1b3823d0222090479e8a111e050ee67868c0105ba3ca41b08c0b05323d1211bc1b10176202478541b181762b1479f80e7017202ec0d88f370ad63d048ca84af1e7506c605d86a71e7e08dc0d880bb04af))) (q (ReplayFast.packedGroup 6 0x202c0008843104224d438c844b0d261a842ff906320ba418473f8f8120be1edc32c87271f5a1ddc3318151068e08ac01c846f103917fe38c85f7169a3a2c7c5907f0cb2150c69b8fb48bef24d42ee90751f0e386483845eda1c20d9a2f5c011004e1a642f383370d4201bc2259299018e0a3c0e18b5b03063cbc7818f37066a3cfc79e9031095e150c64e8f0a8bb30034133873b018d16967bb8ed7206a410c8208f270a8638521dcc3b9207d137e0068267018e463c6d084df0f8e0e3458145a180c2036c0ec8b188b2b003413380c7090636843e380528b1f3bbc79d8a0d218d161e83a8b351e8115ce735919d1cb115b627680f5011a0b5445b456b8b92306a2b3cb3113f22a6a07dc2eb01f5157e00a82f88aa712c40da45258cce072a28fcf7f16d23de2256c6c10959138636084c089bf087c6d087c7009d13062258a868977144437944ad88961c4488344a3895e3bba142c2a7043e0c1414244a18d322cba1d6c06705560eb46b944958a2a1ad2235c6c124b9117e00e8e8688b712bc391443d92a62b32219c5c903091096258899a882746dc8568412882f228c40985dc84e71f8c13944138962182c94643e5803a04ba1ebc1c3043d0f3e0108f388773410c7939041206a3b5c29b8e1484e709cc3d9439f85d62b021cdc7df0e1e1afc5f885eb04450e56195918e86fb24f49208e0c863f015418f436d803a3a42152c0230549015e35c839500ad0d9e010874c86c726ac4c843598f6e239a1a7c9ab1e7d0d2e4d58e8e869326ac77943359e764a647774089864a0224193432d8f0e1284379431f84ce120c23542ff959a34144a942fd96aa3bb202ac69f04ce015217bcef1180e3a32172c6a121110b662268b5c85ab19ec3414133898e04ca166c45917990ae63838b36852b01a45d942578016186a04ac675012900ee01d808281571f7454f85b909c1026e78b809b01563fea12ac4af01d1054e361820e8157020c7f380210156095c14a8fe904aa054c7f84295834a3fe47b18021052a3ff212ac6bf04a90a5635f82ff23de400403a8ff084af400c14a82b904ae3fe215ccf6300421724361881111de4a8c12a8ff0852b400c14a808b1ff10a567b185c91fd2375c5ad88ef11a64a8c8cc84911fe214cc254869b08da004c24e4153834a3fe4403888b1ffa12bc350849102a6400212bc6c308921a845d4425580ea494211fc46f062508f6163865283d719747f840ab847a02ac0d28ff91ffe1e3401092f9102224cc477823f1fe214dc291815303d508fe11f80aa847b3fa4055823d1ffd08fe4f59250847b0b1c0108f631bae437c35088ef072e40045028c1a83d7204445f8b6711de148c2e0852117a6115c2c986a11b3e0dea0a0c3c3097502ae0a08fff200617240f58ff1015612bc7fe41eb8282400c2e48fff031e39bc7b181b9a3f623bc60d418f8b921daa0b7c88d21b905b60f58b12828305040b686a100423ffc8018ff91fd23fc480082c70d8226ac51487b702de3b1402f886282df228c874867082831a847fc8141200105b6350816d1ffe400c7fc8ff12002112429b8f2b12061c4c5148fbd121e195a0b6c6a1088e400434b8f2a82a716e42e581b903550506360820e81931c4c2e2409b8192471c06480f920063fe404d8fe90192020c7f386a120023ff416380210b3a3e8451b8fbd17120db4762409b81361c4432e80c88277112c36087110d2604ec24f867b0982128a09dc54908be128a09ac44b0e16116a094c5510999032609a80c91fd2020c094900112ce3ef47f381a520061b24225859d0fba2a7c40a8fa10b720e5c7fe8fff0382447a09bc6c7140104d67fc809b1fe2020c7f38ffd0e220084520409b8106026a094c6a11fcd03260418ffd1fce03240d28ff9013600843888a748193400c0418fe700420b1c04d871101923fe420c8a7b1f7903267fe802114e902e6225916f0d7e17b42e983cf0e5e07e2050c1c1222d026e9288fe68107028478b808301362b1405c409b8142026c44e81288137236c0508fa10106026c44e88db0e3202847fe80e720023fe417f8ff91f7a070480181350742173c88f8ffe8137236c0508fa10106028444e87190bb23fe47fe88db052a40047ff813d20061edc7b18719232e2d844998ec50d2e021400982bd1cde14cc55b408381423c5c04180a11ff6028404d88db1f41026e04d808301423fea04dc09b01420324094c16f1fd104463ee82df153d032604d80a11fe2007c09381111f7a04a47fc86c1047a400c1d080c882531c647f88129200643fc00f8926825314fc7de41118e3217647fc810d94823ff2064ca7b1e9e0b042dc81528137020c050889d1ff5020e56280a11e2e0284800851b0136028404180c9003e3fe420b900281933fc47d0836106ce0d3c0888ff920063ffc29b884d1ff9020e04d80b90142020c4048fa111fa3fc42b5801f235a0d1c4f383c31fd204ec8798a6b000e016c29c8ead22062f3c5b08cd08107450440486bf0e2e026c05c80a108c207a406489fb06a2095421983ab010620d42af83e507c615747b089810bee19cc2c38c5102d903264048fa108c215ac086409b813602e40509003019204a45248fa08253007c09440c9814202e47f8809b20061b04737915902523e841b082cd06ce0d3c7f481111ffe0b640648fbc82533fc4360844913ae) (q (ReplayFast.packedGroup 6 0x176c2f28c3d25d6186c2ba815b02f202a4062822b0e0a4b0419486b7042a0e5c28b8a61062d060e0788719030640d427b903c830703c403680570e32060c093818d0426092638c82250d4245fc2988b4d01763cfc1638416842703fc0ec8afb0ed9060e38c806d03ae015c6f0810f044a060c01383f7067e000c3ca89ad0665060e29980f100da015c112896504921a840c185af0a6241842dc818520e5060e19b86990e32075c30d815b0152084c0c142498d321c640eb84152582179c1da833325d605e405481838e0627e435b8785091105de82f840120e103c602b83310e321a7c00a82bd0a92009c0bb8ad10bce01b40eb80571bc2089496c81830d3e00542f383370e320af42a681d701e1060e34f80150bce0cdc38c82bd0a9a075c2b381b704c202a41da8249062a2a920bbc06d00ae05da078c0f1154a11ec23485110d760984054818306ba052a078c44b002a467434f85e7066e1c6415e85490a9a075c293857d14ee03141da847b01e202a2124c71904921dfc196c06114ed05de34f871903ae00542f383370c3602a415e854d004e098438181b713f20b848be8aa502ee0cb2200c7fd14823bf2199c7b106de1ffc21c82ba83af0cec97041798426098497080a882b71a642f3833706761c64225861b01520984381821f13f21adc8be8785109e056c37991c50f8903c638282610d7501b6078869f21fe03c458080f10e32039c02b80f1044a0cc400a869f0bce0cdc19d8719057a152401381d715a2159c0db8261015205e403643158e0211ec35941798e32039c00a869f0bce0cec15e831505d605e420d41d78e32039c00a806d0e32039c00a869f0bce0cdc19d82bd062a106c1af80a904c20b5c38189f905c21d8c0eb86f286631a7c2ca4179802a1a7c215840b02f10c5600a869f078e062c200842b02f305e415d81b683af1a7c00a82bd0a9a05dc1b441798a9215340bc84690cbe10ec39e84ba82f311ec35785ff0189055619b80a881e303c438c844b13ed03c60788fcf00ae03c40aa8aad001a3b5c7bb903520860e542a18d411636210c81e8b6b166a3c9a078c1550e32112c0bc80f123623f5a078cfd5155a3f747ac854300ae3af4258818508ae16e445c86a90c024264485809503ae03c41cb894704ed075e7f084371fb505e60aa8aad001a015c0bc905f1f1a3bc40eb9087062a41c442e85d31e7a14cc0108b8520fd0c565568f8d00ae3bc438c907f053b17744158a2683af0e843e89071166a189c79e417991ae055402b800d02f23a947c881d71f0e2cd47818021151105e60aa817900ae003414e8315001a463c063832b051e3504420884321322dac1998586862b3bd477583a1166a22bc6f48e9c853b150c14e839516350a7602b8ef50742173c22d8eee82f3015c771817911ae418a0bcc00d074205e482c8b350c4e3cba0bccf81033a173c4a3817882ab235c0aa427d8d32440a0aac155206a39e413e904307ee0cfc20a83ff078e0f7c3ca899084fb007402b8ed71eee150c5c2904082ab05547ea827d1fba0fdc19f841507fe0f1c1ef8795248909f67ac85431cd6007402b8ebd170a3f6a0aac29d00ae055477a8e91210e007419f880d082a223c1cb8bc32105055602b871908960c540aa8ea51f1a1a7455e8f8703af2d547c54155803a0e84102880b21be483c42182c5058e15140ce85d5053609f42dc85c70d522d0c2b185331f86048409281d702aa0cc4435454580ae089477883f7067e10541ff83c707be1e5429843158e32112c7288e8d0d3a2af47438b551d150a762a28057053a3bd47488f91003a150c5c29082853b015c308829d1d4a00745c38f8a853b184400e83a100ae1c642a191fb21be22fc49a89550d4208bc163892d053a0c547798b8721010a76651847108e6202c421880710b20e849078543053a2e1c3fe858f20dd0a7675b8eef02a204e414e89171599184602b8e511cbe150c308921f062a2752308cb851d15151602b8ee320c639fc00e8b8720b90c562bf874080db01b46ac422b8d3215141af86e30c9d068616b831501c104ce02d8011148a0efc4d38dc704b24c0c14284070151015e008920503422ebc00881a10d3e179c19b833b0e320af422580572532059c890813306ba05342be822a826706844af8057834204cc02b86670022068434f85e706561c6415e853300ae3ddc73c8d351f5106860d0844b0c2218ac33080570ccf19644c8466180ae00440139035207a3ddc8218fa92082008c60c46519eee39e42438fa88c230044308805d1ab1184630880571321193e4f786b48c23112c2f680570022009c38c86990bce0cac19d86110cc20d7c19483b3206a410440885f68c5b10040b3413380221c6434f81330579186e38c861586be17aa308c0110d32179c19b86e689f73d9c27d460b8b5e25d452745af968625ac4ae456195f616bc2b04601959e1aa22ffc2eb09de1fac379425f8e020b82115c6110996215a0b3c0a90386097a02bc69921fe08ac34c85ff0e32004415e85e7066e0cec01385bb04ce031c24186ff02ce025c02b45ff8d42004434c85e706760cdc1158719057a14cc19580270b76059c5a68e8f211242143db872b23f624d20b3c16706be1f9c4bc422b8d321c6422586930d8208aa2f5c3b5065108ae34c90ff0022009c34c85e70656112c2f585ed1022) (ReplayFast.packedGroup 6 0xe5c013800d051e117c907418582f23f5a0b7c05720d904be09788ff1dc904be19f8027001a460c7408397003a2e64833406d809600d4102806d025e05bc013819525ca061400e91dc830b0fdc1c2833f23060ffc01380110e1a061475784b10efa05e47af4195867e460c1cb8027001a0a3c13b9099100e0074732833f23060e5c1478277111e42b401380110b9245c49468eaa82df04bc02b8f9911fe0cfc38680571d5212c40138003001a0fdc8c18e6307fe00740b792e5070a05e41098f5a82df0e5c754828f07b609dc896888f09b620a403e8c5501ca3c1c8be80de825f3e1402b8f83004e003472e801d030901b6025833f0e1a00d40b78195004e0fdc8c18011001a0ffc036801d025e4b941c282151cae12c452381791cd9085629c81b5109a23ea097c06d003a0cfc8c18397004e003429c828f04ee223c8db90c5189e466474b406d804e00340088539030a04bc036419582de012c02b8027001a488402b88070002242c85386a120f627f483b416f809600d40b78027001a2d3c83181858b920cfc8c18397100e23ac4a785331c861e6a0b7c04b11fe012c02b80351dce009c0068e83067e460c1cb801d173241aa036ce57003a47bc77f404b80da00d40b7804b030a2e4402b80110aba41c483a917f0d3220bc195833b20de1f3459e87b713c624d44768dd70102467479b4185806a01b40b79059009706140258f8d1f2217244a08f8a809714e40259087109a41fa025c5390022065484191ef12823514010801d0046012c26d8f411d2214047dd41958a7208142e4856b17b606d4475884d03721a8447488e50956008401182311452426441f90a704ea328c14784d704460cac3f881230702167a0c2cf8120be14ec83185c90372417473f8395103105be036803502de06145c880570aba45fc77581950046117c119822d1f62099c1b28ba2832b2e148374185806a01b482c816f82de06547c68f910a6e17240c28ea4832b065484385531de1065629c86a1032a3bd484484b1025e06144498c9d0042012c2b18fbb16ea3d020cac5390aa62134777416f9f02417c29d90630ad623ac0b788e9046235ec063416f8b9206e473f406d80ae00d4036906d00ae05bc7c44183866e372a0b7c05720f2004402b82050d4241ec6c1907d20b6150c83b87b7147a0cac417406d80ae41b402b907d00ae3e2402b803500da41e4063828f231e0cac02b905b1dda150c258818508ae22e445d9099121a206c13b406d806a015c83c805720b63bb474484b1003a2c5a02ac699066e09941104035802a009c01a903d00da00d402b816f1cf201544af833082df3ddc8238215208501b601a8057207d00d600a8027006900e60118ae915323ada01ac057007201540368039006a00542238e8708be41c47c3805703722034040888f233a3cdc86e8abf22fd01b601c806d00ae0152061c8e9119e0df2036c039006a0054223806d1f223e3472f85c901863a9484d8f8b1e0605bc1cb86a1013a3e3a061c01d002a1a7c2238a331eb2467478182c70ca63e2a036c447018617b403640c3802a111c0c18e911dea421c00e81b9101a012c447919d1e820b1c69980c28307005434f844701e23a3429d856b11d623a40108231213212fc2b940f1803a0c5201cc035007203c4838818312be3a1a0c1cf8700ae45fc18b8081037103c64af921f0d4201b47c88f8d1f163e3c2e483171eb20e8417f406d8d4201b47489087211206e418b804a80db005434f85c9062a3a347458e8f0a761edc18b90f1074239aa01cc035002a1a7c01c8f8720e23ec429d8023102223bc90a833120e63a1c4c7882e80730cc401a80150d3e015c90f803900da03c40ca86a104520c540c18a331fc108a67528f91133a3e2a0c1c0150d3e0c547dd8183211100e67468e910456397a01ac015004e015c00a8447007200d484d86a120fa41dc83690791e7241ec04e8317072e01340b740358072257c02b80351f1100e602b906d0662005422380571d1200e48ce907d20ee0bf47ec403980ae41dc776823d1e7100d67448fb3003a1a842268151186e1e24402888f1086208c32d828f04ea08a41178039006a338409c85930a0618d42b784748307060c1cb8789100a483c421882314dd0c5e00a869f0e2620bc0eb83370c2a16ea18ad1fb11d6234c4dc42498f3e3f5a115c53b11d508562e481b884270e842e78b550baa3e5a036c0150d3e28941f1806c832b2cfc2fa41838e260ca40cb819506be01840f840f18ab6197c236406d9bc237d423640578e32015c03681d7030618e407841838e320f0c91385f124161dfc6f0832c81e301b40fd80f082b705e4972410fa2ce33844458563116103c6078806d00ae043c0068aad238a1694036810f001a471455680f100ae056c109818d0305084e3508225049245fc298908516b23e3a0c1c10f00ae060a0adc6a1021e2ab400680f100da015c0ad906083071a6426f41779c160614251410f8e3201b40eb810f01e2015c0c18b430d5616e40bb9035207a3b5c7bb8b57208505de03681831686176c2f2871903ae043c3558c3d01e2015c0bb8127031a15dc062824900c207643f0870109ce0e4a0bbc71900da075c08781830d5603c402b8225243e05dc350821322fe14c483084671f1d084e38c805701e2487c03681d7021e060c35586991686))))) (q (q (q (ReplayFast.packedGroup 6 0xd4136871105f312746224249801e004c17780351d8a3ff41248ff885df00d4737425f8e22424a060c0c100b2356208fc11f1d85030606081a0842f00d47f841a1806a19645a887111fe219dc77140d7865e1812060c6590e2200d417c869708fe0af42a680c101ae085c06283730fca13bc0d0811501c20b0490f803504da201c84c849d04e9085e34b870108f6139c12f86b313ea1d8c37940d78dfe197c06b40c18e224b0454180c1042d035e06b854d0a9211f2153c5d71665087634e834104ca08720efd0a7122a27f20d1c023133904de2038a6680b7016c07e84ef03bd0016384869d221e001c00291ed03460ebc09b41a3854e068c10f42c584c647a20c3c267231e120c18f838f030d0ac6255859e85371a3434481d28527120c13380c70dfe28d488a427d88964382139c0591689092600e91fb11a6246c000882509660a7c5c483f324060bbc248423d896625ba10bc7111b3620743b892791741075619b86cc83071a7478a4035806a060c38b86c703120f045698327066e085c375418986764b7a0aac01107ad04b634c827d02aa00140c4812d03a9060e01a81250306055401a42358d32098410f830f0f95055638b827d000a0154643822902aa02a2114c69904c227e43818a6c830708a401a800d231e04b6063869903061a641cd83b70b6e070c231812c845300d40eac6990e2e09f435f87df000e00140c48bf100aa321c1db83190152181c3b782610e0616a435b91930dd9049634e87170d7e04920bdc5cb02f505561db8154831300144174177876e0d7489f41558d7e09ca02bc5cb164900d602b80350d3a1c34361812585f6009a02bc155006a01ac4d3869900ae060c158823480af00d4364869903a605dc8a484490d42015c102812506962a7411481b9210905de149825882ab00d40aa81d5047a00d40aa81890d42015c34c83170d8605da0eac24903a908f601a8155001a1a8411e8699231e01544d4833b01520ecc36182b1051a001c79582e520c2063c839423d8d42015c14d4189948a08f20aac6a1006a015c0aa82c503120bfc17e8699062e05de226855d07460204588817713be43ac839431781023bb483c906d16ae3e2217fc057006a1a840aa82c503120a6c361836701020bfc82e8ee320c6267482c42ff8d42111c1078229210a06e4747429b8d860a6a0c4c15513da0eb40c486c3199617f4153840d125602a43678353236506263348643102e0622162c03502aa0b1417e8699006a0a4c03189a70d420894171859b1c0a0e5c1d982a70152015400290eb045214c41728fdf0fa241ca17ec6c300690b1601a8063134e1a8434c86c305c6166c70283b3054e02a402a8005002a43ac830429ba0f6083c82d4293877e166a144c5c9124508f611e81d30d1a04ca12cc06b134e1b244f692b30bfa0a9c20680a90d9e46cc1a98c570bd20f72124ca450d0e0034156805d15f245dc2508af305120cdc0848442847b26a41df806713da269c019868d0bfa0a2c20686cf1b9602a211ac06b134e4bb420f82a714bd055600882ad00ba269c0ea8687148a2b8c14484a110ca0552019c3bf04b24a9c019422fa58e03820c4c3bf00ce065a097c67b08f60622090c0a907660d74194406d803a39e201ac69900da0d8c01a406d806a01b4386869d235501b601a84490d8208a409080350d8204bc036805f08924a6411785390d42307c6eb8699069d08be01a86c100da05d42249267169504be01a806d025e0482114d26721f104be008812f0d8205d402f869913561a84842886320c101b6036869d006a1c348d5416f80423c0a036c06d006a112434c918f157a05bc2ec421580463eea0d8c0211e8101b6036803521f21b04224926680db04840368015000600d422480570d82499c0d8821306ce1b044088a571695084e360856d011a03d452886170cca13aa0d8d21f0d82204447781b10b7212942548b39169506c69518c1b20bd01b634c806d006a088c1478b5b105e2cd4452406d8d3201b20cac6c1011a03d427682d70c2e29fc378406d806a26ac87c806d006a26ac195812f00860894000883f0d4214c48308fdf1a8242120c2c6c1011a03d427682eb0c2e1bd43f585f882df1c0c130872c80db00d4090832b1356089402b806d0d4214c454e8fdf164a4212097cb3506cd04966c18076824300d434c805700ef1a84460406d802a010a025c0210f3d00d6025903d00da012c01a8077004e004400681211d46396c1ea851e824300d40368077004e0034008804b0a72048477083e51cf9048629c80270022048203bc03511fe012c02b8035067e3b6c03b85331152415203bc04b006a01b402b83e5155a39ea01ac06d00ee012c02b80350762411c4269040824317248cc884d11d2222c9468edc80ef012c02b806d20ae3dec8298077018e414c7bd8e7b003a06c458b4077851e41446e887bf13e501b602580352069012e025806d00ee0cfc8c18397004e0034730801d00223a9c5cc8f9280ef012c47f8035009601b4097833f0e1a05bc29c802707ee460c0068347072e0ffc0ca92e504820e141098077003a3a544b0818480ef14e4402880b0002483c43d88432186429c14d8293046a1be41628b3908aa148c29084b7096a01dc3148593024204941bc8e031165084e0068ef91ca600740bc8248832b012c036833f2306) (ReplayFast.packedGroup 6 0x68c38984411de5068e01f826d006a08940d18023045a08c412788af0a62012475b41ef8a623adc0f78eee8347047c01f842103463bc477a8eeb0a6e23aa10bc23715963bba08fc11f20e22b2c83f411f823e196407541cd866a3a2a075c6a101d645fa08fc44b023e07340ecd21f25320a920e6c03f039a41d47c38bbb20dd07363508acb037200947c581c7902222fc406893310ee496c1978543162e328c12182b10e5106e67da8f8b038e3a2a08fc719023e008c33b8141a1263bba086c035007204347fd8141089206e42df8ffe837300d40a0809b031714dc032846a828300d47fc81b9031600d47fc8fa10046204445f81411ec5062e0c58895200106e601a90031ffa12bc0da8f62821b00d401c81b9034a3fe40868035034a076415341b9806a400c01c844b0e32026c226826d039a085c2458065037200747378a59110227a402482fa842f00d40ecc65924a1073601c82a7021a06e601a8ff90e32112c04d880d12a61b0404689e9151a16e47ff8ffd0e663ef2086c0350e3204320d1c6771dd9062e7fc89391ec6118429c88371ff905066278ffc823f3ec411b8eb6820b223c43b829718722d8a078c70d06ca02743748a83023d011604d8b8d1d9500e601a8039013601140788f2f20ba0a646a7888910de430473f80210842296477140f1808a00d401c809b01e20b1c01086a10d2e108c166834881e31a5c350834e808b00e4022803501363cbc010818b1695011601a803901360414078804505b62d6a022c035013603c401f80451f123e447c582991a9e223c44490ad10de072c86084a90dfe397a022c035013603c40a0802116b6375c14c88ef11a600d404d8013007e41dc84180450ad633420a0c6a124c605043898ef2828300840a040f1806a026c01f8f371e823ce40d18e9d00261a5c0c780f11cb1068e01a809b007e3d0479b818f0cfe3962082c105034600d404d80210e32424c01a809b007e420c01a82c70042437c1d089ce8347041401a809b00421c640a0d09324c63bba082c03501363c0c0828e9d143e3cf43508f3f0b3a0a943ec4105806a026c38c80718f1e19da022c9b911d500e60388039020a2d2c022803f04da00d40a0830114a20b5c17589710091050607a84a90e26112401f906316a21084771929920ba39fc14c90c113d221cc82f890b06b101160228b4a80eb2a0c194814d118a078c1e340458e2600fc82c826d0282068c1808365013a2a0c022811f071a01d20d1cb5103171c4c49f4141807e418c771814106020cac2aa905c82833b8c5a8842081830304194413b8746095c02d85f4823f016408f40c19506030208fc0fd0181041601c821681830414022815d018104161758a0281830f1c05482d7192901d60b48bb10af21dc2022c853086a0f1a01cc071007201d40228b2d08b2111c94c801300de00fc24286a1211241cc7c785c901e206e434d9084808b01149278219007e084c90f8420808b00fc59680c1008a02040828f870f923d62082c03f006a0894298846117821f2483a40c1965a493c350803f1d1e4224839801d133a420203ac03524a200e62238713027600e2024c301013a030412f403980e2047c03a8867007e0ae434d871304da00d401c830106ca02740d1832b067a0e5c0c583c7010e214c2018773029a05a42c0800f0092038426d83bd039a11b4254849d103e44b48374049801e041402482a2807300fc389814103b2011401c41d98e26487c849921f100a208c01f869b1dde3e2c8378fb51d16420c2118245062a121c50382c1000632c20a0cfb3004620e203ac86700ea05041808365013a0cf40d187830f45068e02286e882831a6c223803522de3fec7628ff91ffa3e840d19002823f01c4433826d006a047c0a0803f03b20c0404e825f87b229520ecc03f00731c4c1368035093a0204622803900463ada0a0c71304da00d4230814106020d9404e83d9068a25dc80e4141806a3fec7628ff91ffa284c7d0411f806a0114060811f243e00d4389826d05f1047e08f86bf0fbe050208fc0350182487c7fd90031ffe3d8c1158ff881830c0404e81d907b21fe2038c11f018201c45a540ff818a04144c1407181fe20b401f8a1f006a097c36d887f0c7a287c385854100e20a4208fc0c1023e2d2a17dc08d09da03d42eb84d90a1e19ec3808393109d047e07c811e85ab1524295413b8d2e2af208fc0c116961c64060844b023e04ec94c91cd006a097e12f8460854f00d40118fa08277030409d89d484bf0894350917f0a620b945aa90808277007409d80fe823f219c08f413b8d4243e484287d72101047e07f8045027a1c64038921f044a108429840ff806a4942038c04500c203fc0ec80710bb61db42938577018a260c27382d50fc2141407184650ab21a1c37640c1823e04ec060424980ca2204270808d09da03d420c8737054d04ee2259132823f030409d811f006a0194225929911020694388826d011a13b407a84190bae29941b28b32823f047c060813b006a0694388808d0832130c2dc85d7093e15843ea8b4f20c6227c7ea411f818204ec10b8b4f0e2200d473f867f023d04ee032813a83cb1c448e641a18d36154430f4039852e19dc011821500723d4a060c0c1049206840058217169e097c82e402f979615fc5cf81e5005e07649174249801e004c32c921f0492)) (q (ReplayFast.packedGroup 6 0x13401f8713006a122c047863908c2054c053851b0b960e8c078811b046608b4118811f03b20a9417189c282371c4c31c848b0a360e8c08d877d164612bc66b411b8b961b0c38986390e9e379c6f190d10efa4694591863109e6164430489071122237c09384e31f0202b40e0853b02da417c4d9881481e31c4c31c848b007e146c1d1803508c2172c0a980f1004608cc11682310236047c75b85f31ea503c62e5877d164603c426485391d49047e04e836506022f8c25e8ba4823700845a88f2f06ca0b8c5f140f1847a3b8a053c48b006a1c4c047863908c2013401f80a7023604a408f80f10d8613045b98aec8253008c1198129074602049108fb304ae18aa094c44b0cb2076208fc11b091600d4389863908c203c424580350e2618e423086c3007e1d3c22586590982290c5768cd106aa06e4194802525320e5c0e381131ea617447c8411b82a6122c01a87130c721184361803f20b6418c22586590982173c40781d915da417c82e880d06aa1edc4a9927f0651029e026808f02a6122c01a87130c721184361803f0236029c0118233023e203c1d180811f66095c40a411f8046122c01a87130c72118401f83170916196475b8fb71ac63d4a053c48b014e02042648eec814f204445f88d3014d046e245905b20c63b8c32c85cf16a208f485c410d833a268a078c03f20fa03a4257907681d70a8488440a78e2625a49088eee811f013401f8001014e023c81a9047208212bc0da8f76811f029c24587130002023c81a8227207d029e026803f0002029c823818f009a00040538f77007e411c2e480eb00da39e41228a1120861334299873e81d7146c245803f01d601b476b9047133a4102075c697001e1bfc45684830cbe18743d4812f09a9029e38986970916013401f8001011e029c009903f208e3ddc8208129057a410c299832f01831edc39588111269029e000848b011e11340268035207e3ddc24e821b214239e41978bbe811f008c81f86591f5101363898001006a026c026808f1fd218e43618b1d05c6018c2cd83db22020e5c053875f076602a41aa87870ee21dbc2b187d50182146c8048fbf1191029e01a809b00e213b47fc408f809a146c01a809b0e26000424580a700b2023c31c875f163a0b8c2cd8461055e44041cb83b3229e02a41aa87870ee21dbc2b187d51192400a053c48b0a3600d404d8713011e18e43618b1d05c6018c2cd846107b644041cb914f00e2136c47c88cf10b605ec0df80a701b6040c15f40a795be0bba038c0a30de1013601a809b0002013403880a71fda4014060c27100e5029e01a809b08963fa494c80a680e3013403840a780e63fe2038c03501361c4c0388fed200a18e41718063034a294438e8185173901c601a809b0e263fa431c8b1d05c61974031859b06ea0f6c15f8195061a19645ce404d806a026c389848b00e2013402c80a71fda18e4171865d1f8244047f9900b04aa4032053c713089600d404d80590916023c361865d0d963cac4078aed10220d54960832b1fe217dc7fe408f806a3fa2026c0350e26122c038804d011e1ff40f58fe8811f122c04d8fed0c720b8c32e80631f8244047f9914f099101c601a82a70cb23fea026c09b0e263b047638639163a0b8c031859b0cb20dd41ed8d59011e2e72024c91513e500e629c92b68003043401c80010092022c026805f162201c46eb8bbc80e32c4402f80710d421a3434487c109da0d3a038c4491622017c01a86c1157a1f042768112809b110435083491dde1a5414c8ef116b6062c74e40498002043401c844d009a1a84224803f04da00d4038801d03b229641b389d506961a540244071811601c403b8689107101c638c880d2126223c053807121ba0e5c20d8b4d06ca29640dc8e8c814f0094302832b169a0c040dc86c119a21302038c06f08920732026c04d007e09b401a8225003a008c3c788af1ca23adc776853104920122026c4211dda1c640a040018072043401f826d023e1c34000917f009a01c4010802308be3cdc7d880fd00b20302038c11f0e1a1e9a026c4411dd5000601c810d000201c408f870d007e09b4075822d0462029c02690f915d63e2a026c51b0a724a8c8cc804d0362085407882e481d700fc849881111de3e2c29c9199210501c608f870d044a03ac038853081d7089457580eb004608c43c781ee81d7108477740018072043408f813b0d42000483d8aeb20ed000638d8acb19a203ac32c844b03b21c343498b7300de00d440688110002223c45f81a308c200fc01a822521063e2c7fa81cd066a08fc08d41a38e1a112c38d8cd10d262dcc38d8cd1089600fc01a82250c3e14cc22a846f10aa0c4a09dc039021a085c2208eec823f047c838906f007e41d414c83231f0d047e35081a3023e00fc10c8021003a008c1198243049e421c8428f3d1d1a3edc2e4813b2532095e1b289ca849f08c411680210d4200fc1278257014e1a4438992991e7d095e29b803517ee2ed48cc84610ac606c410a8b7505c9029e47488e5213221bc0538278849f14dc00e836d109a3a2a121c0230d4200fc1369221079e41ec7d9805901fa1c4c060c36501810866350803f1022234c10c8243210e072c257907e8487204445f88ef101a24cc5da8bd30a6e164c8cc873f23962d9c70f85c106f50866350811f20f61c4c41c41a38d42) (q (ReplayFast.packedGroup 6 0x206225823d089202041d181e906de26cc0848449011e3ec2084c4490382023c79b40a580a60584084869106520e5c192832b029202f4000844908c2112c81f8fe9207a3ea409480230149042634883291506001c00583b3021104a62248129207a3ea42e88f2682c3052405e80530896111c224842902fe058419c838d070608f40f4855d074602044d989971396277c095883c82ff10e405e844900a611842258691064a0c9c1aa8385071205fc04d823d074606b41269111138a26dc10389ba849b112c59641ad847a112c348868b07da2cb42238b4b0896111c2ae84490746020458889de8293014c34881ad02920d4c0b08324835b1a44003868f035a0ca4193835d049a1eac145424d835a027411980bc835b014c0d680bd047f000411ac04d132106b6003800b07660e9c084c0a902120aa457940bd8892112c0c1901f0892014c230844b0306111c80c80bd0896060c0d681ef895e408a0d6c5cb0896060c8fa8e0a82ff05fc1c38385178905fe1ff800b063a02a41ed827282c30e341c58bc481ff0f8c13940bd8896060c810405b800e016a052c77d180a428202dc4070812036a029c0a50892112c0c1901f0896060c05284472032112c0c186910d1e016c0528f1d0136014c81090230b8a4054257829901fe136c37886f71b3a02f484940ffa3ea3512052c05b00a61a4434785c5047a000407f8f270d221a3c2e28325014a008419383ff25c20004225903f208e281c26d86f10e0626441aa80a8814b000405240ff8002016c11e80530d221a3c2e2844901fe40f426d80010896111c3479035207e411c37a86f10b92264438187e7208225c44a0904281ff1a4434785c50002016c79386910d1e17140008449207a0084000805b047a1a4434785c5089640fc5039046814b112481e405b80b610e402980fd001609a42d0405b80a6001c07e80db03ba1a44005805b064e4a9c05481ad07c209ca02dc053000e03f406d86910d1e171400583a902fe0adc13940538d221a3c2e28053087210c415b869103de112c0c1868f0b8a10e4176805b01fa4a9c003800b014a456c312817f01fe05845e284bd2535014e34881ef0d1e171422581830016014c17680a9075206b42b4827280a7111c003844900160c14084830300a602948ad850f0c4a133a119c00113210846000903e83df101c2f541838d16269401d401f803e008c78e415d8daa2a3c106414f8d3208d43e583092269048e19f825317da1ffc47f88032305044e79c81131e823c0c0918f3d1e76020c0a78f3702ba239486190a71ba23cbc2d888091cb21e24785415d82463cf429d8a0b1e261fbc5f98f3f242a3c2a0a7c71701061b1410041238e2e3cec041869d067e2e0c119914312423c4c0ae82431d3a283c0c18f3682273ce479d808302463c9c0f78f3702263cf434e870d067e24841198b2f0486267474e4113810607bc79b85c91e7625040898f2e82473ce412681230422053c79e42119e76020c47f918304a23a741cb82431731053e0918f3b02263cbc04187b70a6e08443928777047e053c45c423f81061154237860c84233cec041892f029f242c3388e9d04a60842091c24d02263cbc72c8f3b01060cac19f8f3d0f763c0c59e8933108a431469b812322563c2c0a7856306ed044e79d8083002a1a7c0138f3d0f6e044c1958f030a7623b440c85cd1e6e010c7894113a2da020a073c44b0e32039c79e8ae504ad039e79d825f113a3c74000871901ce197479340e78e36097c44e8f1d006a026c2ce82a5000208fc2258f411e4e3cbc3db8f2b0226039c74e425f84be0934471425f84be238a04ac7190aa21b6c43f847b0e8602542a3425f8106482412f82530d321f2c138860d0b5a14543b0848884e342d4183878a84bf020c12b89f107ed095e12a8f1d00023c9a12acab5010509461b083f6849f00440fe424d8ae2020a124c3b707560932121c8a11e1508fe11f80830e2a1afc100423f9e3a08f601a803f013508ce128918c846308ec0414227a1fe41d210dc1292029086646d803a842f408486c902483ff0e341c88220805b00b451c8baa83df1ac403589a724122a4a0f5c2e717d90576008869d18fe07fc0aa414988520d4c0ae81491b7e05120a5c57706a6052a0e3c353259e4b020dcca8d1fc201ac54f82df0b6906962dc89588347018c17184ed0e3a037a0cad02305423b420c7c0350349062e3198082830b018406f417b8d86125a0a0c4e900d217a4950413b80323c72097c0351fe200fc8314129806a3fa401f9046824f420c01f8ffc823f0b8c2cd85c309da02345288a188237007c7d240f18f7a129201cc7130c7200fc01a846120ea197482c80f120da020408d8eeb1f0e14e495180391882239423784a910de012c79b8b1d12a20a3c8608e8682371c4c32e87a520b103c6389865d20b200fc83a86c30cb213047d8906f185e008c3db80e71dd62bb47c383550f0e4a14194876f125e0e5c3ea8a1a81cf203425c82a112321b62053c75f163a166c1578a5e809b023c0268713000240f4073844913561b0481a89e9184e029c81f818b0772017c8c488791eee0cbc1a18a591cf1029e01f90471356309c82087b70e2611244f480e7206a1b04053805f098616d424f85b90bae3ddc2b092850faa24bc4a78796814f00fc8239041006a12741918f76811f) (ReplayFast.packedGroup 6 0x39d47f3801b023b0cbc5cd902282333dbc29981191cea06347d2806d204a24c469a8fe7065600542f3411995463c743b285490a9a1c44223848124c21314811818d02323b4480f8fa516c2443c80a4119890203142659260821713fc2d986b4821339fc7c08a1520b503fe7b780f38962014206ec21d0e1a0ed40ad802680a314e428d80dd204a085c2dc85c908ae40a445c88bf104e222c423887900a23c7403089e707860cac5534051891e2c5c058923d00a23b4403e828f08ba40545c980c71fcd037638d8daf1b6614e406e8fe7036a40a42b29015079a408a06ec8ff17063b442a9902881a7005423f87110d3e0cec15e80a90a9a098410f830f0d9e0b8406284450c82178c2f2824b0de5034690f9014817b0f841ec8d7280db03cc2a8833d0e1602f43c6806d0b5a1a6c61e85a90e86188c2324095888e125a036c0dd012a03cc19c8551168630f431e8aff017a1e34385858b02d2214c4b8806d0836034c0a2406d81e6154461e80dd012a2d0c31e858b0e162bfc0688a1f067a495c19585b90abe238418c81430322118432e80bf000201b407f8fe8817f02fc80f406d800201b207fd04117363b5a079c55116861c2c34d874b0f42105206ec55f0aa22d0c61e80bd0f1a2b1404182d3087e2a84416897481a7197495c40958abe2bfc34d8abb0f06025205ec70b0aa22edc05e80d301ba21fc2968a1f0abe18f407989750b16150413740fd8036198a079c1d10105037609a8b8b0aae034c05e88e10e161a6c2a8887f0a5a157c24c85e10936020c232898d11e9034e05e81b3026902f65db80bd2051034634d855104b604d205fd0231da23dbc60a8fe6817b00d405e803f03ca494205ec1a105c902d60a891c90f1102ce258909d2436225a052d01f000240f204ec00b0c55025e38986388067005434f8067077e27b4142803281272a7c1d383b30d9201ac2da8a8d0e32112431584c30ebe01cc4ff80a92242034c0a5408f872e2a7a040c0f92041016e5bc8299074901460058854809f1a640e94047860222ac04e401fa532002e00580250d1e1a2c223844b0306014c102803503a6011c214837104c607fc6ed82c51b962f14027828f012615747b68383071e0ad44d089bf138e264c4da89e103ee0fd417887f50b46091c44288831a8620040ac83cb003e483c80a40478d1e1124028808f00b6011c2c6840d01fe1934059404780a600d4225818300b63c740288081130e16240478fa5088e1a2c003800b1362070405289d9017e02d44e0897d0292101c4e4812b132a13d402389d10442087c4ab8093012e27740c889d3089e3f12052c05300b6112400580a509e245a4085827e814b112402d86850896014404085890306014c01a89871362023c7d28691000e1a3c31f864b13ca04241ff89c9025605944ca405b811e0bac07e808f00b602b4028844b0306014c01a8081130e16240378025017a2702040c08f00a2001c05280fd01a2036c0ee808081a30294175808e814b023c34880a502923dca059ca2109e10296225868f00a2023c34880a507fe10143b787750b5210b42c240a580a600d4225818300a23e9404784270d220294059866b0fd2059406881e102d9034633480350892112c34880070d1e03448c580dd0b72042206ec0351e3a112c22480dd02520e8a06ec9b31346265c0e081191ea90346003868f07a60662059c053006a01442258183088e023c0528f6d00161e0c0598af5023a099c0dd40b38d22051c3b840a58892111c225818300a600d40288fa5003e029480d902b23fe40ba052c4472032007c224901f23e2408a047c68b026e014a028c68b00a604dc052868f011e01440ed81e7081a104406e86f480a3029422580f301660144052808f0d1e03440a681490de90536348832881a3109c34780d10de902ce052808f24960d740a6405180a600d42258183014a023c78e8691000e1a3c2248051029a101c20583ff01fe1bbc28584f10c7e04244e189b3016625fa07fc68f0de90146052800b01fe057c2d3805081ff492c02980350896060c78e8691000e1a3c22488610b0618f407f8109029210b2084c7b3033234ba07fc9db136602d44bf408f81fa078c02d814d011e16ac0a240a5800e029407e839f00a61a2c00581c302ce03fc11140a580a61a2c0528109026f099c0aa41098d221a3c224836b0fce1dd437a86ef085a2b82052c10900a600d422581830d161a3c0e98691000e112433c814902ce103c206813706d61dd42c08161033234bc3c180a482c3112c0038449074617d40d7819082131a4434787df02c2052408487b282c31f7c029868b0d1e112409487790dea06ac0fc84f107be10b456e816682931a2c347805303a6112c0c186790c59042608481298d1e11243ef87790dea18fc27841098896060c345868f00a6074c348800b0cf21f7c0b387ad026e0dac4cc861908f2042c168827e81e7102c079814d02be2182079c4110816051206ec0070892002c27886750a1a141c50b40bd889616244c3897d13920bcc07983f5180620ca052c44b088e3db42ae89de811f112c00380dd029a19142c1408188961a4400380fd1202036c02d851d0c91014e2258183000e014c05e814902c2029404080fd00b62e741b7804d0d221a3c16781c5064d0206000844908c2001c347808107fe101c1af828d1321)))) (q (q (ReplayFast.packedGroup 6 0x3d6201cc009007245fa028c00f186500ce296897525490026057807b001200cc35886c305ba30ec028822304060a1a028c00905ba177c01986b105560142057cafd0011029e222857b155502667458f431d21023e00d8fb280f71a640194051815200cc0f580088067062c004c033001203bc7e3400980a240640198009009f00540134009809e407c004902100f640a42e4805120322ebc05f407b80a240645db803280a33dbc0049021009e407c81180498a7212bc41b80511f8d00ce027901f00663b4402484b3204501260049021204a0124033c53b1edd0126027901f001240840248525205101260049021204a013c80f88b51f8e019c0198ed10056406422e83c500922aa40cb4049888e0f9c0d3853c805714dc0154033a04a0024810804f203e2ebc80c80331f8e3dbc0f780508067407c5ff90228013013c80f804900da002405e8ed0801301bc024844b0e3201ec34f80150bce0af47b7832b067614cc0198fc7039200240318f1d247a046c4d4812080f73dbc027901f204612cc0378fe7032a01240369025065e2e0403d8877205220a484e864680f70a843b34049a032013c80f808f1da212c438c8f6f00923c7481184d30bba20ac36185c51f8e4484408909f033a3f9c03d8189015e13ec573408f809e407c225817b0179012680c8b1d20461af4814804f203e12bc0248fe7051e1b0c04790250e161774415870b0b8a024c7b78fc7213a3b42047c9f3123246dc85687192421012658e828f009e407c15682d920463b4402490290e2a02642ee8fc71056020684e8f6e8093013c80f86c3014e10744658049204901ce039801f0345013e1e8812b01024064047804f0b721f72047c08f0255020606c83d10101013e1e8812b009e2ee4812404f87a204ac7b7902300d6073c81486c9159a150c4a98949236e242422b928502d2013c7f34133959a2b6c942412b81b20f44810411d8e16152c3a485a90a5903661e8806b131640a43648449092e409408e80d9072e0efc09a853721e217347e340d999720a3c06c812b023a01ac364898b0cae40a4344870d204a04cc0b3918910f20824106824106560c8485d915f07123f1c941894282cf047432b870d204a14dc389868900d632e420f828f01b204ac36491890f8221e4104820d04820cac19083530dca1f2a099c11d0cae1c3481285370e2601ac4c590291972107c181828f01b204ac0998167041a0cac32a832106a602a4157902310da14c20b3c6570e1a409408e806b0d9221e48c441338cae1c348128cb9051e036409583dd034a3dba08ec11d2031035634d80d4823b2ebc7b78ed100d6047454a8e74823b0364095851b0d92112408f84970276047481240d982ce406403586c9009e3dbc4a5816d1f8e17f409980d913d905b67b785390d92013c035898b2052173462081699da212e4811416780d6059a095c51b0255059e22481a682cb1bec02f80f5011a13b40fd80910bc223d20a7c253029d04b61328178824b049409641618d3217620afc439045104ce09982588277007409d411b8042046a0adc23d036104ce14d813280a700d40294159806a407a089c0e702250556056809a82a301a4253414d905628b20a5c70d204904860ea8120829300ec7f341479ff600d481040c390b2216c06141458a7624120a1c09b023e3fa209bc43908620aec6ee407f80fe090a095c11f013503ae7c8908301d63bd207fd103205103c611f901881df1c3431c407f815a228400c8e6880fb1364078402b8866001681484b10916408c0028491014e16e480a829f0056246448d8829102602dc03f8bc31e3a066c0b883971a8e3f1a015c48b014e405425884910b722d043da81f9137a409a002d023205212c446588d3104a429c48a88131c46115c2cc8005202a0a7c5e188a317f21b5c16083ef05e6140c37b86fd123e24a435f86f11136229c26d82cb122211da002c4b11196429c22b8e23122a20944699023096240a401582a11fce1a64002883b160d00ae2cc807d0dae140c6a98929114e11dc0158810814f407c25880a7204202c649e80ff1f8d029e38c901f0962029c037812b20422734811868701620a8434c8fe6816312c405384910b72123c26d806f204604ac810852f0bba14cc41580ef00fa1bdc37882e31e3a02c4408412b892216e449e81cb1f8e40a4033845d078a18dc0cb83e907d63c1429e40a7892216e400386910896408449e81cb1f8e40a422e83c520460a3c31b81970f6a066c66286d881271c6400f8e75014e024c7d2801b2046424c03990148127408c7b780a710ba40a40a1901901262ee480a8bbb2049029e80f8137204a05147d28a910256029c80a4145a03e050c80c801f1cea006c2de9022828701b422c9025203e04de38d80bd202a04ae4338129a03204665659022817b40940948fe7023202f2094c05d0896294a05ecf1d00ba1c6410281290c4202f4890812b1f4a1d7c3ab83290766071c054412b80ba1b2c78e812920521c6410286211f8e173c812812b026b1edc811412b9e3a1b2c8148fc701420e5c3ab841a8253017436590290e320c9c44c83971f8e04a42e88fa482531c6419383a7064a0ffc1a98a5a823304641978f6e8233046443390188233017436590291ede150c39a9022802701b481287111ede046415e8bcb0026003c00a8fa51da2) (q (ReplayFast.packedGroup 6 0x2a2c22b4075804608ca037c0370089013602680b900ea0592026c44b21c2219c011804d00c300dc049901e807b008c02640378e32230c044899f011207ec012813d11860d441a388db113a008c2258083015a30ac1748061233a090405581bf01760dcc2cb841512ba0cac2dc80cf01be1bcc072803d0a3203344338037207a41d47fc906f20e23e1c5dd9058806f0344105887110ee208c856806f006e3e0473f80fd1f5901be0118650806f01bc2258acb09223ed40e680371f1503467378fa102723d8a067c08305d235a444e88db11860d44044808318560ba4225919d01560dcc4ae85db09ce03142d6835b017610540768061030207ec06788bd11e20b5400b40ab80c228c406d84e7007a0c4406681bd24850226461835b11b6227405580e30462020c61582e901de02240708d6901a1022638c808881df112c88186970896440c071808318560904118802511b622742d7915504ba1a942dc87fb09b60cac07780231fd23ff427c8ff881df082c8528877215a124c15940e391860d441ad88db113a038c20a817301de039c11d8c2b004a092430540ef815a095407188db0e32230c1ad8351082a05cc44e8c5b0ff646bc30540e391860d6c1a8833b0e3d038633a866d0bf6257206cc5710c1a036424440dd84a615c434c810a81b3094c34c84950c19034607080e300b20332065c62f0c761e7203ac719004616741b2857f00e902fe4338086817b0dfc0cf8b62811302241b440bb86e62fac4ae40a38e162f5401240a1a03e2174814409789721232012c70b004a025c556865904a200d480f80a1067e105434e811d00da23fc1fb835d1522112c8bd80a31da2008c80a8f6f20460a747e340af82762042051c02711fe0fdc34e81d7025a03740548803061e1adc24485090cda393c37940a1806a01b41289018812f00940368219012e008c07840978046009410c80a50176008c32c91bb2089009604b80a1015e028c01280bb800204647f340a380020fdc47f8aad156a0d1c7d28ed11cea028c7b740af8142000403680af156a4062057c0a1000201b40129018814302bc01180a0815f009401a809700da008c55a90131f463dac1fb88ff155a0d1c7668e73014712c40874097804640f404b8001203d025e04b802581060ba42ef8c2b1b5a0094225919d00c201b444e835b1502045c1858311002e061406d84e7027e060445e4097956a0562012c025006a028c04b8fa5015e2ab473a40af80da4064385801b1482408a04bc097004a0ba45f640a3812e009434e80350046112c80f8fd71f6240f41138c31074241bc8708e8716ee3baa04bc025006a025c12a8025006a3c747e38fa5004600d480a853f240240a204bc255203d009601280830046025c050c2352029025e01280830046026c036800102520292043c11b054a3c72022c02320290096036802301420094078403380024062012c0a100da009400f8033008a00040494045804603442de90408067008c0524025889645ec0198533014211840118087004a011480f80011ef21f4c7f540458046011404b80a3095e382c2e7821a8147008c82040978002025a022c023089625b422b8e0b1172173c41380451ed23fbc513901080671a54385861f006502264ba813e810f0284225870b0d2a1a4c8bd806d010e1054953808909ce1b74051826b08563dc42948489062502263858087254e106c20a80a1089645ec04480a304d627d4215831101c202ae1b981ec81130cf495387030a0a0a0c1178970810f0284225870b0d2a1a4c8bd8023118e02241e3842908560ffc13592c10146141436e808701c1028e34a870b0d6a03dc39c8032811310c41ec83df0f2a0222050c44b22f61a54385806d1b5a227461582d305d20d6c019825d12e22b0c2a7827b118e1d1435680a1002e356405180e1027e19bc1b440a381960454379866d1c95028602c8b9d01c6040427789128127008c7f390150126406404bc2371da101ee05186ee80e724644f94039801200d401c8ff88047002403d80e70e3200d404b802300e600e2011c0970012008c050865d1695028658e828f09161b0c004880f0cba417c7c0865916a22d1a011cb1d051e025c05080ab0012112c361869319a2122c7c586591f6a008c5a340ab969a0022050c09708961b0c349859b072e2c7414782e300c6002401f84af15c602842de87ed045a2b1a050c6c30896125c04b844d0916002401f86a1006a112c32c8639149e11842de802303b2085430187d11d6d025e36180090d4200d404d900100e619641078ff9054e3ff42de8ff080f701ec00480210896025c36187190d26366c5a68a431695025e388865d015e1c4403d848b001202b411e8021006a112c361910f0c72203c230809720ba420c7da89690ba23bbc1cb92a715d9025e004803500f6122c388863908c2112c887802102aa02b43508a430176417c09787b70b9e02841cb915d254e0cac5768b9b1dc501ee04b86c9101e0024056823d0d4201ec1729085153e1f741cb85b9169a4be421e407b812e1b24407800900f602b411e802103e602bc7db8fb5069a02aa057c0ad0b39025e03d8009015a45fc2ce8fb080f7002401a81550072044403d8009006a45fc04b846080f70024056823d006a055436487190b8a2a7c3ee81b907fa0e5c2dc8697101e3f547ed8fdd0266) (ReplayFast.packedGroup 6 0x12c4c590f921123d0c5a6404b801200d400f800700721b0c06484610096014c60e88371196077c5884053806a049a025c01f0072002401a80070d86032423085cb00161e340258f8b1676007404e809880972ffc60e8f431196077c7c6401f8012002c02e80070892063c3648033003e014c025805905ca03247f04059800a002401a826d02861a8400380591fbe43e484087db25664214147832280b3002c0028009006a09b40a186c90892032438990eb1eb23f6c32b8aed102a0e5c3c383551fba1dbc19787b70faa01ca025c44900a6063c3cf804a80a714e4588881521f1012e1dd8f90803f002404e83668017001c005801f001200dc77a8035044a14c475287130a721b0c2e28ebd0b9a012c9168e9d11d22c742cd82e3129e0e5c1d3887500f5007e0048035003e00e4258805300c601647b190f9007e1b0c58e859b05c63e441d3807b00e20a242e486e11f1a04c459540598072002401a81b5148e2ce4230898b05ca2abc10a40538962014c0da815b1671014e11e8f9102de109200fc6c90892125c00280090d9201ac019803504da050c5888c1f10f22044010822d02de496c79e400b800a001c776800b000a0024596800520da240c7ec8005001208940a380771f1200cc58f83cf171d002e0028009044a051c01f907d1dda001c01a848b09621a847c4907b0d86032423080b30fa203a414783971f2a0f3a003c00b1dc600147c08009025e00d47f8905b16961b0c0648fd50b9a001c369905908920162005c0051f020024097905b003e3cbc0108b4b00ea1b0c0648e7f1faa002c2e68b2100b1007e00f80751cfd001e002848b001200d47f8803f02d60e8c097905b0b9201d473f8f810d86001c02c885120b9001e00486c31f0205ac00380531dc62dfc0864075800a416c004812f006a3fc400e824500ea122c2e48b4b1f021c4c31c846114222c8c3028ab920bd01d600480351fe2416422486c900b2035c7c0406f800a00ec00a8b3480db0e5c8c14065a33249040e54061800a00ec37284e501b9016e4c89043184e26bc81e40599696205482f4045800a00ec129869904423684904831b0089011e0db8fcd02ea2a6a022c00500760d5c1738730807b15c401d40378d7a08f2019c005023d00be002818f243e084c1b340258f921182011c2cd203d004e00281230075001600280e7004600940098991007a004a012c013004a37f4009802300024102009c07500de009401b8013203e2b2c02d401380de011401b803300de009401b8047017240a4360880f204a01d43db8299052a13840028f1d0646016400983a104721674017834712360fec3388eb080b301bc0128075053200dc02380b920521b0414a880f204a017c1408f550b722f62023c07500b600dc012804700de0a64360880f204a016481485d30a66114c25c853080b300dc012806f05321edc01782c90a61011e01b86c1101e409433e902900b2011a02dc045010501660378025053201141918082809b20445b64045806e008c80a80f9006e407c0028f1d00da409434b90ff20520094023832f204636bc02287b70532207c4b1804d204e05740178399073a0b0c26e90f5126a1dec393404d804a1edc14c897b005e124c49a85b90f5e1caa023c0371edd01160128037004640540028711008e021c849402f804a21e4409820d033e09da012c037000a026c01a8f6f005e40648118f1d004a008c05190250a861c64022901f1ba2177445c882b1026222c34c8125016e40a47688735002225ca022c00501361c648d7402f800a026c00a869f0e320af42f38337067601b414992d9005e16740af8853015100be01b8005013600d4011812520523c74149923d002a1a7c38c82bd0a66179c7b7832b00da40940608088804b00dc01a8044800b008c00282350002001601b902300de001401b8fe7006e00940369025009a008c02d802f203e028404685ef0b72298c1d08fc6805f008c01b804d00b600940369025000a122c017846100b22f7c81440598e324734012402f804a013401b806d204a04f481487b71da22d0448d8879102602f2012c037203201bc012829f0e32001401b80230972024c7f380a5020a07ec41480810025009602680371da1004e01b8fc6800b00140068b35004a0134011869902c2099c09b815f0206196458c4005800a005434f85e7000a471c002869f002a004c38c82bc8027004c011804d000a005434f813700da00dc299854925ae2b243e7878b204600dc814832b204a008c3db872b0a6201bc499892f02be0a7c414909912162a6c13a8b0500f209dc36a86d915622f741f783cb09fa0bd4217877b21e9004e011804d000a005434f8137006e112c38884e122de0af4017854d0a92179c19d80fb00b20314273806500260182044c0371cee34d47d340738f321caa032c7e70e021bca030c0a903da041a02cc69f002a179c38880a706be034a002c037000a407c07a804d011a175c26c85130a22178442e84ed00ca1b0402c861301bd016601b8005095a407a002c037204601340418037091600948128719006e008c80a8ed1053e104c0398004809b0134011823310ce016413e8060810700dc80c4075806e408a02cc08d098627fc02c80f5095217bc2f0845909da122c02680370df6024406f88f5058215dc61e853300ea028403790191f8e))) (q (ReplayFast.packedGroup 6 0x4c5888f8d1f223e3c45a8a3b1eb22fcc7a94019802a002c009828902463e32009c00b003212c429c801500060044562860f002600340138e691d1e28ec7464027800a11342ae860f158a482434c8253001a1f2c0b18505005a11bc340845101b222fc268881114ba00a45d64019802a000c0048e87158a41cc006920d02ae3ec200ac0050016000c01a901f204212c47b78a4701e63f1a005c03500163dbc00280350016006480c804f204a005422390210006407c013919d1f8e172c0618b5300ae431c5879028804f001401a800b005e39d480c869f088e4084001901f0276009c07f402f806a002c80c8011000e0cc2005c0050ec22b14005800d15660422013c81111de234c0324011800a000c01a8011049e407c8109019204600860248f6e802300140088035004207f48104021800600d4010824f203d00862238699006a093c0279025004202fc07f8035004d00860028035049e013c81281871cea111c008909b02760084814802784563dba010c01100aa321c0bb85ba8033001c7bb8007006a40540109035009e410c34f8003207a009c82084b31dae219c00c4027800a001c81f8021206a013c821853b006a405400a869f088e000c81e88b51f9e467400cc113000a111c003903f220602148238e790b9200645904021800a00d40039015000640f481f844d208212bc01086df208625042e49047158a2fcc8228a3b1f5100860038035004d000e01a800700060084013c123202900860018123004e00840018035009e23fc19f90191da2460c29c8397204605a48778bc2804f000c01a81231edd00860028003006a0082001c0050006009c7ec80352042001c9048ac50d32094c3e586c1235e057c0228701008e00440a8806117d9009e2458009006a009c034802f0d3200cc4d5902680672b1400690851d1e3ee47c7801b0a7648341a380b5164204e40cd85b9037e064a017c74f000e00bc299803324122c443ae82530d32433c7e681b7029e2a6a019c03500ce4092017c035005e00cc7d29215218600d424580090f1239d2019c035005e409401c9023000a00d42458009205239d422487b7006602bc8708212806723bc49a87250ea644ac7b7402f8e9e009c0349209001a00bc7db8f53241a0d6c0198b210b7208ec0a0815f03e2217a019c48b001208ec03f402fa42a23bc1298c2b21ca044a013c0030916002401a8fc71cd63f745628fdf1eb214ec0068f9b003629a2006c3612419000e002800d006a000c010c1232041000e006848b001200d4003804f004e23fc0018123202a39d480c8ed11ede14e45be90290d8a307c0b4814c801b122c0048035001a40947468ac5210a094c34c802f1856006479e400d800a00cc010816b0916002401a800d20423a2412986991e2a30ac8d58045152e3ce483b8011012e3bb2006c48b001200840198035001a39d401b902900731a6478a400d8066122c00487210072397c748800d1d1500e601082530d3230ac36091ab008a044c0018b64806f14dc2e68943074248b439f847308e243c48a688e90032006c3f987b92132253c25f80cb07f207d2019c005004211340b58035000e405481f9209158a094c34c8f150f96411c4a1846f0c1a1b048d580450e021e2c00180110ce601f2010c48b00120084746905f006a40940378f3d00321a7c5629085005f001483c80072086253478a90868043001401a8007004240d480c8f8120b6417400690630d8a1c5c1004021806a1a7c00a80210892001c01790151ede408c00680fe805f1a7c8d58015008900860029021008a46aa00fc005029100362e683a10289002600280070012002c00e901f2042405480c8f6f0a72007c7f3800d0d32031c78a828f20520f240218fc6803f0014005801d2042002480c901f1ede14e400390151b6636bc0459025204628245dd8040803b0004007c0070469002e002803c8013001c042800f00122cd40524009800a0214003800904224082004c007010a02944928293013600240008f2720823b5c7bb802117360cbc02d40098526001c492849d115a14cc34b8085088e4054881902907922e5c7e34007800a002c0048007006a09b401b801f013605546c58d8f02863fe48018f6300c6166c2e48a95077e39bc230801d0efa2c8c8d290d10c1213cc29a863119d9007e0048007003e1b0c10790f8803f00bc00f800b000e00e42e48153005e0024350800b000e2d343618095106200fa017c009006e001c0a982e4803f001c5d7802f01aa007a017c009000e0144017401f803e0fc436480090016001c2dc820f16422d2200fc009000e00cc01b84a9098e007c0258fe102b603aa025c007001200cc364804b041e2292025c00b003e001c00486c9004220343508933012a00fc590853b065e1cac2e687b71fb500fe1079084803f001c26384a9006601ac00583bf0fb64acc147809f032e16e45cb895905ee3cf2005c00500122cb40a98007800a007c005907b000e41da005c6a10011001e002801f000e00241128147009641b43898657074e0ecc01f907d00161d7c08f80a9079e3e2415c804d20f1012e002801f001208940a3803f20fa001c02586c30e2617147ec8059095e3c7c02988d280b3001400f907680a70014004801f0016204404e92208097001400f8b2d0011007e005805d000e0024350801f0072) (q (ReplayFast.packedGroup 4 0x405414b8b63001e002473a81690061003e0028003007600040058007003a405400f8b63111e42b40069019204212c4058400d800a0074001803b2046001400e80030076007c85990292042003c2e4800d000e4054000800b0aaa4aec195806c801f0014001803b003a3dbc00f90b30002002c0039015052e002480f8e75002604ec00d82131f490036002800300760074810801f216640a4000800b000e40548128f6f052e1d1c19789590a76466c3c9886880030034000800f001b0014006800300764084811801100424062008c005000600ec0039015003e003481090230532122c7b7801300222f440128e7480274284622832f02950046433813a801b0014001803b000e007400f9021202a407c0069029002240640be88f7204640947e38a091edd0046002801d000600ec80f80091cea017c0069029000a1b14001803b20423dbc52b894b09da02ba006c005003a000c01d9023000a000c01d801d001a406480f8005000600ec0039015003e0a647b7832301164092006c005000600ec00e8022801700747684003800600447528005002200d40018ed10c1e39445628ef31dda003490681571d6d000e00280030022002c00a801320da12c43078e89001a023c7c48b17024641e2009c00300263e1c00a812300320054562800b0962) (ReplayFast.packedGroup 2 0x5003a000c01d800d203200040059021001200ac812800f072e001c80a801f23060cac7b78539035100260028003003a007c01d800d0002002c0039015052e002480f8e7508923dbc00b8013191a04ea007c0050006007400f803b001a4064000800b000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39915 : (runProg 6 (evenMask 217) (s39915,get4 s39915 0) p39915).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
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
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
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
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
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
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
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
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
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
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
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
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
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
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [15, 63] 0 1 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5907 := (m.poolC false [20] [15, 63] 1 0 (by decide))
  have Z5919 := (m.poolC false [34] [15, 63] 1 0 (by decide))
  have Z5923 := (m.poolC false [36] [15, 63] 1 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 12] [15] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 40] [15] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 53] [15] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 57] [15] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [15] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6149 := (m.poolC false [6, 53] [15] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6197 := (m.poolC false [9, 34] [15] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6201 := (m.poolC false [9, 36] [15] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6237 := (m.poolC false [10, 17] [15] 0 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6257 := (m.poolC false [10, 34] [15] 0 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6309 := (m.poolC false [12, 33] [15] 0 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6329 := (m.poolC false [12, 53] [15] 0 0 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6417 := (m.poolC false [18, 36] [15] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6429 := (m.poolC false [18, 53] [15] 0 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 36] [15] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6549 := (m.poolC false [33, 53] [15] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 40] [63] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6581 := (m.poolC false [34, 53] [15] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 53] [63] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 60] [15] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6609 := (m.poolC false [36, 53] [15] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6617 := (m.poolC false [36, 57] [15] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6633 := (m.poolC false [40, 53] [15] 0 0 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6649 := (m.poolC false [40, 60] [15] 0 0 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6677 := (m.poolC false [53, 57] [15] 0 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6685 := (m.poolC false [53, 60] [15] 0 0 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6705 := (m.poolC false [57, 60] [15] 0 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  intro h2 h5 h9 h35 h50 h51 h57 h67 h73 h74 h89 h99 h116 h118 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := negOk (f:=f) (i:=35) (fun eq => h35 ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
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
  have u52 := (R u116 Z2628 116)
  have u55 := (R u119 Z2787 119)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s39915 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9) u17 17) u33 33),Z3317,(R (R Z7537 u35 35) u99 99),(R (R (R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9) u17 17) u33 33)⟩,⟨(R u112 (R u96 Z822 96) 112),Z4747,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1600 96),Z5649,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2349 48),(R (R Z6570 u35 35) u99 99),(R u48 Z2349 48),(R u48 Z2349 48)⟩⟩,⟨⟨Z275,Z3510,(R (R (R Z7789 u35 35) u99 99) u118 118),Z275⟩,⟨Z1076,Z4923,Z1076,Z1076⟩,⟨Z1859,(R (R Z5994 u35 35) u99 99),Z1859,Z1859⟩,⟨(R u112 Z2484 112),Z6840,(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨Z383,Z3735,Z383,Z383⟩,⟨(R u32 Z1221 32),Z5095,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2047 48),Z6166,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u119 (R u116 Z2872 116) 119),(R Z7043 u74 74),(R u119 (R u116 Z2872 116) 119),(R u119 (R u116 Z2872 116) 119)⟩⟩,⟨⟨Z648,Z4052,Z648,Z648⟩,⟨(R u32 Z1432 32),Z5266,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2234,Z6354,Z2234,Z2234⟩,⟨(R Z3078 u52 52),(R (R (R Z7248 u35 35) u74 74) u99 99),(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3351,(R (R Z7598 u35 35) u99 99),(R u1 Z100 1)⟩,⟨(R Z933 u81 81),Z4771,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R u32 Z1637 32),Z5733,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u112 Z2387 112),(R (R Z6598 u35 35) u99 99),(R u112 Z2387 112),(R u112 Z2387 112)⟩⟩,⟨⟨Z294,Z3566,Z294,Z294⟩,⟨Z1114,Z4953,Z1114,Z1114⟩,⟨Z1919,Z6046,Z1919,Z1919⟩,⟨(R u51 (R u49 Z2590 49) 51),(R Z6903 u74 74),(R u51 (R u49 Z2590 49) 51),(R u51 (R u49 Z2590 49) 51)⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z3827,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),Z5143,(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z6205 u74 74),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z2962,(R Z7102 u118 118),Z2962,Z2962⟩⟩,⟨⟨Z678,Z4164,Z678,Z678⟩,⟨Z1486,Z5312,Z1486,Z1486⟩,⟨(R u48 Z2260 48),Z6398,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3141,(R (R Z7311 u35 35) u99 99),Z3141,Z3141⟩⟩⟩,⟨⟨⟨Z181,Z3415,(R (R (R Z7655 u35 35) u99 99) u118 118),Z181⟩,⟨Z989,Z4804,Z989,Z989⟩,⟨(R u96 Z1656 96),Z5814,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2430 112),(R Z6677 u118 118),(R u112 Z2430 112),(R u112 Z2430 112)⟩⟩,⟨⟨(R Z321 u5 5),Z3652,(R Z321 u5 5),(R Z321 u5 5)⟩,⟨Z1148,Z5003,Z1148,Z1148⟩,⟨Z1951,(R Z6081 u118 118),Z1951,Z1951⟩,⟨(R u119 (R u113 Z2719 113) 119),Z6947,(R u119 (R u113 Z2719 113) 119),(R u119 (R u113 Z2719 113) 119)⟩⟩,⟨⟨Z548,Z3861,Z548,Z548⟩,⟨Z1348,Z5189,Z1348,Z1348⟩,⟨Z2155,(R Z6274 u118 118),Z2155,Z2155⟩,⟨Z2992,(R (R Z7144 u35 35) u99 99),Z2992,Z2992⟩⟩,⟨⟨Z735,Z4400,Z735,Z735⟩,⟨(R u89 Z1510 89),Z5453,(R u89 Z1510 89),(R u89 Z1510 89)⟩,⟨Z2306,Z6440,Z2306,Z2306⟩,⟨Z3176,Z7404,Z3176,Z3176⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3451,(R (R Z7739 u35 35) u99 99),(R u65 Z231 65)⟩,⟨(R u116 Z1028 116),Z4871,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z1756,Z5883,Z1756,Z1756⟩,⟨(R u48 Z2466 48),(R Z6756 u74 74),(R u48 Z2466 48),(R u48 Z2466 48)⟩⟩,⟨⟨(R Z351 u67 67),Z3686,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u119 Z1189 119),Z5060,(R u119 Z1189 119),(R u119 Z1189 119)⟩,⟨(R Z2001 u55 55),Z6120,(R Z2001 u55 55),(R Z2001 u55 55)⟩,⟨(R u119 Z2821 119),Z6981,(R u119 Z2821 119),(R u119 Z2821 119)⟩⟩,⟨⟨Z611,Z3878,Z611,Z611⟩,⟨(R u89 Z1400 89),Z5228,(R u89 Z1400 89),(R u89 Z1400 89)⟩,⟨(R Z2188 u74 74),(R (R Z6315 u35 35) u99 99),(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨Z3031,(R Z7205 u74 74),Z3031,Z3031⟩⟩,⟨⟨Z766,Z4664,Z766,Z766⟩,⟨(R u96 Z1556 96),Z5508,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2332,Z6492,Z2332,Z2332⟩,⟨(R u119 Z3251 119),(R (R Z7460 u35 35) u99 99),(R u119 Z3251 119),(R u119 Z3251 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81),Z3322,Z7545,(R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81)⟩,⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4754,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1604 96),Z5679,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2359 48),(R (R Z6574 u35 35) u99 99),(R u48 Z2359 48),(R u48 Z2359 48)⟩⟩,⟨⟨Z282,Z3517,(R (R Z7796 u35 35) u99 99),Z282⟩,⟨(R Z1091 u81 81),Z4928,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R Z1866 u99 99),(R Z6010 u118 118),(R Z1866 u99 99),(R Z1866 u99 99)⟩,⟨(R u113 Z2508 113),(R (R Z6849 u35 35) u99 99),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z391,Z3759,Z391,Z391⟩,⟨(R u96 Z1236 96),Z5103,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2061 112),(R Z6176 u74 74),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u113 Z2924 113),(R Z7050 u74 74),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z658,Z4068,Z658,Z658⟩,⟨(R u96 Z1446 96),Z5278,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R Z2239 u99 99),Z6364,(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨(R u116 Z3093 116),(R (R (R Z7258 u35 35) u74 74) u99 99),(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩⟩,⟨⟨⟨Z147,Z3378,(R (R Z7604 u35 35) u99 99),Z147⟩,⟨(R u51 Z943 51),Z4776,(R u51 Z943 51),(R u51 Z943 51)⟩,⟨(R u96 Z1644 96),Z5745,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2402 48),(R Z6609 u118 118),(R u48 Z2402 48),(R u48 Z2402 48)⟩⟩,⟨⟨Z298,Z3614,Z298,Z298⟩,⟨Z1124,Z4959,Z1124,Z1124⟩,⟨Z1924,Z6054,Z1924,Z1924⟩,⟨(R u116 Z2670 116),(R Z6910 u74 74),(R u116 Z2670 116),(R u116 Z2670 116)⟩⟩,⟨⟨Z517,Z3831,Z517,Z517⟩,⟨(R u89 (R (R Z1306 u73 73) u81 81) 89),Z5147,(R u89 (R (R Z1306 u73 73) u81 81) 89),(R u89 (R (R Z1306 u73 73) u81 81) 89)⟩,⟨Z2130,(R Z6221 u74 74),Z2130,Z2130⟩,⟨(R (R Z2970 u50 50) u57 57),Z7110,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z695,Z4212,Z695,Z695⟩,⟨(R u89 Z1498 89),Z5368,(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨(R u112 Z2274 112),Z6409,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3151,(R (R Z7334 u35 35) u99 99),Z3151,Z3151⟩⟩⟩,⟨⟨⟨Z185,Z3424,Z7660,Z185⟩,⟨(R Z1014 u52 52),Z4808,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5837,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u112 Z2434 112),(R Z6686 u118 118),(R u112 Z2434 112),(R u112 Z2434 112)⟩⟩,⟨⟨Z329,Z3660,Z329,Z329⟩,⟨(R Z1172 u55 55),Z5022,(R Z1172 u55 55),(R Z1172 u55 55)⟩,⟨Z1959,Z6090,Z1959,Z1959⟩,⟨(R u113 Z2726 113),(R Z6954 u118 118),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z3865,(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨Z1370,Z5208,Z1370,Z1370⟩,⟨Z2164,Z6290,Z2164,Z2164⟩,⟨Z2996,(R Z7153 u118 118),Z2996,Z2996⟩⟩,⟨⟨Z739,Z4492,Z739,Z739⟩,⟨(R u32 Z1520 32),Z5476,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2312,Z6454,Z2312,Z2312⟩,⟨Z3191,Z7415,Z3191,Z3191⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3460,Z7745,(R u65 Z238 65)⟩,⟨(R u116 Z1034 116),Z4875,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨Z1761,(R Z5934 u118 118),Z1761,Z1761⟩,⟨(R u112 Z2472 112),(R (R Z6770 u35 35) u99 99),(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨Z356,Z3701,Z356,Z356⟩,⟨(R u119 Z1193 119),Z5065,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨(R u119 Z2017 119),(R (R Z6133 u35 35) u99 99),(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨(R u119 Z2829 119),(R Z6996 u118 118),(R u119 Z2829 119),(R u119 Z2829 119)⟩⟩,⟨⟨(R Z617 u74 74),Z3883,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨Z1404,Z5242,Z1404,Z1404⟩,⟨Z2202,Z6320,Z2202,Z2202⟩,⟨Z3041,(R Z7214 u74 74),Z3041,Z3041⟩⟩,⟨⟨Z771,Z4732,Z771,Z771⟩,⟨(R u96 Z1560 96),Z5540,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2336,(R (R Z6536 u35 35) u99 99),Z2336,Z2336⟩,⟨Z3256,(R (R Z7503 u35 35) u99 99),Z3256,Z3256⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3327,(R Z7560 u118 118),(R u65 Z67 65)⟩,⟨Z922,Z4760,Z922,Z922⟩,⟨(R u96 Z1608 96),Z5707,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2363 48),(R (R (R Z6582 u35 35) u99 99) u118 118),(R u48 Z2363 48),(R u48 Z2363 48)⟩⟩,⟨⟨Z286,Z3525,Z286,Z286⟩,⟨Z1096,Z4932,Z1096,Z1096⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z6030,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2518 113),(R (R Z6855 u35 35) u99 99),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z403,Z3763,Z403,Z403⟩,⟨(R u96 Z1244 96),Z5110,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2070 112),(R Z6193 u74 74),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u113 Z2933 113),Z7070,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z665 u73 73),Z4092,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u96 Z1456 96),Z5292,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2243 48),(R (R Z6368 u35 35) u99 99),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3109,(R (R (R Z7264 u35 35) u74 74) u99 99),Z3109,Z3109⟩⟩⟩,⟨⟨⟨Z160,Z3386,Z7615,Z160⟩,⟨(R u51 Z955 51),Z4780,(R u51 Z955 51),(R u51 Z955 51)⟩,⟨(R u96 Z1648 96),Z5759,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2406 48),Z6626,(R u48 Z2406 48),(R u48 Z2406 48)⟩⟩,⟨⟨Z307,Z3618,Z307,Z307⟩,⟨Z1133,Z4964,Z1133,Z1133⟩,⟨Z1931,Z6064,Z1931,Z1931⟩,⟨(R u116 Z2674 116),Z6919,(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨Z522,Z3847,Z522,Z522⟩,⟨(R Z1329 u25 25),Z5164,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨(R Z2135 u73 73),Z6237,(R Z2135 u73 73),(R Z2135 u73 73)⟩,⟨Z2979,Z7129,Z2979,Z2979⟩⟩,⟨⟨Z707,Z4232,Z707,Z707⟩,⟨Z1502,Z5388,Z1502,Z1502⟩,⟨(R u112 Z2281 112),(R (R Z6414 u35 35) u99 99),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3156,(R (R Z7362 u35 35) u99 99),Z3156,Z3156⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3436,(R Z7668 u118 118),(R Z189 u67 67)⟩,⟨Z1018,Z4840,Z1018,Z1018⟩,⟨(R (R Z1734 u2 2) u33 33),Z5862,(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u48 Z2456 48),(R (R Z6722 u35 35) u99 99),(R u48 Z2456 48),(R u48 Z2456 48)⟩⟩,⟨⟨Z336,Z3668,Z336,Z336⟩,⟨(R u119 Z1178 119),Z5028,(R u119 Z1178 119),(R u119 Z1178 119)⟩,⟨Z1972,Z6100,Z1972,Z1972⟩,⟨Z2754,(R (R Z6962 u35 35) u99 99),Z2754,Z2754⟩⟩,⟨⟨Z567,Z3870,Z567,Z567⟩,⟨(R u89 Z1388 89),Z5215,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨Z2170,Z6298,Z2170,Z2170⟩,⟨(R u51 Z3004 51),(R Z7166 u118 118),(R u51 Z3004 51),(R u51 Z3004 51)⟩⟩,⟨⟨Z746,Z4568,Z746,Z746⟩,⟨(R u32 Z1532 32),Z5480,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2316,(R (R Z6460 u35 35) u99 99),Z2316,Z2316⟩,⟨(R Z3208 u118 118),(R Z7429 u118 118),(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩⟩,⟨⟨⟨Z261,Z3489,(R (R Z7773 u35 35) u99 99),Z261⟩,⟨(R (R Z1063 u5 5) u17 17),Z4906,(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨Z1831,Z5958,Z1831,Z1831⟩,⟨(R u112 Z2476 112),Z6805,(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨Z372,Z3708,Z372,Z372⟩,⟨(R u32 Z1206 32),Z5069,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R Z2025 u99 99),Z6138,(R Z2025 u99 99),(R Z2025 u99 99)⟩,⟨(R u119 (R Z2836 u115 115) 119),(R (R Z7006 u35 35) u99 99),(R u119 (R Z2836 u115 115) 119),(R u119 (R Z2836 u115 115) 119)⟩⟩,⟨⟨Z628,Z3976,Z628,Z628⟩,⟨Z1413,Z5258,Z1413,Z1413⟩,⟨Z2212,(R Z6330 u118 118),Z2212,Z2212⟩,⟨(R Z3049 u115 115),(R Z7220 u74 74),(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨Z775,Z4736,Z775,Z775⟩,⟨(R u32 Z1575 32),Z5583,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2340,(R Z6549 u118 118),Z2340,Z2340⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z7522 u35 35) u99 99),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3335,(R (R Z7588 u35 35) u99 99),(R u1 Z89 1)⟩,⟨Z929,Z4767,Z929,Z929⟩,⟨(R u32 Z1632 32),Z5723,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2377 112),(R (R Z6592 u35 35) u99 99),(R u112 Z2377 112),(R u112 Z2377 112)⟩⟩,⟨⟨Z290,Z3533,Z290,Z290⟩,⟨Z1102,Z4936,Z1102,Z1102⟩,⟨Z1905,Z6041,Z1905,Z1905⟩,⟨(R u116 (R u113 Z2552 113) 116),Z6886,(R u116 (R u113 Z2552 113) 116),(R u116 (R u113 Z2552 113) 116)⟩⟩,⟨⟨Z472,Z3816,Z472,Z472⟩,⟨(R u89 Z1281 89),Z5139,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R u112 Z2076 112),(R (R (R Z6198 u35 35) u74 74) u99 99),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u113 (R u89 Z2939 89) 113),Z7088,(R u113 (R u89 Z2939 89) 113),(R u113 (R u89 Z2939 89) 113)⟩⟩,⟨⟨(R Z670 u73 73),Z4116,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨Z1475,Z5304,Z1475,Z1475⟩,⟨(R u48 Z2253 48),(R Z6382 u118 118),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R (R Z3127 u53 53) u57 57),(R Z7277 u74 74),(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩⟩,⟨⟨⟨(R Z165 u2 2),Z3395,(R Z7647 u118 118),(R Z165 u2 2)⟩,⟨(R (R Z984 u81 81) u115 115),Z4792,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨(R u96 Z1652 96),Z5807,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2410 48),Z6641,(R u48 Z2410 48),(R u48 Z2410 48)⟩⟩,⟨⟨Z317,Z3635,Z317,Z317⟩,⟨(R Z1144 u118 118),Z4972,(R Z1144 u118 118),(R Z1144 u118 118)⟩,⟨Z1943,Z6072,Z1943,Z1943⟩,⟨(R u116 (R Z2678 u115 115) 116),Z6925,(R u116 (R Z2678 u115 115) 116),(R u116 (R Z2678 u115 115) 116)⟩⟩,⟨⟨(R Z536 u9 9),Z3855,(R Z536 u9 9),(R Z536 u9 9)⟩,⟨(R u89 Z1337 89),Z5183,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨Z2145,Z6254,Z2145,Z2145⟩,⟨Z2988,(R (R Z7138 u35 35) u99 99),Z2988,Z2988⟩⟩,⟨⟨(R Z720 u74 74),Z4336,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1506,Z5422,Z1506,Z1506⟩,⟨Z2295,Z6418,Z2295,Z2295⟩,⟨Z3164,(R (R Z7368 u35 35) u99 99),Z3164,Z3164⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3445,(R (R Z7733 u35 35) u99 99),(R u65 Z221 65)⟩,⟨Z1023,Z4861,Z1023,Z1023⟩,⟨Z1749,Z5870,Z1749,Z1749⟩,⟨(R u48 Z2461 48),(R (R Z6739 u35 35) u99 99),(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨Z346,Z3677,Z346,Z346⟩,⟨Z1185,Z5056,Z1185,Z1185⟩,⟨(R Z1976 u118 118),Z6110,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R (R Z2759 u50 50) u53 53),Z6974,(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨Z590,Z3874,Z590,Z590⟩,⟨Z1395,Z5220,Z1395,Z1395⟩,⟨(R Z2184 u74 74),Z6309,(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨(R u51 Z3016 51),(R (R (R Z7193 u35 35) u74 74) u99 99),(R u51 Z3016 51),(R u51 Z3016 51)⟩⟩,⟨⟨Z761,Z4628,Z761,Z761⟩,⟨(R u96 Z1546 96),Z5501,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2327,(R Z6474 u118 118),Z2327,Z2327⟩,⟨Z3234,(R (R Z7454 u35 35) u99 99),Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z3496,(R (R Z7779 u35 35) u99 99),(R (R Z268 u2 2) u5 5)⟩,⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z4913,(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨(R Z1844 u52 52),Z5982,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u112 Z2480 112),(R (R Z6820 u35 35) u99 99),(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨Z378,Z3719,Z378,Z378⟩,⟨(R u32 Z1215 32),Z5077,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2039 48),(R Z6152 u118 118),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R (R Z2861 u52 52) u55 55),Z7015,(R (R Z2861 u52 52) u55 55),(R (R Z2861 u52 52) u55 55)⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z3996,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u32 Z1425 32),Z5262,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2225,Z6346,Z2225,Z2225⟩,⟨Z3055,(R Z7230 u74 74),Z3055,Z3055⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4742,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u32 Z1580 32),Z5624,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2344,Z6560,Z2344,Z2344⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R Z7531 u35 35) u99 99),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3318,(R (R Z7538 u35 35) u99 99),(R u65 Z20 65)⟩,⟨(R u112 (R u96 Z823 96) 112),Z4749,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1601 96),Z5652,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2350 48),(R (R Z6571 u35 35) u99 99),(R u48 Z2350 48),(R u48 Z2350 48)⟩⟩,⟨⟨Z276,Z3512,(R (R (R Z7790 u35 35) u99 99) u118 118),Z276⟩,⟨Z1077,Z4924,Z1077,Z1077⟩,⟨(R u116 Z1860 116),Z5998,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u112 Z2485 112),Z6841,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z385,Z3739,Z385,Z385⟩,⟨(R u96 Z1229 96),Z5097,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2048 48),Z6168,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u119 (R u116 Z2873 116) 119),(R (R (R Z7044 u35 35) u74 74) u99 99),(R u119 (R u116 Z2873 116) 119),(R u119 (R u116 Z2873 116) 119)⟩⟩,⟨⟨Z652,Z4056,Z652,Z652⟩,⟨(R u96 Z1440 96),Z5267,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R Z2236 u99 99),Z6356,(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨(R u116 Z3080 116),(R Z7250 u74 74),(R u116 Z3080 116),(R u116 Z3080 116)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3352,(R (R (R Z7600 u35 35) u99 99) u118 118),(R u1 Z102 1)⟩,⟨(R Z934 u81 81),Z4773,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u32 Z1639 32),Z5738,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u112 Z2388 112),(R (R Z6600 u35 35) u99 99),(R u112 Z2388 112),(R u112 Z2388 112)⟩⟩,⟨⟨Z295,Z3572,Z295,Z295⟩,⟨Z1115,Z4956,Z1115,Z1115⟩,⟨Z1920,Z6048,Z1920,Z1920⟩,⟨(R u116 Z2666 116),(R Z6905 u74 74),(R u116 Z2666 116),(R u116 Z2666 116)⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z3828,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u89 (R Z1302 u81 81) 89),Z5144,(R u89 (R Z1302 u81 81) 89),(R u89 (R Z1302 u81 81) 89)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z6206 u74 74),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z2965,Z7104,Z2965,Z2965⟩⟩,⟨⟨Z679,Z4172,Z679,Z679⟩,⟨(R Z1488 u25 25),Z5356,(R Z1488 u25 25),(R Z1488 u25 25)⟩,⟨(R u48 Z2261 48),Z6400,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3146,Z7320,Z3146,Z3146⟩⟩⟩,⟨⟨⟨Z182,Z3417,(R (R Z7657 u35 35) u99 99),Z182⟩,⟨Z991,Z4805,Z991,Z991⟩,⟨(R u96 Z1657 96),Z5815,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2431 112),(R Z6678 u118 118),(R u112 Z2431 112),(R u112 Z2431 112)⟩⟩,⟨⟨(R Z323 u5 5),Z3654,(R Z323 u5 5),(R Z323 u5 5)⟩,⟨Z1151,Z5005,Z1151,Z1151⟩,⟨Z1954,(R Z6082 u118 118),Z1954,Z1954⟩,⟨(R u119 (R u113 Z2720 113) 119),Z6949,(R u119 (R u113 Z2720 113) 119),(R u119 (R u113 Z2720 113) 119)⟩⟩,⟨⟨Z557,Z3862,Z557,Z557⟩,⟨Z1351,Z5192,Z1351,Z1351⟩,⟨Z2156,(R Z6276 u118 118),Z2156,Z2156⟩,⟨Z2993,Z7145,Z2993,Z2993⟩⟩,⟨⟨Z736,Z4404,Z736,Z736⟩,⟨(R u89 Z1511 89),Z5455,(R u89 Z1511 89),(R u89 Z1511 89)⟩,⟨Z2308,Z6444,Z2308,Z2308⟩,⟨Z3181,Z7410,Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3452,(R (R Z7740 u35 35) u99 99),(R u65 Z232 65)⟩,⟨Z1029,Z4872,Z1029,Z1029⟩,⟨Z1758,Z5907,Z1758,Z1758⟩,⟨(R u48 Z2467 48),(R Z6757 u74 74),(R u48 Z2467 48),(R u48 Z2467 48)⟩⟩,⟨⟨(R Z352 u67 67),Z3688,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u119 Z1190 119),Z5062,(R u119 Z1190 119),(R u119 Z1190 119)⟩,⟨(R (R Z2002 u35 35) u55 55),Z6122,(R (R Z2002 u35 35) u55 55),(R (R Z2002 u35 35) u55 55)⟩,⟨(R u119 Z2822 119),(R (R Z6992 u35 35) u99 99),(R u119 Z2822 119),(R u119 Z2822 119)⟩⟩,⟨⟨(R Z612 u74 74),Z3879,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u89 Z1401 89),Z5230,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨Z2189,(R (R Z6316 u35 35) u99 99),Z2189,Z2189⟩,⟨Z3032,(R (R (R Z7206 u35 35) u74 74) u99 99),Z3032,Z3032⟩⟩,⟨⟨Z767,Z4668,Z767,Z767⟩,⟨(R u96 Z1557 96),Z5527,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2333,(R (R Z6533 u35 35) u99 99),Z2333,Z2333⟩,⟨(R u119 Z3252 119),(R Z7481 u118 118),(R u119 Z3252 119),(R u119 Z3252 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3323,(R Z7547 u118 118),(R u65 Z62 65)⟩,⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4756,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1605 96),Z5692,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2360 48),(R (R Z6575 u35 35) u99 99),(R u48 Z2360 48),(R u48 Z2360 48)⟩⟩,⟨⟨Z283,Z3521,(R Z7798 u118 118),Z283⟩,⟨(R Z1093 u81 81),Z4929,(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨Z1871,(R Z6012 u118 118),Z1871,Z1871⟩,⟨(R u113 Z2509 113),(R (R (R Z6851 u35 35) u99 99) u118 118),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z392,Z3760,Z392,Z392⟩,⟨(R u96 Z1238 96),Z5104,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2064 112),(R Z6178 u74 74),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u113 Z2927 113),(R (R Z7059 u35 35) u99 99),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z659,Z4072,Z659,Z659⟩,⟨(R u96 Z1450 96),Z5280,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R Z2240 u99 99),(R (R Z6365 u35 35) u99 99),(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨Z3101,(R (R (R (R Z7260 u35 35) u74 74) u99 99) u118 118),Z3101,Z3101⟩⟩⟩,⟨⟨⟨Z148,Z3380,Z7605,Z148⟩,⟨(R u51 Z945 51),Z4777,(R u51 Z945 51),(R u51 Z945 51)⟩,⟨(R u96 Z1645 96),Z5746,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2403 48),(R Z6610 u118 118),(R u48 Z2403 48),(R u48 Z2403 48)⟩⟩,⟨⟨Z299,Z3615,Z299,Z299⟩,⟨Z1126,Z4961,Z1126,Z1126⟩,⟨Z1925,Z6056,Z1925,Z1925⟩,⟨(R u116 Z2671 116),(R (R Z6912 u74 74) u118 118),(R u116 Z2671 116),(R u116 Z2671 116)⟩⟩,⟨⟨Z518,Z3832,Z518,Z518⟩,⟨Z1307,Z5152,Z1307,Z1307⟩,⟨(R Z2131 u73 73),(R Z6224 u74 74),(R Z2131 u73 73),(R Z2131 u73 73)⟩,⟨(R (R Z2971 u50 50) u57 57),Z7115,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z697,Z4216,Z697,Z697⟩,⟨(R u89 Z1499 89),Z5375,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨(R u112 Z2275 112),Z6410,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3152,(R Z7338 u118 118),Z3152,Z3152⟩⟩⟩,⟨⟨⟨Z186,Z3427,(R Z7662 u118 118),Z186⟩,⟨(R Z1015 u52 52),Z4810,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5849,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2435 112),(R Z6688 u118 118),(R u112 Z2435 112),(R u112 Z2435 112)⟩⟩,⟨⟨Z330,Z3661,Z330,Z330⟩,⟨(R Z1173 u55 55),Z5024,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨Z1963,Z6092,Z1963,Z1963⟩,⟨Z2748,Z6958,Z2748,Z2748⟩⟩,⟨⟨(R Z563 u67 67),Z3866,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨Z1379,Z5211,Z1379,Z1379⟩,⟨Z2165,Z6293,Z2165,Z2165⟩,⟨Z2997,Z7155,Z2997,Z2997⟩⟩,⟨⟨Z740,Z4496,Z740,Z740⟩,⟨(R u32 Z1522 32),Z5477,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2313,Z6456,Z2313,Z2313⟩,⟨(R Z3205 u118 118),Z7416,(R Z3205 u118 118),(R Z3205 u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3462,(R Z7749 u118 118),(R u65 Z239 65)⟩,⟨Z1036,Z4900,Z1036,Z1036⟩,⟨Z1762,Z5951,Z1762,Z1762⟩,⟨(R u112 Z2473 112),(R (R Z6784 u35 35) u99 99),(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨Z359,Z3703,Z359,Z359⟩,⟨(R u119 Z1194 119),Z5066,(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨Z2018,(R (R Z6134 u35 35) u99 99),Z2018,Z2018⟩,⟨(R u119 Z2833 119),(R (R Z7001 u35 35) u99 99),(R u119 Z2833 119),(R u119 Z2833 119)⟩⟩,⟨⟨Z618,Z3884,Z618,Z618⟩,⟨Z1405,Z5247,Z1405,Z1405⟩,⟨Z2205,Z6322,Z2205,Z2205⟩,⟨Z3044,(R Z7215 u74 74),Z3044,Z3044⟩⟩,⟨⟨Z772,Z4733,Z772,Z772⟩,⟨(R u96 Z1561 96),Z5541,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2337,Z6537,Z2337,Z2337⟩,⟨(R u119 Z3257 119),Z7504,(R u119 Z3257 119),(R u119 Z3257 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3328,Z7568,(R u65 Z68 65)⟩,⟨Z923,Z4761,Z923,Z923⟩,⟨(R u32 Z1628 32),Z5712,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2364 48),(R (R (R Z6583 u35 35) u99 99) u118 118),(R u48 Z2364 48),(R u48 Z2364 48)⟩⟩,⟨⟨Z287,Z3527,Z287,Z287⟩,⟨Z1098,Z4933,Z1098,Z1098⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),(R Z6034 u74 74),(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u115 115),(R Z6858 u118 118),(R (R u113 (R Z2521 u81 81) 113) u115 115),(R (R u113 (R Z2521 u81 81) 113) u115 115)⟩⟩,⟨⟨Z404,Z3764,Z404,Z404⟩,⟨(R u96 Z1245 96),Z5127,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2071 112),(R Z6194 u74 74),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u113 (R u89 Z2934 89) 113),(R (R Z7073 u35 35) u99 99),(R u113 (R u89 Z2934 89) 113),(R u113 (R u89 Z2934 89) 113)⟩⟩,⟨⟨(R Z666 u73 73),Z4096,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u96 Z1457 96),Z5293,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2247 48),Z6370,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3115,(R (R Z7267 u74 74) u118 118),Z3115,Z3115⟩⟩⟩,⟨⟨⟨Z161,Z3392,Z7617,Z161⟩,⟨(R u51 Z956 51),Z4782,(R u51 Z956 51),(R u51 Z956 51)⟩,⟨(R u96 Z1649 96),Z5760,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2407 48),Z6628,(R u48 Z2407 48),(R u48 Z2407 48)⟩⟩,⟨⟨Z308,Z3619,Z308,Z308⟩,⟨Z1138,Z4968,Z1138,Z1138⟩,⟨Z1934,(R (R Z6065 u35 35) u99 99),Z1934,Z1934⟩,⟨(R u116 (R Z2675 u115 115) 116),Z6920,(R u116 (R Z2675 u115 115) 116),(R u116 (R Z2675 u115 115) 116)⟩⟩,⟨⟨Z531,Z3848,Z531,Z531⟩,⟨(R Z1330 u25 25),Z5167,(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨Z2136,Z6240,Z2136,Z2136⟩,⟨Z2984,Z7130,Z2984,Z2984⟩⟩,⟨⟨Z717,Z4236,Z717,Z717⟩,⟨(R u89 Z1503 89),Z5389,(R u89 Z1503 89),(R u89 Z1503 89)⟩,⟨(R u112 Z2285 112),(R (R Z6415 u35 35) u99 99),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3157,(R (R Z7363 u35 35) u99 99),Z3157,Z3157⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3437,Z7670,(R Z190 u67 67)⟩,⟨(R u116 Z1019 116),Z4848,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5864,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2457 48),Z6723,(R u48 Z2457 48),(R u48 Z2457 48)⟩⟩,⟨⟨Z340,Z3670,Z340,Z340⟩,⟨Z1180,Z5030,Z1180,Z1180⟩,⟨(R Z1973 u118 118),(R Z6102 u74 74),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R (R Z2755 u50 50) u53 53),(R Z6966 u118 118),(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩⟩,⟨⟨Z568,Z3871,Z568,Z568⟩,⟨(R u89 Z1389 89),Z5216,(R u89 Z1389 89),(R u89 Z1389 89)⟩,⟨Z2176,Z6300,Z2176,Z2176⟩,⟨(R u51 Z3007 51),(R (R (R Z7179 u35 35) u74 74) u99 99),(R u51 Z3007 51),(R u51 Z3007 51)⟩⟩,⟨⟨Z747,Z4600,Z747,Z747⟩,⟨(R u32 Z1533 32),Z5488,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2318,Z6462,Z2318,Z2318⟩,⟨(R Z3210 u118 118),Z7433,(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩⟩,⟨⟨⟨Z262,Z3491,(R (R Z7774 u35 35) u99 99),Z262⟩,⟨(R (R Z1064 u17 17) u53 53),Z4907,(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨Z1833,(R Z5962 u74 74),Z1833,Z1833⟩,⟨(R u112 Z2477 112),Z6806,(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨Z374,Z3710,Z374,Z374⟩,⟨(R u32 Z1209 32),Z5070,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u48 Z2032 48),Z6142,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u119 (R Z2838 u115 115) 119),(R (R Z7007 u35 35) u99 99),(R u119 (R Z2838 u115 115) 119),(R u119 (R Z2838 u115 115) 119)⟩⟩,⟨⟨Z634,Z3980,Z634,Z634⟩,⟨(R u32 Z1419 32),Z5259,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R Z2214 u35 35),(R Z6332 u118 118),(R Z2214 u35 35),(R Z2214 u35 35)⟩,⟨(R Z3050 u115 115),(R Z7224 u74 74),(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨Z777,Z4737,Z777,Z777⟩,⟨(R u32 Z1576 32),Z5586,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2341,(R Z6550 u118 118),Z2341,Z2341⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7524,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z3337,Z7590,(R u1 Z90 1)⟩,⟨(R Z930 u81 81),Z4768,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R u32 Z1633 32),Z5724,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2378 112),(R (R Z6594 u35 35) u99 99),(R u112 Z2378 112),(R u112 Z2378 112)⟩⟩,⟨⟨Z291,Z3536,Z291,Z291⟩,⟨Z1103,Z4941,Z1103,Z1103⟩,⟨Z1911,Z6042,Z1911,Z1911⟩,⟨(R u113 Z2556 113),Z6889,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z475,Z3817,Z475,Z475⟩,⟨(R u89 Z1284 89),Z5140,(R u89 Z1284 89),(R u89 Z1284 89)⟩,⟨Z2083,(R (R (R Z6200 u35 35) u74 74) u99 99),Z2083,Z2083⟩,⟨Z2946,Z7095,Z2946,Z2946⟩⟩,⟨⟨Z671,Z4124,Z671,Z671⟩,⟨Z1476,Z5305,Z1476,Z1476⟩,⟨(R u48 Z2254 48),(R Z6384 u118 118),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R (R Z3130 u53 53) u57 57),(R (R Z7298 u35 35) u99 99),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩⟩,⟨⟨⟨Z178,Z3397,Z7649,Z178⟩,⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z4799,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨(R u96 Z1653 96),Z5809,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2411 48),Z6642,(R u48 Z2411 48),(R u48 Z2411 48)⟩⟩,⟨⟨Z318,Z3637,Z318,Z318⟩,⟨(R Z1145 u118 118),Z4980,(R Z1145 u118 118),(R Z1145 u118 118)⟩,⟨Z1945,Z6073,Z1945,Z1945⟩,⟨(R u116 (R Z2679 u115 115) 116),Z6934,(R u116 (R Z2679 u115 115) 116),(R u116 (R Z2679 u115 115) 116)⟩⟩,⟨⟨(R Z538 u9 9),Z3858,(R Z538 u9 9),(R Z538 u9 9)⟩,⟨(R u89 Z1338 89),Z5184,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨Z2146,(R (R Z6257 u35 35) u99 99),Z2146,Z2146⟩,⟨Z2989,(R (R (R Z7140 u35 35) u99 99) u118 118),Z2989,Z2989⟩⟩,⟨⟨Z721,Z4352,Z721,Z721⟩,⟨Z1507,Z5436,Z1507,Z1507⟩,⟨Z2300,(R Z6429 u118 118),Z2300,Z2300⟩,⟨Z3166,(R (R Z7369 u35 35) u99 99),Z3166,Z3166⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3446,(R (R Z7734 u35 35) u99 99),(R u65 Z225 65)⟩,⟨(R u116 Z1024 116),Z4868,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨Z1751,Z5871,Z1751,Z1751⟩,⟨(R u48 Z2462 48),(R Z6752 u74 74),(R u48 Z2462 48),(R u48 Z2462 48)⟩⟩,⟨⟨(R Z347 u67 67),Z3680,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨Z1186,Z5057,Z1186,Z1186⟩,⟨Z1977,Z6114,Z1977,Z1977⟩,⟨(R u119 Z2815 119),Z6975,(R u119 Z2815 119),(R u119 Z2815 119)⟩⟩,⟨⟨Z591,Z3875,Z591,Z591⟩,⟨(R u89 Z1397 89),Z5224,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨(R Z2185 u74 74),Z6310,(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨(R u51 Z3019 51),(R Z7195 u74 74),(R u51 Z3019 51),(R u51 Z3019 51)⟩⟩,⟨⟨Z762,Z4632,Z762,Z762⟩,⟨(R u96 Z1547 96),Z5505,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2328,(R Z6476 u118 118),Z2328,Z2328⟩,⟨(R Z3235 u55 55),(R (R (R Z7456 u35 35) u99 99) u118 118),(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z3500,(R (R Z7780 u35 35) u99 99),(R (R Z269 u2 2) u5 5)⟩,⟨Z1070,Z4916,Z1070,Z1070⟩,⟨(R u116 Z1856 116),Z5984,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u112 Z2481 112),Z6822,(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z379,Z3721,Z379,Z379⟩,⟨(R u32 Z1216 32),Z5083,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u48 Z2041 48),Z6158,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R Z2864 u55 55),(R Z7017 u118 118),(R Z2864 u55 55),(R Z2864 u55 55)⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4008,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u32 Z1426 32),Z5263,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2227,Z6348,Z2227,Z2227⟩,⟨Z3056,(R Z7231 u74 74),Z3056,Z3056⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4744,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u32 Z1581 32),Z5634,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2345,Z6566,Z2345,Z2345⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z7532 u35 35) u99 99),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3319,Z7539,(R u65 Z23 65)⟩,⟨Z883,Z4751,Z883,Z883⟩,⟨(R u96 Z1602 96),Z5658,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2351 48),(R (R Z6572 u35 35) u99 99),(R u48 Z2351 48),(R u48 Z2351 48)⟩⟩,⟨⟨Z277,Z3514,(R (R Z7794 u35 35) u99 99),Z277⟩,⟨(R Z1089 u81 81),Z4926,(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨(R u116 Z1863 116),Z6002,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u112 Z2487 112),(R Z6843 u118 118),(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z386,Z3756,Z386,Z386⟩,⟨(R u96 Z1232 96),Z5100,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2050 48),(R Z6172 u74 74),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u116 Z2885 116),(R Z7045 u74 74),(R u116 Z2885 116),(R u116 Z2885 116)⟩⟩,⟨⟨Z653,Z4060,Z653,Z653⟩,⟨(R u96 Z1444 96),Z5272,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R Z2237 u99 99),Z6361,(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨(R u116 Z3086 116),(R Z7256 u74 74),(R u116 Z3086 116),(R u116 Z3086 116)⟩⟩⟩,⟨⟨⟨Z141,Z3372,(R (R Z7602 u35 35) u99 99),Z141⟩,⟨Z936,Z4774,Z936,Z936⟩,⟨(R u32 Z1642 32),Z5743,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2389 112),Z6601,(R u112 Z2389 112),(R u112 Z2389 112)⟩⟩,⟨⟨Z296,Z3589,Z296,Z296⟩,⟨Z1121,Z4957,Z1121,Z1121⟩,⟨Z1922,Z6050,Z1922,Z1922⟩,⟨(R u116 Z2667 116),(R (R (R Z6908 u35 35) u74 74) u99 99),(R u116 Z2667 116),(R u116 Z2667 116)⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z3829,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u89 (R (R Z1304 u73 73) u81 81) 89),Z5145,(R u89 (R (R Z1304 u73 73) u81 81) 89),(R u89 (R (R Z1304 u73 73) u81 81) 89)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R Z6214 u74 74) u118 118),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R (R Z2967 u50 50) u57 57),Z7106,(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨Z680,Z4196,Z680,Z680⟩,⟨(R Z1489 u25 25),Z5358,(R Z1489 u25 25),(R Z1489 u25 25)⟩,⟨(R u112 Z2269 112),Z6402,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3147,(R (R Z7323 u35 35) u99 99),Z3147,Z3147⟩⟩⟩,⟨⟨⟨Z183,Z3418,(R (R Z7658 u35 35) u99 99),Z183⟩,⟨Z992,Z4806,Z992,Z992⟩,⟨(R u96 Z1658 96),Z5816,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2432 112),(R Z6680 u118 118),(R u112 Z2432 112),(R u112 Z2432 112)⟩⟩,⟨⟨(R Z326 u5 5),Z3656,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨Z1159,Z5007,Z1159,Z1159⟩,⟨Z1955,(R Z6084 u118 118),Z1955,Z1955⟩,⟨(R u113 Z2724 113),(R (R Z6950 u35 35) u99 99),(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z3863,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨(R Z1359 u74 74),Z5197,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨Z2159,Z6282,Z2159,Z2159⟩,⟨Z2994,(R Z7147 u118 118),Z2994,Z2994⟩⟩,⟨⟨Z737,Z4452,Z737,Z737⟩,⟨Z1512,Z5459,Z1512,Z1512⟩,⟨Z2310,Z6446,Z2310,Z2310⟩,⟨Z3182,Z7413,Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3454,Z7741,(R u65 Z233 65)⟩,⟨(R u116 Z1030 116),Z4873,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1759,(R (R Z5919 u35 35) u99 99),Z1759,Z1759⟩,⟨(R u48 Z2469 48),(R Z6763 u74 74),(R u48 Z2469 48),(R u48 Z2469 48)⟩⟩,⟨⟨Z353,Z3697,Z353,Z353⟩,⟨Z1191,Z5063,Z1191,Z1191⟩,⟨(R u119 Z2006 119),Z6129,(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨(R u119 Z2823 119),Z6993,(R u119 Z2823 119),(R u119 Z2823 119)⟩⟩,⟨⟨(R Z614 u74 74),Z3880,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u89 Z1402 89),Z5236,(R u89 Z1402 89),(R u89 Z1402 89)⟩,⟨Z2193,Z6317,Z2193,Z2193⟩,⟨Z3035,(R (R Z7210 u74 74) u118 118),Z3035,Z3035⟩⟩,⟨⟨Z768,Z4676,Z768,Z768⟩,⟨(R u96 Z1558 96),Z5531,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2334,(R (R Z6534 u35 35) u99 99),Z2334,Z2334⟩,⟨(R u119 Z3254 119),(R Z7482 u118 118),(R u119 Z3254 119),(R u119 Z3254 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3325,Z7551,(R u65 Z64 65)⟩,⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4757,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1606 96),Z5704,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2361 48),(R (R Z6576 u35 35) u99 99),(R u48 Z2361 48),(R u48 Z2361 48)⟩⟩,⟨⟨Z284,Z3522,(R Z7810 u118 118),Z284⟩,⟨(R Z1094 u81 81),Z4930,(R Z1094 u81 81),(R Z1094 u81 81)⟩,⟨Z1873,Z6020,Z1873,Z1873⟩,⟨(R u113 Z2515 113),(R (R Z6853 u35 35) u99 99),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z400,Z3761,Z400,Z400⟩,⟨(R u96 Z1241 96),Z5106,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2065 112),(R Z6186 u74 74),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u113 (R u89 Z2928 89) 113),Z7060,(R u113 (R u89 Z2928 89) 113),(R u113 (R u89 Z2928 89) 113)⟩⟩,⟨⟨Z660,Z4080,Z660,Z660⟩,⟨(R u96 Z1451 96),Z5284,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R Z2241 u99 99),(R (R Z6366 u35 35) u99 99),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3105,(R (R (R Z7262 u35 35) u74 74) u99 99),Z3105,Z3105⟩⟩⟩,⟨⟨⟨Z158,Z3384,Z7611,Z158⟩,⟨(R u51 Z946 51),Z4778,(R u51 Z946 51),(R u51 Z946 51)⟩,⟨(R u96 Z1646 96),Z5749,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2404 48),Z6617,(R u48 Z2404 48),(R u48 Z2404 48)⟩⟩,⟨⟨Z300,Z3616,Z300,Z300⟩,⟨Z1127,Z4962,Z1127,Z1127⟩,⟨Z1929,Z6061,Z1929,Z1929⟩,⟨(R u116 Z2672 116),(R Z6914 u74 74),(R u116 Z2672 116),(R u116 Z2672 116)⟩⟩,⟨⟨Z519,Z3842,Z519,Z519⟩,⟨Z1325,Z5157,Z1325,Z1325⟩,⟨(R Z2133 u73 73),(R Z6230 u74 74),(R Z2133 u73 73),(R Z2133 u73 73)⟩,⟨Z2976,Z7117,Z2976,Z2976⟩⟩,⟨⟨Z705,Z4220,Z705,Z705⟩,⟨Z1500,Z5383,Z1500,Z1500⟩,⟨(R u112 Z2279 112),Z6412,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3153,(R (R Z7353 u35 35) u99 99),Z3153,Z3153⟩⟩⟩,⟨⟨⟨Z187,Z3433,Z7665,Z187⟩,⟨Z1016,Z4812,Z1016,Z1016⟩,⟨Z1712,Z5852,Z1712,Z1712⟩,⟨(R u112 Z2436 112),Z6705,(R u112 Z2436 112),(R u112 Z2436 112)⟩⟩,⟨⟨Z334,Z3665,Z334,Z334⟩,⟨Z1175,Z5025,Z1175,Z1175⟩,⟨Z1968,Z6094,Z1968,Z1968⟩,⟨Z2749,Z6959,Z2749,Z2749⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z3868,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨(R Z1381 u25 25),Z5212,(R Z1381 u25 25),(R Z1381 u25 25)⟩,⟨Z2167,Z6294,Z2167,Z2167⟩,⟨Z2998,Z7157,Z2998,Z2998⟩⟩,⟨⟨Z741,Z4512,Z741,Z741⟩,⟨(R u32 Z1523 32),Z5478,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2314,(R (R Z6457 u35 35) u99 99),Z2314,Z2314⟩,⟨(R Z3206 u118 118),Z7422,(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩⟩,⟨⟨⟨Z244,Z3465,(R (R Z7769 u35 35) u99 99),Z244⟩,⟨Z1042,Z4903,Z1042,Z1042⟩,⟨Z1763,Z5954,Z1763,Z1763⟩,⟨(R u112 Z2474 112),Z6792,(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨Z365,Z3704,Z365,Z365⟩,⟨Z1195,Z5067,Z1195,Z1195⟩,⟨(R u119 Z2019 119),(R (R Z6136 u35 35) u99 99),(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨(R u119 (R Z2834 u115 115) 119),(R (R Z7002 u35 35) u99 99),(R u119 (R Z2834 u115 115) 119),(R u119 (R Z2834 u115 115) 119)⟩⟩,⟨⟨Z621,Z3885,Z621,Z621⟩,⟨Z1406,Z5253,Z1406,Z1406⟩,⟨Z2208,Z6324,Z2208,Z2208⟩,⟨(R Z3046 u115 115),(R Z7217 u74 74),(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨Z773,Z4734,Z773,Z773⟩,⟨(R u32 Z1573 32),Z5557,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2338,Z6538,Z2338,Z2338⟩,⟨Z3260,Z7505,Z3260,Z3260⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3331,(R (R Z7569 u35 35) u99 99),(R u65 Z71 65)⟩,⟨Z926,Z4762,Z926,Z926⟩,⟨(R u32 Z1629 32),Z5720,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2375 112),(R (R (R Z6584 u35 35) u99 99) u118 118),(R u112 Z2375 112),(R u112 Z2375 112)⟩⟩,⟨⟨Z288,Z3528,Z288,Z288⟩,⟨Z1100,Z4934,Z1100,Z1100⟩,⟨Z1899,(R Z6036 u74 74),Z1899,Z1899⟩,⟨(R u116 (R u113 Z2550 113) 116),Z6862,(R u116 (R u113 Z2550 113) 116),(R u116 (R u113 Z2550 113) 116)⟩⟩,⟨⟨Z405,Z3810,Z405,Z405⟩,⟨(R u96 Z1247 96),Z5133,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2073 112),(R Z6196 u74 74),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u113 Z2936 113),(R Z7077 u118 118),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨(R Z667 u73 73),Z4100,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u96 Z1458 96),Z5298,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2248 48),Z6373,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3121,(R Z7269 u74 74),Z3121,Z3121⟩⟩⟩,⟨⟨⟨(R Z162 u2 2),Z3393,(R (R Z7643 u35 35) u99 99),(R Z162 u2 2)⟩,⟨(R Z957 u17 17),Z4784,(R Z957 u17 17),(R Z957 u17 17)⟩,⟨(R u96 Z1650 96),Z5785,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2408 48),(R Z6633 u118 118),(R u48 Z2408 48),(R u48 Z2408 48)⟩⟩,⟨⟨Z309,Z3620,Z309,Z309⟩,⟨Z1142,Z4969,Z1142,Z1142⟩,⟨Z1937,(R (R Z6066 u35 35) u99 99),Z1937,Z1937⟩,⟨(R u116 (R Z2676 u115 115) 116),Z6922,(R u116 (R Z2676 u115 115) 116),(R u116 (R Z2676 u115 115) 116)⟩⟩,⟨⟨(R Z533 u9 9),Z3849,(R Z533 u9 9),(R Z533 u9 9)⟩,⟨Z1333,Z5172,Z1333,Z1333⟩,⟨Z2140,Z6246,Z2140,Z2140⟩,⟨Z2985,(R Z7132 u118 118),Z2985,Z2985⟩⟩,⟨⟨(R Z718 u74 74),Z4288,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u89 Z1504 89),Z5414,(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨(R u112 Z2286 112),(R (R Z6416 u35 35) u99 99),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3158,(R (R (R Z7365 u35 35) u99 99) u118 118),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3439,Z7671,(R Z191 u67 67)⟩,⟨Z1021,Z4850,Z1021,Z1021⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5865,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2458 48),(R Z6726 u118 118),(R u48 Z2458 48),(R u48 Z2458 48)⟩⟩,⟨⟨Z341,Z3672,Z341,Z341⟩,⟨(R u119 Z1181 119),Z5042,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨(R Z1974 u118 118),(R Z6104 u74 74),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R (R Z2756 u50 50) u53 53),Z6972,(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩⟩,⟨⟨Z579,Z3872,Z579,Z579⟩,⟨(R u89 Z1390 89),Z5217,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨Z2179,Z6302,Z2179,Z2179⟩,⟨(R u51 Z3008 51),(R Z7189 u74 74),(R u51 Z3008 51),(R u51 Z3008 51)⟩⟩,⟨⟨Z748,Z4604,Z748,Z748⟩,⟨(R u32 Z1534 32),Z5495,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2319,Z6466,Z2319,Z2319⟩,⟨Z3211,(R (R Z7444 u35 35) u99 99),Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z263,Z3493,(R (R Z7775 u35 35) u99 99),Z263⟩,⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z4910,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨(R (R Z1839 u35 35) u52 52),(R Z5964 u74 74),(R (R Z1839 u35 35) u52 52),(R (R Z1839 u35 35) u52 52)⟩,⟨(R u112 Z2478 112),(R (R Z6809 u35 35) u99 99),(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z375,Z3715,Z375,Z375⟩,⟨(R u32 Z1210 32),Z5071,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u48 Z2035 48),(R Z6149 u118 118),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u119 (R Z2839 u115 115) 119),(R (R Z7008 u35 35) u99 99),(R u119 (R Z2839 u115 115) 119),(R u119 (R Z2839 u115 115) 119)⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z3984,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u32 Z1420 32),Z5260,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2218,Z6338,Z2218,Z2218⟩,⟨(R Z3051 u115 115),(R Z7228 u74 74),(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4738,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u32 Z1577 32),Z5597,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2342,(R Z6552 u118 118),Z2342,Z2342⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7526 u118 118),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3339,Z7594,(R u1 Z91 1)⟩,⟨(R Z931 u81 81),Z4769,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R u32 Z1634 32),Z5727,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u112 Z2385 112),(R (R Z6596 u35 35) u99 99),(R u112 Z2385 112),(R u112 Z2385 112)⟩⟩,⟨⟨Z292,Z3542,Z292,Z292⟩,⟨Z1104,Z4945,Z1104,Z1104⟩,⟨Z1912,Z6044,Z1912,Z1912⟩,⟨(R u113 Z2557 113),(R (R Z6892 u35 35) u99 99),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z478,Z3823,Z478,Z478⟩,⟨(R u89 Z1287 89),Z5141,(R u89 Z1287 89),(R u89 Z1287 89)⟩,⟨Z2084,(R Z6201 u74 74),Z2084,Z2084⟩,⟨Z2958,(R (R Z7098 u35 35) u99 99),Z2958,Z2958⟩⟩,⟨⟨Z676,Z4148,Z676,Z676⟩,⟨Z1481,Z5306,Z1481,Z1481⟩,⟨(R u48 Z2255 48),Z6392,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R (R Z3131 u53 53) u57 57),(R Z7302 u118 118),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩⟩,⟨⟨⟨Z179,Z3399,(R (R Z7652 u35 35) u99 99),Z179⟩,⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z4800,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨(R u96 Z1654 96),Z5812,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2428 112),Z6649,(R u112 Z2428 112),(R u112 Z2428 112)⟩⟩,⟨⟨Z319,Z3639,Z319,Z319⟩,⟨(R Z1146 u118 118),Z5001,(R Z1146 u118 118),(R Z1146 u118 118)⟩,⟨Z1946,Z6074,Z1946,Z1946⟩,⟨(R u116 Z2680 116),(R (R Z6937 u35 35) u99 99),(R u116 Z2680 116),(R u116 Z2680 116)⟩⟩,⟨⟨Z544,Z3859,Z544,Z544⟩,⟨(R u89 Z1340 89),Z5185,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨Z2151,(R (R Z6258 u35 35) u99 99),Z2151,Z2151⟩,⟨Z2990,(R (R Z7142 u35 35) u99 99),Z2990,Z2990⟩⟩,⟨⟨(R Z723 u74 74),Z4388,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1508,Z5437,Z1508,Z1508⟩,⟨Z2302,(R Z6430 u118 118),Z2302,Z2302⟩,⟨Z3167,(R (R Z7402 u35 35) u99 99),Z3167,Z3167⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3447,(R (R (R Z7736 u35 35) u99 99) u118 118),(R u65 Z226 65)⟩,⟨(R u116 Z1025 116),Z4869,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1753,Z5872,Z1753,Z1753⟩,⟨(R u48 Z2464 48),(R Z6754 u74 74),(R u48 Z2464 48),(R u48 Z2464 48)⟩⟩,⟨⟨(R Z348 u67 67),Z3683,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u119 Z1187 119),Z5058,(R u119 Z1187 119),(R u119 Z1187 119)⟩,⟨Z1981,Z6116,Z1981,Z1981⟩,⟨(R u119 Z2816 119),(R Z6977 u118 118),(R u119 Z2816 119),(R u119 Z2816 119)⟩⟩,⟨⟨Z599,Z3876,Z599,Z599⟩,⟨(R u89 Z1398 89),Z5225,(R u89 Z1398 89),(R u89 Z1398 89)⟩,⟨(R Z2186 u74 74),(R (R Z6313 u35 35) u99 99),(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨(R Z3022 u57 57),(R (R Z7197 u74 74) u118 118),(R Z3022 u57 57),(R Z3022 u57 57)⟩⟩,⟨⟨Z764,Z4652,Z764,Z764⟩,⟨(R u96 Z1548 96),Z5506,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2330,Z6484,Z2330,Z2330⟩,⟨(R Z3236 u55 55),(R (R Z7458 u35 35) u99 99),(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z3505,(R (R Z7781 u35 35) u99 99),(R (R Z270 u2 2) u5 5)⟩,⟨Z1071,Z4921,Z1071,Z1071⟩,⟨Z1857,Z5990,Z1857,Z1857⟩,⟨(R u112 Z2482 112),Z6828,(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨Z380,Z3724,Z380,Z380⟩,⟨(R u32 Z1218 32),Z5093,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2044 48),Z6160,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R (R Z2865 u52 52) u55 55),(R Z7028 u118 118),(R (R Z2865 u52 52) u55 55),(R (R Z2865 u52 52) u55 55)⟩⟩,⟨⟨Z646,Z4028,Z646,Z646⟩,⟨(R u32 Z1430 32),Z5264,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2228,Z6349,Z2228,Z2228⟩,⟨Z3075,(R Z7235 u74 74),Z3075,Z3075⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4745,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u32 Z1582 32),Z5636,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2346,Z6568,Z2346,Z2346⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R (R Z7534 u35 35) u99 99) u118 118),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z30 65),Z3321,Z7543,(R u65 Z30 65)⟩,⟨Z894,Z4753,Z894,Z894⟩,⟨(R u96 Z1603 96),Z5671,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2352 48),(R (R Z6573 u35 35) u99 99),(R u48 Z2352 48),(R u48 Z2352 48)⟩⟩,⟨⟨Z281,Z3515,(R (R Z7795 u35 35) u99 99),Z281⟩,⟨(R Z1090 u81 81),Z4927,(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨(R u116 Z1864 116),Z6004,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u113 Z2507 113),(R (R Z6848 u35 35) u99 99),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z389,Z3758,Z389,Z389⟩,⟨(R u96 Z1235 96),Z5101,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2058 112),(R Z6174 u74 74),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u113 Z2921 113),(R Z7046 u74 74),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z654,Z4064,Z654,Z654⟩,⟨(R u96 Z1445 96),Z5277,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2238,Z6362,Z2238,Z2238⟩,⟨(R u116 Z3087 116),(R (R (R Z7257 u35 35) u74 74) u99 99),(R u116 Z3087 116),(R u116 Z3087 116)⟩⟩⟩,⟨⟨⟨Z146,Z3375,(R (R Z7603 u35 35) u99 99),Z146⟩,⟨Z942,Z4775,Z942,Z942⟩,⟨(R u96 Z1643 96),Z5744,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2390 112),Z6602,(R u112 Z2390 112),(R u112 Z2390 112)⟩⟩,⟨⟨Z297,Z3613,Z297,Z297⟩,⟨Z1122,Z4958,Z1122,Z1122⟩,⟨Z1923,Z6052,Z1923,Z1923⟩,⟨(R u116 Z2669 116),(R Z6909 u74 74),(R u116 Z2669 116),(R u116 Z2669 116)⟩⟩,⟨⟨Z512,Z3830,Z512,Z512⟩,⟨(R u89 (R (R Z1305 u73 73) u81 81) 89),Z5146,(R u89 (R (R Z1305 u73 73) u81 81) 89),(R u89 (R (R Z1305 u73 73) u81 81) 89)⟩,⟨Z2110,(R (R Z6216 u74 74) u118 118),Z2110,Z2110⟩,⟨(R (R Z2968 u50 50) u57 57),(R (R Z7109 u35 35) u99 99),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨Z694,Z4200,Z694,Z694⟩,⟨(R u89 Z1497 89),Z5362,(R u89 Z1497 89),(R u89 Z1497 89)⟩,⟨(R u112 Z2273 112),Z6404,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3150,(R Z7327 u118 118),Z3150,Z3150⟩⟩⟩,⟨⟨⟨Z184,Z3420,(R (R Z7659 u35 35) u99 99),Z184⟩,⟨Z1010,Z4807,Z1010,Z1010⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5834,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u112 Z2433 112),(R Z6685 u118 118),(R u112 Z2433 112),(R u112 Z2433 112)⟩⟩,⟨⟨Z328,Z3658,Z328,Z328⟩,⟨Z1160,Z5014,Z1160,Z1160⟩,⟨Z1957,Z6089,Z1957,Z1957⟩,⟨(R u113 Z2725 113),Z6952,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z3864,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨Z1360,Z5203,Z1360,Z1360⟩,⟨Z2162,Z6288,Z2162,Z2162⟩,⟨Z2995,Z7149,Z2995,Z2995⟩⟩,⟨⟨Z738,Z4488,Z738,Z738⟩,⟨Z1516,Z5473,Z1516,Z1516⟩,⟨Z2311,Z6448,Z2311,Z2311⟩,⟨Z3184,(R (R Z7414 u35 35) u99 99),Z3184,Z3184⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3456,(R Z7743 u118 118),(R u65 Z237 65)⟩,⟨(R u116 Z1031 116),Z4874,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1760,Z5923,Z1760,Z1760⟩,⟨(R u48 Z2471 48),Z6769,(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨Z354,Z3699,Z354,Z354⟩,⟨(R u119 Z1192 119),Z5064,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨(R u119 Z2013 119),Z6130,(R u119 Z2013 119),(R u119 Z2013 119)⟩,⟨(R u119 Z2828 119),Z6994,(R u119 Z2828 119),(R u119 Z2828 119)⟩⟩,⟨⟨Z616,Z3881,Z616,Z616⟩,⟨Z1403,Z5241,Z1403,Z1403⟩,⟨Z2199,Z6318,Z2199,Z2199⟩,⟨Z3038,(R Z7212 u74 74),Z3038,Z3038⟩⟩,⟨⟨Z769,Z4720,Z769,Z769⟩,⟨(R u96 Z1559 96),Z5537,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2335,(R (R Z6535 u35 35) u99 99),Z2335,Z2335⟩,⟨(R u119 Z3255 119),(R (R Z7492 u35 35) u99 99),(R u119 Z3255 119),(R u119 Z3255 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3326,(R Z7558 u118 118),(R u65 Z65 65)⟩,⟨Z920,Z4759,Z920,Z920⟩,⟨(R u96 Z1607 96),Z5706,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2362 48),(R (R (R Z6581 u35 35) u99 99) u118 118),(R u48 Z2362 48),(R u48 Z2362 48)⟩⟩,⟨⟨Z285,Z3524,Z7817,Z285⟩,⟨Z1095,Z4931,Z1095,Z1095⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z6026,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2516 113),(R (R Z6854 u35 35) u99 99),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z401,Z3762,Z401,Z401⟩,⟨(R u96 Z1242 96),Z5107,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2067 112),(R Z6188 u74 74),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u113 Z2930 113),(R Z7063 u118 118),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z664,Z4088,Z664,Z664⟩,⟨(R u96 Z1452 96),Z5287,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2242,(R (R Z6367 u35 35) u99 99),Z2242,Z2242⟩,⟨Z3108,(R (R (R Z7263 u35 35) u74 74) u99 99),Z3108,Z3108⟩⟩⟩,⟨⟨⟨Z159,Z3385,(R Z7613 u118 118),Z159⟩,⟨(R u51 Z954 51),Z4779,(R u51 Z954 51),(R u51 Z954 51)⟩,⟨(R u96 Z1647 96),Z5757,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2405 48),Z6618,(R u48 Z2405 48),(R u48 Z2405 48)⟩⟩,⟨⟨Z305,Z3617,Z305,Z305⟩,⟨Z1129,Z4963,Z1129,Z1129⟩,⟨Z1930,Z6062,Z1930,Z1930⟩,⟨(R u116 Z2673 116),(R Z6916 u74 74),(R u116 Z2673 116),(R u116 Z2673 116)⟩⟩,⟨⟨Z521,Z3845,Z521,Z521⟩,⟨Z1327,Z5160,Z1327,Z1327⟩,⟨(R Z2134 u73 73),(R Z6232 u74 74),(R Z2134 u73 73),(R Z2134 u73 73)⟩,⟨Z2978,(R (R Z7128 u35 35) u99 99),Z2978,Z2978⟩⟩,⟨⟨Z706,Z4228,Z706,Z706⟩,⟨Z1501,Z5386,Z1501,Z1501⟩,⟨(R u112 Z2280 112),(R (R Z6413 u35 35) u99 99),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3155,(R Z7357 u118 118),Z3155,Z3155⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3434,Z7666,(R Z188 u67 67)⟩,⟨Z1017,Z4817,Z1017,Z1017⟩,⟨Z1723,Z5859,Z1723,Z1723⟩,⟨(R u112 Z2437 112),Z6708,(R u112 Z2437 112),(R u112 Z2437 112)⟩⟩,⟨⟨Z335,Z3666,Z335,Z335⟩,⟨Z1177,Z5027,Z1177,Z1177⟩,⟨(R Z1971 u118 118),Z6098,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨Z2750,Z6961,Z2750,Z2750⟩⟩,⟨⟨Z565,Z3869,Z565,Z565⟩,⟨(R Z1383 u25 25),Z5213,(R Z1383 u25 25),(R Z1383 u25 25)⟩,⟨Z2168,Z6296,Z2168,Z2168⟩,⟨Z2999,(R Z7164 u118 118),Z2999,Z2999⟩⟩,⟨⟨Z742,Z4536,Z742,Z742⟩,⟨(R u32 Z1531 32),Z5479,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2315,(R (R Z6458 u35 35) u99 99),Z2315,Z2315⟩,⟨Z3207,(R (R Z7425 u35 35) u99 99),Z3207,Z3207⟩⟩⟩,⟨⟨⟨Z247,Z3488,(R (R (R Z7771 u35 35) u99 99) u118 118),Z247⟩,⟨Z1044,Z4904,Z1044,Z1044⟩,⟨Z1818,Z5956,Z1818,Z1818⟩,⟨(R u112 Z2475 112),(R (R Z6797 u35 35) u99 99),(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨Z366,Z3706,Z366,Z366⟩,⟨(R u32 Z1203 32),Z5068,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u119 Z2023 119),Z6137,(R u119 Z2023 119),(R u119 Z2023 119)⟩,⟨(R u119 (R Z2835 u115 115) 119),(R (R (R Z7004 u35 35) u99 99) u118 118),(R u119 (R Z2835 u115 115) 119),(R u119 (R Z2835 u115 115) 119)⟩⟩,⟨⟨Z622,Z3886,Z622,Z622⟩,⟨Z1411,Z5257,Z1411,Z1411⟩,⟨(R Z2210 u35 35),(R Z6329 u118 118),(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨(R Z3047 u115 115),(R (R (R Z7218 u35 35) u74 74) u99 99),(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨Z774,Z4735,Z774,Z774⟩,⟨(R u32 Z1574 32),Z5558,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2339,Z6541,Z2339,Z2339⟩,⟨Z3264,Z7511,Z3264,Z3264⟩⟩⟩⟩,⟨⟨⟨⟨(R Z87 u74 74),Z3333,(R Z7573 u118 118),(R Z87 u74 74)⟩,⟨Z927,Z4763,Z927,Z927⟩,⟨(R u32 Z1630 32),Z5721,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u112 Z2376 112),(R (R Z6590 u35 35) u99 99),(R u112 Z2376 112),(R u112 Z2376 112)⟩⟩,⟨⟨Z289,Z3531,Z289,Z289⟩,⟨Z1101,Z4935,Z1101,Z1101⟩,⟨Z1901,Z6040,Z1901,Z1901⟩,⟨(R u116 (R u113 Z2551 113) 116),(R Z6877 u118 118),(R u116 (R u113 Z2551 113) 116),(R u116 (R u113 Z2551 113) 116)⟩⟩,⟨⟨Z471,Z3813,Z471,Z471⟩,⟨Z1250,Z5137,Z1250,Z1250⟩,⟨(R u112 Z2074 112),(R (R (R Z6197 u35 35) u74 74) u99 99),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u113 (R u89 Z2937 89) 113),(R (R Z7086 u35 35) u99 99),(R u113 (R u89 Z2937 89) 113),(R u113 (R u89 Z2937 89) 113)⟩⟩,⟨⟨(R Z669 u73 73),Z4104,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨Z1466,Z5303,Z1466,Z1466⟩,⟨(R u48 Z2249 48),(R Z6381 u118 118),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R (R Z3126 u53 53) u57 57),(R (R Z7273 u74 74) u118 118),(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩⟩⟩,⟨⟨⟨(R Z163 u2 2),Z3394,Z7645,(R Z163 u2 2)⟩,⟨Z967,Z4790,Z967,Z967⟩,⟨(R u96 Z1651 96),Z5788,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2409 48),(R Z6634 u118 118),(R u48 Z2409 48),(R u48 Z2409 48)⟩⟩,⟨⟨Z310,Z3632,Z310,Z310⟩,⟨(R Z1143 u118 118),Z4970,(R Z1143 u118 118),(R Z1143 u118 118)⟩,⟨Z1942,Z6070,Z1942,Z1942⟩,⟨(R u116 (R Z2677 u115 115) 116),(R (R Z6923 u35 35) u99 99),(R u116 (R Z2677 u115 115) 116),(R u116 (R Z2677 u115 115) 116)⟩⟩,⟨⟨(R Z534 u9 9),Z3854,(R Z534 u9 9),(R Z534 u9 9)⟩,⟨(R u89 Z1335 89),Z5178,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨Z2144,Z6248,Z2144,Z2144⟩,⟨Z2987,(R (R Z7137 u35 35) u99 99),Z2987,Z2987⟩⟩,⟨⟨(R Z719 u74 74),Z4296,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u89 Z1505 89),Z5417,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨(R u112 Z2287 112),Z6417,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3163,(R (R Z7367 u35 35) u99 99),Z3163,Z3163⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3441,Z7672,(R Z192 u67 67)⟩,⟨(R u116 Z1022 116),Z4854,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5868,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2460 48),Z6730,(R u48 Z2460 48),(R u48 Z2460 48)⟩⟩,⟨⟨Z342,Z3675,Z342,Z342⟩,⟨(R u119 Z1184 119),Z5053,(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨(R Z1975 u118 118),Z6106,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R (R Z2757 u50 50) u53 53),(R (R Z6973 u35 35) u99 99),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨Z588,Z3873,Z588,Z588⟩,⟨Z1394,Z5218,Z1394,Z1394⟩,⟨Z2183,Z6304,Z2183,Z2183⟩,⟨Z3009,(R Z7190 u74 74),Z3009,Z3009⟩⟩,⟨⟨Z749,Z4620,Z749,Z749⟩,⟨(R u32 Z1535 32),Z5497,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2326,Z6468,Z2326,Z2326⟩,⟨(R Z3233 u55 55),(R (R Z7453 u35 35) u99 99),(R Z3233 u55 55),(R Z3233 u55 55)⟩⟩⟩,⟨⟨⟨Z267,Z3495,(R (R (R Z7777 u35 35) u99 99) u118 118),Z267⟩,⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z4912,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨(R (R Z1843 u35 35) u52 52),Z5974,(R (R Z1843 u35 35) u52 52),(R (R Z1843 u35 35) u52 52)⟩,⟨(R u112 Z2479 112),(R Z6813 u118 118),(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨Z377,Z3716,Z377,Z377⟩,⟨(R u32 Z1212 32),Z5072,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u48 Z2038 48),(R Z6150 u118 118),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2840,Z7009,Z2840,Z2840⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z3992,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R u32 Z1424 32),Z5261,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2219,Z6340,Z2219,Z2219⟩,⟨Z3052,(R (R (R Z7229 u35 35) u74 74) u99 99),Z3052,Z3052⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4740,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u32 Z1578 32),Z5603,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2343,Z6557,Z2343,Z2343⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7528,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3341,(R (R Z7597 u35 35) u99 99),(R u1 Z99 1)⟩,⟨(R Z932 u81 81),Z4770,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R u32 Z1636 32),Z5732,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2386 112),(R (R Z6597 u35 35) u99 99),(R u112 Z2386 112),(R u112 Z2386 112)⟩⟩,⟨⟨Z293,Z3564,Z293,Z293⟩,⟨Z1105,Z4952,Z1105,Z1105⟩,⟨Z1918,Z6045,Z1918,Z1918⟩,⟨(R u113 Z2558 113),(R Z6901 u74 74),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z3826,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨(R u89 Z1293 89),Z5142,(R u89 Z1293 89),(R u89 Z1293 89)⟩,⟨(R (R Z2105 u9 9) u33 33),(R Z6202 u74 74),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z2959,Z7099,Z2959,Z2959⟩⟩,⟨⟨Z677,Z4156,Z677,Z677⟩,⟨Z1482,Z5309,Z1482,Z1482⟩,⟨(R u48 Z2259 48),Z6393,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3133,Z7306,Z3133,Z3133⟩⟩⟩,⟨⟨⟨Z180,Z3412,(R (R Z7653 u35 35) u99 99),Z180⟩,⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z4801,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨(R u96 Z1655 96),Z5813,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2429 112),Z6650,(R u112 Z2429 112),(R u112 Z2429 112)⟩⟩,⟨⟨Z320,Z3641,Z320,Z320⟩,⟨(R Z1147 u118 118),Z5002,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨Z1950,Z6076,Z1950,Z1950⟩,⟨(R u119 (R u113 Z2718 113) 119),Z6945,(R u119 (R u113 Z2718 113) 119),(R u119 (R u113 Z2718 113) 119)⟩⟩,⟨⟨Z545,Z3860,Z545,Z545⟩,⟨(R u89 Z1342 89),Z5186,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨Z2154,(R (R Z6260 u35 35) u99 99),Z2154,Z2154⟩,⟨Z2991,(R (R Z7143 u35 35) u99 99),Z2991,Z2991⟩⟩,⟨⟨Z724,Z4396,Z724,Z724⟩,⟨(R u89 Z1509 89),Z5441,(R u89 Z1509 89),(R u89 Z1509 89)⟩,⟨Z2305,(R Z6432 u118 118),Z2305,Z2305⟩,⟨Z3175,Z7403,Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3449,(R (R Z7738 u35 35) u99 99),(R u65 Z227 65)⟩,⟨Z1027,Z4870,Z1027,Z1027⟩,⟨Z1755,Z5874,Z1755,Z1755⟩,⟨(R u48 Z2465 48),(R (R (R Z6755 u35 35) u74 74) u99 99),(R u48 Z2465 48),(R u48 Z2465 48)⟩⟩,⟨⟨(R Z349 u67 67),Z3684,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨Z1188,Z5059,Z1188,Z1188⟩,⟨Z1992,Z6118,Z1992,Z1992⟩,⟨(R u119 Z2817 119),Z6980,(R u119 Z2817 119),(R u119 Z2817 119)⟩⟩,⟨⟨Z600,Z3877,Z600,Z600⟩,⟨(R u89 Z1399 89),Z5226,(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨(R Z2187 u74 74),(R (R Z6314 u35 35) u99 99),(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨Z3026,(R Z7201 u74 74),Z3026,Z3026⟩⟩,⟨⟨Z765,Z4656,Z765,Z765⟩,⟨(R u96 Z1549 96),Z5507,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2331,Z6490,Z2331,Z2331⟩,⟨(R u119 Z3248 119),(R (R Z7459 u35 35) u99 99),(R u119 Z3248 119),(R u119 Z3248 119)⟩⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z3509,(R (R (R Z7788 u35 35) u99 99) u118 118),(R (R Z272 u2 2) u5 5)⟩,⟨Z1072,Z4922,Z1072,Z1072⟩,⟨(R u116 Z1858 116),Z5992,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u112 Z2483 112),(R (R Z6839 u35 35) u99 99),(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨Z382,Z3733,Z382,Z382⟩,⟨(R u32 Z1219 32),Z5094,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2045 48),Z6162,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R Z2866 u52 52),(R Z7030 u118 118),(R Z2866 u52 52),(R Z2866 u52 52)⟩⟩,⟨⟨Z647,Z4032,Z647,Z647⟩,⟨(R u32 Z1431 32),Z5265,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2231,Z6352,Z2231,Z2231⟩,⟨(R Z3077 u52 52),(R Z7237 u74 74),(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4746,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1599 96),Z5637,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2347,(R (R Z6569 u35 35) u99 99),Z2347,Z2347⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z7536 u35 35) u99 99),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39915 ok39915)
