import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s36214 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 3408255) (lf 1108019656671526962) (lf 548875)) (node (lf 7315234829) (lf 981894680869027912) (lf 7315234829) (lf 7315234829)) (node (lf 5436465225) (lf 78074452492296) (lf 5436465225) (lf 5436465225)) (node (lf 69827377979499) (lf 16375513108) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 6346382602072256233604) (lf 981874339165716504) (lf 9076870068527682142312) (lf 6346382602072256233604)) (node (lf 134153036562613) (lf 5829855753602429288464) (lf 134153036562613) (lf 134153036562613)) (node (lf 5973401685) (lf 8560172030501967134728) (lf 5973401685) (lf 5973401685)) (node (lf 3318163) (lf 8560181045397803286550) (lf 3318163) (lf 3318163))) (node (node (lf 118208171548823) (lf 774711499381112872) (lf 118208171548823) (lf 118208171548823)) (node (lf 8389107771) (lf 9298077833243826683932) (lf 8389107771) (lf 8389107771)) (node (lf 66528037642313) (lf 9224470992137856385036) (lf 66528037642313) (lf 66528037642313)) (node (lf 3375401) (lf 945840591391571994) (lf 3375401) (lf 3375401))) (node (node (lf 10551816850933027127318) (lf 1116988373153112110) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 1459212463588810818) (lf 1071933684510367756) (lf 1459212463588810818) (lf 1459212463588810818)) (node (lf 16175186096) (lf 82465922400276) (lf 16175186096) (lf 16175186096)) (node (lf 3391835) (lf 127550328553510) (lf 3391835) (lf 3391835)))) (node (node (node (lf 22541666230281) (lf 756683906732064784) (lf 1098986069003436100) (lf 22541666230281)) (node (lf 91277957943850287122137102) (lf 1135019267223158860) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 120410953375891) (lf 1107960283042840584) (lf 120410953375891) (lf 120410953375891)) (node (lf 140204578660539) (lf 1108019656671526932) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 87420906365067) (lf 783715955829489692) (lf 87420906365067) (lf 87420906365067)) (node (lf 135802505322647) (lf 8043492064049366286352) (lf 135802505322647) (lf 135802505322647)) (node (lf 16846119123) (lf 9076842994153359736840) (lf 16846119123) (lf 16846119123)) (node (lf 3211535) (lf 9002956946363166375958) (lf 3211535) (lf 3211535))) (node (node (lf 101715094462601) (lf 927833893154439208) (lf 101715094462601) (lf 101715094462601)) (node (lf 16980091037) (lf 7896017198347805163550) (lf 16980091037) (lf 16980091037)) (node (lf 136904835670185) (lf 8781325797102559870990) (lf 136904835670185) (lf 136904835670185)) (node (lf 3309875) (lf 409636) (lf 3309875) (lf 3309875))) (node (node (lf 160531650773029) (lf 981891933230809140) (lf 160531650773029) (lf 160531650773029)) (node (lf 1468220762757849154) (lf 10066599958) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 1675407238955171892) (lf 945840589646282772) (lf 1675407238955171892) (lf 1675407238955171892)) (node (lf 3309923) (lf 15972810790) (lf 3309923) (lf 3309923)))) (node (node (node (lf 756688309946753156) (lf 1134996725959720976) (lf 1126008766681940038) (lf 756688309946753156)) (node (lf 3288670225) (lf 1080980469741125716) (lf 3288670225) (lf 3288670225)) (node (lf 48933972254741) (lf 9224065665972369047560) (lf 48933972254741) (lf 48933972254741)) (node (lf 139105000128700) (lf 891795194289356822) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 82209907429036952849072140) (lf 774708756708950046) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 8120639529) (lf 6862900447727854010392) (lf 8120639529) (lf 8120639529)) (node (lf 1794255) (lf 82472767504396) (lf 1794255) (lf 1794255)) (node (lf 3375385) (lf 945840589646364698) (lf 3375385) (lf 3375385))) (node (node (lf 87421711769739) (lf 819749701120606252) (lf 87421711769739) (lf 87421711769739)) (node (lf 12819292319) (lf 7822230229749414133804) (lf 12819292319) (lf 12819292319)) (node (lf 59930564993069) (lf 1098956382188912654) (lf 59930564993069) (lf 59930564993069)) (node (lf 3195205) (lf 108858899480612) (lf 3195205) (lf 3195205))) (node (node (lf 57727112224777) (lf 954863187500105782) (lf 57727112224777) (lf 57727112224777)) (node (lf 99135754527523827993837576) (lf 135247849357345) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 69827109511255) (lf 107756703236116) (lf 69827109511255) (lf 69827109511255)) (node (lf 3441009) (lf 13153894450) (lf 3441009) (lf 3441009)))) (node (node (node (lf 24740957888523) (lf 810737553325326360) (lf 137454523727976) (lf 24740957888523)) (node (lf 168229171789875) (lf 1144031964036055126) (lf 168229171789875) (lf 168229171789875)) (node (lf 65426781003799) (lf 945830694041731080) (lf 65426781003799) (lf 65426781003799)) (node (lf 140204310388927) (lf 1125982378402299926) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 46732801187861) (lf 927831144039825438) (lf 46732801187861) (lf 46732801187861)) (node (lf 4228341787) (lf 6641539521041959993372) (lf 4228341787) (lf 4228341787)) (node (lf 876611) (lf 1098955282677383180) (lf 876611) (lf 876611)) (node (lf 3440927) (lf 1125984577425653786) (lf 3440927) (lf 3440927))) (node (node (lf 1286173) (lf 1144021519279570988) (lf 1286173) (lf 1286173)) (node (lf 1564857) (lf 8043618185729653817398) (lf 1564857) (lf 1564857)) (node (lf 13503584176538449985582) (lf 127552879132686) (lf 13503584176538449985582) (lf 13503584176538449985582)) (node (lf 3440975) (lf 1126015363751493668) (lf 3440975) (lf 3440975))) (node (node (lf 7181131821) (lf 963872580610580538) (lf 7181131821) (lf 7181131821)) (node (lf 1679556) (lf 14093533217) (lf 1679556) (lf 1679556)) (node (lf 1144050111280234678) (lf 137447141163028) (lf 1144050111280234678) (lf 1144050111280234678)) (node (lf 3473785) (lf 16375513138) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 1335429) (lf 3539327) (lf 9002902928456405270596) (lf 1335429)) (node (lf 12617908397) (lf 1117002666804314179) (lf 12617908397) (lf 12617908397)) (node (lf 7583965261) (lf 9224011622776840503304) (lf 7583965261) (lf 7583965261)) (node (lf 69827243630683) (lf 115455969345556) (lf 69827243630683) (lf 69827243630683))) (node (node (lf 1171471) (lf 1116982327987077144) (lf 1171471) (lf 1171471)) (node (lf 134153036562613) (lf 6641512492847125954576) (lf 134153036562613) (lf 134153036562613)) (node (lf 5973385289) (lf 108860778528776) (lf 5973385289) (lf 5973385289)) (node (lf 3449251) (lf 9076689879462610255894) (lf 3449251) (lf 3449251))) (node (node (lf 963857191877664914) (lf 810740296400142376) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 4094009373) (lf 6862945487022662680606) (lf 4094009373) (lf 4094009373)) (node (lf 1621361844068098120) (lf 891790796242714638) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3522857) (lf 3355754532) (lf 3522857) (lf 3522857))) (node (node (lf 10671579287) (lf 837768497676632116) (lf 10671579287) (lf 10671579287)) (node (lf 112713432342661) (lf 891790796242821134) (lf 112713432342661) (lf 112713432342661)) (node (lf 16846332147) (lf 10066509844) (lf 16846332147) (lf 16846332147)) (node (lf 3318163) (lf 13153894438) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1188989885655154697) (lf 819744752043212816) (lf 9076897070334237114436) (lf 1188989885655154697)) (node (lf 130854635831471) (lf 963883580894396494) (lf 130854635831471) (lf 130854635831471)) (node (lf 8929206032956583854226) (lf 675614714251886600) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 9372081034554964132026) (lf 693636808537489430) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 113810124972175) (lf 900809546141335580) (lf 113810124972175) (lf 113810124972175)) (node (lf 135252279746710) (lf 6346382606463792283672) (lf 135252279746710) (lf 135252279746710)) (node (lf 137453652033690) (lf 639588115316588556) (lf 137453652033690) (lf 137453652033690)) (node (lf 3375377) (lf 9003056025554968707094) (lf 3375377) (lf 3375377))) (node (node (lf 12349284488) (lf 981877088682983464) (lf 12349284488) (lf 12349284488)) (node (lf 8523341883) (lf 7896107270340352737310) (lf 8523341883) (lf 8523341883)) (node (lf 1117020815994978472) (lf 78067876003854) (lf 1117020815994978472) (lf 1117020815994978472)) (node (lf 3359031) (lf 130849266090020) (lf 3359031) (lf 3359031))) (node (node (lf 30239724216359) (lf 1116991671687995444) (lf 30239724216359) (lf 30239724216359)) (node (lf 117661167575234) (lf 84671052677146) (lf 117661167575234) (lf 117661167575234)) (node (lf 139104933028053) (lf 3355738132) (lf 139104933028053) (lf 139104933028053)) (node (lf 3228009) (lf 1071972167417741350) (lf 3228009) (lf 3228009)))) (node (node (node (lf 1138699) (lf 702645109250031640) (lf 9224471024023693590598) (lf 1138699)) (node (lf 11879702697) (lf 1135023665269669972) (lf 11879702697) (lf 11879702697)) (node (lf 102762974726248130400518164) (lf 891787497707962376) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 69827243729007) (lf 1071939182068531222) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 97316511015049) (lf 878297595452440606) (lf 97316511015049) (lf 97316511015049)) (node (lf 12416639129) (lf 6641584554839210524696) (lf 12416639129) (lf 12416639129)) (node (lf 2089175) (lf 9395535884) (lf 2089175) (lf 2089175)) (node (lf 3490073) (lf 84665751093274) (lf 3490073) (lf 3490073))) (node (node (lf 120407060603027) (lf 900827139401121836) (lf 120407060603027) (lf 120407060603027)) (node (lf 17114325151) (lf 9150395803058917769260) (lf 17114325151) (lf 17114325151)) (node (lf 68726792233005) (lf 1071934784022134798) (lf 68726792233005) (lf 68726792233005)) (node (lf 3162439) (lf 1126008766681628708) (lf 3162439) (lf 3162439))) (node (node (lf 89464347826477860678582280) (lf 981884785264377910) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 110514274869385) (lf 127550328455201) (lf 110514274869385) (lf 110514274869385)) (node (lf 1684415537923154006) (lf 130849265991700) (lf 1684415537923154006) (lf 1684415537923154006)) (node (lf 3539313) (lf 1098986069003108402) (lf 3539313) (lf 3539313)))) (node (node (node (lf 42334217805837) (lf 878301993096364056) (lf 16778215532) (lf 42334217805837)) (node (lf 64325255864371) (lf 1117024659922944112) (lf 64325255864371) (lf 64325255864371)) (node (lf 12618104419557713690646) (lf 1107960283042988040) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 1056893) (lf 1044917583901769750) (lf 1056893) (lf 1056893))) (node (node (lf 1237015) (lf 963857187447791646) (lf 1237015) (lf 1237015)) (node (lf 8254873627) (lf 7600770212876601507868) (lf 8254873627) (lf 8254873627)) (node (lf 1876163) (lf 9224254819355742208012) (lf 1876163) (lf 1876163)) (node (lf 3178789) (lf 108861986488346) (lf 3178789) (lf 3178789))) (node (node (lf 85837127663781805736280084) (lf 900815593925050414) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1515697) (lf 8855355991966666555450) (lf 1515697) (lf 1515697)) (node (lf 1144046262788374734) (lf 135249460641806) (lf 1144046262788374734) (lf 1144046262788374734)) (node (lf 3277139) (lf 130849266565156) (lf 3277139) (lf 3277139))) (node (node (lf 7181033483) (lf 1116994973108994106) (lf 7181033483) (lf 7181033483)) (node (lf 1695823) (lf 884769) (lf 1695823) (lf 1695823)) (node (lf 113643749955258445145505848) (lf 107759387836436) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (node (lf 3219847) (lf 115455969345586) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1597579) (lf 139648916504643) (lf 13154222148) (lf 1597579)) (node (lf 1433647) (lf 1144024269602144328) (lf 1433647) (lf 1433647)) (node (lf 7583965201) (lf 74769340989448) (lf 7583965201) (lf 7583965201)) (node (lf 13946306040904549089338) (lf 1126015363751493652) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 25840603750411) (lf 1135014318682636312) (lf 25840603750411) (lf 25840603750411)) (node (lf 34638307680295) (lf 5829873768000938803216) (lf 34638307680295) (lf 34638307680295)) (node (lf 5973286937) (lf 127552476479496) (lf 5973286937) (lf 5973286937)) (node (lf 3178761) (lf 10067214358) (lf 3178761) (lf 3178761))) (node (node (lf 13745439023113) (lf 837761900606865448) (lf 13745439023113) (lf 13745439023113)) (node (lf 12685107373) (lf 6420241643651337650206) (lf 12685107373) (lf 12685107373)) (node (lf 136905372803301) (lf 1125977980355641358) (lf 136905372803301) (lf 136905372803301)) (node (lf 3260715) (lf 115454224154660) (lf 3260715) (lf 3260715))) (node (node (lf 10671546511) (lf 918841538447507508) (lf 10671546511) (lf 10671546511)) (node (lf 7822338331541218279556) (lf 1071934785297694734) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16846315731) (lf 1071939182068416532) (lf 16846315731) (lf 16846315731)) (node (lf 3473761) (lf 1098986069003108390) (lf 3473761) (lf 3473761)))) (node (node (node (lf 92918464454789) (lf 918823943845543952) (lf 130855172161606) (lf 92918464454789)) (node (lf 1450033) (lf 1080977167783411779) (lf 1450033) (lf 1450033)) (node (lf 64327403610195) (lf 8781325793804024987656) (lf 64327403610195) (lf 64327403610195)) (node (lf 68727732084845) (lf 8559982887014198624278) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 927828394321764490) (lf 963859940924637212) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 3825655861) (lf 7600761203478323494936) (lf 3825655861) (lf 3825655861)) (node (lf 6241869853) (lf 9224011624975863758860) (lf 6241869853) (lf 6241869853)) (node (lf 3178773) (lf 1107967979624955926) (lf 3178773) (lf 3178773))) (node (node (lf 50029725442059) (lf 1116985074618228776) (lf 50029725442059) (lf 50029725442059)) (node (lf 4228243487) (lf 9297969753449839362088) (lf 4228243487) (lf 4228243487)) (node (lf 893035) (lf 1044913185855143950) (lf 893035) (lf 893035)) (node (lf 3375425) (lf 13153894436) (lf 3375425) (lf 3375425))) (node (node (lf 1384489) (lf 1144013272338382900) (lf 1384489) (lf 1384489)) (node (lf 48933166964805) (lf 10335035418) (lf 48933166964805) (lf 48933166964805)) (node (lf 139104664461525) (lf 115454224138260) (lf 139104664461525) (lf 139104664461525)) (node (lf 3244397) (lf 1099005860212703270) (lf 3244397) (lf 3244397)))) (node (node (node (lf 1812062219) (lf 878288798956634136) (lf 130855977467986) (lf 1812062219)) (node (lf 11879686289) (lf 981902377450422358) (lf 11879686289) (lf 11879686289)) (node (lf 16376307922) (lf 1071931485487136776) (lf 16376307922) (lf 16376307922)) (node (lf 14093889002893577404478) (lf 82466727837718) (lf 14093889002893577404478) (lf 14093889002893577404478))) (node (node (lf 96766755176584) (lf 819744752982736926) (lf 96766755176584) (lf 96766755176584)) (node (lf 16711622837) (lf 7822194189957278826520) (lf 16711622837) (lf 16711622837)) (node (lf 2089119) (lf 76969169698828) (lf 2089119) (lf 2089119)) (node (lf 3293467) (lf 1107970178647638042) (lf 3293467) (lf 3293467))) (node (node (lf 102815008776331) (lf 954857689941966892) (lf 102815008776331) (lf 102815008776331)) (node (lf 1056831) (lf 8855401020266358947884) (lf 1056831) (lf 1056831)) (node (lf 1957999) (lf 107761669537806) (lf 1957999) (lf 1957999)) (node (lf 3342663) (lf 15972810788) (lf 3342663) (lf 3342663))) (node (node (lf 101166882300040) (lf 1116992771199623222) (lf 101166882300040) (lf 101166882300040)) (node (lf 110514207752328) (lf 1056818) (lf 110514207752328) (lf 110514207752328)) (node (lf 136905775538391) (lf 107756703334420) (lf 136905775538391) (lf 136905775538391)) (node (lf 3309941) (lf 1071965570347876402) (lf 3309941) (lf 3309941)))) (node (node (node (lf 95117487743115) (lf 900809545872900120) (lf 135256305746036) (lf 95117487743115)) (node (lf 29140480991253) (lf 1144046257687216240) (lf 29140480991253) (lf 29140480991253)) (node (lf 135804116164807) (lf 9127215112) (lf 135804116164807) (lf 135804116164807)) (node (lf 3187075) (lf 1107967979624480790) (lf 3187075) (lf 3187075))) (node (node (lf 47832447049751) (lf 1080953531370700830) (lf 47832447049751) (lf 47832447049751)) (node (lf 104466222637210) (lf 9371657643955939688476) (lf 104466222637210) (lf 104466222637210)) (node (lf 1925283) (lf 127552744914956) (lf 1925283) (lf 1925283)) (node (lf 3309861) (lf 115459056353306) (lf 3309861) (lf 3309861))) (node (node (lf 10537353356) (lf 927848737299611694) (lf 10537353356) (lf 10537353356)) (node (lf 581699) (lf 74769341095944) (lf 581699) (lf 581699)) (node (lf 1144045712696787118) (lf 8781695092272004923406) (lf 1144045712696787118) (lf 1144045712696787118)) (node (lf 3391829) (lf 1099009158747635748) (lf 3391829) (lf 3391829))) (node (node (lf 1342130966160048138) (lf 1144016568389754938) (lf 1342130966160048138) (lf 1342130966160048138)) (node (lf 1504262754050629646) (lf 76974940848136) (lf 1504262754050629646) (lf 1504262754050629646)) (node (lf 136905775456441) (lf 13288128532) (lf 136905775456441) (lf 136905775456441)) (node (lf 3391869) (lf 127550597431346) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 9463472261) (lf 734172510832263184) (lf 137452107808836) (lf 9463472261)) (node (lf 3154436111) (lf 963882481382768716) (lf 3154436111) (lf 3154436111)) (node (lf 1522266157712302146) (lf 9126969352) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 140204713140411) (lf 130849266565140) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 9961448981879765196810) (lf 711654507528044572) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 65424633258007) (lf 6641539514444890226704) (lf 65424633258007) (lf 65424633258007)) (node (lf 67626072694811) (lf 135249057988616) (lf 67626072694811) (lf 67626072694811)) (node (lf 3326217) (lf 137449020801046) (lf 3326217) (lf 3326217))) (node (node (lf 48929945346057) (lf 900827139132686376) (lf 48929945346057) (lf 48929945346057)) (node (lf 12685058205) (lf 6715425577628246376478) (lf 12685058205) (lf 12685058205)) (node (lf 128108474212521) (lf 675618012786769934) (lf 128108474212521) (lf 128108474212521)) (node (lf 3162419) (lf 134148203528228) (lf 3162419) (lf 3162419))) (node (node (lf 270361) (lf 954870335466537012) (lf 270361) (lf 270361)) (node (lf 1630279) (lf 270356) (lf 1630279) (lf 1630279)) (node (lf 66528305913909) (lf 84664811470868) (lf 66528305913909) (lf 66528305913909)) (node (lf 3162467) (lf 1107994367903711270) (lf 3162467) (lf 3162467)))) (node (node (node (lf 92919001391241) (lf 963859940119330832) (lf 9002956972751445442630) (lf 92919001391241)) (node (lf 7583703087) (lf 1144027563506122819) (lf 7583703087) (lf 7583703087)) (node (lf 51132995624981) (lf 693629112761401352) (lf 51132995624981) (lf 51132995624981)) (node (lf 114852675792889672121417788) (lf 9224065673668950442006) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1187857) (lf 1134996726765027356) (lf 1187857) (lf 1187857)) (node (lf 3825639465) (lf 6198817661073102192664) (lf 3825639465) (lf 3825639465)) (node (lf 8389369933) (lf 76973061865484) (lf 8389369933) (lf 8389369933)) (node (lf 3211543) (lf 9076897045045469675542) (lf 3211543) (lf 3211543))) (node (node (lf 10404224882845128286218) (lf 1144021519011135528) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 12819325103) (lf 6862999537914772619308) (lf 12819325103) (lf 12819325103)) (node (lf 16846282987) (lf 882783596853903374) (lf 16846282987) (lf 16846282987)) (node (lf 3506497) (lf 1098986069003108388) (lf 3506497) (lf 3506497))) (node (node (lf 57727112241189) (lf 837769590745808950) (lf 57727112241189) (lf 57727112241189)) (node (lf 44535120453641) (lf 3355738145) (lf 44535120453641) (lf 44535120453641)) (node (lf 9298276040563618513076) (lf 134148203511828) (lf 9298276040563618513076) (lf 9298276040563618513076)) (node (lf 3285391) (lf 1126030756914511910) (lf 3285391) (lf 3285391)))) (node (node (node (lf 10403029131) (lf 878296495538143256) (lf 15570141288) (lf 10403029131)) (node (lf 16174686353) (lf 1117010363385823299) (lf 16174686353) (lf 16174686353)) (node (lf 65426915254355) (lf 74770146443272) (lf 65426915254355) (lf 65426915254355)) (node (lf 140204578889919) (lf 1044917583901671446) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 115459056910483) (lf 878304192522305566) (lf 115459056910483) (lf 115459056910483)) (node (lf 1531963) (lf 7896017195049270280216) (lf 1531963) (lf 1531963)) (node (lf 761889) (lf 882782497342373900) (lf 761889) (lf 761889)) (node (lf 3490077) (lf 1044919782925025306) (lf 3490077) (lf 3490077))) (node (node (lf 8043618172539944263826) (lf 1080958479508570156) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 401441) (lf 8043600170231632674868) (lf 401441) (lf 401441)) (node (lf 62129856700463) (lf 7748524301755060109326) (lf 62129856700463) (lf 62129856700463)) (node (lf 3539273) (lf 115455969345572) (lf 3539273) (lf 3539273))) (node (node (lf 3959808045) (lf 900827140340645946) (lf 3959808045) (lf 3959808045)) (node (lf 59928820162629) (lf 13153894433) (lf 59928820162629) (lf 59928820162629)) (node (lf 140204310192311) (lf 127550328553492) (lf 140204310192311) (lf 140204310192311)) (node (lf 3277175) (lf 14093533234) (lf 3277175) (lf 3277175)))) (node (node (node (lf 95118293082253) (lf 954852741401444376) (lf 9076870056433054236754) (lf 95118293082253)) (node (lf 93089501971846011145191444) (lf 1144050655733727352) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 14430036119) (lf 1098953083654127624) (lf 14430036119) (lf 14430036119)) (node (lf 3252619) (lf 9002893895968383074326) (lf 3252619) (lf 3252619))) (node (node (lf 10256777044239291973655) (lf 1134996726899245086) (lf 10256777044239291973655) (lf 10256777044239291973655)) (node (lf 1548349) (lf 8043591149838238384156) (lf 1548349) (lf 1548349)) (node (lf 16443580645) (lf 137448349712396) (lf 16443580645) (lf 16443580645)) (node (lf 3227943) (lf 134150754304026) (lf 3227943) (lf 3227943))) (node (node (lf 1302559) (lf 963877534318641198) (lf 1302559) (lf 1302559)) (node (lf 1728707) (lf 639588115115261964) (lf 1728707) (lf 1728707)) (node (lf 111225898279995991730552880) (lf 9076870019049658892302) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (node (lf 3424599) (lf 107756703334438) (lf 3424599) (lf 3424599))) (node (node (lf 3288703013) (lf 954873083104755784) (lf 3288703013) (lf 3288703013)) (node (lf 131405532684431) (lf 639585916427550728) (lf 131405532684431) (lf 131405532684431)) (node (lf 136905708437688) (lf 14093533204) (lf 136905708437688) (lf 136905708437688)) (node (lf 3506557) (lf 1126027458379579442) (lf 3506557) (lf 3506557)))))) (node (node (node (node (node (lf 17314627594) (lf 3441023) (lf 1126035154961088562) (lf 17314627594)) (node (lf 59927477723173) (lf 1080973872671359048) (lf 59927477723173) (lf 59927477723173)) (node (lf 7583965263) (lf 8559928836122088685576) (lf 7583965263) (lf 7583965263)) (node (lf 69827377979483) (lf 16509747220) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 7526974222789667537028) (lf 981868287690825752) (lf 9224480049914646020200) (lf 7526974222789667537028)) (node (lf 134153036562613) (lf 6198790635077291409424) (lf 134153036562613) (lf 134153036562613)) (node (lf 5973401673) (lf 882780301003620360) (lf 5973401673) (lf 5973401673)) (node (lf 3326211) (lf 891795196839772182) (lf 3326211) (lf 3326211))) (node (node (lf 118209782161559) (lf 783718705078321192) (lf 118209782161559) (lf 118209782161559)) (node (lf 4094074925) (lf 9298113862040845713436) (lf 4094074925) (lf 4094074925)) (node (lf 66528037642281) (lf 675618010907705358) (lf 66528037642281) (lf 66528037642281)) (node (lf 3424553) (lf 9003056027753991962650) (lf 3424553) (lf 3424553))) (node (node (lf 10551816850933027127310) (lf 1135002774548742190) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 1459212463857246274) (lf 675618011645919246) (lf 1459212463857246274) (lf 1459212463857246274)) (node (lf 132507124957360) (lf 82466727706644) (lf 132507124957360) (lf 132507124957360)) (node (lf 3440987) (lf 130849266090022) (lf 3440987) (lf 3440987)))) (node (node (node (lf 40133852274697) (lf 774708755769425936) (lf 1107993268392394820) (lf 40133852274697)) (node (lf 131403519221903) (lf 1135019264605519939) (lf 131403519221903) (lf 131403519221903)) (node (lf 8929206034056162730178) (lf 1125974681820758024) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 9372081034555501134042) (lf 1126034055449444372) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 96216999387275) (lf 810737553593761820) (lf 96216999387275) (lf 96216999387275)) (node (lf 104465954168982) (lf 9297870661063897497616) (lf 104465954168982) (lf 104465954168982)) (node (lf 14698569883) (lf 9224416946743304585224) (lf 14698569883) (lf 14698569883)) (node (lf 3244303) (lf 9076743922658138800150) (lf 3244303) (lf 3244303))) (node (node (lf 10268885128) (lf 954855490918711336) (lf 10268885128) (lf 10268885128)) (node (lf 1564735) (lf 8043591150937750011934) (lf 1564735) (lf 1564735)) (node (lf 1117024664621449416) (lf 9076473702282449567758) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3326259) (lf 115454224252964) (lf 3326259) (lf 3326259))) (node (node (lf 160532187643941) (lf 1080962877555081268) (lf 160532187643941) (lf 160532187643941)) (node (lf 118211393167559) (lf 1107967979624341526) (lf 118211393167559) (lf 118211393167559)) (node (lf 139104933028083) (lf 1044919782924828692) (lf 139104933028083) (lf 139104933028083)) (node (lf 3342691) (lf 16375513126) (lf 3342691) (lf 3342691)))) (node (node (node (lf 900803498022609028) (lf 1134986279256612880) (lf 9003083073541012045894) (lf 900803498022609028)) (node (lf 7583703081) (lf 1080980471888609364) (lf 7583703081) (lf 7583703081)) (node (lf 64327135043605) (lf 74769341120520) (lf 64327135043605) (lf 64327135043605)) (node (lf 16980590780) (lf 10066624534) (lf 16980590780) (lf 16980590780))) (node (node (lf 82209907429036952849072136) (lf 878296495940796446) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 8120639513) (lf 7379409281792660979736) (lf 8120639513) (lf 8120639513)) (node (lf 2089179) (lf 84671790792716) (lf 2089179) (lf 2089179)) (node (lf 3408153) (lf 84669643391002) (lf 3408153) (lf 3408153))) (node (node (lf 102815008792731) (lf 878301994438541356) (lf 102815008792731) (lf 102815008792731)) (node (lf 17114325175) (lf 7896017206044386557996) (lf 17114325175) (lf 17114325175)) (node (lf 68727060930637) (lf 1107963581577871374) (lf 68727060930637) (lf 68727060930637)) (node (lf 3260741) (lf 1071965570347876388) (lf 3260741) (lf 3260741))) (node (node (lf 57727649128457) (lf 954870335600754742) (lf 57727649128457) (lf 57727649128457)) (node (lf 99135754527527676485877768) (lf 137447141048353) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 69827109511223) (lf 311316) (lf 69827109511223) (lf 69827109511223)) (node (lf 3457393) (lf 1044942872669356082) (lf 3457393) (lf 3457393)))) (node (node (node (lf 24740957921293) (lf 810731500307120152) (lf 15972810860) (lf 24740957921293)) (node (lf 168229171806259) (lf 1144031966183538774) (lf 168229171806259) (lf 168229171806259)) (node (lf 65426780905495) (lf 1044909887320277000) (lf 65426780905495) (lf 65426780905495)) (node (lf 17114783935) (lf 891795194289471510) (lf 17114783935) (lf 17114783935))) (node (node (lf 1243022086335823893) (lf 954852741804097566) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 3959840795) (lf 6715326497336932417564) (lf 3959840795) (lf 3959840795)) (node (lf 23757406274) (lf 107761535320076) (lf 23757406274) (lf 23757406274)) (node (lf 3473695) (lf 7305793443383040573466) (lf 3473695) (lf 3473695))) (node (node (lf 15944730714125) (lf 810743601377476654) (lf 15944730714125) (lf 15944730714125)) (node (lf 1564849) (lf 9297996782744185028662) (lf 1564849) (lf 1564849)) (node (lf 140203907735759) (lf 9530343438) (lf 140203907735759) (lf 140203907735759)) (node (lf 3457359) (lf 1071984262045827108) (lf 3457359) (lf 3457359))) (node (node (lf 7181017099) (lf 981886984287633466) (lf 7181017099) (lf 7181017099)) (node (lf 13758922892) (lf 14093918290) (lf 13758922892) (lf 13758922892)) (node (lf 2039929) (lf 891820483057057812) (lf 2039929) (lf 2039929)) (node (lf 3506553) (lf 16509747250) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 1597573) (lf 95668450910254) (lf 9224263857341322543172) (lf 1597573)) (node (lf 11812577420) (lf 1135017068199903304) (lf 11812577420) (lf 11812577420)) (node (lf 5436448785) (lf 675614712372822024) (lf 5436448785) (lf 5436448785)) (node (lf 69827243499579) (lf 1071972167417741332) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 25840603766799) (lf 1116976278525206552) (lf 25840603766799) (lf 25840603766799)) (node (lf 1499191) (lf 6862873421732043227152) (lf 1499191) (lf 1499191)) (node (lf 8120901717) (lf 8560181037701221892104) (lf 8120901717) (lf 8120901717)) (node (lf 3482023) (lf 9224263832052555104278) (lf 3482023) (lf 3482023))) (node (node (lf 963870386017198226) (lf 878300894658461736) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 8389107757) (lf 7379454321087469649950) (lf 8389107757) (lf 8389107757)) (node (lf 1621361844068098088) (lf 9529622542) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3162411) (lf 107756703236132) (lf 3162411) (lf 3162411))) (node (node (lf 105014032031887) (lf 900818892459933748) (lf 105014032031887) (lf 105014032031887)) (node (lf 125908377215173) (lf 9529729038) (lf 125908377215173) (lf 125908377215173)) (node (lf 16443662547) (lf 945838390622994452) (lf 16443662547) (lf 16443662547)) (node (lf 3375457) (lf 945863679390810150) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1188989886728896521) (lf 837759150552727568) (lf 115462009143366) (lf 1188989886728896521)) (node (lf 130853696299150) (lf 963883583041880142) (lf 130853696299150) (lf 130853696299150)) (node (lf 8929206034056095482002) (lf 7305586267904576503816) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 9298289549712696230074) (lf 693636809342795798) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 113811198713999) (lf 918823944650850332) (lf 113811198713999) (lf 113811198713999)) (node (lf 1107989974287310998) (lf 6420169582758764707864) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 6241869909) (lf 78074720927756) (lf 6241869909) (lf 6241869909)) (node (lf 3440913) (lf 9076843001849941131286) (lf 3440913) (lf 3440913))) (node (node (lf 1269787) (lf 1080956280485314600) (lf 1269787) (lf 1269787)) (node (lf 4228309039) (lf 6641602578033813061672) (lf 4228309039) (lf 4228309039)) (node (lf 1925227) (lf 78068681310222) (lf 1925227) (lf 1925227)) (node (lf 3391803) (lf 135247849472036) (lf 3391803) (lf 3391803))) (node (node (lf 161631296618535) (lf 1116999922052169780) (lf 161631296618535) (lf 161631296618535)) (node (lf 117661570228418) (lf 882790198017556506) (lf 117661570228418) (lf 117661570228418)) (node (lf 139104933028021) (lf 107756703219732) (lf 139104933028021) (lf 139104933028021)) (node (lf 3309929) (lf 1098993765584617510) (lf 3309929) (lf 3309929)))) (node (node (node (lf 1006739467) (lf 878287699444989976) (lf 9224480031222948347974) (lf 1006739467)) (node (lf 11879702673) (lf 1135023667417153620) (lf 11879702673) (lf 11879702673)) (node (lf 134704470319301) (lf 9127100424) (lf 134704470319301) (lf 134704470319301)) (node (lf 14093889002893577470062) (lf 1098960780235407382) (lf 14093889002893577470062) (lf 14093889002893577470062))) (node (node (lf 97316510998665) (lf 810737553727979550) (lf 97316510998665) (lf 97316510998665)) (node (lf 16711622839) (lf 6715371531134182948888) (lf 16711622839) (lf 16711622839)) (node (lf 1761439) (lf 76973061996556) (lf 1761439) (lf 1761439)) (node (lf 3522841) (lf 882790193923670042) (lf 3522841) (lf 3522841))) (node (node (lf 102814874558603) (lf 918828892922937388) (lf 102814874558603) (lf 102814874558603)) (node (lf 9371806279240076607646) (lf 9371756731943835041836) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 13429788193594314407980) (lf 1098956382189010958) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3211591) (lf 14093533220) (lf 3211591) (lf 3211591))) (node (node (lf 89464347826477860678565896) (lf 981891933365026870) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 128106595147913) (lf 130849265991713) (lf 128106595147913) (lf 128106595147913)) (node (lf 1684415537923153974) (lf 134148203528212) (lf 1684415537923153974) (lf 1684415537923153974)) (node (lf 3178869) (lf 13288128562) (lf 3178869) (lf 3178869)))) (node (node (node (lf 9887797121270329483274) (lf 837759151089598488) (lf 134156391448686) (lf 9887797121270329483274)) (node (lf 33538661834789) (lf 1117024657037197379) (lf 33538661834789) (lf 33538661834789)) (node (lf 14430134471) (lf 1125974681820905480) (lf 14430134471) (lf 14430134471)) (node (lf 1056889) (lf 82470620250134) (lf 1056889) (lf 1056889))) (node (node (lf 30238650343447) (lf 963877533244899358) (lf 30238650343447) (lf 30238650343447)) (node (lf 94905178124558541550665754) (lf 7895918118056491204636) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1876131) (lf 108861046964236) (lf 1876131) (lf 1876131)) (node (lf 3195173) (lf 7748524308352129875994) (lf 3195173) (lf 3195173))) (node (node (lf 85837127663781805736280076) (lf 900827139535339566) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 104466222612656) (lf 9298077849736501100602) (lf 104466222612656) (lf 104466222612656)) (node (lf 1144046262788374702) (lf 137448483930126) (lf 1144046262788374702) (lf 1144046262788374702)) (node (lf 3293523) (lf 134148204101668) (lf 3293523) (lf 3293523))) (node (node (lf 7181131787) (lf 1116994970222878778) (lf 7181131787) (lf 7181131787)) (node (lf 61028197523471) (lf 15972810785) (lf 61028197523471) (lf 61028197523471)) (node (lf 113643749955257345633878072) (lf 1098986069003108372) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (node (lf 3244411) (lf 1071972167417741362) (lf 3244411) (lf 3244411))))) (node (node (node (node (lf 1335443) (lf 734170311808974864) (lf 130855037943876) (lf 1335443)) (node (lf 3288719399) (lf 927853684363739212) (lf 3288719399) (lf 3288719399)) (node (lf 1728595) (lf 74770146295816) (lf 1728595) (lf 1728595)) (node (lf 140204713140467) (lf 127550597431316) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 43432789794827) (lf 1144003925751349272) (lf 43432789794827) (lf 43432789794827)) (node (lf 34638307680279) (lf 6198817656675055681552) (lf 34638307680279) (lf 34638307680279)) (node (lf 8120901657) (lf 9127690248) (lf 8120901657) (lf 8120901657)) (node (lf 3211529) (lf 130851950936086) (lf 3211529) (lf 3211529))) (node (node (lf 31337759301653) (lf 878304193193394216) (lf 31337759301653) (lf 31337759301653)) (node (lf 12685107357) (lf 6641602572536254922782) (lf 12685107357) (lf 12685107357)) (node (lf 132506789388489) (lf 5682272792713718054926) (lf 132506789388489) (lf 132506789388489)) (node (lf 3309867) (lf 127550328455204) (lf 3309867) (lf 3309867))) (node (node (lf 855771350710796430) (lf 927840490224205876) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 8412634141899923931268) (lf 8657354772) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 2007157) (lf 1098960780235292692) (lf 2007157) (lf 2007157)) (node (lf 3490145) (lf 1107993268392067110) (lf 3490145) (lf 3490145)))) (node (node (node (lf 110510650499205) (lf 918841536031588368) (lf 134153707094086) (lf 110510650499205)) (node (lf 3288719405) (lf 1135020366734786638) (lf 3288719405) (lf 3288719405)) (node (lf 48933972369429) (lf 9002686722688942260232) (lf 48933972369429) (lf 48933972369429)) (node (lf 114852675792889672658419804) (lf 693636813235109910) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 927837190414786698) (lf 981874339434151964) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 3825655849) (lf 7895909108658213191704) (lf 3825655849) (lf 3825655849)) (node (lf 6241820749) (lf 76968230027276) (lf 6241820749) (lf 6241820749)) (node (lf 3277077) (lf 9003083047152732979222) (lf 3277077) (lf 3277077))) (node (node (lf 50031738724379) (lf 1134999476013858856) (lf 50031738724379) (lf 50031738724379)) (node (lf 8523341871) (lf 7896026211044618059816) (lf 8523341871) (lf 8523341871)) (node (lf 8255299691) (lf 78072573624334) (lf 8255299691) (lf 8255299691)) (node (lf 3408193) (lf 945863679390810148) (lf 3408193) (lf 3408193))) (node (node (lf 26940786663461) (lf 1144013269854871604) (lf 26940786663461) (lf 26940786663461)) (node (lf 57729259987013) (lf 10335821850) (lf 57729259987013) (lf 57729259987013)) (node (lf 139104664461493) (lf 127550328438804) (lf 139104664461493) (lf 139104664461493)) (node (lf 3211631) (lf 135247849947174) (lf 3211631) (lf 3211631)))) (node (node (node (lf 122891) (lf 756694357796782104) (lf 134154512400466) (lf 122891)) (node (lf 16174686381) (lf 981902379597906006) (lf 16174686381) (lf 16174686381)) (node (lf 134154714497220) (lf 1098953083654012936) (lf 134154714497220) (lf 134154714497220)) (node (lf 14093889002893308969022) (lf 891795194289373206) (lf 14093889002893308969022) (lf 14093889002893308969022))) (node (node (lf 10403111059) (lf 819741998096760862) (lf 10403111059) (lf 10403111059)) (node (lf 12416524441) (lf 8855211858086892765208) (lf 12416524441) (lf 12416524441)) (node (lf 1144034166482518174) (lf 9395552268) (lf 1144034166482518174) (lf 1144034166482518174)) (node (lf 3375389) (lf 1125984577425555482) (lf 3375389) (lf 3375389))) (node (node (lf 120409073901723) (lf 954870334929666092) (lf 120409073901723) (lf 120409073901723)) (node (lf 499745) (lf 7379517383576880857140) (lf 499745) (lf 499745)) (node (lf 62129856929871) (lf 8781532962685419290638) (lf 62129856929871) (lf 62129856929871)) (node (lf 3424585) (lf 16375513124) (lf 3424585) (lf 3424585))) (node (node (lf 127555698294953) (lf 1135007172595253302) (lf 127555698294953) (lf 127555698294953)) (node (lf 127556839325832) (lf 135247849472033) (lf 127556839325832) (lf 127556839325832)) (node (lf 140204444672215) (lf 108856349179924) (lf 140204444672215) (lf 140204444672215)) (node (lf 3342709) (lf 1098987168514752562) (lf 3342709) (lf 3342709)))) (node (node (node (lf 112709673787531) (lf 918823944382414872) (lf 137455329034356) (lf 112709673787531)) (node (lf 64324987412517) (lf 1144046255204073539) (lf 64324987412517) (lf 64324987412517)) (node (lf 118211661586583) (lf 945830694041829384) (lf 118211661586583) (lf 118211661586583)) (node (lf 3195139) (lf 7305793441184017317910) (lf 3195139) (lf 3195139))) (node (node (lf 1252030385236410391) (lf 1080950779504255006) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 137451705696443) (lf 6641584557038233780252) (lf 137451705696443) (lf 137451705696443)) (node (lf 1990851) (lf 9396125708) (lf 1990851) (lf 1990851)) (node (lf 3326245) (lf 127553684439066) (lf 3326245) (lf 3326245))) (node (node (lf 12617752730) (lf 954858789453594670) (lf 12617752730) (lf 12617752730)) (node (lf 680003) (lf 9127075848) (lf 680003) (lf 680003)) (node (lf 1974385) (lf 1071934784022609934) (lf 1974385) (lf 1974385)) (node (lf 3424597) (lf 1108016358136594468) (lf 3424597) (lf 3424597))) (node (node (lf 1342130966965354506) (lf 918844286085726280) (lf 1342130966965354506) (lf 1342130966965354506)) (node (lf 12322920481182758518798) (lf 630578721870413832) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 136905641238713) (lf 1044943972181000212) (lf 136905641238713) (lf 136905641238713)) (node (lf 3416479) (lf 1071984262045827122) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 13221568645) (lf 734173610343907344) (lf 945863681135755332) (lf 13221568645)) (node (lf 7449468967) (lf 981896879892283468) (lf 7449468967) (lf 7449468967)) (node (lf 1522266157846519874) (lf 945830694041583624) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 139105067163867) (lf 134148204101652) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 9961593097067841052682) (lf 878288799225069596) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 65424633159703) (lf 6862900443329807499280) (lf 65424633159703) (lf 65424633159703)) (node (lf 1558312547454246994) (lf 137448081276936) (lf 1558312547454246994) (lf 1558312547454246994)) (node (lf 3178765) (lf 8560235088593331830806) (lf 3178765) (lf 3178765))) (node (node (lf 84628054252200188107210772) (lf 918826693899681832) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 16980091061) (lf 6862999530218191224862) (lf 16980091061) (lf 16980091061)) (node (lf 136905372803273) (lf 7231799294908138962958) (lf 136905372803273) (lf 136905372803273)) (node (lf 3195187) (lf 135247849373732) (lf 3195187) (lf 3195187))) (node (node (lf 270353) (lf 963869287243235380) (lf 270353) (lf 270353)) (node (lf 47834058006599) (lf 135248588226580) (lf 47834058006599) (lf 47834058006599)) (node (lf 68727329169461) (lf 882790193923571732) (lf 68727329169461) (lf 68727329169461)) (node (lf 3195235) (lf 14093533222) (lf 3195235) (lf 3195235)))) (node (node (node (lf 110511187435657) (lf 963877532305375248) (lf 9076743949046417866822) (lf 110511187435657)) (node (lf 3288703017) (lf 963886879429279828) (lf 3288703017) (lf 3288703017)) (node (lf 64327135158341) (lf 7231817306008113594376) (lf 64327135158341) (lf 64327135158341)) (node (lf 114852675792886373586534460) (lf 82465922514966) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 9346855575561) (lf 1134992876326379548) (lf 9346855575561) (lf 9346855575561)) (node (lf 3825639449) (lf 6346391613663047041048) (lf 3825639449) (lf 3825639449)) (node (lf 6241755165) (lf 1098955282677137420) (lf 6241755165) (lf 6241755165)) (node (lf 3277079) (lf 9224480004834669281302) (lf 3277079) (lf 3277079))) (node (node (lf 10404368998033204142090) (lf 783720904101576748) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 12819325087) (lf 7379508371979579588652) (lf 12819325087) (lf 12819325087)) (node (lf 62129722712141) (lf 9529769998) (lf 62129722712141) (lf 62129722712141)) (node (lf 3522881) (lf 13288128548) (lf 3522881) (lf 3522881))) (node (node (lf 57727649128487) (lf 900819991971561526) (lf 57727649128487) (lf 57727649128487)) (node (lf 57730333745223) (lf 108856349065249) (lf 57730333745223) (lf 57730333745223)) (node (lf 9150688575524852891828) (lf 135247849357332) (lf 9150688575524852891828) (lf 9150688575524852891828)) (node (lf 3309935) (lf 1108019656671526950) (lf 3309935) (lf 3309935)))) (node (node (node (lf 10403045515) (lf 783715955561054232) (lf 130857453863016) (lf 10403045515)) (node (lf 32439284441139) (lf 1117010368419266646) (lf 32439284441139) (lf 32439284441139)) (node (lf 48934106488855) (lf 882780298319020040) (lf 48934106488855) (lf 48934106488855)) (node (lf 17114816751) (lf 1071939182068547606) (lf 17114816751) (lf 17114816751))) (node (node (lf 29139004497941) (lf 900809546275553310) (lf 29139004497941) (lf 29139004497941)) (node (lf 4094124083) (lf 6198817663272125448220) (lf 4094124083) (lf 4094124083)) (node (lf 729121) (lf 9395650572) (lf 729121) (lf 729121)) (node (lf 3522845) (lf 84669643505690) (lf 3522845) (lf 3522845))) (node (node (lf 8043618172539944263818) (lf 1116987276527599660) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1056817) (lf 8043618184630142189620) (lf 1056817) (lf 1056817)) (node (lf 69826438094895) (lf 8781541969884674048014) (lf 69826438094895) (lf 69826438094895)) (node (lf 3457357) (lf 1071972167417741348) (lf 3457357) (lf 3457357))) (node (node (lf 3154485259) (lf 927843788759089210) (lf 3154485259) (lf 3154485259)) (node (lf 59929625468997) (lf 107759387836449) (lf 59929625468997) (lf 59929625468997)) (node (lf 1144050661371822294) (lf 7248166932) (lf 1144050661371822294) (lf 1144050661371822294)) (node (lf 3309943) (lf 15570108466) (lf 3309943) (lf 3309943)))) (node (node (node (lf 112710479126669) (lf 963859940656201752) (lf 9076897078030818508882) (lf 112710479126669)) (node (lf 93091568025198314593337364) (lf 1144050653250650179) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16577650839) (lf 1107960283043086344) (lf 16577650839) (lf 16577650839)) (node (lf 3260675) (lf 9224254824853300346902) (lf 3260675) (lf 3260675))) (node (node (lf 1252047979033116695) (lf 1134993975838007326) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 4094124085) (lf 6863008536317934354460) (lf 4094124085) (lf 4094124085)) (node (lf 15638241477) (lf 1044912086612508684) (lf 15638241477) (lf 15638241477)) (node (lf 3260711) (lf 135250265948186) (lf 3260711) (lf 3260711))) (node (node (lf 17044242358287) (lf 981880387217866798) (lf 17044242358287) (lf 17044242358287)) (node (lf 1613893) (lf 76968230133772) (lf 1613893) (lf 1613893)) (node (lf 111225898279994892218925104) (lf 9224443971639603740686) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (node (lf 3473751) (lf 108856349179942) (lf 3473751) (lf 3473751))) (node (node (lf 4094009381) (lf 954873085252239432) (lf 4094009381) (lf 4094009381)) (node (lf 16040714383) (lf 639585917232857096) (lf 16040714383) (lf 16040714383)) (node (lf 136905708339384) (lf 15570108436) (lf 136905708339384) (lf 136905708339384)) (node (lf 3539325) (lf 134148204101682) (lf 3539325) (lf 3539325)))))) (node (node (node (node (node (lf 1138821) (lf 3473791) (lf 108864805060676) (lf 1138821)) (node (lf 59926403915789) (lf 1080973869248479299) (lf 59926403915789) (lf 59926403915789)) (node (lf 5436465169) (lf 8781289765007005958152) (lf 5436465169) (lf 5436465169)) (node (lf 69827377979451) (lf 16778215444) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 7527046280383705464964) (lf 1080953530968047640) (lf 1126035154961088620) (lf 7527046280383705464964)) (node (lf 16376070325) (lf 6346364587667236257808) (lf 16376070325) (lf 16376070325)) (node (lf 8120901719) (lf 9002893888271801679880) (lf 8120901719) (lf 8120901719)) (node (lf 3350935) (lf 8781541974282720559126) (lf 3350935) (lf 3350935))) (node (node (lf 100615985488019) (lf 783718698635870248) (lf 100615985488019) (lf 100615985488019)) (node (lf 4094074909) (lf 6420223629252828135454) (lf 4094074909) (lf 4094074909)) (node (lf 62129453998121) (lf 78067875872782) (lf 62129453998121) (lf 62129453998121)) (node (lf 3457321) (lf 1107970178648211482) (lf 3457321) (lf 3457321))) (node (node (lf 10551816850933027094542) (lf 1144009973803499566) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 117111747322053) (lf 78073982910478) (lf 117111747322053) (lf 117111747322053)) (node (lf 16175136944) (lf 882787994900283412) (lf 16175136944) (lf 16175136944)) (node (lf 3490139) (lf 134148203626534) (lf 3490139) (lf 3490139)))) (node (node (node (lf 40134926016521) (lf 783715955024183312) (lf 1126007667170312260) (lf 40134926016521)) (node (lf 131404458745999) (lf 1144026466477916236) (lf 131404458745999) (lf 131404458745999)) (node (lf 8043744303020015894674) (lf 675614713312362504) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 9372081034555501134010) (lf 1126035154961088532) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 113809185431691) (lf 819744752848519196) (lf 113809185431691) (lf 113809185431691)) (node (lf 135252682408119) (lf 6641602564839673528336) (lf 135252682408119) (lf 135252682408119)) (node (lf 16846119067) (lf 9224470989938833129480) (lf 16846119067) (lf 16846119067)) (node (lf 3260687) (lf 9224317875248083648534) (lf 3260687) (lf 3260687))) (node (node (lf 12349284502) (lf 954870334661230632) (lf 12349284502) (lf 12349284502)) (node (lf 4228341815) (lf 6863008537417445982238) (lf 4228341815) (lf 4228341815)) (node (lf 1117024664621449384) (lf 84671925010446) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3391797) (lf 127550328553508) (lf 3391797) (lf 3391797))) (node (node (lf 160532187676709) (lf 1080962874132160564) (lf 160532187676709) (lf 160532187676709)) (node (lf 963883583378350274) (lf 1107967980363235350) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 139104664576181) (lf 84669643309076) (lf 139104664576181) (lf 139104664576181)) (node (lf 3178857) (lf 16509747238) (lf 3178857) (lf 3178857)))) (node (node (node (lf 900812294115631236) (lf 1144003925214478352) (lf 9076870049835984470086) (lf 900812294115631236)) (node (lf 7583703057) (lf 1117009266760155220) (lf 7583703057) (lf 7583703057)) (node (lf 102762089264516544363790356) (lf 74770146426888) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16980541628) (lf 945838390623109142) (lf 16980541628) (lf 16980541628))) (node (node (lf 82209907429036952849055752) (lf 783715955963707422) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 12416639157) (lf 7600770210677578252312) (lf 12416639157) (lf 12416639157)) (node (lf 1794207) (lf 9224065668171392303116) (lf 1794207) (lf 1794207)) (node (lf 3424537) (lf 1071941381091786778) (lf 3424537) (lf 3424537))) (node (node (lf 120407194837147) (lf 837764099630121004) (lf 120407194837147) (lf 120407194837147)) (node (lf 12819226783) (lf 8043591158634331406380) (lf 12819226783) (lf 12819226783)) (node (lf 68727060930605) (lf 9529868302) (lf 68727060930605) (lf 68727060930605)) (node (lf 3293509) (lf 1098987168514752548) (lf 3293509) (lf 3293509))) (node (node (lf 89462576903014139050622984) (lf 963870386754863158) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 99135754527527676485861384) (lf 108856349081633) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 66528440148023) (lf 115454224154644) (lf 66528440148023) (lf 66528440148023)) (node (lf 3482023) (lf 107759387836466) (lf 3482023) (lf 3482023)))) (node (node (node (lf 42333143965709) (lf 878300893584719896) (lf 16375513196) (lf 42333143965709)) (node (lf 1482805) (lf 1135026963804553306) (lf 1482805) (lf 1482805)) (node (lf 12617969311018801217558) (lf 1071931485487153160) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 1148555360443678910) (lf 10066739222) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 1243039680132481045) (lf 954870333990141982) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 8254873651) (lf 6862900449926877265948) (lf 8254873651) (lf 8254873651)) (node (lf 1925349) (lf 882782500026875916) (lf 1925349) (lf 1925349)) (node (lf 3490079) (lf 107762474844186) (lf 3490079) (lf 3490079))) (node (node (lf 51129237069845) (lf 819750800632234030) (lf 51129237069845) (lf 51129237069845)) (node (lf 1548473) (lf 9371783759039157452854) (lf 1548473) (lf 1548473)) (node (lf 140203907735727) (lf 130851414065166) (lf 140203907735727) (lf 140203907735727)) (node (lf 3162451) (lf 1108013059601661988) (lf 3162451) (lf 3162451))) (node (node (lf 3959808011) (lf 981891933633462330) (lf 3959808011) (lf 3959808011)) (node (lf 1679500) (lf 15570108449) (lf 1679500) (lf 1679500)) (node (lf 66528440393833) (lf 13153894420) (lf 66528440393833) (lf 66528440393833)) (node (lf 3539321) (lf 16778215474) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 1204363) (lf 98966985793588) (lf 115461874925636) (lf 1204363)) (node (lf 103365905588364) (lf 1135017065582231619) (lf 103365905588364) (lf 103365905588364)) (node (lf 7583965257) (lf 693629111150739464) (lf 7583965257) (lf 7583965257)) (node (lf 13946306041455445884986) (lf 1098993765584617492) (lf 13946306041455445884986) (lf 13946306041455445884986))) (node (node (lf 43432789811215) (lf 1134996726496591896) (lf 43432789811215) (lf 43432789811215)) (node (lf 31339772796967) (lf 7600743184681767469072) (lf 31339772796967) (lf 31339772796967)) (node (lf 5973385241) (lf 9224263824355973709832) (lf 5973385241) (lf 5973385241)) (node (lf 3514795) (lf 115458787917846) (lf 3514795) (lf 3514795))) (node (node (lf 963870386419851410) (lf 819747502097350696) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 8389107741) (lf 7600815249972386922526) (lf 8389107741) (lf 8389107741)) (node (lf 1621357445551554600) (lf 1071934784021889038) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3195179) (lf 108856349081636) (lf 3195179) (lf 3195179))) (node (node (lf 10671579279) (lf 900827139937992756) (lf 10671579279) (lf 10671579279)) (node (lf 117111747289221) (lf 9530515470) (lf 117111747289221) (lf 117111747289221)) (node (lf 16846348531) (lf 1044917583901540372) (lf 16846348531) (lf 16846348531)) (node (lf 3408225) (lf 107759387836454) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1188989886728962057) (lf 900809545336029200) (lf 127556637229126) (lf 1188989886728962057)) (node (lf 1071961176731410574) (lf 981897979403911246) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 1744981) (lf 82472499068936) (lf 1744981) (lf 1744981)) (node (lf 9372076526007534436538) (lf 7305604289999667413014) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 113811198828687) (lf 927831143905607708) (lf 113811198828687) (lf 113811198828687)) (node (lf 135252682399894) (lf 6715317487938654404632) (lf 135252682399894) (lf 135252682399894)) (node (lf 6241869901) (lf 639588120148426764) (lf 6241869901) (lf 6241869901)) (node (lf 3457297) (lf 9224416954439885979670) (lf 3457297) (lf 3457297))) (node (node (lf 32437673631771) (lf 1080956277062393896) (lf 32437673631771) (lf 32437673631771)) (node (lf 4228309023) (lf 7527082322370501181480) (lf 4228309023) (lf 4228309023)) (node (lf 7449976939) (lf 9529753614) (lf 7449976939) (lf 7449976939)) (node (lf 3522875) (lf 137447141163044) (lf 3522875) (lf 3522875))) (node (node (lf 161631833489447) (lf 1135006073083625524) (lf 161631833489447) (lf 161631833489447)) (node (lf 1646665) (lf 891797393312587802) (lf 1646665) (lf 1646665)) (node (lf 136905641205973) (lf 108856349065236) (lf 136905641205973) (lf 136905641205973)) (node (lf 3342697) (lf 1108000964973576230) (lf 3342697) (lf 3342697)))) (node (node (node (lf 1812045835) (lf 734173610880778264) (lf 127557442535506) (lf 1812045835)) (node (lf 16174686383) (lf 1144030864524427348) (lf 16174686383) (lf 16174686383)) (node (lf 134154714497220) (lf 945830694041714696) (lf 134154714497220) (lf 134154714497220)) (node (lf 115457138711704186634747966) (lf 1107967979624366102) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 96766755192972) (lf 810734798842003486) (lf 96766755192972) (lf 96766755192972)) (node (lf 12416622761) (lf 7895963151853741735960) (lf 12416622761) (lf 12416622761)) (node (lf 2089167) (lf 1071933684510392332) (lf 2089167) (lf 2089167)) (node (lf 3195163) (lf 10335076378) (lf 3195163) (lf 3195163))) (node (node (lf 120407060603019) (lf 918841537910636588) (lf 120407060603019) (lf 120407060603019)) (node (lf 516145) (lf 8855256905078282829868) (lf 516145) (lf 516145)) (node (lf 13429734148749316948012) (lf 1107963581577969678) (lf 13429734148749316948012) (lf 13429734148749316948012)) (node (lf 3260743) (lf 15570108452) (lf 3260743) (lf 3260743))) (node (node (lf 128104984289417) (lf 1080963977066709046) (lf 128104984289417) (lf 128104984289417)) (node (lf 128106595131529) (lf 108856349179937) (lf 128106595131529) (lf 128106595131529)) (node (lf 1684412239320891446) (lf 135247849373716) (lf 1684412239320891446) (lf 1684412239320891446)) (node (lf 3228021) (lf 945864778902454322) (lf 3228021) (lf 3228021)))) (node (node (node (lf 9887797121271134789642) (lf 837753098071392280) (lf 135255903092846) (lf 9887797121271134789642)) (node (lf 33538661834773) (lf 1135039058432458864) (lf 33538661834773) (lf 33538661834773)) (node (lf 16577650899) (lf 882780298319118344) (lf 16577650899) (lf 16577650899)) (node (lf 1056881) (lf 1071939182068645910) (lf 1056881) (lf 1056881))) (node (node (lf 47830836387863) (lf 981874339568369694) (lf 47830836387863) (lf 47830836387863)) (node (lf 138001394393243) (lf 8855148809891132719132) (lf 138001394393243) (lf 138001394393243)) (node (lf 1990891) (lf 891789699281633292) (lf 1990891) (lf 1990891)) (node (lf 3227941) (lf 8560181047596826542106) (lf 3227941) (lf 3227941))) (node (node (lf 85837127663781805736230924) (lf 918829992434565166) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1597507) (lf 9298113888429124780108) (lf 1597507) (lf 1597507)) (node (lf 1080995317913600174) (lf 8781596013080202592270) (lf 1080995317913600174) (lf 1080995317913600174)) (node (lf 3342675) (lf 135247849947172) (lf 3342675) (lf 3342675))) (node (node (lf 1342104577880981514) (lf 1135009371618508858) (lf 1342104577880981514) (lf 1342104577880981514)) (node (lf 1504262754050629702) (lf 130849266565153) (lf 1504262754050629702) (lf 1504262754050629702)) (node (lf 136905775554793) (lf 1107993268392067092) (lf 136905775554793) (lf 136905775554793)) (node (lf 3277179) (lf 1098993765584617522) (lf 3277179) (lf 3277179))))) (node (node (node (node (lf 1597587) (lf 684626312694005776) (lf 134153572876356) (lf 1597587)) (node (lf 3288719375) (lf 954875282128011340) (lf 3288719375) (lf 3288719375)) (node (lf 50033618231379) (lf 882780298318872584) (lf 50033618231379) (lf 50033618231379)) (node (lf 140204713140459) (lf 1099005860212703252) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 43433863536651) (lf 1143997876692082712) (lf 43433863536651) (lf 43433863536651)) (node (lf 30239992635415) (lf 6346391609265000529936) (lf 30239992635415) (lf 30239992635415)) (node (lf 1794139) (lf 130851011411976) (lf 1794139) (lf 1794139)) (node (lf 3260681) (lf 134150485868566) (lf 3260681) (lf 3260681))) (node (node (lf 48929945346069) (lf 900812295390167080) (lf 48929945346069) (lf 48929945346069)) (node (lf 16980091067) (lf 6641611579735509680158) (lf 16980091067) (lf 16980091067)) (node (lf 136904835899593) (lf 675618011847245838) (lf 136904835899593) (lf 136904835899593)) (node (lf 3326251) (lf 7248068644) (lf 3326251) (lf 3326251))) (node (node (lf 270367) (lf 927840484519862324) (lf 270367) (lf 270367)) (node (lf 8412670170696942895236) (lf 107756703195156) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 68727597867093) (lf 1107967979624251412) (lf 68727597867093) (lf 68727597867093)) (node (lf 3514795) (lf 13288128550) (lf 3514795) (lf 3514795)))) (node (node (node (lf 92919001325701) (lf 927831143100301328) (lf 135253218738246) (lf 92919001325701)) (node (lf 3288719401) (lf 1135020364117164099) (lf 3288719401) (lf 3288719401)) (node (lf 51132995625029) (lf 9076473698983914684424) (lf 51132995625029) (lf 51132995625029)) (node (lf 114852675792889672658419772) (lf 8781343815899115896854) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 927837191354318991) (lf 981891931620196380) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 3825655833) (lf 8855139800492854706200) (lf 3825655833) (lf 3825655833)) (node (lf 8389369941) (lf 891789696731086860) (lf 8389369941) (lf 8389369941)) (node (lf 3293461) (lf 9076870023447705403414) (lf 3293461) (lf 3293461))) (node (node (lf 50031738740763) (lf 1134999473396146216) (lf 50031738740763) (lf 50031738740763)) (node (lf 8523341855) (lf 7600842279266732589100) (lf 8523341855) (lf 8523341855)) (node (lf 909419) (lf 1071934784022020110) (lf 909419) (lf 909419)) (node (lf 3440961) (lf 1044942872669356068) (lf 3440961) (lf 3440961))) (node (node (lf 31338833174565) (lf 1144021519816441908) (lf 31338833174565) (lf 31338833174565)) (node (lf 40136939708425) (lf 2550431777) (lf 40136939708425) (lf 40136939708425)) (node (lf 139104664330421) (lf 7248052244) (lf 139104664330421) (lf 139104664330421)) (node (lf 3244399) (lf 1099009158747635750) (lf 3244399) (lf 3244399)))) (node (node (node (lf 221195) (lf 756688304778575896) (lf 135254024044626) (lf 221195)) (node (lf 11879653521) (lf 1080981569252753494) (lf 11879653521) (lf 11879653521)) (node (lf 16376307908) (lf 1107960283042971656) (lf 16376307908) (lf 16376307908)) (node (lf 140204578889967) (lf 10066640918) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 14161207443) (lf 837759151492251678) (lf 14161207443) (lf 14161207443)) (node (lf 16711622825) (lf 7600842268271616311320) (lf 16711622825) (lf 16711622825)) (node (lf 761937) (lf 76973062012940) (lf 761937) (lf 761937)) (node (lf 3391773) (lf 891797393312727066) (lf 3391773) (lf 3391773))) (node (node (lf 6862900449933387776138) (lf 963864889196724268) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 466993) (lf 7822239241346715402292) (lf 466993) (lf 466993)) (node (lf 69826572574799) (lf 9224254820455253835790) (lf 69826572574799) (lf 69826572574799)) (node (lf 3457353) (lf 16509747236) (lf 3457353) (lf 3457353))) (node (node (lf 127555161366664) (lf 1144014371850010678) (lf 127555161366664) (lf 127555161366664)) (node (lf 127556839309448) (lf 891820483057057825) (lf 127556839309448) (lf 127556839309448)) (node (lf 140204444672183) (lf 409620) (lf 140204444672183) (lf 140204444672183)) (node (lf 3211639) (lf 1107994367903711282) (lf 3211639) (lf 3211639)))) (node (node (node (lf 86321394720901) (lf 918841536568459288) (lf 137455463252086) (lf 86321394720901)) (node (lf 64324987412501) (lf 1135043456478969976) (lf 64324987412501) (lf 64324987412501)) (node (lf 135804116164759) (lf 1044909887320375304) (lf 135804116164759) (lf 135804116164759)) (node (lf 3219847) (lf 107762206408726) (lf 3219847) (lf 3219847))) (node (node (lf 1252047977422454807) (lf 1116982328389730334) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 137451571470490) (lf 6641602571436743295004) (lf 137451571470490) (lf 137451571470490)) (node (lf 1990819) (lf 134149814779916) (lf 1990819) (lf 1990819)) (node (lf 3162407) (lf 10335649818) (lf 3162407) (lf 3162407))) (node (node (lf 103364630364300) (lf 954870335063883822) (lf 103364630364300) (lf 103364630364300)) (node (lf 1614019) (lf 9127862280) (lf 1614019) (lf 1614019)) (node (lf 62129856946281) (lf 1125977980356362254) (lf 62129856946281) (lf 62129856946281)) (node (lf 3473749) (lf 1126030756914511908) (lf 3473749) (lf 3473749))) (node (node (lf 1342130966965370890) (lf 918844288233209928) (lf 1342130966965370890) (lf 1342130966965370890)) (node (lf 16040714439) (lf 5534662808028219293704) (lf 16040714439) (lf 16040714439)) (node (lf 136905708437736) (lf 1098987168514752532) (lf 136905708437736) (lf 136905708437736)) (node (lf 3441021) (lf 1099005860212703282) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 13221601413) (lf 878288798419763216) (lf 9002956971651933814852) (lf 13221601413)) (node (lf 7449468943) (lf 981896882039767116) (lf 7449468943) (lf 7449468943)) (node (lf 120410953392339) (lf 1044909887320129544) (lf 120410953392339) (lf 120410953392339)) (node (lf 139105067032763) (lf 1099009158747635732) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 9961593105863934074890) (lf 756694358065217564) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 93696104730989123407757334) (lf 7822131135164449013776) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12765696388745191374874) (lf 8781695088973470040072) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 3293453) (lf 945838392368316438) (lf 3293453) (lf 3293453))) (node (node (lf 84628054252200188107210760) (lf 918826688061136936) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12684992669) (lf 7379508364282998194206) (lf 12684992669) (lf 12684992669)) (node (lf 136905372803241) (lf 82472901722126) (lf 136905372803241) (lf 136905372803241)) (node (lf 3227955) (lf 107756703334436) (lf 3227955) (lf 3227955))) (node (node (lf 29140078370853) (lf 963877534721294388) (lf 29140078370853) (lf 29140078370853)) (node (lf 1468216364308684866) (lf 82465788272662) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 1675407239156768820) (lf 891797393312530452) (lf 1675407239156768820) (lf 1675407239156768820)) (node (lf 3228003) (lf 15570108454) (lf 3228003) (lf 3228003)))) (node (node (node (lf 110512261177481) (lf 1080953530431176720) (lf 9003056051943247773766) (lf 110512261177481)) (node (lf 3288702993) (lf 963886881576763476) (lf 3288702993) (lf 3288702993)) (node (lf 46734814781461) (lf 84671522357256) (lf 46734814781461) (lf 46734814781461)) (node (lf 139105067245757) (lf 82466727821334) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 82208726765350394861289480) (lf 1144003926019784732) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 8120639541) (lf 6420178589958019465240) (lf 8120639541) (lf 8120639541)) (node (lf 8389369885) (lf 1125976880844013580) (lf 8389369885) (lf 8389369885)) (node (lf 3293463) (lf 891797393312612378) (lf 3293463) (lf 3293463))) (node (node (lf 10404369013426501148682) (lf 810742501865848876) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 17114325179) (lf 7527082324569524437036) (lf 17114325179) (lf 17114325179)) (node (lf 68726792478797) (lf 1044913185855160334) (lf 68726792478797) (lf 68726792478797)) (node (lf 3547567) (lf 945864778902454308) (lf 3547567) (lf 3547567))) (node (node (lf 57727112241161) (lf 918834390481076278) (lf 57727112241161) (lf 57727112241161)) (node (lf 57729259986953) (lf 294945) (lf 57729259986953) (lf 57729259986953)) (node (lf 9298262528114529304756) (lf 137447141048340) (lf 9298262528114529304756) (lf 9298262528114529304756)) (node (lf 3342703) (lf 1126035154961088550) (lf 3342703) (lf 3342703)))) (node (node (node (lf 1155085) (lf 783709902542848024) (lf 134155988795496) (lf 1155085)) (node (lf 1378133375436881971) (lf 1135024764781297750) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 65426781003847) (lf 891787497707978760) (lf 65426781003847) (lf 65426781003847)) (node (lf 17114816703) (lf 1098960780235423766) (lf 17114816703) (lf 17114816703))) (node (node (lf 46731190542357) (lf 900827138461597726) (lf 46731190542357) (lf 46731190542357)) (node (lf 4094124059) (lf 6346391615862070296604) (lf 4094124059) (lf 4094124059)) (node (lf 663585) (lf 76973062111244) (lf 663585) (lf 663585)) (node (lf 3359007) (lf 1098962979258777626) (lf 3359007) (lf 3359007))) (node (node (lf 8043618171440365453450) (lf 1135001675037114412) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 96718788214909369626001440) (lf 7822320306140008218676) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 13503521126143666798638) (lf 9224263827654508593166) (lf 13503521126143666798638) (lf 13503521126143666798638)) (node (lf 3359055) (lf 1098993765584617508) (lf 3359055) (lf 3359055))) (node (node (lf 7181033517) (lf 954865386523361338) (lf 7181033517) (lf 7181033517)) (node (lf 59928551661581) (lf 13288128545) (lf 59928551661581) (lf 59928551661581)) (node (lf 1144050661371822262) (lf 130849266090004) (lf 1144050661371822262) (lf 1144050661371822262)) (node (lf 3424633) (lf 884786) (lf 3424633) (lf 3424633)))) (node (node (node (lf 112711552868493) (lf 963853888912908312) (lf 1099005860212736104) (lf 112711552868493)) (node (lf 93091568025198314593222676) (lf 1144052854756982908) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 135804116066455) (lf 1125974681821003784) (lf 135804116066455) (lf 135804116066455)) (node (lf 3285391) (lf 108861718052886) (lf 3285391) (lf 3285391))) (node (node (lf 100615582834835) (lf 1144003926154002462) (lf 100615582834835) (lf 100615582834835)) (node (lf 4094124077) (lf 7896026204447548293148) (lf 4094124077) (lf 4094124077)) (node (lf 16443547845) (lf 1071933684510982156) (lf 16443547845) (lf 16443547845)) (node (lf 3309863) (lf 137449289236506) (lf 3309863) (lf 3309863))) (node (node (lf 34636696870935) (lf 1080959579020197934) (lf 34636696870935) (lf 34636696870935)) (node (lf 46734412161093) (lf 891789696731193356) (lf 46734412161093) (lf 46734412161093)) (node (lf 132507192074417) (lf 693636807732150292) (lf 132507192074417) (lf 132507192074417)) (node (lf 3490135) (lf 409638) (lf 3490135) (lf 3490135))) (node (node (lf 3020201997) (lf 963880282359513160) (lf 3020201997) (lf 3020201997)) (node (lf 130855776862350) (lf 7231763262812585050120) (lf 130855776862350) (lf 130855776862350)) (node (lf 136905574121656) (lf 884756) (lf 136905574121656) (lf 136905574121656)) (node (lf 3359103) (lf 1099009158747635762) (lf 3359103) (lf 3359103)))))) (node (node (node (node (node (lf 1204357) (lf 3506559) (lf 891820485607211076) (lf 1204357)) (node (lf 103365905588364) (lf 1117002669690388552) (lf 103365905588364) (lf 103365905588364)) (node (lf 5436448841) (lf 9002650693891923230728) (lf 5436448841) (lf 5436448841)) (node (lf 68727731871803) (lf 1044950569250865172) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 7527046286980775231620) (lf 1080947480969371672) (lf 9224480056511715786868) (lf 7527046286980775231620)) (node (lf 16376103093) (lf 6420151563962208682000) (lf 16376103093) (lf 16376103093)) (node (lf 5973401625) (lf 9224254817156718952456) (lf 5973401625) (lf 5973401625)) (node (lf 3416479) (lf 9002902903167637831702) (lf 3416479) (lf 3416479))) (node (node (lf 819742003801809042) (lf 810740302842593320) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 8389107765) (lf 6715371534432717832222) (lf 8389107765) (lf 8389107765)) (node (lf 66527500509225) (lf 78068681179150) (lf 66527500509225) (lf 66527500509225)) (node (lf 3506473) (lf 9224480007033692536858) (lf 3506473) (lf 3506473))) (node (node (lf 87421577519247) (lf 819754099167117364) (lf 87421577519247) (lf 87421577519247)) (node (lf 125907840344261) (lf 78073982926862) (lf 125907840344261) (lf 125907840344261)) (node (lf 16577896691) (lf 891795194289242132) (lf 16577896691) (lf 16577896691)) (node (lf 3539291) (lf 135247849472038) (lf 3539291) (lf 3539291)))) (node (node (node (lf 40134926082057) (lf 810737552788455440) (lf 9003083072441500418116) (lf 40134926082057)) (node (lf 104465417232526) (lf 954876381639639118) (lf 104465417232526) (lf 104465417232526)) (node (lf 8929188018558074372242) (lf 675614713446580232) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 9372081034555501002938) (lf 693636808403271702) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 96217938927759) (lf 837759151358033948) (lf 96217938927759) (lf 96217938927759)) (node (lf 1107989974287310998) (lf 5829873772398985314328) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 138003407855771) (lf 9224479997138087886856) (lf 138003407855771) (lf 138003407855771)) (node (lf 3293455) (lf 8781695096670051434518) (lf 3293455) (lf 3293455))) (node (node (lf 101165338640520) (lf 963862690173468712) (lf 101165338640520) (lf 101165338640520)) (node (lf 4228341791) (lf 7379517371482252951582) (lf 4228341791) (lf 4228341791)) (node (lf 1080992018976014504) (lf 9224065669270903930894) (lf 1080992018976014504) (lf 1080992018976014504)) (node (lf 3424565) (lf 7248166948) (lf 3424565) (lf 3424565))) (node (node (lf 1315079681447624741) (lf 1116991674574110772) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 113263121064130) (lf 84664811528218) (lf 113263121064130) (lf 113263121064130)) (node (lf 139104933028069) (lf 2550431764) (lf 139104933028069) (lf 139104933028069)) (node (lf 3211625) (lf 16778215462) (lf 3211625) (lf 3211625)))) (node (node (node (lf 900812294652502148) (lf 734172511369134104) (lf 9076897071433748742214) (lf 900812294652502148)) (node (lf 11879702701) (lf 1117009268907638868) (lf 11879702701) (lf 11879702701)) (node (lf 102762974726248130400632852) (lf 882780298319003656) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2089087) (lf 82470620135446) (lf 2089087) (lf 2089087))) (node (node (lf 79724190736521) (lf 783713201077731358) (lf 79724190736521) (lf 79724190736521)) (node (lf 12416639145) (lf 7895918115857467949080) (lf 12416639145) (lf 12416639145)) (node (lf 1761487) (lf 891789696731217932) (lf 1761487) (lf 1761487)) (node (lf 3473689) (lf 1098962979258662938) (lf 3473689) (lf 3473689))) (node (node (lf 102814874558611) (lf 900814494413422636) (lf 102814874558611) (lf 102814874558611)) (node (lf 17114325167) (lf 8855247897879028072492) (lf 17114325167) (lf 17114325167)) (node (lf 62129722466349) (lf 1044913185855258638) (lf 62129722466349) (lf 62129722466349)) (node (lf 3342661) (lf 1107994367903711268) (lf 3342661) (lf 3342661))) (node (node (lf 89464347826477860678582308) (lf 963877534855512118) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 128106595147973) (lf 311329) (lf 128106595147973) (lf 128106595147973)) (node (lf 69826975031351) (lf 127550328455188) (lf 69826975031351) (lf 69826975031351)) (node (lf 3506545) (lf 1071964470836232242) (lf 3506545) (lf 3506545)))) (node (node (node (lf 42334217707533) (lf 819744752580083736) (lf 16509747308) (lf 42334217707533)) (node (lf 31339638579237) (lf 1144034163059310682) (lf 31339638579237) (lf 31339638579237)) (node (lf 12618104419557713788950) (lf 1098953083654029320) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 1056895) (lf 945838390623223830) (lf 1056895) (lf 1056895))) (node (node (lf 1243039680132513813) (lf 963859941058854942) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 67623924949019) (lf 7379409283991684235292) (lf 67623924949019) (lf 67623924949019)) (node (lf 1990885) (lf 8781532961585907662860) (lf 1990885) (lf 1990885)) (node (lf 3522847) (lf 9076680874462378754074) (lf 3522847) (lf 3522847))) (node (node (lf 85835946946058649289785356) (lf 837765199141748782) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1548465) (lf 7896107283534492270646) (lf 1548465) (lf 1548465)) (node (lf 132507191861423) (lf 134149948997646) (lf 132507191861423) (lf 132507191861423)) (node (lf 3195219) (lf 1126027458379579428) (lf 3195219) (lf 3195219))) (node (node (lf 7181131823) (lf 1080966176089964602) (lf 7181131823) (lf 7181131823)) (node (lf 13758922892) (lf 15570313320) (lf 13758922892) (lf 13758922892)) (node (lf 113643749955258445950812216) (lf 1044942872669356052) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (node (lf 3187075) (lf 1044950569250865202) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1335435) (lf 100066497421366) (lf 127556503011396) (lf 1335435)) (node (lf 12617883788) (lf 1144024267454660680) (lf 12617883788) (lf 12617883788)) (node (lf 5436416017) (lf 74769206771720) (lf 5436416017) (lf 5436416017)) (node (lf 13946297033705294348346) (lf 1108000964973576212) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 43433863553039) (lf 1134990677303123992) (lf 43433863553039) (lf 43433863553039)) (node (lf 31339772796951) (lf 8855121781696298680336) (lf 31339772796951) (lf 31339772796951)) (node (lf 8120901705) (lf 115457848393736) (lf 8120901705) (lf 8120901705)) (node (lf 3547567) (lf 127553416003606) (lf 3547567) (lf 3547567))) (node (node (lf 1253401) (lf 878301994170105896) (lf 1253401) (lf 1253401)) (node (lf 12685107381) (lf 7895963155152276619294) (lf 12685107381) (lf 12685107381)) (node (lf 1621361843598065704) (lf 1098956382188765198) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3244331) (lf 311332) (lf 3244331) (lf 3244331))) (node (node (lf 12819095707) (lf 918833290969448500) (lf 12819095707) (lf 12819095707)) (node (lf 8412670172896167502018) (lf 1071934784021995534) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16577880275) (lf 82470620020756) (lf 16577880275) (lf 16577880275)) (node (lf 3440993) (lf 1071964470836232230) (lf 3440993) (lf 3440993)))) (node (node (node (lf 84122371432581) (lf 900827137522073616) (lf 13288439878) (lf 84122371432581)) (node (lf 130854635823246) (lf 1080977171206242382) (lf 130854635823246) (lf 130854635823246)) (node (lf 48933972369477) (lf 8559964864919107715080) (lf 48933972369477) (lf 48933972369477)) (node (lf 2072701) (lf 84672461881366) (lf 2072701) (lf 2072701))) (node (node (lf 783713206245908618) (lf 954852741669879836) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 1515577) (lf 6862891440528599253016) (lf 1515577) (lf 1515577)) (node (lf 8389369947) (lf 8781289767206029213708) (lf 8389369947) (lf 8389369947)) (node (lf 3490065) (lf 1098960780235997206) (lf 3490065) (lf 3490065))) (node (node (lf 50029859676187) (lf 1116985077504344104) (lf 50029859676187) (lf 50029859676187)) (node (lf 8523341879) (lf 7822230227550390878248) (lf 8523341879) (lf 8523341879)) (node (lf 8255283307) (lf 945833992576598030) (lf 8255283307) (lf 8255283307)) (node (lf 3350935) (lf 891820483057057828) (lf 3350935) (lf 3350935))) (node (node (lf 161631833538599) (lf 1135014320561684532) (lf 161631833538599) (lf 161631833538599)) (node (lf 44535120453701) (lf 891797397272313882) (lf 44535120453701) (lf 44535120453701)) (node (lf 136905641074869) (lf 294932) (lf 136905641074869) (lf 136905641074869)) (node (lf 3178861) (lf 1071984262045827110) (lf 3178861) (lf 3178861)))) (node (node (node (lf 106507) (lf 711652308504789016) (lf 14093746258) (lf 106507)) (node (lf 11879686313) (lf 1144030866671910996) (lf 11879686313) (lf 11879686313)) (node (lf 14295908548) (lf 1044909887320260616) (lf 14295908548) (lf 14295908548)) (node (lf 14093889002893577470014) (lf 1125982378402283542) (lf 14093889002893577470014) (lf 14093889002893577470014))) (node (node (lf 96766755192968) (lf 878300893987373086) (lf 96766755192968) (lf 96766755192968)) (node (lf 12416622745) (lf 6641602569237720039448) (lf 12416622745) (lf 12416622745)) (node (lf 1695903) (lf 1098955282677268492) (lf 1695903) (lf 1695903)) (node (lf 3277083) (lf 84669643407386) (lf 3277083) (lf 3277083))) (node (node (lf 120409073885339) (lf 927836092177694764) (lf 120409073885339) (lf 120409073885339)) (node (lf 516129) (lf 7527109346167288709164) (lf 516129) (lf 516129)) (node (lf 13429788191944845393964) (lf 7305793436785970806798) (lf 13429788191944845393964) (lf 13429788191944845393964)) (node (lf 3293511) (lf 884772) (lf 3293511) (lf 3293511))) (node (node (lf 128105521160329) (lf 1116992774085738550) (lf 128105521160329) (lf 128105521160329)) (node (lf 127556839325892) (lf 409633) (lf 127556839325892) (lf 127556839325892)) (node (lf 1684415537855774774) (lf 137447141064724) (lf 1684415537855774774) (lf 1684415537855774774)) (node (lf 3277173) (lf 1044943972181000242) (lf 3277173) (lf 3277173)))) (node (node (node (lf 86321394720907) (lf 878304192119652376) (lf 137454926381166) (lf 86321394720907)) (node (lf 64325524299827) (lf 1135039055815114819) (lf 64325524299827) (lf 64325524299827)) (node (lf 14430134423) (lf 891787497708077064) (lf 14430134423) (lf 14430134423)) (node (lf 3162371) (lf 1098960780235522070) (lf 3162371) (lf 3162371))) (node (node (lf 47832447000599) (lf 981891931754414110) (lf 47832447000599) (lf 47832447000599)) (node (lf 138001528610971) (lf 9150296715071022415900) (lf 138001528610971) (lf 138001528610971)) (node (lf 1925315) (lf 115458116829196) (lf 1925315) (lf 1925315)) (node (lf 3260709) (lf 9224263834251578359834) (lf 3260709) (lf 3260709))) (node (node (lf 103914386186381) (lf 927837191689322542) (lf 103914386186381) (lf 103914386186381)) (node (lf 565315) (lf 74769206878216) (lf 565315) (lf 565315)) (node (lf 1144046262788145326) (lf 9076743918260092289038) (lf 1144046262788145326) (lf 1144046262788145326)) (node (lf 3375445) (lf 137447141638180) (lf 3375445) (lf 3375445))) (node (node (lf 1342130966965370924) (lf 1144016570873266234) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 1504246261309030414) (lf 630578717978099720) (lf 1504246261309030414) (lf 1504246261309030414)) (node (lf 136905775554745) (lf 1126007667169984532) (lf 136905775554745) (lf 136905775554745)) (node (lf 3375485) (lf 1108000964973576242) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 873787397950750852) (lf 878285499884830736) (lf 135253084520516) (lf 873787397950750852)) (node (lf 4228243495) (lf 954875284275494988) (lf 4228243495) (lf 4228243495)) (node (lf 1522263958689046594) (lf 891787497707831304) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 140204713140443) (lf 1126027458379579412) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 43433863667727) (lf 734173611149213724) (lf 43433863667727) (lf 43433863667727)) (node (lf 65424633258023) (lf 6420178585559972954128) (lf 65424633258023) (lf 65424633258023)) (node (lf 67626206978131) (lf 134149546344456) (lf 67626206978131) (lf 67626206978131)) (node (lf 3293449) (lf 135249997512726) (lf 3293449) (lf 3293449))) (node (node (lf 31337759301641) (lf 900812289283219496) (lf 31337759301641) (lf 31337759301641)) (node (lf 12685058221) (lf 6862972508620426952734) (lf 12685058221) (lf 12685058221)) (node (lf 136904835899561) (lf 675618011981463566) (lf 136904835899561) (lf 136904835899561)) (node (lf 3359023) (lf 130849265991716) (lf 3359023) (lf 3359023))) (node (node (lf 270365) (lf 954862087988478004) (lf 270365) (lf 270365)) (node (lf 8412670172895966150788) (lf 107760797122580) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 68727597867061) (lf 1125982378402168852) (lf 68727597867061) (lf 68727597867061)) (node (lf 3539297) (lf 945864778902454310) (lf 3539297) (lf 3539297)))) (node (node (node (lf 110511187370117) (lf 954852740864573456) (lf 137452242026566) (lf 110511187370117)) (node (lf 3288719377) (lf 1144027565989544014) (lf 3288719377) (lf 3288719377)) (node (lf 64327672045651) (lf 9224047651573859532808) (lf 64327672045651) (lf 64327672045651)) (node (lf 114852675792889672658288700) (lf 9076491721079005593622) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 927837191354310794) (lf 1080949679992627228) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 8120639543) (lf 9371648634557661675544) (lf 8120639543) (lf 8120639543)) (node (lf 6241820701) (lf 9395404812) (lf 6241820701) (lf 6241820701)) (node (lf 3326229) (lf 9224443976037650251798) (lf 3326229) (lf 3326229))) (node (node (lf 50031738707979) (lf 1144006675268616232) (lf 50031738707979) (lf 50031738707979)) (node (lf 12819325111) (lf 6715425585324827770924) (lf 12819325111) (lf 12819325111)) (node (lf 1007723) (lf 78068681326606) (lf 1007723) (lf 1007723)) (node (lf 3473729) (lf 1071964470836232228) (lf 3473729) (lf 3473729))) (node (node (lf 22542605918217) (lf 837769597188259894) (lf 22542605918217) (lf 22542605918217)) (node (lf 57729796874311) (lf 8657354788) (lf 57729796874311) (lf 57729796874311)) (node (lf 9298276040563618513108) (lf 130849265975316) (lf 9298276040563618513108) (lf 9298276040563618513108)) (node (lf 3260783) (lf 1108016358136594470) (lf 3260783) (lf 3260783)))) (node (node (node (lf 9597722763) (lf 774708756306296856) (lf 137453047332946) (lf 9597722763)) (node (lf 16174686377) (lf 1117010366271782998) (lf 16174686377) (lf 16174686377)) (node (lf 1761367) (lf 1125974681820889096) (lf 1761367) (lf 1761367)) (node (lf 17114816759) (lf 945838390623125526) (lf 17114816759) (lf 17114816759))) (node (node (lf 14161240211) (lf 837756396606275614) (lf 14161240211) (lf 14161240211)) (node (lf 16711622809) (lf 6715425574329711493144) (lf 16711622809) (lf 16711622809)) (node (lf 1056861) (lf 1071933684510408716) (lf 1056861) (lf 1056861)) (node (lf 3440925) (lf 10335174682) (lf 3440925) (lf 3440925))) (node (node (lf 8043492070650799079562) (lf 981879287706239020) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 466977) (lf 7896026217641687826484) (lf 466977) (lf 466977)) (node (lf 69826572574767) (lf 108861181181966) (lf 69826572574767) (lf 69826572574767)) (node (lf 3490121) (lf 16778215460) (lf 3490121) (lf 3490121))) (node (node (lf 127555698237576) (lf 900822190994817082) (lf 127555698237576) (lf 127555698237576)) (node (lf 1679437) (lf 891820487016497220) (lf 1679437) (lf 1679437)) (node (lf 136905775308983) (lf 115454224252948) (lf 136905775308983) (lf 136905775308983)) (node (lf 3252619) (lf 1126008766681628722) (lf 3252619) (lf 3252619)))) (node (node (node (lf 112709673787525) (lf 927831143637172248) (lf 1098993765584830546) (lf 112709673787525)) (node (lf 64324987297813) (lf 1135043453861691459) (lf 64324987297813) (lf 64324987297813)) (node (lf 16577650887) (lf 74774038855688) (lf 16577650887) (lf 16577650887)) (node (lf 3227907) (lf 7748515298953851863062) (lf 3227907) (lf 3227907))) (node (node (lf 1252047979033067543) (lf 1116979577060089886) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 137451705688218) (lf 6862999529118679597084) (lf 137451705688218) (lf 137451705688218)) (node (lf 1089999767986520226) (lf 135249326424076) (lf 1089999767986520226) (lf 1089999767986520226)) (node (lf 3211559) (lf 130852219371546) (lf 3211559) (lf 3211559))) (node (node (lf 12617752716) (lf 963865988708352046) (lf 12617752716) (lf 12617752716)) (node (lf 1630403) (lf 1044909887320236040) (lf 1630403) (lf 1630403)) (node (lf 111225898279995991998988336) (lf 9003083042754686468110) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (node (lf 3359063) (lf 1126035154961088548) (lf 3359063) (lf 3359063))) (node (node (lf 1417261) (lf 927851485340483656) (lf 1417261) (lf 1417261)) (node (lf 13893165199) (lf 639585916293333000) (lf 13893165199) (lf 13893165199)) (node (lf 1121531563521933496) (lf 1126008766681628692) (lf 1121531563521933496) (lf 1121531563521933496)) (node (lf 3473789) (lf 1108013059601662002) (lf 3473789) (lf 3473789))))) (node (node (node (node (lf 1122313) (lf 756694357259911184) (lf 1044942872938086468) (lf 1122313)) (node (lf 61026049777679) (lf 1080976071694614604) (lf 61026049777679) (lf 61026049777679)) (node (lf 118211795902611) (lf 1098953083653881864) (lf 118211795902611) (lf 118211795902611)) (node (lf 140204578791643) (lf 1108016358136594452) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 9961593105864873598986) (lf 774708756574732316) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 135802102669463) (lf 7895918111459421437968) (lf 135802102669463) (lf 135802102669463)) (node (lf 1558312547454246938) (lf 9003056017858387312648) (lf 1558312547454246938) (lf 1558312547454246938)) (node (lf 3326221) (lf 8781596017478249103382) (lf 3326221) (lf 3326221))) (node (node (lf 84628054252200188107194376) (lf 918841537642201128) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 16980091053) (lf 7600869293167915466782) (lf 16980091053) (lf 16980091053)) (node (lf 132506789159081) (lf 7748308128972945932302) (lf 132506789159081) (lf 132506789159081)) (node (lf 3277107) (lf 108856349179940) (lf 3277107) (lf 3277107))) (node (node (lf 1315079681447624741) (lf 981883685752750132) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 1468220762355195970) (lf 891795194289332246) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 1675405039931916340) (lf 10334978068) (lf 1675405039931916340) (lf 1675405039931916340)) (node (lf 3260771) (lf 884774) (lf 3260771) (lf 3260771)))) (node (node (node (lf 110512261243017) (lf 1080943082922860560) (lf 9224416980828165046342) (lf 110512261243017)) (node (lf 7583703085) (lf 981901277938794580) (lf 7583703085) (lf 7583703085)) (node (lf 64327135158293) (lf 8559982879317617229832) (lf 64327135158293) (lf 64327135158293)) (node (lf 16980590836) (lf 882787994900398102) (lf 16980590836) (lf 16980590836))) (node (node (lf 82209907356971112272592904) (lf 756694358199435294) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 3825541145) (lf 6641539518842936737816) (lf 3825541145) (lf 3825541145)) (node (lf 1794263) (lf 675616913275142156) (lf 1794263) (lf 1794263)) (node (lf 3326231) (lf 10335059994) (lf 3326231) (lf 3326231))) (node (node (lf 87421711769747) (lf 878300894926897196) (lf 87421711769747) (lf 87421711769747)) (node (lf 12819292335) (lf 7600869300864496861228) (lf 12819292335) (lf 12819292335)) (node (lf 68726792478765) (lf 1071934784022036494) (lf 68726792478765) (lf 68726792478765)) (node (lf 3178821) (lf 1044943972181000228) (lf 3178821) (lf 3178821))) (node (node (lf 57727649128485) (lf 927841589735833654) (lf 57727649128485) (lf 57727649128485)) (node (lf 57729259970569) (lf 7248052257) (lf 57729259970569) (lf 57729259970569)) (node (lf 2023543) (lf 3355754516) (lf 2023543) (lf 2023543)) (node (lf 3375473) (lf 891820483057057842) (lf 3375473) (lf 3375473)))) (node (node (node (lf 24740152582155) (lf 878297595049787416) (lf 135255500439656) (lf 24740152582155)) (node (lf 168228903354419) (lf 1135024762163740739) (lf 168228903354419) (lf 168228903354419)) (node (lf 47834326425623) (lf 9127116808) (lf 47834326425623) (lf 47834326425623)) (node (lf 17114783983) (lf 1107967979624382486) (lf 17114783983) (lf 17114783983))) (node (node (lf 46732801155093) (lf 918823944785068062) (lf 46732801155093) (lf 46732801155093)) (node (lf 4228341811) (lf 6420178592157042720796) (lf 4228341811) (lf 4228341811)) (node (lf 12987084339227268874272) (lf 1071933684510507020) (lf 12987084339227268874272) (lf 12987084339227268874272)) (node (lf 3408159) (lf 1107970178647736346) (lf 3408159) (lf 3408159))) (node (node (lf 8043618172539877081226) (lf 1144008874291871788) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1564861) (lf 8043681235024925491252) (lf 1564861) (lf 1564861)) (node (lf 13503584177088541343790) (lf 115458251046926) (lf 13503584177088541343790) (lf 13503584177088541343790)) (node (lf 3408207) (lf 1108000964973576228) (lf 3408207) (lf 3408207))) (node (node (lf 3959791627) (lf 963872585778118714) (lf 3959791627) (lf 3959791627)) (node (lf 100344827939109294114897932) (lf 13288611910) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1117028513516011702) (lf 134148203626516) (lf 1117028513516011702) (lf 1117028513516011702)) (node (lf 3449251) (lf 15972810802) (lf 3449251) (lf 3449251)))) (node (node (node (lf 112711552966797) (lf 963877532842246168) (lf 9003083092232709718120) (lf 112711552966797)) (node (lf 12617973941) (lf 5756068777307456864272) (lf 12617973941) (lf 12617973941)) (node (lf 1108003719927611542) (lf 107761266884616) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3293443) (lf 7748524306153106620438) (lf 3293443) (lf 3293443))) (node (node (lf 100615985504407) (lf 774711505823563816) (lf 100615985504407) (lf 100615985504407)) (node (lf 4094124061) (lf 7822338307344378200092) (lf 4094124061) (lf 4094124061)) (node (lf 1908841) (lf 1125976880844734476) (lf 1908841) (lf 1908841)) (node (lf 3326247) (lf 8560235090792355086362) (lf 3326247) (lf 3326247))) (node (node (lf 10551681742394114621454) (lf 1116988376039227438) (lf 10551681742394114621454) (lf 10551681742394114621454)) (node (lf 1459208065542299714) (lf 76973061971980) (lf 1459208065542299714) (lf 1459208065542299714)) (node (lf 16175186152) (lf 82465788182548) (lf 16175186152) (lf 16175186152)) (node (lf 3359067) (lf 115454224252966) (lf 3359067) (lf 3359067))) (node (node (lf 7315234853) (lf 963880284506996808) (lf 7315234853) (lf 7315234853)) (node (lf 5436465229) (lf 7305550239107557474312) (lf 5436465229) (lf 5436465229)) (node (lf 2056315) (lf 15972810772) (lf 2056315) (lf 2056315)) (node (lf 3383707) (lf 1108016358136594482) (lf 3383707) (lf 3383707)))))))
set_option maxRecDepth 524288 in
private def p36214 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x138c84987b4845708ac1b1822ea3bf087c1f586768ac314cc2b046ff86e21bfa38bc7ff0e2d477685086eaa14f00648cf439da14e0e720cfc273033d1a9e3c486a68cef014433b51db8bca17323bdc7630f8a1dea3ecc7b90fb11fb63dc87eca12f425c88e517186e20e72374c1a509c645c437451d98a5a435a851c3712145447e1b8911f035d475e3eb87b4a1371f9c37481a08fd7426c3f541a78372069a8eac2e72221474e0698187021942a61b890a8a3a343d40d651cf85ca45aa2b0c6490ac144560c380b68f671fa43d950a3a22a06ba3d1c7a309c51a8e27190a3073919de0bd809f000619dc35151cd84a203328e5c259019d47261908642a38f00640b845798cda15e2106c2510419471626c80ed237206048e1c6dd0d81461e00d84fb230d470608191bf859204928dec51b0a3a01128ddc37d080e0f7a356c4df0d5a0612770c1350c0e096c77051b9890e03b408d51b78cd212d42cd863aa36b09cc13b8dd28dff1bfc0d651b387ca0e428c7c0dd096e463a357c7c70f2a1aba8d8c245082203028bdc05922f546be2c391ad89f213da8c9c4bd2326469c31d51ab89ea005a8d4c37700360f241c951a78ff21b663ca86d8a34b161c27b51a38792011a84cc4fd09ed1b9e1bb80d50b164262347c68f0dcd1cde39b857a8dab065c08f86d502d145de02d9176a3430af40cb849301b6046a382c7c50e09463e0cc918ea33f034c8cec059002d466e1ae811d0e6a1b163ef86c4a3331cd41ae43ab87560d728cbc199023e0314355c6c50fbe1aaa394c7ff0e5146560cb812f229345240b546c98f2a1b228c9c30d02d91ab636e878a8d171a2c35651918f7e1b763ff86dca31f047c36a816ca31b1c6c3eac7e90fa9462e878825ea31313b42db5187879a0e4a8c2d1730345460e85184e2a3030a2c12f513b832e44ea8bfc73f070545f63cc84e28dab1b543f986c28f871a2c3e1517b81ae005a3aac7c50ea945e600c80168e131a3c384517781a6005a3a4d0bf0e9145d61c2844e8fe31fcc3f851738de21d163c487448d971a3c365473f89c61cfc8b8c7e70f3145be02d815e8ed30bcc0af467b80061da43dc867aa2db061c0ab46918fce1a423a5d0f5035d1bfe37f874b073d45ae14a9110a2d311cc0a5516781ae016c00b516584ee06928b1c51d0bf945861ae85e907571a2439a414b86ee0eaa0a3c14b028e005a8afc31902e51e4e26f87930891456e26f915b0c9d457626f865322b71ff43c551598626455e19b836aa2ab0da41b08226a2a7023c0468abca2a3162427b415b870a0f420acc15b001a05628a7c38507c52b56562808b15a91cce399835ca12b138c84a81f0a29b15d42ae439586ea0e528a2d14506b909e61588278a2970a546e650ed8b1a176a3eec68f0f2d1ae687686b88d131a243ee514989be1b543f9878c8f271e343b8c7f30ee11a36346879309bd3d7e7a3845f1ebd451e15885c706ba194c8a2c7310ffb1ffc3fe51438fd21ae2392c7f30e49450627d8394a27f104c06c513d8a4217f213cc30504f144ee0b6827d0dae1c9e3ef872689af163427b427984b60c9426b827887ab0e141ea5139866e0bc289bc7b90e2144d62988f4ea2130cec0c946f7a2121bda896c30d225944ce3eb86a2a26319542f0512f8a7213da1d2c3770749194e3338652a25b19a425e835d02da1ccc895c7f30da944a633685790e6f0d743e187c50e6d152e334866d0a95449e3eb87eaa24b137c3bf87ff0f151dde3ff87768ed71efc3aec7ff0eb91a063b585a10d021f423d7c7e70f5d448e87a81aa8f371e6c271468788e2177a26bc7250e4e1a1c34487330dae0d7426b816ca2431bec35dc7b90d75447e887839c8e9f1e243a7511d80a608640fa511b818e02c2873d0d30de91c5602b90e68d0b1a1438a51198cfe1c4a88bc6850dfd445637f83a10e971a143a846758cea0dc43a583a08d9b1b34350c7e90d41444e239810ca22343940d750e1852e438486c510f8e9e1e2437e467d8e3e19f4886c67b0005442e3a591098fd21d9a883c3830ce31cfc338866f8cde000a387c73f0fce1c6233cc70f034219e437646f38d0a1bca882c535213d440e104808688330dcc20c5101834a43fe869870aa1fb42fc3b250af809a42ba858c00321620692358c7e70d6143ee3c4876a8f3f138c20c879f21f31ee43b450f7843607c287ac4e30dee1fa43cd50f386e6106c13190f18ed61e2439050ef843e06ba876c7e90e3543ae0dc81aca1d30a5c864c4e32192098a873c01d002d439637b86750e36098a871c16301cd43860d790dfa11a1c6a86ec71b21b719d437b81aca1b30a5c13150d78f3e138a86ac71921a71f9c37450d1a19e432427150cf84e6098234dc7e70d35433613a90cb89c60984864c79f218f1ee438f46778fae19da862d09703e5430e38686750dee06aa860c677000542fe3f3873ea17b0b8c13150bb80ae031c05950b9835e429685286f6a16f138c3d0867f8d0219fc00150b5834642ce00190b18dd21f9c33750af82c601b2856c057002d42ae02a81f4a1530e84853c74b214b19d4339c6730005428e3cd90a18fd21d2a84fc4e3212a07d284ec7d70e1d426e33c879d8f3a138a84cc4730855425e27190958e1e424e3eb879ca12306bc847c70d211b1fa437b508b80aa086c29a81f4a113103412185050af1) (ReplayFast.packedGroup 6 0x2daa982c2e5219146ce14c91b2a293065c184806922914c0e0c0868f09bd4c063c8917ca5ff0a5c85152fd837206aa88cd11925bd4bee13b81a2a5c74b8c13052f983720684873d0e703554bde88b87aca5eb442c1d046a387661a8a2e4c5e50b914bce29a92dea5e3077437881a0a5df087c0d552ed80a219fa39fc73f07014bae49589370aae240a974c9850aaa25f2973c21b035519e633c81f2a5cb086c0d745cb8b961f6486b52e3a1e2106286dd0db0dd51a6634c8750a12b086c84a52e18f86201296fc04f03e11e660fe8798a5bb1d248b852db859617ea96cc24d0b014b5e01f82d302514b562c884a701ae10a2285c5e50a154b4e1d68526a5a3424484552cf867e4b3616482a4a59702dc058824b01a14b260878046a49b0b8c92652c78fe21cca962c29703594b0e19d82f0a5830a6c0d652bf88ae4af62168426a577115c95cc4a701ae49ba68cc29b1a310a0e1b3836905054ade14c8262a2f70de48bd516786f2459a09dd10d0d9e04ea95ac43b0b414ace14b825e8b3b17942ce52b18876372a892d1250939497e230925ea55f11741cf52ada28a1942955c56d04b202ca954c417075a4a9e22b83a8a54b115c1d05141879a4502951c473253d4a8614c90bca53f1284937470f8e1e098294ec591094210a294dd0b303414a6618a8644a52f00640235295859617e2949d17303414a46376909d03e54a3e38f8260855b2714154c2ad06c20aa2946c2e321b14a2e1d9837ea513020c123831d04114a1e17190cca50b112c1ca5283894211ac9375281837a06b293fc4fd08960e5a93ec297185149ee293852305aa17e2938d271085149e627e8392a4ef434c92b5275889649ce2139271800e0e5a937c591085519c6338837ea4db1d3c1cf526b8c8e173a934c5392131499e2ba850ca4cb091c1045263887e105a8d6c58923591a9e3538712a4c30a6491e525f853603ea34fc69f0e8d49761258228a4b7006c1e48394a4b30f1c1d346298c8e189e31484ed0c4d495e0db81a0a4ab087484a514180364502929c21924a30a6c0d7524fa28603ea926c297226d492e372835ca4931a244015247843206ba922c7630f19490e1e383a88fd30b643f45241a3060e7a91fc37509f613da91ec27304bd48ee104895ea4730a9491bc2c9021148d61d6842d072948ce0db9122a463173428381aca4230eb49088394a45f08640f8522d83fe0692915c3b3073d48a68ca8650a44f031c022522586361912911c3bd073d48862f2859ea31f463c271521f87260e5c1d6842d243b0e7c885d10b082d486e35d910ca43319fc90bc72104bd4846216841685db0bb4908521584be037c20b521384ea097a908c2ef06d5483e3c88718a41b07fc8ff520b875a0e7a904c2650b75481e1da839ea40b11742308e40a40710ec21f8daa9b733ce421e8db8a403095c2c251ff838206828fec1b1034147ee87d86f0a3f30c7c32251f784e247b28fac43f04ea462e8c58416a3e708442b9856ca3e310f48a351ef84e647b612f91e9a1aa06928ddc2e323d146e602c801d06ea005a84cc3750b1242628d9c79b23471f542e651958d1a201a8c9c3730005463e87d8416a2a719cc850839ea28f105c87e8382a277097c35c80f6a25b0ddc8cf4ad586e642da3ffc5770f861e323f9c03b019d1fa624a862c8fcf096c0d247df865e451a3ebc37523651f3e0cb91928f970c1489d47c58962465213cc19704f11ee6246918e8f63454c56a47a7832e44b23cac01b23451e260cc91b88f0b12cc8dd473d858e0a8a1c1c36f070517ae33585ea8bd319ac2f4416b832e05aa0b4c19702d1059e0cb816682db065c0b6464f8cce193a328c6670ca1192e333864a8c9b199c32640bd833602f205fc19b017d0e061b7838086ff0dbc1bf45e78cd6179a31ac6690c690e7e1b8839e818b066c06240c1833603022bdc66d0af5047e0cc811e8237066408d411d8332047231bc6690c6d18ee334863a8c6719a431946398cd218e22bbc66d0aed1cb639e872c8db71cf436d477d8f2a1e123abc7950ef91cbe3ca87568dcb1e5437240038e5e000a391c72f0e451afe39786be8d6f1cbc35b469f8e5e1a7a34cc72f0d311b463c486d08d7b1e2435e46b58f121ad234ec7890d391a5e3c486968ec71f143b1475b8f8a1d6a3bcc7df0ef11dce3ef87728ea71f7c3a947818fe61e02395c7f30e551dfe3ff877e8f4b1ee43e746cf8f721b3a359c7b90d651e863eb87b08f2f1fa43d346938fd21a4a3c8c7e70f951e3e3f387a489c71e8427144df8f2e137a3c6c79109bd1e2e3c784de8e731e3426f46838f16137a1aec73906b9000e3418002882f0dcc20b441b86e6106a38ac3750e2905fe0ca817e830306540c04183832a060a061c19b01850e861b883a0830b06540c251b7860e46da8d8c19b236145061ba914087270dd41c9439186ea0e421cbc375072d109e1bc8426884b0de4212442386f2108a844c66d21110e3e1ba838e87530ddc1d443a786ee0e9a214c379085110ae1bc842aa30f0dd48c351eb83921cd61ae87350e071f7c38151e984c61c7c0f947dd8c5e18aa39dc35d09be1f7439d479989c6426c3cc47318e620d728f3c35d0e7a1cea89bc26303ea1c7e89b871ea3cb061c05851e387f2052a8f0c057018e021288ac0d3030e45ba849c0c7015d1ed602d9114845f)) (q (ReplayFast.packedGroup 6 0x682a27c457231d1bde37b8416a89b0f2c1d4532784e64c9a98bc25f036e4c5c38c544b88fa0ea2a24c27721a61e448b285492569511e13981a2a7af0a54989474384e614f68bf853d0a830e0c3a387430de61e949eb81a48a7b150429e81a5288351042d0517f86de435c3d1917f0f4a1bcc2d0854903495116a1187a2a887150429e81a5256a51063d286eea87f0b949ee543d80aa0b8ca1dc67d219d50e60dc83b3267950de172853721a150d614585e0a867167c22b9431851650be2f185dea85b0b8c867542b876a06dc99e5343a686167aa14c2e709324b8a6bac5370a6235d2a13c24d044d5096073916502c207dc04353358cce4cd29f4c19927d14f0e29693c2a31f0dcc8c7467186de19c23efc6670fbd4ff624693fca33706648cd473783361cda3ffc19b0ffd16ce0cc85b28d9b015436646a780a61a9a2d2c5a52449456e0ca915aa29312ec8a4524d80aa493214ec2b305394f9e02a93e6a7c710049f147cf861a1f3aa0ac58b282950461229410a80f08e4a03542386e2000a9ffc53909ad4d5e15d9356a34f0c2c8d3532f80324cba93ac4fd24e94fde24993fea75f10449fb41d7897a4eba0eac1d706d207529dec53927794e6e249939aa633035498c542185924d5296fc20125bd44c62c69130a6cb16349b2516385aa458a39ec33f0e7901fe18e807ea7330dc49cc541f85ae17f2a0ec2d70249442e957845d2215506e1df8380a833005c02180d3282f0b4c0924289861e0a22a0ac44b084e001c1ca541386c60da415154118822030435793f6a81f123c28085e8a81b091c113540b83320aec3995409847215e2a03c5590af150161249403867e089aa00c36906ce09fa394d17901990a76199848701de171c0d4811d053a1ca436053ff858617a29fec0dd023e11243b886c2a337124c161919a8e6f09142088736a1c7438c358866e95f304b457c468184e61a0420b50958a6a42529fdc79d213a48ba309c613247d4fe62c7847108554fde12285768fff091420887fea7eb13e42f68522a5ff13e42f68524a2c3117497f45b38586124c8b045a58b6616929f9c7e30bd516ae2d58644a7e3017406253ef8f164fb63bc8466a7d714742c253e981d60ad49258184a7cf086c9265395874e052c901c3ad08ae4e526dcd2031b7149060fe81a0a45f014c9174ae7832e066c0ca8a9100762b9a5e4c199032a117c07a413b832e065409d4b7786e20ecc9204b7197922ddc0dc8b70979306dc0e08bc8a7cb087429a855c8d9b065c0cd819503c2077409c86cd01312f065e9827317814f8e24184dea52f033494b80ce80ff01fc0bb53e184a203429efc05100054f760ff93b4a7b701540015101a20207ca9ecd16504ee138c9ebc53f0b410c5e18b827e8d4f1a9c0fa439180360e429eac7970dd51ace88686b3218e039c9e9c13304c14f461e483a8a79f082c4a5516d800e00148b653cd8a6a138a9e5c43d08314f260fe90e3034a4f1e35986eea78b0064856517f86de45fa9e1c79d23ae45323cfc3730f3d4f061e384fb0a4d19d633a8766a77f14841e753bd8caa15a29ddc44f0b794ee622f829523e943ce22f829521e54ede1d681b10a514ed68f48260959309c456453b382d2060436e86d2a7630cd40c153af861a18da9d6c4f90bda14a29d5c67d04c54ea685f90d30702037c0d153a787d202c29d2c36f0cfd083e1e583a68417082c1b3820ea747004412a824901654e8612284110af11aae1618493023a1aac061539f81160cc40c2539d86ea0ddc1e7539b8586179a9ccc36f20094e5e24c8418a72b105c87ed0fd07014e4e22f8416a72335147ef83eb1f954e3e2cb8e6ea71b092c05580cca71715a49c4c571270f09342c24fc39f9e0ed47e1538588fa042a9c1c03902514e06088802ca6ff1304263842a8e6b1cd40e2537d887a36a29bdc313029e05ca9bcc4cf09a215c29bbc24f06220daa9bac44307014dce3b68416a6e3014c0015277836e06ac93b86f4a6df4dac2c183fd04b24db626780aea6d7159c1268582a6d31d3c3d5536781f60e8435f8750a60b14dc98253658caa176a9b1c10f0516042a9b0c057018e00648f0808326bf0c740b9535d8ad202ac2b552958bae4a529adc53923594d6606a84750b1e109a89ec2d522794d5e06d84870235469e25e80690a9205ac8d38638a6ab03fc0925353847e15da96fc53125bd4d4618f8642a69f0b5c094534d84b2034297bc1bd0a1e4bdc0d645198a3213da9a5c01902ed4d2623e814a95e72b2459780dd15e516962d2831b09ee0bde29c864285eb13ac292428785ea0d7c17b4285850e0d94142419f83fe067a9a3c04b0cfd4d162d08419268743ec3e85341a3f6106299fc72304c14cf68c28380a6770fa48b8533986de42da8adc33522b54cde19a8650a66b0cd439d533384ea4c4a571caeb01d62aca556cae301da2ab2998c45723e92dae3fe865096d32dac5b4532f818e010a996c1bd03554cae17481f4a65307fc0d05327852a097a992c68503e54c8e8599256a64317942ba8a6aa63f016c8f2531d86de1e8a98dc2e5226d4c66239842aa3c300648f05317a1a6068a98ac6890f1508be1178560a627435c988d0c704bd4c3e28281a0a5274a4c1c0409d80a60272986c179042202da985d0f521dd4c261b890b6a60f434c0d246a78d4e027a5b5c5470a8a) (ReplayFast.packedGroup 6 0x53eaa9bd04d01ae3bcaa7dcf4b01ae3afaa5cc53106e25274a5c54d18e2e0882a5cce9b1eb13bfe02a93089d3714c43a0845f1b5e2dde21e918e8e8354fc5bb874129725342718ce9b01ae03547184e9b9dfe034c74d54d19d22035482754b98a6207fca6b86ed213a4a24a56d4ad01ae035471754ad9de2034c746528980aa53423a0c0e92a7e09c41b884e70e824a24095805505c64f6ca1e80d90cfe44343a887472a7a1c8436783b304ba0e7c1c0845701e210b409e849508454a263a08b7719873bd406b904e8e830dc4a9f82712a622ddc29881ff29ae431485886eb0de2014c85086930e8a1d04a9a953701ae53ea3a0c0e906f6139c27f83b3295a4a2c1cf917107020f5c22b83e9085a1d0406b842319863494a5c8c3c8e831d046778d5f251242eaa9ad53301ae54d2a9fcb771bfa14c40ff8f59218b0dc48624f599bf2035c6cf4ec3834a07841304b7796ee10f4a7182711d860dc474880d30d663bd2761d4a527261d943b690d30e4606940ef826096ef2ddc6fe837129be54ea5bbcdfd08be14c43408b771e013a761d994a09b1f382406a8d8e9c673a7406b80d51c65391e7ac80d51c8d36867ac80d71d8535f6a9f8da101aa35f2a9fc12b01ae3682a63d4c71c3554f682c84f920c954ee6cf80d31b114cee99d90baaa733d4c27c8f4ca9f753ec6cf5537a9f637e2a9ad04d09f2414aa99cef909f23bca780ce0109f237ea34fc27504c101b634f806c9d3b3a740698f00aa63013c0fe90b0a0ef406c27e90769b43362c0698da0a54b0fa4952552fa99e06e437a952da1a653da703ce0d09f2381aa95c27728d538fe71f84fd1c9514fe32a862c826309dca6c843f0a7e1ad4098552983724902a93d5231ba153663e886f129b1549613b8ffaaa4707f48b253c984ee4f22a90c43b2725438e026827721c5547e1029164a94b0dc4a52551d809e4c22a8dc6b10e311fae24c82e70a5e1faca455519819a0102a8bc43d0876386a3bec77d0ff154561298584aa270b8c0fe93b4aa231b2c3fd4cbb84e232eaa87c43f27255436026867e8137026c899879caa174c9c86f94ceaa1304f43688720aa0f1c84130550584ea51f2a81c1df000545ae10c916aaa0314c40f950dba1b653da8efc37123bd53fe37994f6a9fb110c13b853ca9f7110c29e54f9843a19daa7bc271034553d613894f3852a53c60db94efa1b6068aa76c2c504fd53ae02890b6a9d3014c85b52c983624b22a73d133013d52be1f494aea9cb1c84a3e47dd892a1f742d054e386e24f1a359c0550d654bb61b892eca9c314c4943413181ce04c433f546b8a6251aaa6fc53103fe4312a6ed02109f2407a9eec2e304e24f72a5bc053296d536e138943ea9b310fc9ec54d784e248b2a67c1b9299d5356878841aa8ff14c4a3f524fa49e1c6a6f3cde71bd613ec70a4de789f213f46f354d3818e0202a68c2e303e5533e14a81aca99b043c07b54cb81ea03ec15a811e9b4b36940698d8ea993043c0724da39b1a034c6d154c789f2384a7bac3b3189d3dbe79281bd1e113da67b4852d0a663dba7b4cf690a5e3dd2a62c5310f351a0621d8680a88709c4a218764a78f14c49a2c27128d51eae13b843f0f554c1e9e380e48f3f09d4072453f88321e7c9a287650a7e4c1aa51c1ff23ed1ace00186b30eda10628ffc11104ee10fc0e087ab81ca4f1c97d47419bf2323c746904d201a413c0e083bd295a1a4c34b86eb0e821eac8ff94a306fd530e37992fa8e9310f43a454bd818e001ca5e54c1876a45c2a5fc44320ed52f69979417a82e0112944c0c7000e003494491e0a977049402054b9801a52caa5bc535216d52d60ff805521664592a59c0c7098a02c2a58d0b324194c3e125836a8a9b4c3c2a654af842242ea9c4c4e50caa4e249de54ad877a07049c054ab88be0e82a54c05528895096003800d04ee509233ac45f0cea4e4aa53c62f0c45529633d93928f1f10f41d9874987021d24a5041a18766434c85f878f03424a2ca51c5470a19528622f839ea93f14c4a4ed3db0f45526e02a9422a9330944104549782e60202954d2a90701525623983a8a927094c12c8084a923033c040548f800e0f2c023548d83fe015485850fda7260ed487e5335832a4cd2a45c6310c1d52261b7873ea8d745f4a21d0d3245945fe273946a8a8345fca218540a90f43c420b5485a7b6520e29a87a2a18b015417190c496b70b8c9ee4b23a7b61d4257cc3e1010d2bde2f291b295c32bdc57c8ae102662c8a57cc13515f12bde57b8b5b025e2c6aa40c31302e551fe17190d0a8fb0b8c130547b84be2d5e07780e4963319543114ad796ae2c640768ad6a8f319f41304ad9a8f22c840758ad8a8f303c40778abea8ef115421354759a9209cc6bb54738496033a683cd071a1e09c46a5547183464c4698886eea8df4ec434787e4a8db1e942cf4d0784e609dc683520fa41e1682a35c6550bb91a0613984170d021d9486990bf034a15241c15449a17e51241c1546984364bf2a30c53528c1519e1da8380a8cb513c1d4546388ba463aa30c5311ae5517e13992b2a8bb130c2b452dda5ba0e02a2dc5311ac551661da945787021d241cf517989d613a48bc545386de514c89154558bc64d92a28c1b906de5144a2981dd03d24a6aa29c7a3216e1bcc0ed81a0a8a306e497e91230dfa1bd433f90d303c6))) (q (q (ReplayFast.packedGroup 6 0xdbca4e549f86de527aa4dc5310581382e70580d51b214eae21e92a8a29b1e5c2864da1852a4862340c0dd01e50976a4d825d0d0204c41b78da11e7a035c75e8f1f217b0154171908b852a4eaa6d0c25d0d024534a4d90bd052a0974340836f0cfe1c846d090bd29360dbc33f825d0d0214c47a594fb0e421c4c171928d223a422c7aa8d2d298e3d4285ec25d0d0242f48a6c05529f542f68a6825d1e4d368685e8da0a9c7086433b549b84ba3c3aa12c53520c51a9e0bd82e30d4d4f5629a93388d4f087429a86a6a29b14c499c50e38a5a4532661c1ff03e12fbe298949a84bb097466193d517de330c6ea474183ee1d025f7c05508860dbc871844304ee0dbc003867f000619bc88386f10e8e1ac41eb92fb07020394a1281b1075a043c088804717dd4f56340819f1987330c12e836f2879330e9ea86811985531e23891e2a7ab0974703825d29c6035c1478ecc9c4f04440724e07852a15360ff91ee84bb09747ee8e0700aa389c1b7854d03fe0b82713c25d1ef91536713825d9c0e153402a829506de19fc37e8721299e53fca63827105c609722a6c54d1f3d3c060d8952c8a9b381ca8493dd0a9934161b281248a9b341402a85310a9a3c029b0d3d524cd1536095836f2962153460c83d707ba4d8465b5535838253daa90c0c7292d5426a848f9eaa1f2e4c1ae550980a253fe1b7867f0e263b062988ec0a9d7429497754e188ee1c2e1fb814a8a9b3b040ff854d0e15381e34094eb1c0e067ca70952f1b3d381ea758681033e1a0414a8e0704e2097c38d908d299e54d2703c0d70d02514470354eba9c6035c76654e38d023e6aa70c6812a6951ee1b7947aa9bb54241315419a8320112a6cc363041152e610c92fca8ff43d4923546b88ee42fe1fa814a8d0351ac85f94b90d0251fc9ca83f920c614d434082c11bf952e63408d628abf191c2af50bfa8d642fca3fc681087a37f2117c533045d51ae3408131205d01360268caa8d0314c4340947f28d552d60278cdaa8ff04c41608fca80db081402683dd02c601b41c150bf86de51fa2a6d0bf06fe1ebc869854ca93707fc92a547b80064aa2a35c6811ba947ae15c91eaa8cb0dbc883529b85ca098a09ec6cf027948b61f4809ea3e347c41c187470d6e1c8ca3d51b385c6422a74dc5e508c246ca340ce9b087604c4340827525365194390825f052a48b4787529ba5363cea74dc36f02623a6c21e946b1e7643149ca8f5107f234b4a3fd37125531db43a392a8a8d73a6c21e929aa8cb10f4a24c74521f64aa294dc27103fe535c8fb86f10d6a43ec07280ef082d4a2e5ef9148a18b14b4160c43d06de431416046819b5e10ec098868108ae48b43a28381075a0ea46f8522d84e61bc491650c5875a51927f6c29521dd3f9e10c91109dbb0dbca754ed984364442760c1ff25113a6e7808daf06de14c43d19117299e370a709c36f29d104ee27e9064826304ec0988fdc97a310fc20c4131826204ec79041bf84b2095c0224131837e04c409d81a19cca03547ec4131834213f40df813b17a2384c1b881311fc1384e09d8dd497a304ec3d0ce6501a63b5a338c2cb0bf906fe09d8371037e37540d084fd296a04ec7f041bf834213f409d81be8a833b6406b8fe688b73b7406b8fec837f0dc47f0819f1d3637520d0c13b034206fc7e042e183724a6a0dfc1bf0276399406a8fd91baa10ec13b854085bb39a40698ed8837f04ec7328fe101aa034c27c8fd91baa3b5c7ed843d07660e04a4d874683431e8409d81a106e207fc0df819f00aa42c413b8dd4837f10eca908765289237520d0c13b06e22f445e78fe10a6207fc27c8fdb0766384c02a93db0cfe19bc85886710ea21c4c0d082b907b60f641cf81f3037e116c17082dd0e753a6ea8790fb29b1067e0cf8fd89c4f3f8427c8fda9c2704ec0cf8fd91fc213e46ea878f1fb51e8609d8fc0833f035c76b413b833e04ec7a7454b8a96035c06a8e268a973b040698e448277067c2a5813b06e236bca7094fa827704ec27e819f1ea51d061eb91e08a97067c7a7819f027613f42a583711b5e53847a9454b8a96067c284454b833e04ec27e845f1ea614c48c7843f1b5d04ee0cf813b1e61067e3a0854b033e0dc474880d3287a3bd23a0c74109fa152c83247418a9604ec808428f8a620a3a35fd4ff0f45152e74d827321890ede6f484fb1c250b6ea6e84fd09f641f20cfc19f06e20edc16d943d198510de82880d71ded0ede1db819f05b64ee47cf42db876e067c09d953d2a5e0b6a218c2e50a6e432a1dbc19f1bf90b6e7d184fd1f110a3e0ff928a833f0dc49e38e9b04e60dc43a0853103fe51fc86887a30f3a1e6c9898f5905be0b6c35f86f30f424284147845f231e2f240cf854b294210dc21881bf076e1cea89fc12b01d244fa98ac52d1f414a2e17192890e3e433a3a0c74109f637ea74dd4e31d3543161b8946a9d371d043bac4fd1c011d0609d8de48e7f1d543ba469f8d3e417427d90148d3f13e427e900e827704ec3a08f4e827714c477f813b0e82142672180d31d7d0b0621e873e82770dc4a5c8e9b00aa0b8c88690c70d3e3a6c17183712972015488690c7256e4f6c3d687470ea203a409580d90a624314273953907664a2c1c0839f07b60f642a3842d0882115c2868509084619ac16084950bce04ec98a55398e8254e274dce9b0e82) (ReplayFast.packedGroup 6 0x78c0d246ff876606e437f5577875a178c2945541852638125abd2a905263d241b792a9052637dc21e82712aee0ebe8be918f26261ac45ab4293a9520ebc3d082e50a6e0ebc14994a9263a1c8c130914984e21422866cebd01a63902775ceeb1cf90ebe149843d075e117caa090cc875f45248668293075e10f422f95418a56463a1d7d2a9075e3cea306c195033203ca1d7d0cd0a560a4c21e94a904e247c417282610e421c6438e86b50e8a434c89380e501ce0e040d2860d075d433686682930a6e10f48a4845f231d45269548fcaa19b0a4c21e90cd08be14dc8c750cd852610f4a5492a905ca452486695412069433617285372552097400a801306de46948668f44a29310f4954827123e2098439087190d6a1d1486980e501ce0e045ef81a5075f04542039148852752a4a9d8dd52afe117c29b94a906de0b9498284e30f3a1e8c8c782930e9e1af48939371086a10bca508bc9076a0ebc30684df0d961a3c0c194ca8c1b199c334860cab3f0eb4a50557fa55237c2a54d57f06de52a4ac1c5312b05567622e8416aaff55fc9548fd71bee3d241388b5b2081565e0c880b0aa13161c2f685b6a91714bca45460fa18e1fb413095090c1d55fe02a8537267155de29b9036aa8b126481b52a988264aa2a86c5350a6e41baa4ec255019d4b4e2c385ed2a7d4aa621b81131fb93db60f581e92221044e089958c9e2b06c49694e1986de5432160ce9701a63bea089ce19087a3c54160836f255203a414a80d90256044cac48f6c82270a5423084170ece1db48a1908d0faa1c8c001925f01ee49440d685cf25664adc0ca83270226024411a8667276209b492552a986de55dc7b6850927561c8c9464f6d886e3db2930c36f2179391e16382a49c330dbc12e84371e2a5674723954524c20a5498292a9290e3862954ce0522a23802723d59d1e2a551414b959704ba0dbc00a8013293a13dc17193052552391aaa2c2c11c05521e29a9544a4c3118421d948724c13c56abf843706de55dc78a5151802a004c8a8455d8ae61572acec4371b69441e0279106ab330b8cacc53e78a6a4f9a877c29721dd566e85290eeab330a5c7f35597886e3692acac53520d9564e29a8dfeab233a440698ef4a72f044407b4f059e0a034c75850f185ce4e5c87890d8ab1f3b340698e5485830b04ac6c437209d1f9e2c387e68d731ae412f42c184ba005400982c10a5613dc2c684372b05562e14a958984e2097c39193aaab0f013c65542c1858255faac2c53720ad560e29b9068a55310ec8678723255156061698126aafb0a54abe557f886e37f2abec2e51db155ee2219052aaf31ddc234557784e24eaca81c6f30e460694a818260a85309c421e9428a12f14dc84b557584ea1c3e221838105ca1c3a99fd33f2755425e1729096aae709d4a1455718e460b94130554f9d3214cc749552d8a6a3a4aa4dc1b129ed4c1e98381a2886f14c4a638436a78f086c0ff805503e14cae02a932a886f10dc20993c7033d4f5e14c952ca18b0a5414c8fac886f526c21b8fd88fcf113caa74437a93655c43f390c506de09c4ab984370a5a4f5c7cd5311a62253daab9c7e72ae24314a4d825d002a004c13881ff287e47dc82b829927fe4152a4dd49b0fcd55c63d093c78fce43141b793c6aadf1bcca6b47e79baa43141b794df0fcd55b613993128fcf1f9c7ac4e0f9c1e03546ca556180a205ecab0910ca8a314c40ff80552375391e70085891c091f9e72387e706de370ca9d853121d21e8c85b911703ca49423f3c7e71c064314009825d002a13dc2c3858d1c0a38049cac273287d1f9e7018dc306de4314a6f852b218a0dbc0ff87e728a24e549fd8dff07f2342aa28d0c503fe13b4216843b28a11f9e10d879d0f3645f484e908d21a607bc3f381aea8a30974a9d8e01052a51448f68dfb04ca553a09ec05102f604f48864e479c8e4312ab5c4cd0bb555a62f693f52acf14a4ab2c2570b01558e2db831b04fd1bde92884610ded48262f19208aac31aec07d555f85ca315aaacce9301a63bdaaa8ce8f01a63bcaaa0c461290e4ada8a8c53922a143166d790c52a820dbc7a8955107f25564696555d8b0e553a862d0c51b5d556e29085faaab34dc49d555578ca655560c295538d1e2022aa8c43d2729553e2f685baaa9b00540098fe327fe3f7aaa5c5ed0bb5431686295418a625502aa4c67d256d551e1fc820eaa8b1e6c14d9543a11a4b92769c2e51da55506a6394faaa7f176ca9ec4cd029554e62de85b705a217eaa4ec52b293954b671b82951da1542631782650b794b46171829504364b42a7fc2952171506e23e847101b1391e1b794de84bb04c412e8e471be109760988e4728360974775c0d31dd10976098825d29fd38b671680d301aa3baa716ce2d01ae39faa7fce471cf9506e098941b1c8e3f2aa0dce470262506c817549f84ea3d12a3dc7190f224882a0dd3dd02623cec723ce471baa506c723825d0f41506e02a947b283551e623e91e2a83751e4a4f5193887a506c8c98746a9d706e4a75547b887a51eaa4fce4704ba3992735ce6b01a63b6aa3cc0d51fb2391e12e8e472a76527c1389479295b4eac39182610de606940f082c0a93f391c12e8508a8f3391c12e94ac9c8f527c6fe949f05c6391c9d5872304c209c47a74e4784ba527c723827105c601541b79478a98f)) (q (ReplayFast.packedGroup 6 0x7f45dd40359186470416487f50336065454f88c9152e05dc1b3831d06260c8418c8a9515362a640a4812506a6006c01a844f15264ae40ce8bc305ca2ee21a9c19503360cfc40e881b22ee089a0a4c19503362a64551881d103604ac26c8353153a166c5bd81491542181c46c814d8efa18da0a4c14d0292005a5bdc19503362a6401a8b112b562a4a46cc4d90c0e105424e48c99186066c0ca8177063a0c4c54a81d91535230e3fa82c90032066c0ca88c3103620748cf812491871fd41648b7b118605bc0ca80cb22b20dac19f935f11b20764464535f832a016400c82c9024a03f48538b17118f076446248c3832a230446188c696f71fd4164819b032a01e440d881d118f429c09247f58fea231c0cc819b032a05c400c80c715022dec1648ba781fa04925bdc19b032a206c40e801691cb2394471801691bb236c46e8016962307fc1008b7a8feb231c02b81708e4f1fd4393827c918f56bc5d38039005e4d7c0b8806f0196231c588835f02e52e7646088c3002d2c5e46a88d9002d2c461649159032a0a2c1b583191622076c0ec88d511ae23645848b9d16352c4616481951182230c00b80fd0545231e5d3817101964d7c0ca817306be0c6446382271621231e5d381712b5e032c0b9835f059245640ca88c7044e077c58b48c7ab5e2e9c01c802f02e2032c037819505160d7c11388c9160a23144638b15173b005c0ce80fd0c1b18345ce4ba7833606545d39573153556c618982f0974f4d7c0ca819b152a076454b9405152605cc18c8ba7153156be0cc819b032a2a04ad7831d00f205d2ad7c19b032a06645408abb2ae62b040ec8abd067e092c1134ba7833a2e9c1718bb8ab5b01e48e64729818e032c394521b80820b1c90d47298682064c0828728ab5706745df55a980f60f92ad3c19d0fd9569618c827ea4370c741b5824f2435568e0a19573862644e290dc2510081183690d860ca7a706640cb819b032a2a9c0178a90a51f0cc40c15157858a455a918c2e3251e4a22883c3730cfd2b663ea908d2142117414b9231255d184621f95728ac31584324861087bb0f748834ad795b22b5a873c1b721ce068a958d3d308313eae7728f8ba01a126480c47ed9d7e3d5c24c8f4a8f6f3e6c7d384991d99184630887ed0f6d37166e28f8b1f2210fc6e04dc59f564ac46e24fab888610f47d555a1815e133c059559385f6564615c8730ab1f096406653a98d2206dc9d4802caaff162c2145569867e09341b55509a6ca4ffc89882cb09f617f2a76c58b0896109a58cc53916314f3e51093cf0a8a287aa65c25703a152a61a082a4a8df0c64a765415858a0b2c2dc5407850e0bcc19d8156a7fb0c3c13f53e9899218b29ecc4bf085149ee4c589930736266a8c2c4eb24f50dfe8c2837ea78f0554262815ca30346042ee4fa9843208747d4539392fa24ec2a28982a6e707fc97c532b8096566a8e1c21b1a910ebe8e1818283cf0a540f38f6d075d1fae1b987eaa56b0cb49f446ff89f21bfa954c531278d4a2e1b8867ea4eb12dc9fe47ff8cda1ffa39bc66d0e6d0e761b8839ca2b7199c8ad47cf8cd21f3a930c4f92a11495629b932aa49f100ca03522789fa5052901c58b24e947c600c92268fa31f449ec51ad843234d23a5c21b0a6a1d2a8c6c21900a653fa8a4c53524a9079e85b908b03ce53fa856c377215944fe14c918c9e2b084484f4eed887a37ea74ec36f24c2015485b8bc98a623e7a5bbc31105e11e1e00784f68dff0f2cab446cba13a3b02359c4c70bc110d60bd88ee85270fe48f19203074d018621a80610f421b2c03084350d660a4c21e82c12b1e117420b876d0e46452495946cb886a0184a9d429384ba005400982930d96135a2aec55d026d1b2e03084352a7614ac98e86f32b22535c28446b3a55210d40308eea8cfb0a5c92346759d02034c7764435886a19d421e8dd48ceb19d402a84350526097499c85352a9a508c22e93728ceb4aa47e58435886a015489a9338886b10d4138843d06de1aca21ac36f1b5e537c6fe442f80aa19f49464137a14242348b88f150355045609b841a80c319d421e842f022a10d4149852b27261d9c8508e9d1fb643ec3b691ad00c23c8233acdd5086b045422f913f0d961bfc21e878f0e9219d49c994a507621d9c3b2876d21f2450c3ea90d30e4656847aa829923ea10d237fcdc3022a10bc22f8293052a1e1c21d8b770dfe36ba5bbc015002637ec700935b2b251e1e14a8f6d29491b2e009801504ba0a4c217852b09ad10be08a845f16ee10ba21ac2990b9e173412f80fb057a024ca3785ea885f045422f913f052617fc1b7918f21ae138c85b8435085e1aec87c874f1792106ca5594a108020ed424f87870efe1b2c347868329960d440498182875f0a543cd90b7219242340f281ae822b4aa47e592a91e7655fc1d78271022a1fe637887211d850ebe1d792a91e750ebeabf843d06de09c41d74115887a09c48f8913f25521ad43a290fb01ca039c1c08417022a101c077928b23ed01863e886f30d6e10f489f82930bfe0dbc8b2827727b24ad4073830b097a18e43fc86d902d6018400151ad802600548d68fe0a31b493c95b4b578b7a16dc13285e304be46342e64293a9520a4c5ab95419d32034c77e4b5785263f945ab9541087a52949c990f90eca434cad082931ead56861b7827121ae) (q (ReplayFast.packedGroup 6 0x4143f085e915de03e43ac87090392086c05083f281f30f0c07c839b0bae2baa082c7050eaa07241e180f904360e6c3298aeb0bb22bc204cc195032e00c400f803500de4f4c573819b152200e456d807115da032426e84db06ae1a243a9810515d2026407c8af10b7e175457785070bd104160cb8195112e226c0cd8a91014a005c07e813f020a16fc154413f89fe1612082c689032e065426d83570bd2507457740998ea61a240188197032a2b7c01a819b152200e456d806f15ce022416484dd09b60d5c1a7801f0ab603e42df8653100a1d8c1f9839b15d602642eb85e915dd03e605083c309fe141c96d8aee81430b241cd8aeb02060492038c197032a2b7c44b889b03362a4404484dd09b60d641ab834f0a0a01c40e4821b0af21efc3e387c10ffa1d7439786890786028400b80a507e22ba2050c21b11320b2407e80a115e2194432985370b7e0aaca22833703ca2b92050c343055616fc2ea940f15dd01c628287030f82493c8448ae90aae1334578406f806a00c426e8359032e066c0ca801f00e201bc5488ae70072563c56d8aed0a0a028457480cd271a094456f8add01f21c0c3e090890af608741008b7881f30d641ab81c9039608640fe8b78814314140cd8195032e2a4426e84db01422bc41a180f9249e422456f8551049608b207cc34305921f1c39783c307362bac08185d9055502862828195032e226426e84db06b20d5c0cc828b0aaa026c2bc85370f8e1f243978709078607241cd90d70f462bac35d9117020603e49238b82813713741ac834f0aaa15e4970865080e301c426780350062065c0cd819515222b9c01c80cb15b6026c27f85050b0a2bb204dc1970062065401a819b152200e40658ae700e2007c04d940315be08645c5409b832e065456d84dd09b60d641ab81c90e021c1c38187fd0e2e1cbc3e083c307320ff40cb819515b622641f48359069e066c2a8908915da159c2b18adf15e2088432880530a6e026a038c071032e0654018803528424704575409989fe141c57785d70bf501c622b814b006a00c40cb819500de2b9c574839b1712066c0188195032e01c4029889711360a2c04c86a50d761b3c05090a7175a2f341718138814306640ca80f3173d01c610c8bc480df508401ac0310332065c0ca8aa7068200d42658ab300de01c42688193099e02845d0810502962f72082c199032e211c22f917b17c102860cb819915622adc0cd8a7f2b1e03348e68ab504962aa42aa856f170208045f64071806200d40cb8199032a2a9c0378847033629fc4258105002e0284554825100e20332050c199032e00c4423884b032a2a9c082803500de005c0cd8a7f014203341b3824b155607645578151227102860cb81990062211c4258195154e041401a806f002e012414590a717162ec40508bcf05c61b3489b40a184322f1a037c19703320064105806f155100d60cb81990062066c53f80351552031c0374035832e0664018819b14fe031c1054031806200d4050813f02e10286a37803500620d043068141014205d40c382a28143050430687290c0e00d4018834106260a8c0c388170e52181c0188199014e02848e3877c82831ca430380350332066c0a083670626500c06687f4828300c430687290c0e00d41a08199102a05d41b581412696136240bc199033601bc54244d9828e13641258249008118363948607006a00c4145836906ca0b1c306934b2a3118360ba8815030e183240ac14302e9183630680a7014206649a5877d828e136626c877d002d18360cc819b102a2a245418a85151606740ef860c8feb2a1c54281d915151ca601a820a8c0f5084018406f96222efc0fe8b7e806b00c41a08035059203fc1514035803200c40cc819b006a031c02b88170082204c00b8105099e1cf485d4035803200c41a08199006a01e403780cb00f6568c3fa836b02de0c840c98105028e214439488572806181a428c19910ea2164448854917d11fd601880350196568c037807900320d040cc87f5027e051c4288017044e1362428d1550ef91fd60658019068206640c981052806051c26c87290efb215c303c1d910b5136642c81d910bd051e435886f002d00d600c8031068206640cd921b00822a141639405150e0764545915909a2095c2678a8f0ade2a342ac8bea8063066401a819503362a04018807915761fd40b7801910a221340a38ac103b22af40a482c517322f3c55f827117790d4e18e820c806306540cc803510a221343fa835309b22aec58880310efa0c4c18c8ac1157e076455e8607280a45dc39e477d8fea00d40ca819906a6136455d803110a221340a38035032a06641a984d915762c440cd8a811582076455e8149058a0b1c55f8607ab562ae226cc31d040d00c60ca819903362a040188ab900662b0c003800526960c4c18c8ac102be2afc0ec819d157a4e3456284bf158e0e941cd8bba86a7066c0ca8199006a2a041b3825104962aec55e81d915824d2c3fa8195033200d4428884d028d052619f930e806b00d401788c30fea05241648195024a05dc07e8367063a2e7402d80cc82930b24ad28035007600e446191c1032a13641898353163a2c8458d81d9162a4e3458f83a502911366461817686a70c4c588819506a656ac584435396220764ad5819516162c14587938d074a2c340a4c39b16fa) (ReplayFast.packedGroup 6 0x1b2418182330e4a0d7413d8b93052e2e6a39ac27d10ce211c42d81a900f2215c0ce8da7087a3c4213ec199091a037c08f86c30d921c9413e830312a2286c0d48dbf04d6369a13ec27d033a254411a87351437250403c88a492a324ec03c88a08e6b06a4195950e8ba301740048041003e27044cb892310f228544b98199046a06a419585d1115e01e44a8819d06062edc39a45d1860a036c25d816d172644aca0542798be60b5c00482d5008e010427582cb05a217bc5d38397079e2da427a85bd003e164c27882af06ca0da41b080cd040e05dc1fb85d102962c2405384bf099211e4178862d04f222cc50d899712a2248c5ce8a3e9167227c451889d11662e760ce8af09437007c25b830914362184570848d01ba1b5250dc3090012007c009800f16362e8450d8941173a215c0758d88974312dc4298911117e24a424681350da9286e58d819d1afe36a474e8d9884f30024275839717423eac4e48957133e286c4f18a3f116608ec0ce8069163609e25d3c0130012011c5b4801f0b260abc1b28369174e081c0bb83e306f60f245d0878702162eb451d89c1132e254443c88af01de036c0ce8d7e975b004c0858bad24ea229444f88a31162067458d80ef1afd2eb6430885710f62c6c0ce8dbb240a36c25d3c0090082164c157805d00fa01ec0639155174e0f82184c2ff06120c1459c4ba7802600245b48047003e0dec1e48ba10f0e042c5d389731382265c43c8a3b115e06a406d8bac974f004c0858ba71142229445188b1108e06a458d8bad81de36025d3c4b724ea218442b8b1b033a1f2a5d0c92310a649d444e47878996041c23f45d186ee052c26585d10f0e02da2e8c5a30ba217d216fc2df05c60b945cfc1812aa6193a5ccc66d04861cc25c4c599057a179a5c1c33725992e06009800f050e0ce454b4b7f852a25925bed4270ad12deeaa9865281f3500407c822896f327141cd89ba96e309241134b6f80260424967810c96d313d400988c296cf13d40098b4f88d62ca653f814a964f06dc3064b2183fa446258fc01f004600844c58907163b14840ea43ef834a45cc1c043ed8802266c241880d133e12b45ef86830eba0fbca5b83ec9637038406f884695d32ba449e4b1994ea29242cc89ac962b13d42758285059e558a588c0130012003c4f1812f162d2c366d38dab181e36cc1df81bd122924be495892f0a022452585c24f03a12c26009800f031a055c05b8155094a0ce418a82f2960b3c9c7b582751b692bf64f7855b12cd2bc6009800f0fda2b0c0ae4aef9b723ccc7ae84431b612bb61718aeb85ca3bf2574c95101c2227a573ce0104e23f8256ecae715ba545ca5f4ae7a036408421f8de895cb09c46fe4ae395c609c413b8ff495c738541398dd895bf0c7c129820895bb37a4a8b8e0895b72b6c138952495b7376c1398e1a958f37841398e22958b00240078311041652640414ac38026003ca034ac18012003c0438cdc957f0ffc1f84abd848e08a255dc31102b92ade009800f061e501a55ac1ff19912ace2a88650956322bc1be88aa955f00fc0e84aab80c601944a54aa985e6051a551c5ff05e52a866c98dcb052a377a54fcc6319420a5c63a4a9d89fe00c45b88bb5037a2dba54dc24501851f8608487e102192a660c38108952f055c18982f2952b45a426093189527013c6694a91835e448407d4a8f8a664c2a545c71b0ece4852380c45d0262001c38d8721214243ec3804a89864205ca541ca83188a314c13a8c0e950b30f46498c4b192e0a3c6384a83950631e413b8c12950709cc1388c1e8a7f163429c853e94ff130421549f58b16236622588c291932da45a748c3a7b2109a44dc1ab221e0e8244cc9f313ea13da14fc5ad283e17f414f810a9123497c986925090eb49ac316485f8cce0cbc8cc485980fa4f82428c05b031a4b2a425c0192339205e2278471102b13040a547f5830e474c08487e1859204a205ac33f01691efe1e494948f0311c495c477d95c62bf23b0c59108451d6629894248e5f20a40d4882489b3001c26c47298432430c917471786de000a383c04f03fa4a449204705843224ea380d211255d1b3e1f490a88d9b06dc0d146a5835e443c1cf460d86e2181e85281aa8bb3025c854456fa20e1bf21a7c34f2239158e138921889bb09c498844db86e2454a26cc38d08510f0e0db90b486b30d645b380ed164d0d6607780eb16510d5e2f292f6869f423c923422da11a494a110c21925f1083612d81ae82eb163458c4151843206aa0a0c4fb0a5104fe1de850f26d20e7a07ec25501a103e61b0835f04fd029616781248147113c93c845081333ba4aa2902a80e312b4037c739006b1e0424f4031806a0b249aa806f006a00c40cb819b032a2a449e9889b112e01c40518099002d02861cd83c2813303f419f82c9054501c60cb8031032a00d40cd8a9100722b6c03780c9018e225c573889b27a6137426d835906ae007c56f807115da02643b0813f01f216fc0a080a115d2029400b80fd0551050644b889b01120b241e187590e12072410d83f315d2029400b80fd05560d7c19b820d15ca076456e410587360fca07cc195032e00c401a806f27a6066c548889711360b2407c8ae9014a2e9c00b40f981321d844018031032e065456f803503362a4401c8adb00de2b9c04484dd09b60d641ab834f003e))))) (q (q (q (ReplayFast.packedGroup 6 0x124420085a9135a19a425e873a90b32d9c1e946c38f162c3436189071312262c0138c0d05c6304a3c5c00909d64a12361c0130d860fb48aa80a7020e21640ce890d12221e2c45f485992822514460878b84b603ac364c12d1c551b0e361819d128225144a381a904b6009c62c46c391fe076448843ed9206067449d435984f217bc2f984f5002613c416a82d105960b5c157836506d20d841f6885901a2033c02e807b0d920f7c0a5810b07a60d6426284d1014e0634178862d11660c2436180db0f1625dc4b7896912f625461cd80988f1725443c5878f03521f2c5848d828f970a5414b8d948f1f243401389ba8f1730343dc8c131842306c8788c228d87261c483898b12c6009c361435984f20fb42f9836106d20b5c16585ef01a2033c1ef814b07a6004c085836505a20b5442c807b0d9201742c9800909d6003c15780b714520844114878b0986196c0ab82f311660d641ca85a904fa1e3c4cf927b01311e3e25e80db0f961f3c6c093731b190d66514814b089e0d623c5c4f127150f7e00784f107bd1b2627a8013001e13c4430885310ae067436084cb099212fc0ab888105e218b457846c190ee219c009814b021621ec1e9887107363d1c72082991e3d0fb613c85ef0be6164c27a8013001213ac16a82d105960b5c157836506c21b041c983a7014616f41f684cb02161e2c433886110e221cc43c887b10ee0df41cd86c91ce60a547df478b874e13ac00483930026042c3c789570f16262a4abcab11612009c62e8c6f182e3124a978c8a8f1f0e9c2758009072649ec3c58957115e05dc03c8a6514261e3c584c90d01de249a3c7c027033a31345868c470f1e313a509c94f073625523c5c9bb122a27f44fc80ef04f6037c5098b0c87db0e9c27580090726004c083847f07da05dc03c878b14520d661ac927b14ca24544fc8ad3928e037c0ce8b0c94cb2b4c1cd892114ca253a569c92712aa2996013819d18490d6623f8a2915620d62514cad3138a03ac473478b8026041c1d384eb00120e4c433887110e621e443d8877109a0df41cd80f11ce50fb61d38013020e11fc1f6878b0e6a1874179478b874e004c083847f09d600241c98a6506b22ac456b8ad314521e2a569c0ed01de2342558ce731d020efc615435988fe0d6448a89fd04f639040db8c2a94cb0e9c23f84eb00120e4c93d88af0fee255c5868359122a27f413d8a13836e302a1f6c013020e003c0ab82f10e6a0fb493d87f7115e255c4dd89d706b2096c6c1495794520e6c4908a1312ae289a514c927147628644abc02706fa49d2457c8a911620e6c45647f781be036c45743ed83320e9c275800907261fdc4ab8993131e0fb44c5495781b61e2a3fbcde31b0e374c74e8d9c8f1713ac004839311522ac44578b1b1bc51cd60098009001e219c430887310f221ec4268147108e12cc58d832d01e20bfc09693b28d8309e42f9800f09e20da41b080cf07a6052c1efc4cb099202dc9c5822884fb274c4d6888d14ca23e44f688b909620cb407582ff025a036c9d942798bde17cc2c9801300120b5416882cb05ae0abc1b28369003e010402382790b5209f44ab83cf06f60e14225878702161cd458483df14ba223449980ef090e09ec08e81a90d82260c36e9155014e022447c863b865a06121efc00900820d941b4830714521e2c439887709720ffc5a68ad30c760f7c3ad87f695a7150c2a4858504122b4a5a6c05d040e05dc42b8069108d28a61b283691452286425c83ff169a18ec3fb875b07be0174103817712aa01a44584b4d86ca0da42a185490b0a08245a8478b8332007c157836506d203bc243827b023a1b143c584b9097a246c45581a902ee25b406391548f1719a43c58585169a284c2018a1e969b0ffc2048a2e9613219c4de89d3138a26fc0cc84b907fe19a418384870e721fc431d85430a9216141048b4c8e6b13d4009800f09e20d941b084c1099e133431182f302be05cc5cd873510ce25944de88a513a627144e488d109720c3406d833101da2c2239ac013001e057c39a8b92973702ac8aa4b9390b622844c1897712f6231418684bd01b603bc1968b09825e4eca4abcb670f2a113a4a8c7b712ae07644f1480d921a286cad389c88e6b13c427a86230d8624cc49488bf1dc22442361c1a90f6e299c440829d14a109f600480470082007c157898710c2241c4d6827d079e1b0c4b181a90e6a052c4cd84cd053a26c239ac963135a13d427884c7097e13242b889930c46267c4d8855b0c063ee2361c4f106d20d848aa82290156478c2e8c4c9271509f633488610332261c00f8013070a0f24225898f0f0e12e4085899b01de121c08e86c504f61e2c0d483ff0812258c4c9936b134509ee7298e5f08ba395a13cc2d700120b5402085ef0be6164c27a84eb05a20b2c157836506d20d842de8b69174e0e5c13c80c722aa1744361827b04fa261c4b1880d120e228c0d480791ef224f40ee81d9219509f60048041003e1cd4433827d12191cd6364872501be37b414b8dd08e4b214c0d4885a8d933c2c6e082711ef11b0e004800f02c2440a13dc0090082164c00984f104f6261c4b18861120e228c0d4807902e624f40ec898905e6050c30c8107119616142b589b101d6268c2ab8e5a84f70024020801f0e6a24344298903113a066424680df065601e408f88ff0d86) (ReplayFast.packedGroup 6 0x51d469a46b385a20b5448382d710a60b2c486814d09ea004c2f786b310b2052c0858927161209e42e38937098610ac13d8923852e2356731845d1ccd21660a686b30bea0b5416b82cb05a2241c2f7892110a6243400984f106d20d8426584c9020e22fc49b80eb065a216448a851b125615a42aa8eb51cda21ce14b8e5a90b322fc490801f09d6003c1d680230802149c40f91cb011202dc0c282290dc615443b183f08d670b5c16582d5029a0b4448385ef003e214c486800f06ca0da41b085bf0be21acc23b85d309960f4c49b88bf122a0cbc0758023103e033c04480b7030a08a43728551100e194a359c92109ea004c007814b0bc2249c1e986570986134448a82f3125210ac1cd815f013117be27a84cd0d66214c4868013099a133c2638937020e28a449384338b8e09e67388e4d04e63ae20a6c4f5002613c416a82cb05ae0d941b085ef029a10cc3238279121a214c26084cf098e24a42158107117e28a449385c71ce23a8c16f84151222248c17985a90c45211e40f86c18046245213cc14d04f217bc2f982d505960b5c1b486c08f170a6414a8c688d83004c26784c7020e1b04433884d10f603c41ef46c1898e133c51483df0d8200843c7882907a60fdc06746c18d8230ba1efc3df153e1b0661281b9184d0f7e1ac83df1c76070472c43df836e0f7a219c14d04f217bc2f982d505960b5c21984f50026133426084cf098e224c4ea8107085628a453086c107a609ec507802712ae0a5c61a46c1899e23f41b4836107ea0fdc11480cf130a21140d4808b00422fe2219c4cd126d0f7e0de82971ec90d667b781b703823e020a6c2d706ca0da40a683590f150f56012887086b30b5c0a683591026216443982d510a60b4443082cb10ce09e42f785f309ea13ac0ce83df0b7a0f541d38871004a2ac457843df85aa0b5c0a6885305a221840ce81f706b2204c165886704f217bc2f98009001e0abc1b2836906c216a443c88470102525c53283df11aa255a1efc879060606741208877080a219c0098009001e3dbc12d81470d820bcc0a7861902862da41ef8881112621342559335011a10cc6974a65981e284e6d381bd1b65211e0bb88471636018c659485985ae0b5442982d110c20024007836506d20f5c42c85a910f22d341048857010a06740bb8b1b19652166409836506d22234363878b8412215a363c3d70012003c0fb819d00ce15240428cca829b0b54363892105a2241c165890d029a09e42f9836506d20d841e9814b0b0a08241ef84cb125623fc8aa88bf0cda08fc181878b12051b1e363814d06b209e42f982d105960084413883510520d941b4836107a6052c2c2820907be132c41e882322aa206c3368243060620943c5c09725691b1e0a6835904f217bc2f982d505a20b2c157836506c21e2c2d486c7121a241c49188d501be304a363c9570d8e235442c89c101be30740dc8c0e8d8f255c4c3882713262e844cb8405048231a4608848d0532037408e88a30d8e05dc34593f08f171e2c486890718e2235642c8297173a315242ccc4304e230423c5c3d312ae13d4009800f09e2052c25f84cb099211e431182f302be216461689b701d623520a6c35904f217bc2f9800909d60b5416882cb074e05341ca878b085a16a450989bb122a18ac5328a9f174e06e46224a139426009c011881e94270e9c27a84f114ca2e9c5788c7b18de31cc509845d28c6249c29b84c9097e188c63e4ba797422e9c5ce8271121a06e460e4ba7981e312462a8c4f189a0a5c22e8ad915152e864c38907153e0a5c0dc8c5494cb0e9c27a84f118b231a462e8c4318223184138946324f614dc26484bf0c4631aa0a6c3a706b209e42f785f305aa0b44165814d14ca2e84486881f0046280454f8ba704e22e746084ba798da0ecc6374b9d84e20a5c6104a65930e241c3158a6514022e9c5ce8c62974f06e462d83b318b92e863158a65140209c460e8ad383723042500cc491eea311a0a6c2790be60b5416882cb137624544c5862b029a275c12d8957942631120a6c2d113160b5448a82790be60d941b4836105e20bcc0a685a913f20824569414d8bfe04ac4c5859309ea13ac2de8a0b089e0c1c20984a7140212bc0a6849c90b32e4c1718957037230fa315c021004e20b21acc2790be613d40098009001e13c416a82d105960b5c1b2836106b221641d3878b0c5621c4433886110a62da42d48a6504b6051c17882f32572128c3614a6595e22c34509462b86ca0da410483590be609e442c878b074e17bc27a84f105aa0b44165836506c2299431582f12572129c96a85a90d871324311462b86c20d9416582d105aa17cc2f7827906b221641d3878b14ca13d427886c3094e4b542d4862a94cb0bcc5328987120e26244c5802712ae284c5c981b9173b0a5c6504b9385ca31aa532ca65121a2454488825b16a32c346368c6f076631d2586cfc3077a0efc7df4af1988a3c7c1de8f2494cb29944a289b713ae06740138c451563315414b8c4294cb29943c7802704b6251c0ce8f6e94cb255c0ce894104b6284e62c81b918e9255eaaf8c448d8717cc13c835910b20b5416882cb06ca05cc36188a91146227445288a7113e009c12d819d18891b0e0cc85f304f20d6442c82d505a20b2c16b82af06121b0c06d80dd130e241c4c98989131624f44cb823b064a)) (q (ReplayFast.packedGroup 6 0x72c28d804706122a0c4c341cb83920b5c165880d0e5e17c401285ef029a0b5416881cb04fa0c263d3927d186909f61b4872f05ae0b2c16882d5029a17bc01285f10392072c06780d109fe0abc1b28867130e26fc4e68305014e1f120e5d185101a13fc27a8013001e13c4157836506d20d841e681cb0aa215b42b491550992130c268865b0112031c215864105e6081c22683e302be05cc459873504fa0c2451486690f0e1c2455889868f0f090c11d89588e132d3495a88f0839708a40e38725060a06a44be824308061c240e587030f8215ec322820927251c260d489630db308241f64305930e27344b28243249e1f1c3e486d90e12072c0ce8941040e01f402e8a1b137a0c1406d84bb02d9072627f80250bde053400482d505a20b2c16b82af06d20d843c38987137e1acc023851b139a090c20181c90e061f042bc924f0aa208a44b247878e5e17c401285ef029a004c00482d505960b5c1b2836906c21f7c02383cd0796146c41e878708aa2da2440c96f145e155c51b483d907a13d4009800f09e2220411485690986196c21582f3089a057c3db8dc5147d220641e84f50026220426194770539220600780b709ea004c004842b089a3714513897311ca025c69d483d89ea004c27884cb09a213142b4842b04520a762268dc510f229344b9829d1475203600981070996042a3efc013019e31643c58c270322041a397c5f1004a17bc0a68009001e0b5416882cb05ae01043978c590d66261c584878b22aa565c613472f85ae002416a80410be2009427a8013001e13c4165836506c21cbc058883d099613440c8818d098a146c0a582f1085618b461687a7137e26ec4e2895113911e9e3c5829b18f51cbe2f782cb22aa1cbc16585ef22aa1c9416b82d500120104012814d05a21e9c4c38965011e301c5fb827317f51e9e5418b088e4b26fc0d4896e838f1c9443340258bde053416a82cb05ae007c0e387df10ce21dc409802510e21e9c28d8885107a4554392880c907b003c278836906c202cc058822909a215a2406c4f122aa15b45788559011e34fa3efc1c7163e007c2f7814d002613c416582d7004218ac41488350f4e17c428d883d0fbe13242658b9d0ad22114083881b22aa15540758af10352396a3efc021105213d4009800f0296042c41c80ef04f2171c42284c309a210ac058827b22aa06a457847a78bea0d661e9832588ee052a0e3c369003e033c58f85ef0026002400784f105aa0b2c16b82af06ca0d840e385730f4e219c43b84030fbe02dc4268229032a15442b483250cb62aa2192c24304b60c9417d835909fe44a23efc4d111011e9e1b4801f019e071c2b98b9d0bde090c0688b1f029a13d400984f105aa0b2c157836506c206643e284d1031a131405382f1085618b432088dd0f4e20345168a5112f6299c2ac87de901b1edc0db87ec8f4f01744ea896513a6203419980db0f4d1f162b98b9d0bde090c336808900ba053427a8013001e13c416a82cb055e0d941b48361016e08a42a885690cb6130c32f864105e610ac2fa815f09fe23745a689bf138a23444e4880d0806121c3e24b4d833219b40098009001e4ad44708b1708060c9489448dd85f60c1c4f641c786d2007c0678b1f0bde053416a82cb05ae071c2fa8359169a16fc46e80270b0a280a46ec08900260024007836506d20d84433888504b6160c5d681470aa2224c44082f1065e194c426812b10bf201c37293b0838f0da400f80cf01122c7c2f7814d001e0b5416582d7055e0d941b084ff11ba219c4428bad1126199c1978881016e213411481950aa21914104888d10ae0c1c0ce823b10be1cc438187fd0dba071c329829b0309220627a801309e2132c0c684c5014e0bc421588810e4a18b43db48dd8be20da400f80cf163e17bc0a682d505960b5c0cc80271742146c3c788dd01de03ac4fe84cb11b523765d68a0f065e199c1d384f50026003c46e80b712d2132c0c884c5035227f4215827a91bb02240098009001e0abc1b28369014e23743228209030a282c4a386dd060e08ec3984bad801e0da41b084d1016e2e9e2b28228974313d400989cd173a052c0858a5501de09e42e38a71098610ac13d81b7052e38f258fc01f0bde053416882cb05ae0da44308b1f004e209c4c580cf169a13fc5d0851b13452e864c98861130e004c278836906c215cc1218403173a042c4cd80ef1742258c2b681a90ab2396a5d0c0890452029c2a888cb0af20cb48c88184973b003c278836906c213242658569045202da5a6c5f529c20f4a584c8271326003c4b180b30352023c5fc4af190b6008441249339f5e070478b46b398b2319c1398c428bdf0b542f78933029a17d435982d710a60b4448382cb00262bc428d8b4d02162c245584b4d92562484429890d002613c426484cb126e15a408388bf0aaa03ac7368e5b052e09e2578c009008e2a0a2f7c2d105aa241c0a682cb05ae17ba499c2d105aa241c165890d029a004c007836506c22bc432b84c309a219041798929117e24cc488815f1dc12bc616b82d505a2241c42982cb121a053427a85e108f6132c45f80eb15633a5472182731cc92a7e0a68a8294cb207c00480411242214c4868013001e041c45f80b101d602345fa4957984a30a41398c3290b324ac40f8921001e13c449b85690aaa08a448180b3011e) (q (ReplayFast.packedGroup 6 0x56c1f38455070a461c59e85fd169219ac249841306420c7c18d8af5032e0c5459c83670c7e16142ff84a1168e2d14204813322490f9e18d82bf06420c7c57a819706ce164c2d4844b16920f9c3358493167a123427f85eb0fc61a341ff8409167e2d1c1fd8580891b0f3c1fb816d88d6052a0adc2bf063e0c6c1b3844f08a20e148c385930b522cf42c28b49168e19ac281849308121e9c9f9403386360c7c49f893d144e2b3c1908af505f201740ad801f006600f40638b2b057e1ee45a0816d1096016406b9175010d05b618f831b05f20c8457a831516720d7c36c816b0da61b5c36e877f0d8a05b458984cb03262d0c0748487023905b618f831506362ce4193818101da20f45a1415b86360c7c5138321062a0d9417c8367019e056c02b8089127a2bd449f80170e2a01dc1e8870b167a132c25f846b15362b8422786df225628fa0adc0570112017418d831f159e0c8457a831516720be4003808702b62d044a8848d02da1b4c36b86dd0ee62a6c5a1870b06f611242228593082a18fc5a28617098a2d2c5898329025a060a385c70b07a12a6e59c84cb097e2c4c570831d864e060a0adc31d0e16056a513c365144d28fe0b5816900ca25445528a27807604a21c8c31f06360e4459f831516720c9c37288071551255e18f831b07222cfc1908af5096213045a24391863e0c6c5138b4315720e44369877f107b0c7c18a831b16720c8457a812d097e2d14264849f9696182c24f439186360c7c18a8b39064e0c8457a812d0cd6065c1b282f902d2255c5a089510916049450d80e9072220f4552495786360c7c5138b43062a2ce4193832115ea04b4335836505f212fc5a284c91696255c2498acf024a03a42378a3e92af0c7c18a831b1672182c193832115ea04b417c836712ae2a6c3284a27863e0c5418d8b39064e0c8457a812d0cd6065c1b282f906ce121456586df0dba1a3c8958ab902d64f8c341805d1676101420183ff154a2d1c59e80d1229e289a55cc31f06360c8457a84b115722d12565c18101d203b40928ace92af065c400880722561b94346816b0306101402e808912ad2ae618f831506362ce4193832115ea04b425f84c316862d2c2e08ab90ca6201c372818101d203c40768b37237e2b3a55cc31f06360d9c54d4aa9899a13042638b4b168a2d0c3058a9f8b82193a54dc5510aaa16045a34a3f83021b7c89586dd0cd6065c0b5844f147e1a0c247849316762b3c1c28129167a00ec0328aa4947f10041ff8b3b070a2cf2516c5a90bf11b660968133162613145a2439185f21b7c895816b00ba1a3c18f831b01c224fc216895106422ba41b28367024a04a401d802f1676122451684df0cda2d1cac7917707221b641f34a2d863e0c6c1b38407081a2cf45a38a278b0a45041f34a1b96720c9c0968365030203a4092497b880e1ce4895816b00ba01944abc0cd15490e464a880e1167a1b7c36e912b02d60174068803b07222cec203837d09122eac341495192a22b3c06e8b4092a3038406d8ad09167122c5c4483d832a101404686ac902710549f7480b89ca46223f6c2d7024d1f7e8b69176863b056c1c2846b089d020e00c805723c20c7404147d7872656a402247c985ae17e23e3c5c70c9d1f163e287c7159a03c456547c781d603b459947c5961e2ae40778b068f4f0664249868c8ba7174c2fc47358cda0ca42aa860525591cbe2088a9a8e4b1c947a08201198d1c960ff81fd19d91b6621683ad00361f5a315c0ed023917be2c7846d085510ce23580d50dce131408443d5861e0ce41b5429d83824d84906414d86e2460c957402585aa0b4416582d7002613d40a685ef004a130426784cd098e203421585e10bea0a7421988670f1e146c1ea443389ea17842198a29109a03c443d44338c561b640108861112610cc43d46d9908a20e421988268c57007c1b48b9b019e0fdc31581b7035239344c285c712ed18ae13d8e3b1ca23974139899a87ab007c27a85e109e20da443389d5138a2734514802110522e6c067935d12ca0fdc2ab827b036e392214ec14d0596009426684f5098e17842fa8013098210ac16b880d099e17bc00484f105aa0b441ea8041008e0f345cd851b089a15ac14e8867139227544e28965139a27045148557082a3a7a14ec4f50bc20a740d481c712c626144bb8a2908650f561ea83090d662b5c61343d590ce261c5148956860b18ac1ea881283930a648a54025804a07242f7814d05aa0b4416582d706d217d42c2880d06ca0da41b087090e5e08a418288611326268c4b185590352396c07580ef1196132c4cd43058e1208a418287250db206a410e8d3704e63502392c7251e1234a429a825b00a608740fa880b0d0a520a392c4f50026003c0d4872512fa15544c286570992130c26882f312f610ac0af87ec860b0c1478b8f29052a3922182c1cb037241fc1398ff28397072c7da40258392053416882cb06d20d844c389bf004a17d413e89cd0e1208a44b285591f6a3c5c0e5c2731f05009616b82cb10ce26fc16881c9004a17bc0a6800905aa0abc1b2836906c2072c02085f504fa2734384822912ca0c140dc872f0ab246b2397c36906c21c2411484f5001e2e7405b84d10bc11c26278865f0ad109f61b4858483970b2c1688987004a2a7a0e4c025029a002416a82d105960b5c2f8880d0392) (ReplayFast.packedGroup 6 0x1b743729593100e289c3278aa31289227612b825906ce08c447f8bb1103e22fc371808b0d1602f402e806302ee22725d8c25904ae207c9cf88be975f004c2788bad82124de42bf4bab804a5074151941310c2224c42b8323067e0d042c181d30cce0c0c42d884d0aa2214c11981950ca60ae48a24ba1804a17ea3e5c7cb1b052e761548a0f13f2262c4dd887113fa037c07785c71b292e6e278938b0afd169e20086670b4d2e265c48a01077e0ed479f4b89988e3cd40de8f0a95a730745698c0e82b3101c259815896d7199c19991989267199c956478585ae17ea3adc2d503a51cee33383330e75169e25984890f1a1d6c3c245a384fa24cc632427d836e06e464e406580ca0d9c32285a304fa169c9ff857e80cb168c13e806527fe160a5a6caef15c606e46e24b4b9b6238341398dd6968f0cbc32946998d32119a55ac19d15dd17de6678cbb19c1168e2c283670c850bde55a8cf284fb2d1c13e85f70b4613dc2c2857f06ce0bda5a4c66706522dacac94b478b4e01941b485f6968b18743214b43866a193a5a0c277244206e4a6187d2967f06e4a774b3d8982131405b4b3b8bda13949fa94cb0a512ce610f93c2966f163c54a4b33889655fa595c37109c52c8e9809220963f50044ab4b13801a001c57c4b0f89ca13b42dd4b0986e64762583c3a915eb131c1d34af189fa112c2c5838f09b20e523b5c7df0ed64452574c4a30bdd2b4629c93bd0ae20934a014acf86ee3222566d14329992b2e14d8a9095731ed495291d2956716441bc912e955305e422b810c954b001c54dc4711651291e2c7847128ed28fe6e281b715dd289e11d830306b9286e15a80ef023526ae19c937692f700eca394957861e455a3bbc6830eee1192393c59b236e03843934951a89a131c107493f878e11c41d4483d86ee13da33dc67b082d1f8e13a947b25651ee612f951b1c4d1e9e1af8367044d1e4e29f87b68ee71d9487d90d30fa11dae18981768e5f09cc0fe91ec8e5b086c979402b805606aa385c29725011a663bc8802805b1a6401646db879e011a36cc1b9052e53ba1abc29706ad1b5e95d8f568dab115c95e838086ff0ed40db837e8da711cc2f446afa602167a34dc68f1d2e11cc81a468f88e211d473e402b811e00aa2f4c4e71651145e12b93ea8a23195429c856a89bf00ec09341058802041226ac0970ab6555a258c2d303a10fce2018559249e1dac1f9449f865e170c32792490bd107263e581c91b01124627e858b24e1123e13882751d8d038e13a82612a36038a246c37116460e7a22cc1b707cf0a5c86d42bb8576361c6fa8dad1ba6542c6f942bb9f960aec7418e87051e390215dcf3b2a5e40b2011c40f0922008c15d80db232d0e469d086af0e5d0d6e00a84cf098e04220b4c01123c9056e0ad89990b2e291a0adc59b0b2a26aa0acc48906fa1e4a038c51b0bf501ae2d485fc80670c6c18f893d06422bd418a8b39127e0d941b3803309aa12dc2588b41168a01ac5a5832900e22d242d48a2d0bfa13042df84ff167e05645a385550ca620143e18579048618fc595861b0a2e135a0acc0650b024ffc31f4071863e0c6c1908af5006612c45a28957098a2c4a035c31f06360c8457a80330962130c5a240658a221612019c31f063600cc59d832115ea0c5459c82f906ce1b640328b3d00e201ac3338b4b09a2130c0ac8bb280e30c7c18d83650912123c241849116822d245a18acf0b5228b42fe847b08da049c8c3844c80d7101c36c819712f6137c044868f063a2c4c26284d1168a2d2c305807080cb0c6c18f831516720c8457a86d900662cec0cb82f906ce0f5c0328aa500d62c4c193815b101205a41ad84df0802103459f8b47099a13045a58b450b02182c559435b86360c7c18a8b3906422bd436c8b3b0cce2d2c26684c309922cfc0ac8b4307360e945d74169863e0c5418d8b3906ca1224247848316822d245a18a2d097e13242df8b451696182c327415b85f20d9c36d868f02d60c7402e8089019901ae36c8197098a134426784cb168a2d2c59f8b430c16199c194840127c6120c346872d0db6201c175816b0f8e013c12f806b0d361c62032c31b063e0c5459c832115ea1b640198b3b032e0d94207806502b62b3c2488169162613142688b451696182c333806e82d30c9c0b4808d167e13342638b4b1686199c076930282d3060c37186dd0d161a0c1ad80c282b70c8418f831b15ea0c5459c803316760d94032840f032e0d9c0b48b131436056c37183910d162d2439780c3168e09049f58b2a82d3131426884cb28422d145a58b43166e182c3338329090646543e3415b881e065c0468a1b167e1b7426684c716962d0c33384830d05019600f802302522b3a019c2f906360c7c18a8b3906422bd40198aa50db2056c0b58065167a01741f2415b96722bd436c86d30ffa1b743bf815b02d22c4c193808d03022cfc26384cd09822d0c5a58b450c16193c230849c82d31314268849f1689056e369877f0dba1ff436d8b3915ea1b640cb8a9b16860c7458984c509a2133c5a28b4b167e199c194860b0c9e101424e845909bd00ce18d831f144e2b3c1908af5062a0be41b38033019a0344044801f007a2cac15f816902b625420b4cb3915ea1b6436a8169090e1b4c5a186dd1535056e18f831b06ce00cc068803d165603345138acf06ca)))) (q (q (ReplayFast.packedGroup 6 0x284c1b5915912ae287417c808722c60ec448d84a1080e0df425c844d11c6456c52643c5801213ac1d6839321da009427884f50c4a188c2f083370c66004c15181090bfe0eec2fe8a1306d6255c17c8a1d22c6246c250844d147e45642268407004a17f427f84b9269e007c01883c50eaa2904333878c948324dc526895f156a26c251fc489090628ea50ec4c12779284e275857d0a4e092428843bba1da009427884f50c4a188c2f083370c660a8c07485bf2a960eea319cb77029e2b121ddc593075a0ea400484eb072613c427a86230c4a17fc3198a151426120c52e89550a92401c1dd901e942b28945108335266e200440387f10dca075c0c088ab025656c2509ca1126f612e2319c00909d60eb41c988c111f2239c46f854909062f6c3194a01a1da13d42f0802509e2189419b85fd0b260eb41d485bf0012003c2ff8a0106d6074c8ac895705f20c44043891b09720ec450888c1112e23e439280690a920ecc67d4a11880e06548ad895f14fa152431943b1875a0ea41d884830e4a255225cc4b9097622e248dc8df144a246c4c7894b032a0cd415c823b1265280627a85e109e2189419b862313e70d9c47fc4a505e122b650a88df115a289241bcb11026604b447643db880e0df451d883711c62904526848303362d0c47f880507b61f0c9d747ff815e0ff23e7c9f3128e27e441688a913fa280c25b84810a8e1ffa2d3c1970f9e29245058a331442169c53e49ff868e0ce431243f387360fca4fdc3370549276614c8b56932335440308d5e8eaf2b4c3ab8a12915b12248ad48a182f2115c51480f110cd1ce645e88a1038a22b2129c2530b051936aaa864c8c6719a420384b90e721fc4319498d88c20a6c4e247b18f622a345408097150d1df63be8aad01e203bc5534699a83a131408643bf8b8e1a641df457b847e10342bd496b9c72195471a4961a41e09824a9d1e9219d25369368b2a9293006485646d589b61d1c36a493999520804699491f85c62466139920f219d158629985608bef17dc13a82731965184e30a86129227131c1d4490f8b1e10aa485d34122c921be02b80c72b4121a6124833f045120ce0298cc2905f0f1c583481d801a27d23abc1b70382371a39dcf5d04ea3c8a0accd8702b23652205c40b1b2639e421e8ea08817102c6c584431ced1a367258e3d04ea35fa325c8030ef211a2205c43f087636121dfc5c7168d056622e8d8a80cb01940ac84b5096e2c020acc06515fe12f45b64065896612e425d8b028017056418a864300ca0dd41bc895324020ddc1e7815907c2002c44e951509de17fc5a6861d270e16142bf938b26f208c41b482590aa2131c2fd80450b7e0efc205886f13f5102e005804509e613a427787570c96252444c891912d620bc50889ff06060ae40cd840b09021cea325c4890d1a192c203840f10651d5e25984ab14391a361ba837712721d5c4b0464b8cce192c8ad8807103a066c34643bf931a26644c889b5119e122420384b322b50566032837524020ddc1e7800b121e21a42c9806506ea0f841bc8953129a4804489889d06ee27648078159077e28020acc37518fe0dd41bb81c1077a2494485891f17aa2f5c138815890d301941ba83e106f2254c4a6920106ee0f3c44e800b283e17f436d82cb10d229944cc890b147e32024a9c5a908992536900891300ca0ddc1ba83cf00162274a8a8a83129a161412c804517112536541894d033a26641be8990929b254c1be894c950724941be891e877f0dd41bb83bd077e3cba532c06514ca22744899387161a2a0c8e4801500224f1a541c379154612a45414b0d89e613bc5a6862d098212fc2b885e116192d3632b865b161b17ec1b4858295470de41ba83771f560ecc04c4a839342279412d89ca94cb0194005891306ee0dd41e789d9121f243c02249d986ea0ddc5a8491380ca0ddc1ba83cf13b21614129824d129207644b5490f84b21612437c37506ee254c3ab892490d3002c023837506ee2a0c4898b0d121e21a412d886e92270de41ba89fb169a2462487c37506ee2c34013891304b6243a4cfc27104ee39ba47fc66722b90196032889d863616aa42dc8010dbe192c47e8985273e2112423c9b11326232c26ac963038b0cc426a406580ca071401285fb0cbe15fa3abc19d1711071603281c509ea2e843ab85e1021e004c2788585049a2eb4a094757898e2e6a06ec0db01ba265a381c10f108e29920e2c06517421c0ca0f941d08f60712381c065174200941ae8adf10c2215c429819d0b0a093412c87030bae07142fe47038012010442984f50bc2071c621830508ee0f4a1aec25703a5071627a8ba10bc216fc56f80250b522eac07482a10b0a096412681c5104e266c4cb89b110c2258c24094210666232c9cf84d50dc2264c3bc84c108ce10544cf41c58b0a093412b8259046203a456f800f038a257c49b8985108a224c181819d0572066ca1080af11fa0cc49cf808b0dba2e1439841c58cce161412b825906ce08c4074828b15be002444e83ed127625dc4818973104a216c18184810572066ca108129118a007c0228335075a0d748cc88ff0eae1c0c0c28469038a023488f489d8cce161412c8367046203a456f8333175e5084094801f0062227415c88ff15460c0c0ce8b6b23ce1c0c40481c50436194a551c8c1273e208a47fc2b90cce) (ReplayFast.packedGroup 6 0x1b94050896f13ee28bc2069408814303844bb89690906100405040e181c2493c4f3419b94c228dc4c28a0f14e2025c1f940c3832a13c42b8889d018620444f78a37136224dc4c28235012e066cac986dd063a04ac0968a891179066e5c28b87172206740f29094818706543338b43100e1ff437280c3032e025c2ad80e11a6a34fc6a48989122209ac0d982670e61065e4b189030336090c11d897d15be24ea070c0970ab60c741718d488187276c4c9892112de08d4ac9409b80ca1874876889d004a13d42f085bf0bfe0a8c07480c30136065407081970cce0cd45a188070ffa1b940c2808915a208ac39c884706420dac118819b038a276cac989208337259cac98902832f27bc4d888bd126e0c9c17d83210572065c56f956902d5065e51b8195277a29c45cc86dd030a022404b822b1309038604d806521da00942ff80e113de22f4190836b049e09240b5c95f02cf07644c240e189ea178401282a301d216fc25c8335168604ac40386e5030a0224a028a890e71026e8768065113a009427a85e10b7e004c004800f0bfe2c5c47e889711c2232c19483210c9e0dac3fe809b117e093c12488c71181026e11886670652564c0cd8a9d0136206c12c88f08187004c27a85e121da0094151810901d2019430e85bf0012003c2ff830d01c2059c06185bf0bfe0cd45a1812d100e276c37281c5030a259c0448ad10455059e2ff85bf01d20c34009810921da13d42f08009001e12e4061cb170652193c402868b11c2003c9a792d7003e00ec45f881b016210141208ad10456030c04788c481c316fc032861d09ea17848768025054603a42ff830d0026003c0b081550212052c53088fd146e03842408a4d0b5201ac9a783cd08a9038630e89ef025a0c9c2ff82ff09ea17848768025054603a40c086df0e560bac3b8912b0dba20440cb828b01c2289425d83ff276605ac341804f0ac62ea2070d0ed09ea059c2d589b10c8a164caa585a9079e29341bd80e1096e11220b3c61d13de0bfc31e831b07ca26c402e848f02cd0c361868a6111fa27bc51b8a0f064e04b41cd8483030211a43bc86e0861b113418689d707b6236a226c8e713be0f6e09684b8861b004c004800f09060c3458b88e106520e6c325864e861b120c25c8b43025a200c4ed8779073611a2032d0ed004a13d42f085bf09e217fc3128623066e0a8c07480650982052c22683db094a12f41868a0b14ba23e451984830736192c5a144bd912e22c445788a91686120c32543db829e56c2186d0ed09e213d431286230bc20cdc00980250546042403284c10296058425284bd061a065c226866701d216fc2ff83db09720cd45a18801100e1fc437281d70c7206142c980890bfa2b4409582f116ee0d9c04484eb280616049c98527038a022c0e8803910690f6e47388e107b6236a252c4c1004a13d427584a505e22ddc1b3830f0a9217f41e783850b791526004800f0a364ef411483e507c202dc1c291412921113627884f50c4643b400985e1004a189419b82a302120194260814b01d216fc53088fd14fa28dc0ca8669094a0bc45bb836705f20c3c189895f136222f425e83db141e2abc2508937057206742a48727149a0e14226954b079d15262a28a710a3616121edc48307361004abc868280cb13d42f090ed004a13c43128337054603a431185bf0bfe18cc032836705e204ac0a7854907b612e44af88bd234e29f22a4c8df144a12e619a8b9e80cb01942a884f109ea189431185e1066e08a42c084c106f90f162a3854914d90eee56d8b0487630ec44b6437d91024ba42ad855914e101961be80648763240c4b1893b104a1b1c4c140658bfe43b427884f50c4a178419b8025054603a4311863300ca0ec41dd83c52a96129417883670b0a28721e2c02509e213d431286230c6617f4228828911fe287428d89f9128e282c4c584c1062622a407080690a92166c2d343bb89d600241dd839708a2002427583930bfe43b427884f50c4a178419b8025054603a4311863300ca0ec400981090b7e003c2c9954b0afe4d3c9bd803b0972130425280b105e208ac17c885b0fe218dc45c895d14da2104519898300d2151c0479410877713c427a86250bc213ac1dd8b1f27750eee2ff90ed09e213d431285e1066e009415180e90c4618cc03283b109d6004c08485bf0bfa11343aa88ff06ce0be4187831304524d3c1e28527007613041dd8847118223e445f86c710350f16012852127061f3a1ddc195269e113401285fd0b7e13ac2ff8527148200ec19a84c1108e216415c878712650ec601284f509d613c444c88df129628841858a150b2644f4144891a80cb43b427a85e1004a13c43128337054603a431185bf0bfe01942c983bb06fa0ec450a88de8763164c3198009001e0f14178812b029e021c25c83b114220f6e46088f9234e225a1e2c3ad001213ac27a830f014616f21bec4f509e212843114065875a0024275839308aa43b400984f50bc200942788625066e0a8c08485fd078a002427583ad0726188c319828b0b7e003c2ff87550a4e21a43c6915903a2021c032803907b60df450f840d11590f6e7e38f37204e1cbc673437d86fa0f6c526833312e51e3601285fd039a4d3a3aac9f30b010f1600484eb075a0e4c27890ed004a13d431286230bc20cdc31985bf001e17fc1e28a010bda)) (q (ReplayFast.packedGroup 6 0x7e43128267021a27544e28b43100e20243fe86e5136e0b7c45080a5130e0bec19a8667032a0b8c9d88089024a0abc169915523ce08540cb426789e213d40fc862d092a1894061842d0136019400985ff055203a45b7810905920a94516832306be0d8c133826b05c627bc4b3821b04321932135cf1b05c63ecc10481ff1289099e0ca84b9030229844c289ef14f21b8436e866b090a1a243bc846708321db4391825f05f60af439885e7042609cc78d41f980ca004c0fc819b833604320fcc2d90186026c0ca80650bfe0aa44ea89c50cce0cd45a1880710121b940a788a1014a261c0fc93b11fce022478d8ed104ce09ac17791e704620854113896483f3030c03282a90136271445080a5130e07e4128cf1b04e237320fcc06500aa0aa4407908a829f0aa44ea8b43100e1b9419a8e5f09720614095808904320c344b240c381360654032801305160cb4086831d14c203c472f828d04a2053c09583db12be07e413c80c3136107e672681ff03f22e942ff8593066629f418592c70c690f6e72f800f06222ddc1b083630672081c4c281a9043224dc691909303a10cce726831505e23ac41b181ff2475053e16c8a61085a38dc0c092b90dbe1b8475187f10d120ccc2c9814f0b520f6c53c414f89ea13c42ff862314fa053c0eb88bc8667393427a84f11d7209e49718919092a529a128c4f509e218944f7825b04a226c218ec42d09ea13c42ff8b4310061a241998e5f1c9a12e418e828d05be18944ef862f123e3ae42d489e907b712142f3433381d603c414a887b1e3602940e4899a863b2d0c40386e5065a397c72684b9030a04ac044821901860c340e48962861b0ce43d382f081870c3c178836104fd026e03285ff11ce23f406182a911a20cbc2e387c710061b1404d830d063a21345148487056a286c08e8e5f1c9a06dc13888bf11960b349fe431d80ca23f4061809b061a239c2ff82a911a20cbc3e388090b8e199c05288cb063a0aa446882b11746397c726826b23ce084c0fc81b3118a230445f82d313550c7647382a911a2171c14a8f1b039309c40e4430d91ce0aa446885c71fc5026e47385ff11fa019406182a911a20cbc3e388090b8e026c471866709ea004c004800f09e2189458b830d1452213405288cb05f60ac412d8bd31f0e3cac8f3823103f206cc46088bf15be12c401c88f1048a206a186c013001e002458b82a911a239c412d88cb04a316d414240c38136238c47e866711ce019427a80130012003c27885ff01d22dbc0868109118a0a2c164833313f618943168b17145a125447a85c1090a2a7c40188090d121de423380c31f0e086c0ec8fff1182046e56f856a818710643b6872304be0af417d85e7178209cc8f382131e35026e47e88e700ca13d400984f1085a109c061809b0c5a23b420a811b0552066e91b89fa8237239c009810d11a2171c7f78fad052a3a8a061c8fd11ce019427a801309e2189447c80c3004a27ec08688d10b8e046c2c9859b0512232a08dc42d09ea13ac08d93fd0b79030e47c842d11ce13d400984eb0b6e23d42ca85c10186046c5c1810c823740047dd82a91d720a5446840c38026042442682a914523ae204dc01309ea10b421388e7090223f40328009001e17fc30e8b170652026c47a85c1153e200c34486c51166232c0618109109a0aa4514939b05863a8c21f811a818710b458a409b91fa004c00780090c3a2c5c4738065004a030c2e3809b11a1030e44e88cb0026003c004861d162e13d4216842711ce0194061810d11a2096c7388fef1452117c4268fd501c31e14a2687ec8187004c00780090c3a2c5c012806501370aa41528b6f06be0d8c462820903b22302032c4f50b7e1784876802500ca026c06188e701c2238c260848109ea13c42ff862d11da0c5419b82f109561054151812b093a03a49f6878281c3026c03290ed002616a4260890f08a1030e04d84c10b7e13d42f090ed004a019404d80c300260cfc151825101c203a427885ff0c5a243c18a82f1025612e40cd4251867e0a8c07484f509e217fc260862d062a0bc40a49569025612e453884111089038627a85e121da0094061833f054603a40ca80650b7e13c42ff80e10c5a0c541789569025612e45308a6714e21204255866d10250386260809a8187026c03284f509e2030c18a83da8187026c03290ed004a13d42f085bf001e17fc06180e104a20cdc17882a306d604ac074830d097224dc12a87fe84a3026c27a84f107b5038604d90ed004a13d42f084f101c203a4151833707b5038687680650136030c44e802509ea17842df800f09e217fc18680e1011202bc18e954b001609441edc4c10c590c76322806484a3065419b82f106d604ac12884b902fe26c44c28a7112be1b9415c83310cda289a061c0c30a210c3604d806521da13d42f085bf09e217fc1cc8b67098218b419b82f1025612e4530898506620604370877908d212040cdca4d0b521142070c3fd0135030e00585ed0c89026e04d84d2814306dc69f409ba1da019444e84f50bc216fc0098009001e13c42ff861d01360c8c1b1833f0ae202dc0508b1711fa238446588c50c9e156c40287c3018622fc11a8b49171e08645e540c3804a074c27f851d249e23c2050c4f10ae2009406181d103a6007c27f85210a3a0df40cd8b431006201440387530f86) (q (ReplayFast.packedGroup 6 0x466c3f2801f07be13fc14285930bd5085608d887b004a295c335836906c2239c03289df064e017c17d821505520b1c2df8655124e08a44bb82350b6613fc281858314a90856132811b10f6009452b806513be017c27a84eb138a28a42ef825b0136185c52e816b8b724e3a08dc02514ae01944ef805f09ea13ac16482cf138a177c4cd825b0136185c52e85b90b2e39bc061cf850536400204dc9df11ce004c0078a5102be04d476f8e2b05363b22032c05f0c32297404d806502d628a443d811b004a0b3c061411b8136017c30c8a5d00ca05ac51482ac80cb239c02f833d0c42294408d861914ba12bc2ff821514ae009415189c5065a4ff44cd830705620192119c15705e1085604d88e700be0cf43108a510236186452e84af0bfe08cc4e28a29065a0adc43d823d00ca0be4183827f1335019633481950c6e1fbc3fd86dd23ce060c1188089042a019211ec669032a0b3c169899b124e0c1c31b87ef0ff61b748f38183046a08ec0448977281a2552119c61914ba19a419e81950552504c15182c70b7e19544ab8229055e0b24493899b12ee21ec1838331046a0eac9cd41d794520726a0e887a82d70aa4a0985d512ae030e52b85971335026e473805f067a1884528811b0c322974061809b1389046e095812f05e20c4c458409b865a12bc2ff809a81871884528861914ba12bc19e819509ea13ac2ff82a928260a8c2ea865512ae08a41578a57133616e44bb8597060e0cc472e86690c6e3acc3fd821b23ce25dc11882288137060401a86de80cb0dac3d3897680bf13d400984f100ca030c02f811b14c2026c15489c5052e0a642e18a57004a05ac4cd889d0c4a188c16c8289092a16bc2138e5729aa09820b5c2a9138a0a640b3c2970391026e04d811b14c20cd402f806509ea004c27885ff01d22dbc086810912ee0b244fd862513be0b8c0ec818112aa1b9456f880714aa155c328411b80be030c04d806502360aa417582df02d608cc2e3823d02ce164c0eb861d0b5227244e08481082a12ac15e876f088e037ca0e8866857b17fc3bf849a83af0aa417582df0466171c11e81670b26009427a84f10bfe188c4e9812526f6228443388a503ae54449ab423d8b8e0bac16f802527fa261a119c2a905d60b7c01284f5002613c44ea8297053207244d88289113a16bc3118427102a09ea0e4c1c91c7505ae061806502360aa417582df00be13d42788625113a05ac4ea89ef04b626c20b5c0c300ca046c15482eb05be13c427a862d102a189444e809b0026171c0b385a9084e507415489c1130e228443380df02b1059e01285f88237017c061809b00ca13d400984f10bfe03a45b7810d02120b244fd82a50c4a0c8c1af83630412046c3c28167046622740b589888467059c0ca826502d6259c4a28233060608f499b8933100e0ae43728911273e074401c882a847b259c2a88557032f16044f3416b8cce13fc0ca82e303021b8c36e86e50d161f0c403865102d6065c49d81d1155e00e428e801f12d220944be857b047a103c10080c482d715440ec85570b0225620b3c16b13dd046e185811b0b82059c4f7411b93d207644bf40e181c209c41398df481c3527c6d6405f80ca026c0ca80c300be038408d8b6f00260424086828b059227ec152835f06c60af427884f50c5a1174104830b061a12847f4430d83fe1284791430b92be17044ad42bd89e213d4312845d06e2004c2ff889d145a109c7f482091e463dfc0ff853112be251449d893d0436084c5a491d08237118c73240e180be030c04d806502360aa415e82eb05be03844508e6485d717042e289d485bf29e42e389ce857b0aa473182bd114227542e0941d139d046e03284f5002613c40868109059227ec31688151f95017e061809b00ca13d400984f100be0b7c5b7810d021225dc16489fb0c4a18b44ef88151ef6076410d895502363f4216fca6109ea13c415489c50b860af452b83a90296205401280710bf6188c51683f714aa51341fa889d147608ac093899b12ee21ec2ab80eb01be364215ece6305363dea0cdcd191a6d017e0cd806516de3994032819b16de0aa44e2805f22aa026c07582ad824a21ea0cdc05f14c2030c04d80650bfe25dc156809103350ab619a8d3704364cdc40386e5030a03a414d82ac8337026c2ec897680bf066c044809b14c20cd4061806509ea13c42ff805527621b7c37186e50e561a2c40386510aa20af45b782a9138a170c52b805f04520ce44ff89df113a0bac17d899a80bf092c123824d1072255452a805f23610af604d8a61066a17fc04493b10dca201c3288551001e02bc4bb855714aa07e612c85808337003c0cd86cf016d066e061806516de0aa44e28f7d029f0a6c73240c3818601947f140c38136019400980c303f20af40cd82d9002613d421385ff0552053c4ea89c1138a2d0c40386e505be4ec4185845f082a272440a8fe71f310c2e7f38fac85bf17fc0a782d9002613d421384f102f60b7c7d68d6f25a2444483c82ef84220fec2b842df80aa0b6413191070e410af603280130516043474b82951f490a3602a8ad484cf03c417189de83f3019400980c3013607e4145810d04ce277c135c0f11d2d099e12d8e9701d603c443d899b283a2c520fcc06503f2419c7aa81ff23d907e60328f5504e2380a061c09b09ea004c27885ff0186) (ReplayFast.packedGroup 6 0x131c01144b1893a2b7c18e800f09e2111c122940d095f15b4252c4cd0ad509161fd80b0826b127418f8adf0416017440f926512561044122831d117e17fc481808b01821aa43fe86dd094a186430b8911125204d494744a5a5d64cdc49b43c59a7a086c6b84333801e02c4115827d078a030c1998bf703722fe224ec02309ea13c425f86c287b70bf44708835011625ba050c013020e003c05782fb07b6028469a43db85fa1ec447080eb137d0f1617e821d12dd02860508c048667030c60142cd841632bc1e2870519ad034616680d111450c762658022861b03847e991b51e3d0c0e4df89650ab6275217ac295060507664db896503b225020a2c00f09e2088c95540dd86421912068c2cd01ba218202fc5bb0289008e068805f09ea004c00484eb001e13c426784c509a20bd40a5842b0c460b6419d831505e2050c1b5818d031208c415185e107b60b7c2fc889d0b52123ca0e82cd093601c412c8adf072a2e7404083e106660c7418680690045126e278856904561d641be8dc91a1a377414b834e87b713c41ed856904560df483643db8012003c12c8adf010233dc1f2806881a3017c27a84f106c20da401280d10592177c1ed84cf09a2063416f822726f241b4233c58106f90f6e1b283db00bd0c16182881f0d82214a226c989127a07644b142799c3a3ff41388f70828b004c08584f50bbe051413c888910c221e44338599059a2a8213cc279139e261c4e0859901be388213cc0ef1cbe1f2c13c80dd11450516009810b14ae271451d899b0b322c6c55040d181a20d9402f817309a2051220ac88510ae151444640d186ca017c06883dba5860bd627a84f1098a134431642cd96361fdc43c4063801e0024040893d1146241c4d189ad104e018c2a283da81a30344012805f09ea13440c485db05510346068802506ca0da41b0805f09ea004c27885df0216133c26284d10c5a0b7c178818d044e4de474b858106fa0bd48408fff1f6e3dcca978e1e81a3017c267800906ca0da4104800f00be0b3423380d1010e0b1c012836109ea13ac27884c509a218b422683e105e219140c685bb044e0e149bc85810829123e4cd8987090301940b540d1804a0b1c166836901a203340e7803d014e02a42c284d1082b13c42b683a909ea177c16f837d0829119e163800f00120d941b4820901020f94007800906ca0da4104808109ea00942ef805f00d2134416f8cf6889b0d941b084f509e21894311815305e10c36186887684fb168c13e8f17037a3d8a224c3670451111e1af94d8878b33340ff8cfc80d30f14034894a828b13d42788145028618b2175c34125990b7e17582df14ad10567ff8f73208a387c138927a85d70bac53085c31389103e1a08e4687e70fcc5348505140d0fce2818507140509f6628827d18c90c3643d8871061a215a1efc0210d5501a61e28069113d0f161ef806307890f7e40c806711550f160348830864f0f1419343db99aa332c0db8bf280d32aac034882287570314122823712f90cce44f88af0e490c9e4ac854312b90c7641c8823106a20b4186c39b0e490c2e0db8390860f2afc256924486073f5422f8fee85ff259407888c483af075c68b42fd85fa2314047881a85fb025c046882485f7396c72481b718610af638188528567009428e835c856306e469a427b921a03c445f423d852e39920b5c27b02d611842318f9682d70acc82a40f988be40d2032c2970536235202fc01301f20434032805f001e05aca9e84cd0cae197432d81c9016e0ac446889bf12ca025c69d823d1ad226342318d5885630ac407888e127220a5414c90c50567117c7cc42b184f60ab64918e96847b133411e42439d460a5c733423d937e2344007865d0cb607244b280b7012e075e10d8d208393003c114822b049602c20b5c013253d046e4508a29109903e602f801301f20b240848657055103e602f834301f1019602f801300ca04340848343059203e632b82a48187030c0de81c11a51030e69881b71a79026e04d91c31a6d026e10c821d1f050196473805f09ea046c04d8659054627142ef80c30236017c04d86590546271432a88e700ca277c19380f91c7a3944736821b12ee08a455e8249049609344aa8927107229540ff81fb056606e439b40f98136046c02f86590546271403289df11ce096c4cd80f9025a569445840f980ca277c04d811b00be196415189c504b6266c32a8013001e17fc72a95a502aa25ac10d80f912ed026e08d806513be004c00782a9138a026c52b816b0392096c4cd82e3042a56940aa41c98136295c732816b8552075a061c0eb0391026e15489c500ca277c473805f0026003c0b580c30c2e29440af809b026a4f5a061c5e3055227144ef84f509d6297411e899b0b72096c2cb80c2847b239c15489c501d6029443d416b823601944ef88e700be004c007823d0c2e090c0b595a502aa1b24458416b94ba178c27a84eb02d6266a121c2a9138a277c4738013001e096c4cd95a502aa22c40968214847b0aa44e289df11ce004c0078a5102be026c09a82159c520a5c71b411b91ce01944ef8327032a017c27a800909d60d841b48365055e009452b811b10f608544cd82c5059a271451485df124e090c11e82ff05fa0c04458895514ba081c03c8adf008214941ef4243846a090c4bb8ba714a908f6249866b23ce)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x12ac2224489a47a1c6c8a184f904ba4e5c31a8c3a878332148148deb02220a64138913a83f30b6c1d4841f084211c4312862b09f20a1420980e904ba0aa40fc8639003e0974098827316aa2d645a98637091212ac222873f078107e614a81f88c6f0ea422b923d0c6e1372315c25d1e610b6e16d829504ba3e222a6c25d1bc90b6e31284f904ba18ac16d901b0a9a407216dc62b0c4a097409882da8c7313e412e8131201237aca26827109ba115c12f863783621c6c566948e85b713e431b82db0a9a528c6f542db85b62b6c6418de9087e1ee231bc63705b6401c6f49331289918de1b9853103fe47dcab68de68c6b32141478c828c6709cc98b462b8c4a13e412e8f330c56311c79c8dab15de09d43dc462b84ba13e479c81311e5e513422b91f51b55189612e900e8c43014c882461d9bca09c47984523aace148a25ec61d097a34e230ec219043a3e3a30cc4c30969185e13985c88a4b15f4292435380f20d4a125c2470496525a300c0f7224206ba2f5c2e50c6225822f3c5ed09f20f4429445d9a7a20f2457a45d7aa7a17822e4c1c1034516ee0278b2086030c0439a45b5803a1f5a2d9c3752a1116ae27c87e68b53014c8a4457786e63a6a1d5c3fd075508562bb82148b4f0cd4326459d8572289a2cac43f0fc515e606987f48aef03a49eb4553885a16522a4c5311065142e21f890a8977121c31544b7866a061225ac5872a95124622584908963034c54c449d89f25572223c0d5254510361fc83a688070c545a243ff8b1e2a921eec0d50da50f1637887d086a30dc48ed92210bca142c2ce85c90a1e103425a832f09120e848be85530c0248a218dc5ed0b0e13e42db831b2ab90c762ef84c90bb909f60698108807b00f4a4e402d877a06f4016922284b30dbc1ee423386e619ea118d3f50bda55940a041f985323e4a03bd0a100ee0e7a0a2c0551de5031602a8ecc8183132c2f0407d84e234d203bd08d228603dc01381ac80d70f941f08077072900d61a2833f020d008e01a84b70182022418e802309e212ec17e851103f100d625b80c10112031401a807d063a008c27885ff0992127425d859905b208ac481893b118a25bc4be83db06fa26143c38403266e20143e190890aee15e44b4854709fe140c4b6827d12fe56a401d80250bf6175c035889d101a111a060c023098e031403e831d0046003c0a280c1099212ec11880b706720722118c22b12760df469a81ff1ae503060a280c500fa0c74011800f099212ec2a492d90b0224ec46280b712de26141b1823104b20cd41788825025610140c186e30d16030402e8232828b0c74011800f09e205141a884c909760ffc28883392b520934122822686a3008c2788598828b008c2788599001e0c741e280b7044a05142a880230bfe159425f84bb0a920bc41b5812b004a0d421e2c02309e212ec2cc851105fb0ce4a134233927207f40ff8cac818b008c27882110a22003c18e8211096e02dc06280350046132424e854905fa08cc1be8d6484671524004800f0b020d8ca49817704650bf6258800f063a084405b84f509d60f8417e83851aca0df42c0857f06d2146c13f85ba85fb002427583950b5214a45cd82fd07890316108802309e20314288c4c7099215c2062c21d060d00d618e8023001e00d40628211098e132405b956506fa12e66b2830784323e8211fc21d0a21073e10d8d3a818b0c740e788c500fa24ec01a80230bfe131c264896f130a0cd4ab2897d06fa08fc2018651100a1a2c3e1857909fe03149a9854712d903160ea801f0a920f9402e80c5104a095403d81d306c208ca0e7c035049208a419c84ba806b008c263803481fb0b8c84f40358972154418e8023001e13c42ff85710ad2092415984bf097615241ff856306720bc41b5938b0112091409581cf006a03f403d83068b4706540cc884c8b2b168c58c8595134d158e19c8b7087ff008c27884c70a92158c1194351806a0c1e46f8a2510be4cda01ac035060e060c37186e50ec6201c3288abf146d00d647088ed095a2afc01a875e860f06541a88335065a28dc53c8a6713aa0ffc18382c90926224a2d1c59b1631166626384c90ad115ee4a0819d130d08ce18e80230026003c25f82328ac70ce42b84549893a0c5425d45459326156c4b14233846612ea28ec013020e232c4c3899710c203ac205451184323c5a25ec21b1aa50ac66948d2b05622dfc68a42b1856234d20fcc1f907b512c625884bb804613d427884bf27d112c694c849c895f258c4c980971195111e09280d11bba37246c8916b1a19104614b82991cb50fce46889bf012e259209ac47b024901f6105813500fa01e401184f509e212fc2648ac50c590eae9c8809b12dd0c7e00784c7016d0c2e10d8bf885fb0fcc4974135893a2b7c18f813524ca13c425742b1843634a209ac023098e04d427f849d063e2b7c18e800f016208ac1ed84b906fa34d469f8d49088e08248fc8369049e4bfc1528d79052e20a44e6830b121904d624e831f026a093c1044135888e12c455e849d15be04d425b820b063a0ccc004804109720df402e802309ea13c425f862d16ee04ac8e08333003e10441d586a90dba0ac44b788e101164a3a158c00f015e0bf469d82b11ae1104600780af104a12ec41a43ab875610142088a2e897720a40d482fd1a7512e62648022896f) (ReplayFast.packedGroup 6 0x4ce7a780d9826604c406c8fca8267036408b84fd09f604cc09d8ff11ff63b6c6ed8e6b01ae3fa410191ff18ed04ee09980d9022e13f427d813b02ea37647fa854118ea080e10193d082eb03646ea813b0a6207fc09980d9022e13f416e845b04ee459437890d30de60e2c63983c902ea520c7f5840d044219fa1c5c11709fa0a1427d80d718724f44a0d8edf0bea17944d4917c85bb03641c583732a55080e22b8202827703646ea81ff0266036408b84fd09f604ec7fa82dd0a822b8c8b2843f0de21ad4713413b8266036408b84fd0382067c3d0813b1fc108860298d4482670884095811709fa2a1406c8dd50a9a14ec02a80d9022e13f427d8373026652c47fa454d8a76045c27e82850442015406c84fb1fb63f847ec81a1038209dc06a81112962218cac089088a7703647ee422181b23f74095811727a2506c27e82850442036427d81ff0a6214ec6a38d4b1a0e35342f286e90bea26a229dc53103fe045c27e82850792036427d840d0afe37547ed8fe11fbe09dc2ba89a50dd1088606c8fdd022e036427d8fdb03fe08847be438b822e13f47f0428f8f8a2b5c0e081b90d65080e21f827724c6069c3b281b10d6253243ca41a7a5f647ec931417d8996133c0a5417586e63f6209dc1110f5503660be81a702ea0364a858273027604c40ff8531051e1ba41b98e2c82fb05d406c81a704e606e410182972a1604ec08b84fd09f605f42bf838b0de61d643d18285134a24242ba81d520da193c749438b834e05d40dc944701b105f60ba80d9034e06e4a85817d071653dc6c4438b834e03640ba950b04e606e4101829702fa3a5c08b813b09f61bac377908d218e4bf486782e3043250fc68e954107f24e220bec17501b2069c13981b904060a5c09d80d501a651ac77d90551c060e2c0be94f6834f05d406c813b051e069a1c5c43f06e61dca0d3c0d904e6045c27e84fb0262069c33a8da31c6210fc142854d24c6115c1d493d10716075429d8b2f01a606dc61f454d822e13ec6d19443027514ee08b84fd09f6069c6d1828501b238c421f81310cea09cc0ea8c2f036e53dc59786f1071643ec2a683a883e74f4409141a781b2381c09d40d98276045c27e84fb026203647d8903d034e3c0c0698ea91c2a2b8c14a825f0e3613748a181b1036e327c9e8879508ae53320d3c11709fa13ec5718b5a81b305d408b84fd01b218d4a978ef901a63a5206cc1b90276045c27e84fb025603640d3853b03e60eb41c383c90716075431b82851b26048c13894f715e62cb43758a890f2e2cc42a1850c8c6f045c27e80d527ba383229dc11709fa04c481c80d51d0d07ce08b84fd075207cc29d829728a114ee83d80d51d7107ce238944b1d41069e09d94cf0d961be206cc413025603641b981b90276045c27e8131034e5144145829703e637d482386bf0a5a14bc8219131209107ce09d81b9034e045c27e828506e613ec9e883a903aa0eb41c3863504e21afca7b8b2d0dd614ec8a641a7834e0a5c26e8634834f115c1b9811709fa04c427384e5034e03846fa90470d7e53dc296852f0de21bbc821904921f6431c32a841b0fd209820d3c11709fa11f4838413b827618e4325863702ea09cca8581b904060a2c14b81f30cb6069c32e826121a21c6c846866b83ba4bf232ec2e31b49196ea8581b904060a2c14b81f31b4a1bbc863942c8c9b139c27287dd083107ce13984e7087e53dc37886ef21f61e940be92630b3e07cc7824639822e13ec0ba90590c721932327c3c92895193608b84fd09f60974326464b822e13f427d825d06e605d4325864da0fa41dc06a8e1b2a5e3aba325c3730c6e18e6a8581b91b1e38cca7b90d52a0918de08b84fb20b118d63ba81168c5700043d181eb83d6078c9da413b8276045a312c43f24c6167c22b945482eb370c08b84fd050a05d47cf811709f63e74138856f262a4d122b7c11709f63e842bf8575134905d6138811709fa13ec7cf8f9d1f4618943e9856f1f3610fc0ba92211f491896ab78f9e82eb10fc3b687d317a2168424a862f0c6205d47d3456f9f3e09c406b8b5b1d99153622b92628a3315248084515852e080a244c1b90911142e21f913122fe115c2f1934324c512ae2989010891342cca7b44458ade4bf20f9c457285d045e08b81f287830dcca4241178a9a045c31543b7a3661c7ca82411784ba045c1db8ee4822f09740698fc11bca39d408b8f892a5e18aa099c53102650ede12e83b7201a035473a81172a5e3e221dbc25d06e6537c80841f384ba3f02099c43f04ee01540ff91650a161bc437686b5213a039c09981f285b70a5c0dc8203a1ba48f20fcc29729e105f637790c70de21ad421f8119a562039a08bc62509f2097409882db01ae18ac08b900720120a3c771411784ba0b6c312862b022e0f2c2738515002a004c2728519023203a409184f9050a035c27c825d02fa07e46428deb022206dc56441f984ba09cca3881b7187609cc27c825d28e206dc31a417d89f209747c68ecb051e3e4208cc28b052a0a643438f92822f189416d862b09f2035c12e83a908ae11c40fc83c1022e0a64773828f2045045e31282db0c56097427c83a908ae11c40fc83c104e6107c210828501ae104c91e871b228612241db8c151b362e5c5ca80f701f647bca3881170232009c0be823b04061ccc5af8b5d0ee2)) (q (ReplayFast.packedGroup 6 0xdcc1b8902b0a460dbc30383c903a916962788b0f0b4a202a20ec37320aa413c07d841d20ad187682985f50c62179431f8a768a47131c1b98371074e40aa20ed051099215d43248a7281f7141c07d837320a600cc7cd852320aa10744a88c8f1fb20a5c3198f4a883b0dcc283852320aa00cc20e904f01f6414c2fa8373209a17947cd836f0c0e13847a581b9126207541e4840d1abe07fc394461b84324dca20ec52306de141c303803301f6186c27d841d078e17e41b482d50b02149a30dc3730a0e4154828904f01f6414c82685f50afe4c82291c4770065141e23580328a0314045358a090a0a24c2280c507122e140449645078a0e140c502441d878e13ec29142d185b218a2019c4c901f60dc420e8df11e760dc4819902f04ee0b440ff803285a3189c16c82d0883b16c42108591083a230a2d8c37306e240aa2a7c00701b20e52272c1b91f2900ce019864485a3000427081ff220103ee26486c30b12186c27280fb25aa129c2d8862281f70dbc2a78ee50b26186c798869f01b21b0c9cc8471202e11cc73a82d10046115c35580fb1aa2252463f81c11bca13747e040fb82f603ec35d86fb21d63e2230dc54f06de1b0c9cc8471202e11cc73a82d10046115c6f2861b1f820a6430e917a8c37153c1b78de50c360dbc2a78ee50d864e64238901708e639d422b86831aa205ec3438fc08d070dbc2a786c305a216240118fc106de4e64238901708e639d422b89d90532107c30e90ac8c372a241b7854f1dca3794361939908e2405c2398e7505a2115c7e0939900460dbc14c861b03ee2c4c30e90ad1aa218f60bd86868c3b0dbc00c8c7f1e624e5c13886b88c37000427091ba8a9f0b44361858900460dcc1b8845709fa112c40e801d22f649fc46183d701aa11b42358683205e3ba47e58e7d13b20a64317863d25420dc47748df109c21c6c38c91430f5e4e5c07d854f191205ec0fb95211aad0b4636185890c3a13f4225861b0b7a16dc16886cb27fa189a365c4a10d85186e01186cb0c364262365c3e509211876361836f20224e642398471202e39d4671836f1e6208147e082990c3a47b2361c6c300460dbc93486068d870dcc1b8902b06de0dcc80684c706e6413c82883a724b20eb41e4904d0d86323a308c29b0c211b260dc83e68d8f058c45b46c3853a3d2a360c64911291ace32484ff0bca17d453d46ab86de0a647e0468d86e641341d685e31f360a6c97b468b82220a1443140bb86e633bc64780bb1abd1a1e171913e8d07415423590348cf70fdc92c414da31e48d40a646758b221284237842a8cdb1344060465da24645f40ed909a8cb74cb48f9850c8c9f130c9c5464d85ca45aa325c2770e7514360de850c8c7311e40a5463784e254c231ac21b21221cb2312c0c701050b0e9c08111075a4a9c07b411d858604720e1c4510729047e24986890d8a4fdc0e1811e8c2305ec10c8a908c0f0dcc80645d18a6207fc33c45cb88862d022e4c5c923ba488a09fc1c1027d0ede06c83b68b670eb4a254577837215be14d94ee8a9b163c30c842a8467117421f82328a9714dc14b82e5069d15060bd8aca8a77129c9fc452d88be03ea285c36f2a05116e01193fe876f11c42f4438ba9ee1bcc9d542dd83fa4c8a15dc2d30072049a12ec39b09061dda101c05b016d05d60298da0812b014c10c86068127013c85b409186e2024454880fb26ce1aec04a910c81230dc404887510742025c04990b88123445ca118091035d04ee2f285ca82670dbca41413189a2130c0af4117951603da06cc11709f603647a680d91e42045c15d813b01b213f40ba854b040604c47ae83b71e2104c60998175040615d429680d90276045c2a582bb09fa0a1427d81310afe097406a868d1c7e26949434203826204ec06c8f5b01aa39220bac1310266080c296817484070aec06c811709fa080c13a8f5284070aec09980d904060dcc86b90c704c20b643d290f9087e48841c585a10c9a18c47bb4131826614c4098845b022e036409d8e4101aa3cf486682bb09fa3d1478f86111e92038427d8f3f1e1a0dcc2ca933305ba3d1a22dc0d9022e13ec7a680d91e420aec09d813301b2045c27e80131c8614247a98f0f01aa3d2c3f585951eae3d5423e85b2857703646d7413b827603647904221837a4b9a09dc1310276045c06c82211e7a13f47a284fb1e7e04cc15d8f430a5a2c242bb90f90f4a3d1c6d6838b86e6139c13a843f266650cc93142bb826204ec08b80d904423cf427e8f4509f63cfc09985310aee3d1c15d8dad04ea10fc28585eb1e910aee099811701b204c427e828b1e8a36b4070843f242617ac39087191e9243ec3c8862484430364098813b1e1a0364098813b022e035c75e84fd09f603a415d413b822e13ec272813b0442478c1fc85d0844308840be811709fa0a1420980d91ea653ec6968daf04ea01440bd88cd1b423c3a110c0d9022e13f41108f0f1ea636bc14a8275087e47d43dc845727a2312a16ec28b0a15088606c8f4a8407036408b84fd1ea504ee08b84fb01b213f409d82031e2e36dc7b88f631d8a0a5490980d70e363d6c84691f52502115c9e88c50840704cc29680d9022e13f47878f5329f60a541b993331b5d04ee02a813a82eb03647a8413b81b23d44099852d25a2045c27e828509f603640998f191b4e3c4c13a856f216d) (q (ReplayFast.packedGroup 6 0x125406a84c51cfa05eca6e88d711d203bc20183a3109d04e61b880e303e60f840b283851f963ba405c903705ce00a46ab800104ea0d5c130871b0e421c748a186d1224e0a0c24a8425084603542c78e7d206a05ec14c868102710a0e1b8948b205d02e61f08165070a07cc05c416583e60dc40718ee90052355c1f09227206637c40b28fcb0b6e10b41ab903724de035473e817b050613440c9910906be1914313428386e239f48198df11f9609d477488e9119a0a0c052884f06da0b8c4ab88d686af09d41b882e712c20976318902e82cb0f840f9922701c613142508371206e00a426090331dd2355c5ef8bdd06e637c4817863f0c62283452f8a3511f61004046817b04ba210c0b295a9117507ce1b880e31dd200a46ab83e1097e107c599837101f640dc81790330c6218fc265846f11f605ec73e40e388d60f840a580e30982163c21183851225038e1f0924301c5058e0b1877c81c70f8407181f307c2052c01480e306ae34740148d691ac20f8426784c10d9e17d46b385e50c650d5e1f093d106ad108674b84210c5d0d5e0a583e101c60ea41d68385098210940be86cf0bea169434385c11d2e3a3c6168e6506ae39522e0c68d0b821a562f2838c8b83170452c468d992204446fd45a586e6222c427842102f63beca9b85e51df1108674b8e8f0bca3a52135c5c704d50e3664c81111c050db607780ed11a505c682d8c951fbe41ac1ab8fa081c711cc0a580d508e60ea41c2869480530f84210802906da0dc43598171085a0e341c2844b098e13046f89033099e3f2c13a85a51f2a1b0473e80d50cea0424346810f01c51b0614a92130e361c8484686b5035a4b243cf45a586e237c42168c89071239f409181110f7221f4078884e871303543f041718b4a05c48a083710d66322421080292062133426384c101721b4c2119037071237c42c78e7d024640d408886c08d6705c4345c3c700e6490a0b8c02906e205c41fb902c82e300a41fd81708b4b0fec014417180520a9c21083710dc616941c2844b07ee130426690311f961acc06a868b02e11ace1b89033121e4a7c81a86b3206d05c61b88ceb1be2003406b936f1dd205c436345a580520a9c21083710da61be426083d30d9e169481946f987ee00a2371c02906e20fdc8188575205d1b4e2a7869589821092319ca591116170607688f688430dcc014837107ee40aa014c36f06e60dc4014902b0c0e4964153814a80530dc437184210b821b4c7e58029085a0e142258df1206609d4319902f0d164a7c2f5c5eb206d1a2e1b890331be209d473e94bd1912048c345463386e23f2c22590331cfa33ac1b88633052a3e52319c3710e5e3cea014c5c106e21b4c73e8fcb08421b8c014854f244e109c8198f3b09ce163c1ca9035003a0a643978cea80530dc436984210dc61c1405c9037079a0e1c1d685c11f961a541f2837109463ba402b902f017240dc6448e7d1be2048c08880290c651a561b8902f191239f436790331be2048c13a863102221be443140b989421d82014c37109c2162c36784950942131481b80b105ce02e4307869500511c1637183710da610843829033103a1b3c1f294b307a51c1636984210dc60f4c2d283e5098a015c88d45a586e240bc2c984230ec2163c81b86310b491be6912888e8da710840a545c18842052c371842106e20354a7690331f96000427081910cea04240869037021e0a2c07180b704224c6a071c3711f96016c02b8ee919d61b4c6f8816301c50e261b88fcb01aa53b41b6838507121094213935909ea164481a9177206e3ba4173819109860a1c08489e113e21f242e089ea88431b8c37c84208e07044442a46f9870a01ca210c41f16d21c541f2441f81f60dc4210841f01aa153c06b82a7078e0f347e58ee9191240dc6f88e7d02460b9c088888310da5204424812f0996213a371c36f06e24014235836f06e2052c80246df8036459a2adc55b0ab229ca369c6d305c60ba47eb46d39daa0b9477746cf8896162c21146c3885610942c584548d1b46ac2154649910e22542ab885c8c730a543dc462f94f629642e389d08c3b29ec4c0855714d516de2a78424874750742db42a780e60e8c1e9837306e240ac2368371070a12fc1b9902b1f9603ec81b83870c5e40d42d2858b166654e406a80d70c8639f4774835f06ca0c5414c82e7054e26e22d2c63f0c910e8e2358477074510760e08f4a874701cc1d18385070e496c07d8373191e413482a861d0c721324746868d083a15fc2c2938b06ce190c405441d86da10742d285688c3b0dcc82a904f01f6415c30e904c80e7131c1d386c30996131c25f852301f60dcc1b883e5205640dc8178af1083e11bc314863f206639f48f886311aae28d447d808d02f6210c77495a900e6055a365c20b12011b0e26383a70a9e0dcc1b8902b07ca00741ca84e727b11ae61388fd88d570ce4179462986e218a473e46879d2a325c0888e008c5f0dc481780fb206e18bc318903309fa162ca9c464986e240cc81a83cd0bea1922341c3e524fd148e291846d0d0518a61b88c89205e40dc8198631024618fc3148df08d07148c1b8846b1e7611bc34146498c9240b2341c371206a06c473e83711be23f2c14c84dc8c93179453b46338c7e40cc318888e8c530444447452386e60dbc3038371205618a41e385228c53) (ReplayFast.packedGroup 6 0x2cdc802402985560dc42708163005210b4225903301f640bc0f885a10c6240dc01992b91dd205c49188fca82e3058c1b88171205d07c60b18371205e001400084e10f9a42740f8817183fe3cea07dc16306e20aac014844b061900a607d8163055600a40198591084e036493940fb82c60dc48178fcb1e7603ec1b88163206609cca1f903681f7058c1b880291e7603ec81a82ab24fe00748178df119d608148fb82971f2903ee0b182ab000a0dc40b880fb0d1e40dc7ca91cf1f9505c6155816300520dc490190331be205c406a8e7d1f963e540028295035e437c90941f38bb619c42f0417182c60dc4155890f0b1e128c774929f206e130c00285e105163e548ea8fca82c70aac0b18471127e00a4141825682c70aac235814b055611ac01482ab03e6133426780290556490c2fa816306ae05c409182a908421f14142836d0eae0a3c56b8f5304ea3c820b8c02905560d5c0b882cb88e60e22155c3730556413482780051e964dcc7cd42ab86e60dc4815836f105e181a0f9c4c72405070600e8086800b0b2c0f983711e760aac0e080291f960e1c0028285240649fc00e8ceb040a47b47ca8295052e1a6a1c3c1f306e23cec01ec2711be10016002803d134a15642ab8995099a26ca165c1f306e240ba155c5b103e707041558005278200f40f9821b1f3907ce16583870b1e00a40e0800505564f041ab846b0506480c0f98123055254f41c7438780520704165800505564f04108835708d60a0c901803d03e6048c1c3842b04ae0034154838f099a134405b81ce871f001401e82110c92187421086950d0d0e1e002803d0982130c2ad8a390aae28c21b6cf9d1bf63d346488e8f036e1c0a1abd1a90792139c06c81648597070400282ab278200a41b98357059641321abc1c1000a0aac9e0803d06e60d5c8268c8f083a24b21abc373209a15d482741cf843a073a155c1c102c7148c0b141d59f36087c6af4163a7a2490c0ea400583820d5c002801d00364d341c381c102c600f42a8836c82c70e3c1d381c106ae006c00e8007000a0dcc1c9836306ce0da42608177099e0e8c26387e102ae3e6c6e18cd31caa3b34094890f0556058a1d1c21b00790e4e01e85510b010e3e0e08357003600749a68005070f00f410883711f2a087cad08d5686af07040148357072600f42a884fb0afd0d5e0e0803d0aa20d5c1b6c3c70afd0d5e01e837104363e52153c0d508de06443f041c186de00f410d8f88807b0dbc01e90130382354410c8f8884bb03642f441c186de0dc48028373201a04e623591e281730354889403d807a0dc481880b91e760dc41b9902b038237c42168029003649fc8199187205a09dc09c82a725f61bbc3d292210b42167c81a85e326ca097481b42a786e2139209cc371206603ec2918139205d07061b88373205600a400d927f2066461c81683971e76139c06c902f0852109c2508523027340dc31f86311f2a06e449a40b9807a0dc48188373205600a464480b91e7604e481681c1054e153c1c784e709fa109c817903301f6148c81b863f0c6224d2153c1c106e60dc4815842d089637c4819827725f61bc437786b50f4a389c910859f206a1a6c2f1858f0bbe0a2c59f8f9482730dc40148f3b06e640ac27d838f072605b46f8842d0896007481b903319d640bc13b86312882547a05cc03d06e60dc48159031017213ec09c816d80462aca09cc03d06e240bc05c8c8906e640ac0148139240640cc81b863f0c5218c40748a5f02da24d47ca81b71e7505b60148a2309fe0dcc1b8913d0a3e29dc53784850812502423287790f8104e61b88c8906e640ac07d8139089611bc314413986e240bc29184fb00520e5c79d801d19d63e5410281b70d9502e61e9803d827200f41b9905123c602e2039cfa91ad900f601e813902da01cc0148523054e0b2e8d483c90f2a13f4a0f8500854f04e4039852301f600f40b6802906e6413c7cd8c8f037a24b448e85430a8e24d49a8890082db0dcc8264139805200f409c846b02da0a0e90185f50bfa163c16585d682db00a401e83ad079211ac901816d04af163ca9f416da17e05b20f9c0d50fc205c6267916882db05c4836416588d629fc1d2407380e600f4071857e827311ac1d440e387ea05b205dcc010432317a039c03d06e641441b980730173357c10c8f9a80e70dcc826840d23c60f242918c8f2a2a413c20e8f4b03fe240201ec02909f6461c1e38393003a4964921852327824d34235837320a2323c7a58f9b07f206dc05d882080530dcc1b880b9205600a434583e0805301cc1b980b906e240ac1f093d101720dcc82680e30272413c0d8807306e600a405c8d5f06e240ac1d4814b075a00f41f483f5099e414493385750f5220fc47991d70116438a09cc0b906e6413c647807306e240ac20e892d0aea42fc82840e386e602e4647904d0052357c2c2938704ae3e6c20e8219120901ce1b98371017201cc81540b9817201cc07140b981c60f8405c8139070a0ea209cc0d709461092039c3e1054e0f1c03940e386e23f2c1b8813901f640dc81783e10172035c0718b3320660dc49ca8f3a82730dc4817837107c202e406b80e3166640cc7e58df104ea109421692b90bd5038e25180b986e2038c0f983e102ca0e147e583871dd200a46ab80011be202e481b82e7027240cc2c586cf29da)))) (q (q (ReplayFast.packedGroup 6 0x2dbc21589b702d603c414b8e9680f3003c0cb8079006900860078197006a008403cc3fb016d0086009800f00460a1c0048b17006a02240c181c5136e0aa407484b70dc21b1437283350cce06540cb833f16de088c1528e4702060d9401282c51222051c4f48989092604742ce91a100422514453882b00f2081a0e2c013001e008c1438009162e0cd40cb8551006a02240b882990b8e170c25b89df13d21b940128807097e0ab20c1c0010026003c011828700122c5c19a81970aa200d404481710ca6201c37284b7030603a415489b7052a099c7de80550a6e3c5418f419786e6095c0ea8023050e065c4ef803502e213d40098323136e0e444f785c7038a13140c8842b13c6085475d84991d4507160008023050e065c4ef8257064626dc01a8373072227bc2e389db03aa05c40098009001e043458b8215038a0154aa7909e8723008c00784d10cca0d1c05b437384ae065c01a84f5001e0c8c2f084d10cc6072405b4323806a0dc40c8837284af065c27a825706460e1e26685e08647008c1438257136e07540cb89df002613344f785c7099e043474b4257899e0a2c0ea8023050e065c01a808902e213d40098009001e2c5c12b84cd13de0cd425b86e5100e0a042df865314fe3b641554281802648e4154425780460a1c0cb89df0026003c0048b1703aa00d404484f506460d7c1b0836306860cfc0c289670dba1b944038257098210ac4f1803500460fdc155809906de086c22e905084af27bc3338195004613d42df956b0ca6155c4f38583056612d448882810c8208d44c488dd2b2107560118287032e277c01a817109ea004c0748257052a26dc1b981d506e20b242608a7f0546278c19f83f712ce026410d845f20a10dce15484f509a20d042ed802505450dc600780b7067e072212bc023050e065c4ef803509ea004c004800f055629fc21584c504ae2c5c0e480f1067e26da0cbc023050e13244f784cb098e0dc44b381c906c6276c1b98555032d0dce011828706e2259c26384cb03920cfc4db8361099227bc009800f00122c5c19a84bf006a02240b882ad1f42201c14a86e5096d0dc6108803509960c7a1b7c21b20d90db627a801311b107560098009001e07540a3434f9452046c43d426b85be3a5a0eac9df01da2c5a01ac035099e0dbc1358023006a0dbc00984c706ae0aac1b6810d05163bf46928537069d01ce0ea807286df008c143817105c600d426089e306ae133426384f505560dbc24c8d5f2b323f9ca1a905486df00d41ab82ab0026003c011828702e20b8c00484cf162e131c1b7810d05163f9c6b5435789ea004c9bf426b80462bac0b84035871200d2080c2b3001246f4061c3cf008900d6011828709ea004c004800f02022c5c01a84bf0986277c4f780c3077e26dc2f0810d04d505f62e38e96818700d401184c30026003c143800902020e1c58b40358186132401a8023050e278c009800f0012040458b89ef07460cd41159155077e15444db82ad100e1b940be8124855b008c14389e302e213d400986510ca6180c2df82970b8627b43db89e9145a10a20bec0e90f4e0cd40118287030204bc1c940c38026003c01182870012040458b84f508560dc408680c3077e0e8a061c17d00460a1c4ed89df002613d421589e3029602641cd89d7006a04041b8810d0592003c0048b1709d617544f482ad04561e9c4bd94032ad250142a8882b0a4a279c488808d0186140c1c842ad82fa008c143801309ea10ac15589670436197c201417d806a004c08084f508560dc408682c9001e008c1438009162e2dbc152834307450406011828702e213d41b982ab020205f4265819313be0d044db866d052a0ab2080c023050e13144f1803506e613444f784f5020203fc4ef85e1136e171c77d90750932415201ac023050e13c41ab8401006a15c41c489db12ce2bf425c44038432359201ac01309e208ac01a8b7c8803004c2688109899204221dfc4f104561e9c8aa95690ad10e8e0118287070f276c27889670ae22bf404b8d6486af008c14380130012003c1ab841306e60e240a389db162e0e8c4f184bf0986277c4f780ed090e0e1c4b380971a390e1e11583870aa20efc4db43a387461254011828713b6004c007837300122c5c4b3809709ea10ac27884c90ae22bf46b243a3892a004c0078023050e0dcc0048b170f4e0e1c4db80eb1c5e20dc1c9c173114d0e3e01182e51d6d0e260b8802315d90e1ea09940286e713d400984c5099610aa1abc4f106e2132c268819306820d142b883570556008c14380130012003c0a389df136e259c077821903ad0dc61558023095205c414380130012003c1ab89e3162e0db41b784991d1a19346af436f9ad605ec74c436d855605c4717916b1a490d5e00082ab02e2008c17182e51c72463469342ab804612a40b882870f6e278c1718ed2851f008c6ad8d7b1ada348469f82e521e50a0e5bc89be84af003c59e40df93ba037c4c4420592de25dc1cd896882e300040b885370f464f6c76b41f189e215c41d5417180463f920b1c461001a42848a1908d07420fa444840338a6a00a600090b6800b1ed492e931e80030dbc0148fc106de00a47c4800509c200041b7802902c644dc14b8295202e00cc73a416386de00a415582e305ca3b9480c8507257103ee26086c280670aac1b783710052) (ReplayFast.packedGroup 6 0x95a098c013001e04c2155c4c30bb509b615480130042003c0af84cb05be09b2148c0210026003c9e3426d9d2e008401184f5002613140c6842b04da35a47f1864d20e909b601f814b004605ac7c38fbd05ca277a0ebce891f320a547ea419b84a2066c14c81d684af008427a827d0bb60aa412b426b8042004c00784c3067a057a133c03f001e02dc4c3830307e601f2128c98512fe170c4b240ad807e41b474b8035015a09447c3425789ea0c74406834f04d5071601181c50c85090601f84af1ea209c41f682191b9101f603e8d0c842700fc1d38171050630aa103c03f0042003c0eac18d016107160108013001e0c8418a93c68307062413e403f898e07140c18313007d019e413893d00ce263a0cbc0010416008c0cb8cb91582332c67f8ce504e214dc28587a2807f00fc0108013001e06240e3c4c102ad060e01f80210046004c0c481c5021a049e19b82f28117154c045899682372a5c0af40a986c60d9c17940a780460c3c179408b8aa62c642cb8a4480e7008c80082e5210d00fe12084c709ea0e1c053808b0152131c011800f09e2133416f84c1099e0d5c0e2802500e22e042b5803f08c2046c17f8127007602bc039403f8152133427884c7014e0b7c0128071038a133c01184c1170215ac2fd8357007e022c0c189cd13aa25942ab82fb1d3e513422e8e8483070714267802309822e041ab85c7130a06a40b58e5b07ee073a053c1c50156029a02fc021004613d4275815302862adc02f40a7898e133c1a78e96807f02a426380a7121a060c26682df1d2e133c0e2834f023a00fc09340a7899e029a0c0c2f502d5040e0009122814f022c05484c70042008c009800f098213340e2815706260bcc1b180a71d2e0b7c2e38183126d029e1a780a704f5022e263808b099a2982045c0a9098e271401184f509e2191c2f084c10206249c04582df004a01c426781c514aa2e044bb856b0352155c72d82991f05022e05484c70206249c26084f50c8e17844e28023001e071c0c081c5099e04745c088e709be25dc41c80af0352022c6a141c794a200840118013001e057455b8ac313360c4418a895514ba06743018f768207130427a80a9098e191c2f0810303060b7c0c0803f2b01060e012955a8303294427a86470bc22714011818113be182c8018fbd052a3aea0c0c4f50c8e17844e2832f004204ac0118143069e2e044738e5f030225dc10d8b7a82070084009800f099e055a078c2a9283a176a056cfe306de2dfa054c0a9038a02ae08e8124815313340e280a9015602b412a81d10042004c00784c1099e055c18980f1265e05da078c1c5023e131c267834f004613045c084f50bc202a41d484f107fa15ac159826a815b02ac05480230012010c0ea81d0815704740e240a98482131c10380ad01520d3c2d180ab0112002402383a9004204ac011818301e205f41ab821702d6071c1218065056a121c5d28e891ce23aec726829105ca06dc48a8903117e0ee410986ad0206471424b843925c5085e493887b004e27f2078c34f184e03c40e3418389ea0e1a078cc27004204ac0b8890d12ca271446882bf042e0ebc25d40ad840e002402384c707d2008c27a84eb001e0c140568527030602bc1a78211099a03c42b38c29186e178424a8c3105ca158461a4183831a0082056c305040e008400780ad031a02ba056c2070012011c26384f5099a02b49b585e1069e05c40c18c2e840f00040048047040e0c1426380230482133c1a78c29186e309c84b8bf48483047c0e24215823e1782103c023019e07561b1836705e607160108013001e1304267815e832f0c9c9e7418587c202120c1c9bb121a14144e6417d8f1e219a0b8c30918b20c243c58c26828f051c0118b9305ca39840888dce828f394462c81111b7d047e08e8337054503c60568021002603c48b7411d80460d841b282f281e3008c0568b80814f0b4c557407983fa18d2010c389004100d62a289b08043065c010865f00f2008427a85e10996008c14389ef00f213d401085e1136e0cbc2df81970aa200d40448171002600240078b170ca611b440386e505560a5431d4079804216fc0cb8551006a02240b88023050e004c004800f01e20d341aa80a713d2047426484cb13de2c5c03c89670ca6089440188070d121b9425b80e905461cf416482c51222051c4c4811f04ea4e6a053c02100460a1c2ea80a713dd0476010819709ea178c32f85da820b0e6c082877b08d103c60118287004203c44f7865f032d040e0ca81850dc21b74362873104da1e22078c0210b7e065c2a88035011205c4011828709ea004c004800f0c8e199c03c8967044a029c4f485db09962c5c0ca83350ca6200c40387fd0d121b9425b80e905460abc16482c50e62051c4c4826f2735029e0cb803500460a1c03c8967044a00842df85510112004c004800f004a0a8c0748191162e0cd4aab40798c8e065c01a84f105dd00860cb84f100424de40108197006a05c4011828709ea004c03c80e9055226dc26584c5052a277c8f1842b02d501e60118287004200d405689db014e20ac202808900260024007807905d652a42078147004a24444f4824107bd01e60118287136e008c143802109a227bc01a84cb032205f44ef402182e2008c14384f5002600240078b17004227bc03c83470992130ca9e89df0502)) (q (ReplayFast.packedGroup 6 0xbf48e5830502e226fc4148965011e0c2c5ff8c050a220a0a064c06500be009403889fb101a00240318047007e0e9c0108023031a080c5c084bf09460d3c1098e97042e12040be407180ca017c012803f0042008c27a814300e2080c0508339170207242b284bf04fa0852038c05f004a050c0048063008e019401f807105fa472c18283db180101c602f80250286066c0048063008e01940e2803f004613d4275800f0a4e1c242fe807105e6029c1b38313062216f4067808107ca028a038c00900c6011c032803f06c60cdc06783330579018e03280df00be009401f802300e2032428d80a100c617b40a187090456034418982f306c60cf4067837d07b635da068c05f004a019414480df0396026c06840a1807e0084011800f09e20634058820306722e040e484c326b9018e050805f00ca00944fd880d00e20f442fc836d08fe032428d81c5007e008c27a800909d6003c27880b305e6029c0a387a706260c442de856d0102453c1d5866500c60ec41be830700f902ce032803f09e20cf419d83390ae20df405984d28143017c03880c90a36019401f80210046004c00784f102960c9423c84cb097e13242cc82a91702055c1be80b706260bcc1b180cf07b6028469088bf121a03ac42940c9804a00fc1ac85fa80e3017c0328025038a00fc010802309ea004c004800f09e2010403885fb0bfa0c940a183cf0192051c1af8363067a0cdc19c81f10ae220342f08583097e0df40ab835304fe09046b982b11af601f4a1f4147804613d4275800f05e6029c1b38313062216f406683850381032602f802500e217ec0a18065007e008401184f10406032419c8b810c9e08a2038c05f00ca00fc010802309e2083c28d83cd00e2063410180c906722e04a2e822880e3017c28d806501be009401f802309e201c4179833d06760cdc19c856906fa20341d5827f04ce104483685ed0336026c13c851c81670eac406803f004213d424a84bf09460a3c2f0834f07e621cc83640718012003c1b3831306222be4066406580be00940e2803f0042004c004800f00ca057c03880b3031e063426884cb02860a8c0a585fb02ce011c28d814682cf017c0328071004a004c010800f02be050c2fd818d031e05740048521039a010c1b5816f019902ce0098021001e01940c4815e80e3004c010800f00ca057c01f805f004a01c458e82b303a22c2c12482550166062401f84f10ada003c1d383ab002600840af941309a20df40a1906d08220762038c0130042003c032815f007e017c01281c5004606240c7818d09a2132c0a182a30296051c03891cb060a05c44ea89c9136e0a0c3058c8c828f00fc2788569045607c41be906d082226fc43389d313aa26dc48689cd12ca066415f823906010196262805f097e009401f802109ea004c004800f09e2055413e80650546051c26185e10ae215a4159824d00e2011c1b5826d02de21420a3c00f00ca017c25f802104fa0094151834f002605540e284f509d6130c25185e10bf23a5c0a395a50b79051e010827d00be009415184f50bc200fc0e4814b001e02dc0f8834f0b5e123c0b3826680cb008425f827d001e004c0aa803f0296071427a835f06c6095c0588203044a0d4c19f83470bc20d3c2518e9702ee01ec06385811d22105419388c9143226f4032814684af130c1b18021097e09f401f814b09e2095c19f822b0ad209b602f82b3004a13d400485e1069e01c494b8047060a084a12bc36306be003c009802102aa037c02f8025007e13c42b8834b04ae0f6cad6827f095e07c42c0837d04f212fc13e82a9048217b43ad4257807e13c42b883631aca00fc278857100be00241be82b30b06146c0239297060a300206fc05f0b26026c06f4143804213d40a1419b8042004c57441438312063c077c2a30cd9037e06f859300be07140118b69050a03bc4d6819b1c2218c47044127850a008401181430626049c28e419b8b260a140e289ad0336265c21d826d0c62376c2c982850336265c21d825704db0a140128023001213ac6f78dcf072a44f42fe8907228206dc6114257800250dc0cdc001004636f42188da881df037c6d782731ba9037e2c9805f038a008c142809b01be29244cb827504ee3cb431883ba81bf017c2c9809b16d2071414280df033610fc325805f16d200942fc886100be13d440680ef030712fc26185e081df16fc01f8993004a00840118013001e03bc26585d302be232c4d88b8101d61352077c99b01de3a3206fc59300be008494a818301bd066e4c389d30b36270204dc0250026026c22885ef0bf1037e2c9828500be009401f80210026003c94a811f05520a8c0a585d506820cfc0af80b70136037c0f8803f09e215c42c9828504ea232c4cd803510c203b41c7409b8042128c228405f8136017c0cd82a909ea0946265823f89a2176a0e5c0231bbe372c0008e23212e343a0cdc0210312026a02fc09b0042062404d84c500bd01ce4cd859700e5017e04d805f004213d40c784d1063a029c136405f8136071427a801309d616e426884cb063a10ac16f826d08a2017a04dc1c5007e008401184f5002613ac00784f104ae055c0af8b81023a0c4cad282f30b720cf419b85dd0ae2041c056803f09e215c400780b704a2026c133819b052e12bc11f821d0395095e25f825681bf037c43542578986) (q (ReplayFast.packedGroup 6 0x10dc77a40739b3e01c622182770a7a3bd2035c58f153501a627c883c80cf000484a406587d2196a031c5e10c3e243a02fc65503e500fe10e80010c4100d60d686fd0d2e1af4161402184e24c1a009d0e50359003ea0b80428013008400980630012003c012c1890219003e02f802509a234140074025804a018c27a800900be50742ef803f09e215c416f8125059e02b2012c05f004a45540924023852e0a5474b400f8042008c009800f04d6130c3b4400980c6017c27a808701e200fc2788087004a0efc2b8800906c6119c007801300be03fc0108009066e0554164835f04fe00fc0128087077e018c0a581f109e215c403283db06a64e0c1204009807e009404383bf00c6052c02f81f1004203fc27885710592071427a801309d6003c15285db00d2055403380092b4a16f40f9808f089a00d407083db040a4e0c10e824080cb009401f84f1010e0efc2b88d648013019c007801300be03fc010806902aa018c27a808705920a942ed803f004a0efc0a5806503e213c42b881c500460024275807f062e56b41cb85bd07b60404696837d0115019e007801300be03fc010806902aa018c27a808705920a942ed803f004a0efc0a581f109a6128c2788571004611442f680672b5a094c1ed837d00d634b2033c06500be008401f8063010e03fc26984a3089e003c009806902aa00941df814b03e213c42b880230012019c1b38177019602141ed83851a5a06fc039406780c613d4043805f05920a942ed8021007e03fc26984a308a216bc2f6800f002601a40aa8025077e052c0f884f10ae20dac0e9858302de0df406682cd07ca090403e806680d3018c27a808700be0b2415285db007e00941df814b03e2008407f84d309461254278857100460b64038915912ae0bcc1888069085a11442f681d30b060df4120807d25c635b2034c06309ea021c2ed803f004a0efc0a5806500be07c407f84f10ae20b240e284eb0b7a07cc8a0808f00d24e0c01a84af0482038410e8204806b00fc2788087004a0efc2b88063029634b4683927b006a356a034c065038a002400791bd01020f8c0348196811f00fc0128087077e018c0a5806500be07c407f84f10ae2008c28d803b06fa0f6c69a808b9af635dc9ca8d72810f017c16480210026003c1a182a301fe130c0af815700e24562032c06300be0084009812303121f82031c025007e018c1d384f1099212fc265802300260084007815f170215c403283db1a5a0eac038858100e70df4035c07d1af650fc6b9406580be009425f84cb0046004c010800f02be2e0401f84f1099215c403183a7075604740ab831304fe01c427580cf019a0d4c9c185b5024a11ec2378581089e0df4120806b1a69018e02f84bf0996008c0098021001e057c5c08071004a00fc03187f307b5018e02f84bf0996004c010800f02be0474094802500be019425f84cb00260084007815f1a5a11bc031811d02ae0c4c13f81c509ea13ac0358451089e16e41e6878480d7004c010805f0996003c25f815f023a055c189827f007e13c42648023170215c401281c509ea13ac2de87c91a0e022c01a8d7680cb017c00980210996003c25f80ab02bd018e009802100be132c00784bf02be047409a4025807e00840118013001e009426584bf04062e040af402580be00840098025031a081c01d87e10245009602f81c5007e0084009800f00c601cc0128291031a081c0af82032706130c0328b6f2839019601f802104060d4c04484f50b7e17841b8833f0292154415182f9063203a40358669011e026c03288db141e275c30285a680e7018c02f802109ea01cc2ef85db05920d0c15184c3222901ce01f8021001e021c039818b016d01ce043833f068e01ca043c06300be021c03982c929520a02039c2df00e5021e098802080e7071401091d3010e018c02f80a113be029452b84f509d616e403940a18042474c031803f0296017c009800f052206341038e9706a602940af82bb094609ec0c0857b1ebd021e01f814b1466297450589d314ea0e6c2e281d680c7018c08e812500bd018e031803f0042008c27a81870f6a2dbc1558b8080c701c408e8089038a00fc010812b004602840c682b304060ce45c081c90aca0f54179855105f20c44031811f13f603a42df806b0cd2023c04d80651316236c5078915010e251a04dc03f004204ac51b88e113262484043894e811f008409588e714c2266c4aa8927010f06540bf8335057208ec925406b807e28cc5058a5d00cb120c082406380be004c34c405f80be019403182b30142017c012806300ca01c40e8800903a61484021803f041e0acc06f80210026003c27885630ada01ac25f80cd099613241d5815706fa0c4c03d915904fe461c4068267082241b40cd85ed014609e4093406b80c6017c012806500e2074c290806b007e052c02f80630566019419b80b280d70194038800900be009403181d10086033401f814b056613c42b1856d03a60b64010802309ea004c275800f05e6029c9bb8313010e023c0a9842b075601ac04d85ed03121344207837d015a104424d848f10ce036c452408f807e13c42b68021004613d4009800f04fa055c08f84c3069e17841be8eb51d6e396c736854b1a4101c601180a880c700240318047007e0e9c032805f004a13ac278807113f617ec40685270192) (ReplayFast.packedGroup 6 0xace14b82b287c7110c9e443df8a6a0f7602a8028869b06dc1a692ee827f14d40fe813f03490f6e29881ff05110f5614b827305d50f4606a8674878b04c438943c3852e0c521dfc21b0575019e0fe80668777006c00b43b981b245e21d8c29902ed0ebe00c801687570b9417043a382621c821cdd1a3031d0e5e14c82ea872711c49694391884e16b49b242ab86ea13f4155438fa11a428432a8539035a06ac145821122624a942b843898cae43b21c3c21b164d0df630b83738de606fa1b8c1ff037e1a14a80436d8262541a1acc1ff00cd0d5e4a883c701a10d3e693834f18810d562c685ed08960c6c930849d04fe0c1416285dc86a717b42c3934908fa55aa1a8c27104bd0d3e1098cc4869b04c437e433b829a063a19ac19921a64ca2199c21b06010006000865c8013002436f432f80022c8a193c0010c6d0c9600086a2864700043cc40938002024a190c00126450c7e0008488812b000404a4319800242d209dc00102750c5e0008b38862b0004a3f431380021afa188c00124650c3e00090f485bb000416e4175800205d2185c00129890c260008af681fb000407e430780122522182c0090c250c0e004876a8603000488242ff801249a217ec0012a910bee0008a8e85eb00042dd42ef80121f7a175c00124310b86000909e85bf002442542cd800250ea161c001268d0afe000842e857b0024856413d800204f215dc00129fd0ae60008da0856b002426b42b380024caa158c00123190abe0009482855b000484542ab80124692148c00121790a3e0009486851300049fd4283800253aa140c00129bd09f6000909684f70004ab04279800253e213ac001291909b600085a884d70004999426780020b8212bc00129c509560008bee84a700048584241800254c211dc001287908e600093da845f00049ef42178012506210ac0010789084e00493c4840f00049e6420580124d6a101c009214d07c6000937083cf000411741d9801245ea0ebc00922cd0746004923e839b00248dc41cb801245da0e4c0010ce50716000866e8387000486041c1800244320dfc0010f45066e00090d6833300048be419780021e720cac00109c5063e000879a80070004001418d801244b20c4c0010ced060600086e882ff00248d7417d80121c5200bc009002d05de00090c882e300048744167801213da0a9c47501aa15320a6c7b30ab9052600484f906f2135c2f6858d088e11c425a85df0cb21854a0a82a2828f0354a7641438dfa49420a0c001078504fe87f90f6826b11ac04d4131800219fa093c00121a10206239808082470a5c056411f875a47c208ec1b900e104460db8070820b000417280532875033622e814c81670004a74402180023b5c7668ebf00423bcc0dc8d9f04e21afca7b86f103d619fa039c3c901bd00860598021019a01cc080c4fb079a104c00d81c281673b5c76680cd00e602cc1e68ebf0b0e17b40a0831d1b3e06c414590da81e300040f340e188be00b206fc4770751036e13994f281a300241ba85870bda46bc59d8141058e0c72066c0011dae3afc6cf8271187a3b340db86bf216a07a487340ab878e512a054c1a30dd61bbc86990a10f2e1f543d28350814f10fc13b92fb034e53bc37785c528d901fe230829b272e448496040739d9a01fc7728ebf01563ba403980210b26161c76b8d9f04e210f405380a905163bcca9985ed0bbe115c90e8417075a1d94780852881573b9401080611dae367c138843d2b1656249d58e2f05161adca64938480ff3afc03f8ee51df63b3476b829700423ba422e80ab1b3d029e00080a6815709c421e918a80ff3b9475f8efb1d9a3b5c14b80212b12367a03ec5e3015501c600091d080d3002403440219de2008406a8e2f01a23b32010cecd1de201fc03e8ee91d7e02cc76b858f084e10b40388ef31b3e09c40548ee529da3be40dc950b167e00849b18e2e815350e47664071801201fc77880b30b1e109c2168ed71d7e153477c827300e23b9491f852b019a50c405440719b3e3bc403f80b30a9a3be40388ebe81a300040f38ed6819f186436740b39df63afc7668ed7052e00046cf8271014f097c90c871b211a06bc12f871921a6076c0d240a1827e48242e4408780024c4a03fcecd010e3bcc0508ed71d7e06e403f40a181663b32016c1110059021e76680a71dca3b5c004800101423be405984fb1de23bd40568ef715663bf42978086819b00041398d9f266647dc0f1921881673bc40598ed68193086c87340b3852e0a5477d84751c5d02b6000874a81574284846839f276e06b2054c0010d5d029e7668ebf014201ce0398ef88147481c8ee86cc81433bc4050846d1df50286004800109f23bc42c5837909ee14ac03e8ee908ae3b5c14b87a321ae1e6c88b87d9214206b42e6839f036255da04dc8150d9d023e000959a811700049824081902a1b9a03eced71d7e01f47798ef11d9a0204000800903720de40458ef904e6542c0d18e2f0dd6434c1ee83a90f2e45f41d6852b0a1e13dc2f2858f1df5022e0dc858b1b3e13741f3952f05163bec71785e109864c6203eced700fa3afa043d3331b3d01f6778807d010311cc766800103ce38ba03ecef1289a30f403e827301023bec59b8e2f29e63b32040c07d289a30f413981f91d9901fe86d8d9e80fb01f44178ee480fb3bc477c858b1652))))) (q (q (q (ReplayFast.packedGroup 6 0xd3409886fd036620bc7e59031258a116c81a41b381b200541168fc108b64b1480b411980d217fc028813100060714390876d0d6206cc417902b19123f2c8a0842d023237c20d9c05102621f6c39086fd18fe40145ec8fc1289a115c1968e75036611f480b409f841e05ec10f922c80d30184ac6902a809b027c02684f480c70ed400184db0e8e115c95e9466809b027c685804d036e027c25d859100d235446a290db05160a5414b8d1d1ad211d403181d080d3013403483b508f1013604f804d1a1634746a2827100aa0ae20a9d2bf2455013625d8379013e054c6858c011ac23514026831e82a7027c25d83791a1630046a28153009b01241d7804c82a709c4098843f1ad2054c9ac8d67085a08546b14069813e12ec1418068871b342c68e8d612a5e3512175c4a126310a0e6ab8591152a342c68e94f51a8901a604f8069180105d614b80f585c605da034c09f097616441bc8d5709e235a4034801b12a21efc00b8d611a3a2074683857680d3027c25d859109e235a46858d511a8a09c414b9471010e06e42958d6100d2358ca7e8d6681e7322454a8c2c8177108c649409f817605d402884bb01ea0bac0e4809f086203cc0db828285d702ec23240f580a211940e481310862423437880f3036e53dc6f88dfb166e533c6c440f399220c7c60c40bb817605d425d84ff00a216441bc9423039204c43a88693211a1bc40798539040a05b40e882eb18fe379407a869e85d700ac60c8c9329fa325a079c05101e5095e25a8c70845b31fc1a6901281e7072484680f3036e0542079c08f192902ee0ba84bb0176014409886f10382431c35d859106f208b454a816505d60814523825702f60a54993868701e50bae0b282eb0292291a175c22f19320d34175422f839242342df90ef05d508b66f88c89036e0d3497d9031040a40ca05dc175017612ea0b2c591078e059207ac1b725f502ee02885911f962a5411680bb045e05ec0e086bb01ea2ca2117ce97127e39d205dc051082a072484692c124a206dc05d422d8b222a54028822d09ee05ec11781c10e8e1aec07a8427085a0e041d68477074903d622b8471071a03d227bc591152a362474b8c2d0292267c0a0422d80a208b420ac415185913c627b847127a112de0288408891f42748d9444d9d26533c82d44318392423421881b9258a0c7c70144319bf6113482f43d180a20704863825723be10c499382eb040a41c2175d06d089a37fa14fc27105d5095e6c4844d1d2d05d628084bb04ae01440e48175011e0fcc1e8838f053e06e4747821905750a7e1bc845b08ea4d6414f936487a301440e4908d0432566497e905e82eb01440e1909d0b220de425b83d1091e09c40ba84f9040a12e627884e082eb08ec0ba8e94896f01440e090c7011e566425b820520d9095e28084bb0b22095c25c8b292b320a4434d450383fa0bda280c051038642742118fdc89af07240e1908d213a135a247c05103864274247446580a204c423244f7a7f211c440b8426845b08b40e44257897601442c881c3213a13dc54a820f07d2108c12b44f780a208640e1909d0a9240ba16dce8f05b63a52275d02f12a2324a141c38f050512ee25d84ea89eb35846a28055063e342a275cd450502358a155c2ab09d644c4145825f04e237ea275d00f08ae3bb420b4283a0b60c7c6ff409f80a2072435083eb043e477c14183f72152027c2758e8e87e70fcc82d44bb885612ea278d2ed0f7601440e483eb043e0fdc85481370516115c2b9855f0bc108ce7f18fe104663752275c28b155110ae97687210e26014421180951fba10ac171819d04c1139e1f5821f029912ee27384bb1abd139e25d84e688cb086437e871308c9139e1ed904e89cb516c01443359ac206e46b1945b066912ee25d8d6328b601540ff91070e264a246a244bb8976014488387130dfa135e21194b920b112ee26b84ba89c73f741588e9089c3108c83144df86ee0eba26bc37700a2441c38984231fba46cc11d84d5a0c60814832425784ae3a42269c21905c112ee02891070e26108c81744b987e640b225bd28d047641c225ac34d1fbd06ce14b90ef258a436495985cf03662d22257cfd9064e37e224ed3cb196d123e2118dfc823309c408c404d80a20132196c29504f509e61f4827883f7117c14a8090836b07fc2988001064102760ed81aa811f14d414483eb03fe14d410d80530512123c0f8809503920a0c04781fb065a1ef40da86a127ca1cdc04e449b8a6206fa0c0c5310301126614a845f2145125e29881108927034c1dd42c3809e07f416182190dfa1c4c0d781ed04b6094a247c0530432539c0e14489877a1432243d3e71c9912167978e9d1c8112060de842888f34ea402a81c488ef0fa412b446987d2084444d4467875a07dc8fe91f088cb4bf42a48ff0888b117c85494af08891136138843f852e0baa212c21b084910ae171842a862f0fac18b443bab3a48d4957443987d6087c59a40cd8a6a0332015c1b729820ed4015443188c61842217c2e3248207f4215c263035207b2214c055220e1bf497344258a6a0bd2211c2190a91108613981408207086c29a8102883f14c4014426783fa099a20ec531066910560db8094882307c4157440f80aa102617183328807014414144018a6a086c18843f780a2023a1f9c1b901290fb623684550845) (ReplayFast.packedGroup 6 0x31c0b283ad0e924b7473283e902d1059699791f1021e06c4983416184a61d04a32406f81ca016c65b8dd500de0b7c06380f11b12061c0b480af07d208448b08e0301ce099413985ab1c01039e285862a81cb12bc0728de5064e3f02072c04f00de0c9c21e809f84b23f72037c0bb15a9000e2ff801f00b60594036806f04e2000c815830719dd01be66d83071f9501b61418cb68007007c04f805b025601b403780e5000501be21e80e7060e2f7c73e8fcb17ba0a54037921681cf33ac66d958b1981039621e805b030e068c0d283ef0de20eb435a90fb01ce03940b0810f02ae4cbc24a849c834704ac0ef81db03460c1c5ef8fcb17ba09840378720834703a400f8ceb19b60ddc1e5944b21c2096a001c43d04a6000ca3281f707ae47849d58cea82cb0904212816504e23f2caa38fde82cb37c4aa38dfe827f068c99e86f1075a1ad4a64932e80db007c1418df1196e551c027813f1bfd018e031802100da059427d816d00aa0bda0b2c06300da059412bc0211be23f2c9ee902e8477323c8288055070d018e031806d04ae0084026805506f204c411d821318fe08c4595423b80aa04c439087130de20de467181fd0e5a404c102823b1f81018e036825700420134196805500c50cd60db827121b60dfca1580a3052a0f64259844127dd018e2c88063026231c43898ec119250cb61bc821300aa0de409886f10e261c8417b82050476107c7ee423b8476046467a42f78eb24c2215ec42708ae481a15dc2310051047e0d8811e80db008403680551fb204c43898ec1209d0a4e1e2928884af095c149802105760ddc02a823b02621c4c8d98ec109a90aee64481b700aa0b8c2e8902e8527095c010804d00aa04c438991b31d8240bcaa3906284af3f04026802100da0a4c12b42b5a3c61a6c746947920a90a4e7e5840d075a0ddc10280550472107c3a38381085a4a74abd8dfc84af008402a8759267108ce11d903280db01b4010805505c60a04883872115ca0982118c32103ba2c9a08cc055085d02ae139895280db0084026811900da13ec1ba805507823f7c17f845b046501b602a94230e8e37547e0843d28ce31c4055806d19b50466010804d04623f2c4a883c718e2103408c8fde846337547e08fcb087a08c41498fde846308c408c8c70846314d421e944f289908be15e8ce283a337940be8cb6823306dc21440bb8a6237f2055c43d0e2e441ca3287470de20f5c1c0846723c1023e7e0817d19b5020e1e6823080db01b47ee407d818e442c22e83ad228e4bd48f883d707d24e8c8f080830411013602680210056034c047838d011e0134010802b01ae357c047804d004200ac06b8d45132220bc03e8d56815314c4275409fa00a338c08c8c7e8057027c02680210056023c05580bb03a22e2c5c68d5f1ac2129c95c81b91666115c1c68d071ace02a423a8d6883a335840dc81031aca036c6b4838f0616358a06dc29715b201c47b681c8817702ac047802b013e01f427d83751abe05b4a308d6508024c246008049077501f6026802109f60dd403e8d6908b635946b181cf03fe107c0789277009234742498c0080fb13ec14b84e51eda117414b818f00fa0e6a055c08f066a00ac047809f0176355c4a88d69180202ac1ab8d1d01b6359a05dc08f013e02ec4a88297180206dc86d8d0a8177355c047c02b013e0134010822f03a2023c029821905760b0c04a80bb037233c2047c4fb00a6086415d83750586023c9458b270dfa1c4c33e842304b6116c83141d180a6086415d837504ae0b0c04a928b164e14ac0dc86fd0cfa096c2c681d119223a3c1018cf084b73a5c67b8203193108be015809f045e014c26b422f80a604c437e87130cfa108c81790670156138a015c04d0042027c0158d51045e355c17b8d5f06f24ae422b82b51956342c13880a31802080c12d42f7971a2e2c2ff8d0b057309c421e850b00de1fe498e42b5864e342a117c22f1abe111c12dc0f11a3908be6a88d0b03db09c4a56415180de1bc2015c09f009a0084117802b0432014c09887130a3102ee593860d037241347478c9106f2080a015c1510432014c0018131038a1d4437e87130d2219f42a481ed205e00ac15d904f06f202ec1018e9083db413c3c0906682a3014c09887210e261bf4378821904ae05440d78ec3033a096c0f6406f8e8a43ec1c18381082e01bc20c42839832137c6f8422f813e08bc1388053058604c437882f7034901be2568483080e01ba12bc05315a908be65b82c3013d08b630d8fdc842b0dd41dd411980b2137a04fcd4507b63f72026c04d013e04620e1c0d9002a37fc6fd845b0372380c8a885151c01046606c80150232070c6b081b9042a359422d8d6922a214546b342159ac206e42a88d0b28c20c4a0e1c0d9002a014425b83f308b610c208cc4651a89027e0268119013e035406c816d038603640b680d50b22104c00a92ed0e26085425c83d0842b06848ef8fde813f035406c809f02da070e6a28d1d25a2359204fc0d902da03542c8841300a204c40e186fd0e2644cc04f822f09c20d347f68e7d01e61a6ca26409f80a23f2c12b81a1013e3f7a08cc04d023210ac4c88d5f01b200546a28d0b04e2083c6b482b50a560a32107c7012565046608c804c836714ac15a411980d204646a8882f1aad046603480d9002a014408c801f036e)) (q (ReplayFast.packedGroup 6 0xc15f806f8042035c069806e80fb018c03c800301b20054209806100fa023c41780a90042034c04f808308b641c416093b91c05020e04180f28153005406c82e300aa0f04051845b014b0b3483840a3a0d641b40d98126811f4054139901103fe060203ec06300f2000c03e882f011e027c380820f28be2b9a04fc0f11dd5023e417808f0e024a32047d03305c601540938421015101f614b8061202a09cc255808680c701e400180d9002a018c047807d033e37547f0827704ea3f72047c45b1fc501f603e80790202028a041c451228101f603c800301b201340a8819f1baa3f640b68fe11f82015413b84430146058404f4063800603642df8083105e018c03e8fca80c7000c041882f0b7e01e402684131f96018c8a0842d2b3a1d9c3b6816304721e82041c5bf00060364053814d00fb050c0b68fd880f301f40668003002a081406880a500f2020c04780d501ae00841aa80c8811f005410290510476323c10d808f1eb1020e10291410896020c82a407980fa0334001829700f20afc0108f5901ae436c0db8c8e80f3033414b80a501a201f40018015040a001c006804d22820f340a4844b0042414410b8079018e33ba052c0d100fa03340018175014a05fc01080d70251029600180cd00fa03440ba8007009a05fc0108f5901ae034c13890551d1a039414a8cef29de031c05285aa82ff005410281a301aa03240bf852b1dfd068e82885351dfd05d615f80211eb2035c138816920190526946805525161c82068c07d00060344417902b01ae095a068c07d019a000c00a820500d2035406b802101a205243ac81750191034681892d11cf9032683692d11d2d01f600180cd01920054102858901b2001c0d181a700fa06d40bf85ed01a20eb41c48457243e0e7c1c2874d161e49848638265060a46020dacc992b2a0dbc188407d834e000c06680c903461c04946802101a6041c03e41a78006033406481a3002a08148a083cd085a069c0418015000e0034026959506de0bd467b828d018e085c01041a7841e0a5cace82710ece550c6ff41a380c2005410290130a6a40440cb8199031e4274869908d2552535c97282952a7503260308015040a068c0d3882f0191069e809840118fd068e0308015040a068c04186ff2009068e00a8205034620bc8a09031206a10b410d93e70dee3baa0d1c06112a24012066c003019a067c00a82051fbe01541ac8fdc8287067c7ef805503423f8c10d928b028505367e08fcb086e3f72034c069201903360018015040a05340a881a3019a04ac3d08dd51fbe31c422f81b725ce01fc37e8fe30e9e482c06840cd8042068c0a8814d0006005410280cd0bda03441d6838908ae1232066c10701b2001c64a80cd1931068e0a88003009a461c1e681a301a652f41f241a382a24504216814d00060054102802101063f8cace82390ed905360a68151814e000a0a6c82f1f95029e0308fc0811f09c487340639fb237546388fe11fc606dc053400380c6000c2538379009a016c04784fb042a2ccc0b6813701e7028c079807d036e436c14a84011d2504de0be830281e730642008dfe819332242009030814737546388fe11fbe09dc064408f80c6000c02692b925aa10b422b84a706f204dc0a680f302a209c40478c7f036e436c03a82951ce9023e1cc8457014605a464c8475185a324c14a874329de023c64b416981ce10fa0a8cde528b23062079c15104e24ae42c880f329e64a0c64440f381e607e434d41519be214ec0a8414da5aa10b495c84571f8231c494194591f9504de96a842d094e0de41098303013e03c46c483271981027e7e0809f19b501d602d818703960bbc1818075015e11a4058408f8362179a03ec0f11859000e047804d00c6016c001821500fa041c60c832702fa2fc203ec063009a01f404e817d0cf633aa03ec05b042a306403e8271003a09045f8408f80060134031805b042a0dec09b805d011d04de638809d19b5041e0b282ba813b013c16e4003800602740838129a01a04a46478df917c62f8413881f9066a413a094cc8f009a06dc6fc902b04e253dc1bb81f90dd6415484692e702524142083cfd9013b000c04e810682530fe4206845b0a264ef2083c063009a31fc6f281b71f8204dc86d828b052a0a5c73a9017030e474c0838457034e04a480a82d30bcd04de13881b707ce1374a799017051639d423e91d2813b000c0318137025617fc04e814d02ca08c456a4165836e00040f481e324ed053660c8b7516e60ae204ecdd5087a31c40db83b527524a4c37a809d038904de0018063025617fc09b814d03da30646fe81b70369054660c8e031bfa0a5c24b414d991237c45ef8bdd036e10f40a894f6826f01347e58c711baa06dc21e8fdd03fe495c94986eb075a423420692e71fbd01f6567801680df03c47464003809a018c00180e500de40346fc8cef1fb209c4073807c814b06c402082cf297501f66fc8271018e0064806831902c210fc03e81b1088641541f4804120a616ac98f80a480df018c026800301ca01bc6718de51f820b7c13884e9018e016c0788e75030e05a405783e9042201f40f5818f029a04dc2b3901280fb0c6408f839c80df018c026800301ca01bc21e816504ca09c413b8cdb1fc20b7c2d5807d1fc505960b280e7267204c412981e12a0d059621e8cdb05be) (q (ReplayFast.packedGroup 6 0xc7d28f7d01be370a09fcd3b000634b209ece430006395209dc39901aa035c010813f029a052c07d83e90d4d03ee809843720c50336066878100422cdc0a0814327f2125409e80fb05c63c82066c59105d6033208ac02b1f4a3e847ce8fa30a6a0452066c14302764b5422a8149028a3df40668f208293050c0a28fdb1efa08b479041458eb2050c07d8f5507863c3a07dc14300563e8407d8f9e828734ec0158d2c827700840a0813b08ae4a7a0a0ce430056395209fc45702761a6c73295991ca904ee13d813b1f4a0a647be413b80063d447aa8e43043e150209bc2e909a5026e2c78471127e026c0a584cd03e504ae173817082530b940b84119836201c202fc16d01b21644238839100bd036e49f858f08e2036c0a540ad815a45a208bc3f5074d0456139832e820705b4235825c80bf163402f410186ce092a07ec2b7093d03ee029825481e7015407e40e58c1e0702070c58b169d037e14c829e81b70e4c26083ec819311cc07d814a815b1efc26782ca815311cc8b4924301aa03ea053c271158d027e2359242813b0ddc0e5847d289612c401b857880e70a5c0438177027601c41378269065206ec4994067852a02b201ac0031e9601847988daf00ea00d4284809d1e76019c7a8809f189601cc9f38f54813f000c03384811ea1019e06c80150006116c0338f550b2a3d4a04ec003006a142402a8003002a03647a580611e6201d401a8509013a3d5422d84091ea1027656c829708ba1c043b381c9022a098a01ac0031e9601d46d780611e620a5404e8f3b006a17646254035837a00d204ec29501d2000c6d780611e6207ec22f80e11a5a013462594a1075a153ca5e842d1992013ca52407580063c82034c72321b101363a690a10d76045a016c42d2991000e016800300d241341bc809f009a37ec1388075094e4ae406b809d1d1e11d409b905f02d2403a04ec29521b606dc19380f280eb027c1388069000600840a2813129c901a605480db019216441bc80a700d206e402680750372015411c93090c1a03943a881dd013a0742054c0a70152362206dc0a900d2029c0648d89009a164404f8df1263211cc54d84a723c6380c01093e71bfd032606480a781520134001802d013e06e436494f70dd6036c06f80a7211a428486d831f25fa0a2c02a821100422ae434d92b881bf423474b844d071e0ad473e40a79d1a4154053905081b71bcc15740a7871e51e48154069815206e404f802d014e35f406d8535057e01a206dcd7d05c6015433c81ff1b1d029e05481b9013e09c4a7b86ed0dde427486380a701ae51f401040a7813e00b474680d300424a348d980a6819300b46fc40a981e2027a053c0d9002a02a482840a399b2084c636409d83720ecc0a9929280eb008425392b908ae01d203fc21318e101be253830280cf03648a8402d805a019c001806f01e206e406c801500fe09c41f3831329ee1bbc86382610a6a0b8c160845b2ab101fea9d81c300f21022037c02d00ce000c03782951bf609c412f871921a6535c82c406faaa237ec02a82e300db09c41b6402d80da06e4033804d1baa01bc03f845f005a03946388cdb00f2111203fc06101b2001c7e087a1047210a43a8876d08765532037c06700da06e46ea80d9002a01bc04e807f1f963f8c22d80df1fba3f7c1d6829c813b019c03680a7009a01bc0748fcb18e203941e494bd19b501be0308fc10f423f2c02a806f02620c8437e866b032901be2ec8c7080db000c7ed406780ce01b40dc807902621834978802880db019c036809f000601bc0838c9080df0dd4001804d003e0854079804900b604c401086f10e261c8408c406780da01340be809f00da019c03781b9083a04a404e8c9280df0dd402682150426012418f806e80cf01b4001804d205a05f4678804f00cd01b604f80f10202027c02680c9037201e40368ce30256028c06d81030392405c1c790128257006463f8de504e20502036c079037201b456a860d02624bc203cc1b90002078c0f492f880db027c0dc841d00060134036902f00f2464c08184311b1251e46ff4079985a3064138843d07ce4cf42d9807882531074679406d813e01340368307198232dc0dc8271087a0f9c99e85b319ed01b600f81b919d6015c0368271087a04fa064c101013e000c02685ff201e33c45f38be51d1e04a4816810701e6032402a82b91bf503262778003205a041c648804d026207240e093390de21c8410390a121f23b0c82d80c904e6417c155905c82530ddc0798dfb036e09c421e83e7267a16cc82f410181ca000c04f83271bf503ce678821319210396027826681a3006406394ba8193117495783a1075a0fa499791f102424e8c0e940bb80aa0082051c22f2009027e0018fdb037210747ee408f80b60852033c09d00ce324482d83c90819020ea2486f080fb06e41914079a06a32641838cf680df06e465b80bb064501a606c80151c1e116c70540638eb200a2001c0790006036400a806300fa023c064806900de008406b80d3010501be06c801505c6015419980a280d301f4031800300de000c00a80d900fa023c064806300f2027c03440c982da02a622d9054813f0b8c06c80150346028c06a853525a2049c74a4069825601e4047807d00c6000c06c8069046603540b680c9283651341718055055a13da047c07d00c6) (ReplayFast.packedGroup 6 0xca06ec46b257103167d080c50065019e03380dd1cc904c61579117044230a416f8cbf084a38f206ec0671fbe019c06e8535051e3fdc1878123a8d23caa06ecf7d00cf019c06e8e5b1d6a3a9c6c886c91c91041671a82e32a5a05c206ec0671d2e048c06e40f588aa4b5206ece5500cf019c054c0f11f41019e07a806701e23e94015805b0262035c95c84a708ae0a6429a82af02ee066c39182d90fb2057406e80a880cf03d403381051f763b447c981330e4654146e64105851e041207ac0df01e904c6147809b8532026a08ad2d12afa3c1a082c0c5020a4f5476540f581ea3e94968802081eb14d407a41058a6a029207ac29901ea0082081c04f1981038697d8dd081bf035c07040ad87be0082054c299256e0b442e740a585c60ec204fc4d103260d042f0409b81163e9a039ce99166e41d202fce9504d63622025d07304d63812015c04b005634b402f893f12a204d40568d691802359c68e8d0b04ee34ec0db856e80bf012c696802b1ac204fc69d809b037235a405680a91a39012e025802b014a00ac04f804b00be3c84039854b1ead01ce02f804b1e423d345de802b0bfe111c09e81351ea6037c2a8913500e5037e1478f508097017c015809b00963f8c04d80df12a202b464c802302a5037e04d905f015a04d474b950b20e1012e015809f00be00ac056813500960b6c732404b826a0a6c02580d9800641847f2950b20e5029604d8f5480bf3c3c052805f0056026c83a8fe3026a0414838405f805620bc7be8f9d1f4a11c402f813527a23e7c7d18c5f262a0df2064c533022d029605280d701aa008402880c901b2040c7be81431ca903667ef8dff01be3a4a064c0a501ae018a052c0a5005602b409a80c91efa3e9c7d182e50a6e049a052c02b013e154405285bf0056036408a853302963df208ac26d039a07f467c40d98056129c96a8b33085a04547be40a58042029406c411785ce049a06cc0631f4e00ac22380c9905e164459481350206115c3ac906b1fbe416c1848e9280c71544010805100c502a614d8d7500e102960288537005100ae0158fc11e4202940408fe11baa53f47ee40a58056029406b80a900d63f8a054c02b1cca3c847be80031fca03246a240a59cca3c847be80031fca35141bb802100a202947f1858f076e059c2958136814b014409886fd0c220a6c960845721d606dc7ed944d18e100ae0158d511a5a04fc6b580a508e60ea404083ad1ace342c683870e814b34ec68e8069852a022a015c02b00d2390c79884730752111c04083ad1eae3d4caba8dae80d3029406b806b005602a403480d904fa3e9206cc0d908e60ea41d680a501ae020401580a900d20b94029814081b300ac05280d7015201a413e8e5480d33e9c74c806908e609cc03590750db207e4830944d19350296015802100a20364173811708e603541d4808100d60eb40528141828205447d190cf0e421d149ba8dc282a30e8c86c4141a02a0f547c4411782621c8413082711b110366015802100a202a474c80691f4e0354139806b087e41d2054c447027901a674c808120e500ae01580a901b20ffc0a081171eaa01a47ab414187fe0504326815082830ac41ff81411f4d045e79892d5085a07c43a38381075a045a06cc2b101b1054e0db84dd1c05036605480d700560364035815180d23e9206cc0d700d603640ec814599f2560c04940d99f4a4ae422b84a701ae03620a0c0530281036614c85390b220ddc00b804902620bf43ed82d910e902a601080a91e1e03640a28f5681b300ac054802102da09741db84570c7a3d52054c02101520514001805102621bf439094cf264e41848398393028641d2054c02100a2036417381310e4202a206cc02b02a203640b69019086e41a20a8c02b00d6054402881310e4209ec91e845704ba2ca40b6858b20e5054614c8fa4805700ac6a2802b08223f7a064c29b009714dc18a402b82a235940a88f5102a2012c003802b01923a4a0a4c6c91bfd00ae0a8804b000e3e84015814882a3104469684110096001c0a880c91a390546208804b07fe35a414c813f1ad614cc04382711a15052e0298162828b014417382ac81b70984066d0c7033501a6172805305f9012e06684130096035c06a802100d206847be8fe51fbe3514790840302963f6c06d8fe280d301a468e954f1dba39d2034c15300d23d4478781451ead01a602881c903824234863806905ce0ab4054c14d04c101a67d38fed20dd012e034804b1ea23c846648d2d1e1e01ac1598f54809703340a88069009634ec6b284251955012e03480cd02c2012c7d0806b0a9641b2025c06b0a6606fc88b804b043e0bec87792fd004602a482f404b8a66334c025816282c33e9c8378cf900d60acc83a4069819a01a40a8cf7d1fca3f7c6a2821f00d63f8c0f3814b07d245a4732414b85360bea034c0cd02a2052c69d8d1d1ad635940c6853300d600840df8d6905ce01a20a5c06b029605820b1cfa1039e0eaa0b0cfa720de41d474c8297031a0fdc0104151819a05440a9cd3b1ad655f46b24151819a05220a6c2711b8505260a4814b8a6e02ca0a4c0f11f4d051614a82fa828704c43908397256e09c41738e04807f0b9401f413b9aea00a207dccc91e1e013c1df40cd819a035c06a8021027a04fc09d8471029609e407d413b827e035409d813c8283)))) (q (q (ReplayFast.packedGroup 6 0xfac29a800501e601aa019c0331e4100fe1bc8302806700cc010840f1e1d00ce00283790066084c29a80651eae3c3c10d803e80cb0de403740338096312c1da803300ca34b2019c04b000a3c3c790821b18960ed429a80f3004200fc0198f56807f03cc01082e5222243841458f5508ea474a019d2b925aa115c2169456800b3d447a58067000a00fc7988535006638f422f937d231d00ce019804900a6013c721845f1e1e34b4664821b052a2a44063849902f24e9a033c067017600fc9ea8f3080cf012c002853527aa0124029804f1a5a33240c380c7077202c405783e904220c947a6833b1e1d012e01f8f30800b3d440028f4b004202ec88387131e1e01cc7904005807e3cc47a58c4b076a019469680051c86012c87e4005807e3cc462583b51e96001462583b500cd001622b845d23a63d54787828b0542086c88f83e90009019e1cf874d21f2012c20b40638e9e081a01bc3b5006d00fe7a88f2100ce104c787803f1c860a54abe92d125ca3d5c01094fb0df6129c8638daf1666484c7a9403f80ce3c3c03b8d2d00c634b41f5803e80ef086c29a80d502fa0dd40798021060601dc25382e51ead0256353806b804200fe029803f0dae42a2033cf4b1e1e086c0338e4308be0a5430092e5211a2a2c6d7406780ce3c3c00d837507323d3c0358203039633241058d2d07fa08ac100843880d701ac01040679e1e312c0338f4e80ef0dd4054809480cf019c721829508be01dc18540678436019c29a8375017234b418b8f4d09f6139c18540b983960084171809480cf00740338cc8812b072c04a40a9803a0b8404ec04f1991025605d82e080cf013c0334083aae206fa026c2952942117c0264067878a4b7a032c3eb00a60e7202dc3bd00ca45c201bc43d291100be00480371fb2020c02d80371e4200bc010837705be019c66d408380c217647e04067806e000c05481fd084a3f7c03e8fdb2a8e0a246a2405b9efa00de2ec80371e6200bc010806701720024089837705be33246d7843d04b23d3a01bc02f0042019c05c800906ee00dc08982df0106025402d809d018a513423e80c90a6e0b9406c8271267d03660498cb68193000c702958b1d3103166fd832719e1027667b8d6920be1094aa3906c80b7025400181b900f203c402d80c5013a0e2c6c440c599ee41d429b8322812b000c14b808b2b123812041c003058609f467c405b800606e404a813a806f019c001802f004202e480c8083202e09f46a8805b006d020e033802f0042020c05cc00906ee40347a5811300060b7c82b958519de0b943838425009e06e482882ad209a551c746944d1abe11f41e19054806f379401b900f289a0f2c22b847d1cea0a5426e91f503624eb480a40379bca0ddc0dc952f09ba39d4145944b01a64e1401b8016810737941388067000640642df8297256602e438d8721289a1f5487d84570b9e106c305860902e1019e062802f004200241bb8f891e1e044c16f8cd303fa370c033843d01060692062c0091f3502b601a8f56805f1764017807580ea0f72017c02f07b9020689a80032b0501ce8d98f5080d702ec204402fa26a00bc25585311bfa4eac13886f30e463b0a02fd449009710f46d7403b82e20b9c82b402f801200ec0048f9b005e3f647a580090006415c173817100120e64148827d056a357a01dc531209d00be00490510a6a00248288fd91f36123c0cb402b84324952004c00900760082004c02f001211cc2bc802a807700bc015800908e6478c01d804b1e423f7c2008c70809700ac00480d500d611cc8f18081018a03a40258f5520da41c406480728097012c7b4812b1ead012ea86829702e204441738c9a80773df404080c50056002423991e31f4e017c78781171f4500be015800901aa01ac2398377005e0084015800901aa01ac062803b08e6478ca2683070f7e02e406c804b1fc63c847f08fdb0b963752025c0ad00963da406d85330292416a06dce050d924182025c297009605c201dc02b001211cc06a806b007503667d38f7d00be0b9c03380da8173405c7c4900f1f823cc43648de4816b1b2462b403b8b1629fc1d28191086602e4090803b016a0a92017c18700b6072c25891d3024200bc152833f015d02060408008818b111c004c00929c200aa056cf5520e2380c1f18cf681374c940df4067829a3c3a02fcfa10a663e9a025c2e700950026004805f1fc5002602f8e6500be00240158067015a0a6c04d95472b0631c40888f20813702b402f809a815b017c7be409b851e3f7a02fc02b0272017c0568e9680bf026c056952d052e031406f805e818b04cc74940ad81e2026a052c0bb0051026e7d28e550012026c4178759014a037c07a40a5a50620bc7c48437014a3b3a054c5371fc901d62988fdc80cf01d47be400981c60ddc03380090152035c0e680dd026a54340c781bf211a1bcc05680c51fe6337ca948f28818b03140988e68818b0a3c0918ff6815b3e146688dbf2a463c22054c009015a3f7a004c067005602a4062800901ba04d4a8680d901e23acc7538c3106fa392206cc21b01b2063c0828eab186a42349964105852e017a06cd57d01b23d5a062c0a9018a41b4082829100410316054821b018a04cc08a8e3705c6015418040c580060312099d3e70041031601092d1090d02a603380c501ae073472a80a91526) (ReplayFast.packedGroup 6 0xddc1e7809b0b560c34052c99d119e03b4432409b86ea0ddc1e784c9097e0de41ba8377089e16ac320830d135e26844da815b0c06412203dc07b00ff0dd41bb82d505ae17c436d407b89e60c72033c4f300ce058418e406785aa0b5c03b400f86f20ddc23f82a9001e019c0078379055201ec7228003014a3a9203dc08106f20ddc23f80af1cc6390414b89c7010e09c40ac400f9d2e0de4154837708fe003c0688fd5052a01ec4e3400f86f24152002c08106f20ddc002847f0552003c03f8e9701b240ec7f78295013503661bb903501a3020422f89c7052a01ba03fc379000a0aa41bb847f00ce01fc73e80af88ba08f44e3407f8102003c1bc800506ee39fc121809a80cf0de41bb829b138e118c23080f11f99003e1bc8005001e0aa41bb847f00ce271c1bb807b00fe02bc22e8e7c815f0de468f80d91d4901fe1bc837708c61184815407b86f23a5c82a837701f1019e011814f1fc5015602a8094801f020400281410006003c010886f0422025405d82e3226e4934089400f8282031c00183770022003c0c580af044a012a007c141001e0dd41f08624801f019c0a0400589e6004400280e9001e01ec06e400f81d200142798011001e01ee06390bb015e062c15184cd0181019e1ba836b01a2093c03f400f810203a400a84f300220064007828b05460d0c19b834102be12fc09285db023202041ba800306ee1b6c2f6806700dd003e00180e9002a13cc008866d001e046c2798182801f02041bc84f306ee19b40748005002a0dd4008801906be0d8c091833d0bba178425f8157283a113c007807b2b5a04d436d812b0bda055209ac08104fe000c1bc837503a6145c2f68641026a055656e840b03fe01bc14a8942826b266450b8a4b1486150c56d400f86ea0ddc00793bf297503a6002886f028202541bc84a900420144143805585c601544f2405186ea01440748d4480ab02041bc837526723e2a002c081042200140a087a70d56047c010809500aa0b8c85581630e25047e1158019023e089c06582492975047e00a84f300220cfc33083450bc212fc0af40058422005400880c7023e001409a815502ce062c05884c122dd059e03c822882ab0ce422482f2826b0de400a80110032088c112805906d605bc55d8134800b084408f801509e600440018167000a1954111822506d60bb4151816f018205520b3c3771e75047e040837506ee008404a80bb05c607d4386871302c6000c2428003211a031c2798011035e001408f828b0caa0fa406080b082c700841bc837509520a1c4f293a51f15058616482c700ed0576008833f068202ba0a9c08126710546040818e809f013c09f414b810206520a4cd450502037204ac08100dd01d604081ff012a01d20a1c0812611050600180dc827f020401441379f36000c7a541319ff21164841408181022f22094c453025103ae4e3887f01d623aa094c47f1b8a05ac51e4057818e015c0c38244820b06e40db8ca2815b0b9405640e19e5e000c80540a58a6e04a405240df9e7e000c81f40d98a96029629b806e8127015c06380930146064405740a3814601fa049c0c700ae024c9b690ba812701e404940a3848e024e114835f041201fe1f091e080f30da412480d080df3c84037807501be06dca29406f80ea00bc03c8f2100de31b203cc0751e4220bc01480791fb501d67e580751e4201fc09b8131014a063c08393391fb231c400080a3018e026c73281a9263e0fa408f407f80ea04dc7908379082606fc04981070472336c0cf807e819306dc1da925725261bac21690a1057901f607d933880eb02cc6a28fc11f9601d403e80c901b101f603e8fd881b33c847e08fcb037e508c02482150281016602c84a8814700040c781b12142567c8f8409b831e01c4850908d036206bc8f88211075a4cea03ec0d900fa27d47e0406f836e01ba01fc4a3007d01f61bc807d1e3a3f240df86f30136028c0db80e08137549c78e407d86f23c8400181430036023c10981050042336c0fe807d027e461c1eb819501361a7417490af1bc1050e7908fcb0283041c638413fa6123f3a09dc49509b1033e23680ce8273112c1e9839480b3016406383fb03a904de7098d44823f42348509171023e06aa09ac05729a504ce0278cea826352d4984412b924a270c0d48974820b02ec0eb810480270a5400941238cc60d2a07dc05301f5045e0279422822b013c67a4113852a393202dc1bd077a488c02d850f08ae13b4a17410580a6561a06ec0dd1a59027e265809e8067112c01940fb80aa344a07ac2710a1503ce1398253034a07ac1b940e38a6e038a074cd1d1d3a3542041c5370105038e172837081bf00bc63840dda26a02ca06dc0a91979036606b80a4819300840698e650173117c0ca918f0e9e02e2062c0611e6102e6216959f0a9d02a6ab7849a814f0b9429b8072812b01541494073809e01ca03bc0c700320102039c1fd013501be20e8fc480d7022c7084067810e05dc17280a680cb057c8ac815680c70ab4720404b800a3cea019d2610636190a002c033000a3d4479080d51c86012c9688f0e8097035c01040339ea2001402580331c86018c6968f2107d60252031c0651e420de40318c4b042603ea031c591076a018c01080bb04721b52031d2b908ae018c1cf40659e423d5cabe8f0e80673c840198d2d043a)) (q (ReplayFast.packedGroup 6 0x1160408b2a8087020430740418102021a01dc081231d00e604081ee806f02040fa40298102049c0cc802921a6077c8b24005800a080a018c081019900960408036803302040df4017817604fa00acf9f1e1e370c0548f7c80230014109400f8032001400b400b80a604fa002c4f309de01e4005800f0022022400a85710ad20934a0185e108f6002c2798015001e0de4008808909de01e42b88569049a500c2f08227068a0ce41b080051caa047c25f80210a7e05ec3db88ee802b003c32f80788023003c0058079000a34ec0638015263e00c400a8079001642ec1118011018e02c427780190ad200940b080ff00ee01040e940258016031c00880b1001e13cc060401580f2002c85d82250022031c058800f09e6019c077400f801601e42a8800506f20ddc02e801f001e0224063801508fe05ac515883b080a02fc354875d07e10056005800f0022031cacb400f802a00e401d800f06920d0c264810c801f01e401c803b004a003c00c822706ea0ddc2648045079e01ec0908046801f002c03c8375002213bc00c800f0ada0f84a49400f8492003a012c03b0072002c03c8015002213bc00c804306c60da42be82a50ada04042648024808700e4005807909de010c2b68347044d010e01d803900f200542b2804302421324022834906860432022c4c9002a13bc15293790219010e03c80390aca13bc9bc80150072042401d40418086147c020403b807200141bc8d3b00160ddc23f816b09a228ac4758097011a25e441d83470196089a01cc005001601e427785710ad21e9c1269403044e0d841bc80dd06ee09fc01c847f02d601f44ce4039868a0ce41bc801509e60044277810d097e057c316802102e61edc032400b80f2001400a84ef00aa0164010803b00ae002c01c80dd098e4de4260810d054a0d7c19b817304fe01f4570403987f601e2018c02106f2195425482870f6e27941718f7c8017015c01d80590042015403c800506f200541ba84f3002213bc00c801f08f64de426084cd06b604342b585db00620a842278045019600e41b582f9001613fc18d8dc5050a25d44728999149e24941988667046a47aa005c4f30bb60de427484ef03e6002c31185bd050e1edc8af806593ca23bc09688b4808b46f49ce835d0089015e01d80590042015403c800509de3954032886f1a7605ec037851100ad01be279809f06f20a8c19b84c10f2623ba02bc37909e644c42f084a90f6e198402b406580b2008402a80790aa200141bc837700ba007c23f82a902d625e40328089018e0242032c37706f205ac23f8e5509de34ec0bd937911d500ee02c802100aa01e4002837906ee0d841b282f100fe39544378d3b032605ec032847f0075019626083790f26015a02cc05500f200141bc801506ea00442778019010a032c267851109821334227856b00ca0d8408d806f00b201fe090835a80df13cc03f85da80b317fc1bc837700b20aa40b5806f138e298c51e8a5b0b0a122c27f80fc80cb0de400a84f306ee0044032810d0bc23954092816b01d502461bc837708fe05ac41d89c7046e02f419594d10d51021602a801900f2024c00884ef013205bc0488085094a0044a4982088133005400881c6812713bc9bc409186ea0f8202ac4cf000a01e400a80110122032c06382270672130402a815f0041024603c801506ea004400c809107f613040af8339281a0612048c079003200440028021020201562b3821107d2005427783fb0b3234eca01818900a901e61bb807907fa02441ba80a281230ddc1fe80c700224db203cc00506ee01e469d822b0122024c4b840798022006406390bb01620d141148101263e01e2049c1cf1f4102467ca83eb1f4101f60a68f7c80df0dd41bb82d505ae17cc36d405986f20dd41bb812880af34ec72a8193086901560868e54807705ac4754005810201bc02a8375012600ec02a800506f20dd402c805700420a1c17189e51f160204a63403b8076000c02a800506ee015c025403b810200ec145802100aa02ec1719137042221ba01dc003007600141bb847b2262012a01dc055018e00141bc837700fa0484048809b030e132c01d8003026e3cec7aa845d052e271a01dc08106f2008404c803b20a9026605280210132380c83a94291ea902661bc84a906ee0a5c4e389cb08ba0262052c37906ea0ddc7989005201a405c001845d09523eac529409b802a004405884c7021901f6063807c81230574152407d802206441ad80b080f7005409082c7021501c6040894c80ab037404081bf00de0dd40598d5101ea342a028c08100e1003e1ba83770032032c061400589e60064002836106ca003c033807f00a2034403d85db0986050400a801102360bcc01080fb00a901ee04080050032003c033805100f60b241638047075a01fc06882c5051605041b28361002a0dd400884ef08ae12fc04d86a50422144408d807d0979014600c8005001e01fc279831d001e0014033801900fe034416482c7008e0eb4057814106c20054008809108ae12fc08d802100a2136a048c375000a0b2400c82c7008e0ddc1e7800f00ce01fc06882c5051602bc05280dd06f20dd42d58d070122117c35c8b4a81a313cc12840af80320014007807f00ce05041b284f300f60b1416482c7008e026c11f801900f60b241638047058a01fc1b2837906ea) (q (ReplayFast.packedGroup 6 0xb4671400b80960054002800b05ca0134033813f002a00140b28bf28017000c0a24009802600240258005002a002c00c813f0002041c342800d05ca020c007808a801b000c02580051812003461180f5190d004e00a804b000a000c09f80130002005c0db80291845005e00280150006000401181b7002e30dc1a98ca48027012c0028015027e004617280190002020c0458685001f067401c4003802a000c002c00501ba003404e813e800b003c0028f4a801f3cc40088009001e3d3a008c05f0295003e24d80dd022e33240088daf004a312a004c01500123cec644804b036e01546f84009802a003c04a80dd0012004c00c80f50035004e07080131a9d006e0058d08801f012c00a801119d63cec00180a7206d002600f800f001200bc02580211e7600f4a89400f81ba00546ab83db205d002667580111911001600a8033004e003c04a804d000a002c014801c800b0014007800b1acd0016005858b003600540198009004e0254026803503fe003c0a081491aaa349c02780311962001460440098066003c00a8141004e002401f804d1ab900fe00a802707b600ce0078040804f0374007c0430012013c6758045009e003c01981ff002a000c04a8035008602240048379008e162c0268ce9006201d401f8026809b07fc04a82e501c6022c24d80010d0a00e60d48038808f013c007803303fe005400180950086011c9ca811501c5011e0798d00808b013c00a8033000602540078043003617dca1f80da8067013c00780430012331c24d809d2845003e0218009001e332c02e8f40801f003c0218cf2801f00cc00a8095006a000c0218009008a4094820800f007e0082022c0a7012900ce00a801b15b6010c2819065012a000c05582410065010e00882a7006a012a020c01903e2358a01dc01902a6445c28581e5041900d600a8023006a00ec6168015020e390a01dc0091cf900de000813e806b002473e8035003604f455880831d3100d600a803701ba050401a8e7b0026346a01bc0110032040ca11403582a6014c07382711a0500ce1728cfe80570a5c015400f9c320112003c007001d00c600380c8805f001c047402d800e0852013c007069d00460038010804703c404a401d8282344200bc0030209004e13e8094801b05f4003c015003a008c025800d2a5e001c0098017082600d40348f48801b012c00e8007001a004c0198f3e802700740138031002600bc0068c90804f004c0068f4c802700bc00e804b004654bc00981bd1895004e011804b002e004c00e952f082602b200ec01d0096008c14a8050803b001c0068757003a06e40178df2803b001c0178dac800f005401d8006801b005400e802d002e01846f240078096008c14a8037035e06b40a581b10422008c00b845f00960a540308007001a1d3c35e839f295614b407b83ad07d205e404b810f004e02dc0238bfc806f42340a8402d803a012c0118295005600b2018c04b04e253cc011402d818a005a00ec02d0096008c01b801c805b20bc0258017005a008c00e804d1e750076016882f006200746d64031802e008c22f8070803b00742169141004620bc025829500ae305a00ec82f0062008c00e804100960a5494d402d875a008c2a7842d003a20bc02582951be23cec1a882710e421c6431c86b521a63224a4d802c803b008c00e8016808336b40018df68077008c03280178076035c00b403b802a025401d801500460a5409b806a8077008c00a82950056008c00a813700d23d8201bc295005500b600383cd228200b4023403384e2008c14a80408047008c069801680473a4472a80231c86000c74c94db1b1100ae138804080470254728401d88be00ea00dc04b005600cc27e844b003a006c8a089f5072a035406b83ad0042005422b800900461c6c850908d073e39f481694cf1e75008e173826308da008a00ec02b006617fc27e8009006e00740ec89f5097e04e4143802101aa033c17384c909960aa400a802316c22c945b2812f0c062bec5448b62806f00ac237803305ca010c01b806702862a4c6608bf1036e004a01bc03305ca00dc2c584fd08960274341813b00dd010e00481330086018c7864043801201b40338cb4806f00ac25f84908057112c27e858b0d9e125401994ed0982035c40e84c5002a008404a82e300861c4401580bb006e084405b80dd00da342a025c095002900ce00a80090066000c17f804a8067025400480591e9237dc225805b01be4504646803308b2412a02dc0091e921b24a97904b26b23a2a02cc44b00b23d5c02d9075193638148a090610d923f9202dcf5700b2112c02d8c9b22824184702952f1fc9016e22593591d3101667ab80590066381483a84591fc9016604a81b7003e162c27e844b00b24d6403b827121b60a2c14a8ead00e60ef4a9a87510f5a45c424490e70dd61564846805b1d6d01de70b8d97077a0a5497b920929e1016603b8e251c2e0a5c02c4077889613f400f80770ea206dc22c90db02620a549118ebb08ae051a03bc0771c2e420c7b38459194501de88b858b00e60354213845700ee308c05a8ca680ef1c2c0508f7680e701cc6118c572a5e30da039d1170de64a0414a8d972a6a393a021c2e7008501be04080e480cf02040394065810202e202ec0812a390166040811c80af020408840018102000202ac0810625) (ReplayFast.packedGroup 2 0x4fc0258005002a0044002801500060004003800c8007001400a800300120594611400980960014001800901524214025800500560052004c009000e003a004c0090015001e09f8049000d003e0028015006e00360258005002a013c00c86850e4604fc006803b01ce003c131400d8092)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36214 : (runProg 6 (evenMask 217) (s36214,get4 s36214 0) p36214).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1052 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1058 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1062 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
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
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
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
  have Z3919 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 44] [32] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4279 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [28, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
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
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [15] 0 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5997 := (m.poolC false [3, 36] [15] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [63] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 51] [15] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 53] [15] 0 0 (by decide))
  have Z6085 := (m.poolC false [5, 54] [15] 0 0 (by decide))
  have Z6105 := (m.poolC false [6, 10] [15] 0 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6139 := (m.poolC false [6, 36] [63] 0 0 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [63] 0 0 (by decide))
  have Z6183 := (m.poolC false [9, 18] [63] 0 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6195 := (m.poolC false [9, 33] [63] 0 0 (by decide))
  have Z6201 := (m.poolC false [9, 36] [15] 0 0 (by decide))
  have Z6227 := (m.poolC false [9, 58] [63] 0 0 (by decide))
  have Z6237 := (m.poolC false [10, 17] [15] 0 0 (by decide))
  have Z6257 := (m.poolC false [10, 34] [15] 0 0 (by decide))
  have Z6261 := (m.poolC false [10, 36] [15] 0 0 (by decide))
  have Z6285 := (m.poolC false [10, 58] [15] 0 0 (by decide))
  have Z6287 := (m.poolC false [10, 58] [63] 0 0 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6295 := (m.poolC false [12, 17] [63] 0 0 (by decide))
  have Z6311 := (m.poolC false [12, 33] [63] 0 0 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6319 := (m.poolC false [12, 36] [63] 0 0 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6369 := (m.poolC false [17, 36] [15] 0 0 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6397 := (m.poolC false [17, 60] [15] 0 0 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6417 := (m.poolC false [18, 36] [15] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6503 := (m.poolC false [24, 36] [63] 0 0 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6537 := (m.poolC false [33, 36] [15] 0 0 (by decide))
  have Z6549 := (m.poolC false [33, 53] [15] 0 0 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 40] [63] 0 0 (by decide))
  have Z6605 := (m.poolC false [36, 51] [15] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 51] [63] 0 0 (by decide))
  have Z6609 := (m.poolC false [36, 53] [15] 0 0 (by decide))
  have Z6613 := (m.poolC false [36, 54] [15] 0 0 (by decide))
  have Z6673 := (m.poolC false [53, 54] [15] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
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
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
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
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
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
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h21 h37 h50 h51 h57 h67 h74 h82 h83 h85 h89 h101 h110 h111 h115 h118
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u37 := negOk (f:=f) (i:=37) (fun eq => h37 ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u32 := Z1625
  have u96 := Z1626
  have u47 := (R u111 Z2401 111)
  have u48 := Z2454
  have u112 := Z2455
  have u108 := (R u112 (R u111 Z2473 111) 112)
  have u104 := (R u112 (R u111 Z2474 111) 112)
  have u128 := (R u112 (R u111 Z2475 111) 112)
  have u80 := (R u112 (R u111 Z2476 111) 112)
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have good : Claims4 f s36214 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),Z3882,(R Z7730 u89 89),(R u1 Z14 1)⟩,⟨(R u21 Z1105 21),Z4570,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u48 Z2035 48),(R (R Z6740 u37 37) u101 101),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3107,(R (R (R Z7269 u37 37) u74 74) u101 101),Z3107,Z3107⟩⟩,⟨⟨Z294,Z4102,Z7838,Z294⟩,⟨(R (R Z1355 u82 82) u89 89),Z4734,(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨(R u48 Z2243 48),Z6842,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3326,Z7364,Z3326,Z3326⟩⟩,⟨⟨Z545,Z4255,Z545,Z545⟩,⟨(R u32 Z1523 32),Z5163,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2645,Z7035,Z2645,Z2645⟩,⟨Z3508,(R Z7469 u118 118),Z3508,Z3508⟩⟩,⟨⟨(R Z747 u47 47),Z4411,(R Z747 u47 47),(R Z747 u47 47)⟩,⟨(R (R Z1736 u2 2) u50 50),Z6085,(R (R Z1736 u2 2) u50 50),(R (R Z1736 u2 2) u50 50)⟩,⟨(R (R (R Z2890 u104 104) u118 118) u128 128),(R (R Z7175 u74 74) u83 83),(R (R (R Z2890 u104 104) u118 118) u128 128),(R (R (R Z2890 u104 104) u118 118) u128 128)⟩,⟨Z3735,(R (R Z7582 u83 83) u89 89),Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z158,Z3987,(R Z7760 u118 118),Z158⟩,⟨Z1173,Z4614,Z1173,Z1173⟩,⟨Z2122,(R Z6762 u74 74),Z2122,Z2122⟩,⟨Z3147,(R Z7290 u74 74),Z3147,Z3147⟩⟩,⟨⟨Z328,Z4134,Z328,Z328⟩,⟨Z1405,Z4779,Z1405,Z1405⟩,⟨(R u111 Z2333 111),Z6872,(R u111 Z2333 111),(R u111 Z2333 111)⟩,⟨Z3384,Z7380,Z3384,Z3384⟩⟩,⟨⟨Z599,Z4282,Z599,Z599⟩,⟨(R u96 Z1561 96),Z5241,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2674,Z7064,Z2674,Z2674⟩,⟨Z3560,(R (R (R (R Z7514 u37 37) u82 82) u89 89) u101 101),Z3560,Z3560⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4452,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R (R Z1791 u3 3) u51 51),(R (R Z6261 u37 37) u101 101),(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z7195 u74 74),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,⟨Z3773,(R (R (R Z7608 u37 37) u83 83) u101 101),Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z4042,(R Z7790 u118 118),(R Z188 u67 67)⟩,⟨(R u32 Z1218 32),Z4658,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2151,Z6792,Z2151,Z2151⟩,⟨(R (R Z3206 u118 118) u128 128),(R Z7311 u82 82),(R (R Z3206 u118 118) u128 128),(R (R Z3206 u118 118) u128 128)⟩⟩,⟨⟨Z377,Z4194,Z377,Z377⟩,⟨(R u32 Z1431 32),Z4926,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u112 (R u111 Z2429 111) 112),(R (R Z6924 u37 37) u101 101),(R u112 (R u111 Z2429 111) 112),(R u112 (R u111 Z2429 111) 112)⟩,⟨Z3432,(R Z7404 u82 82),Z3432,Z3432⟩⟩,⟨⟨Z646,Z4322,Z646,Z646⟩,⟨(R u96 Z1604 96),Z5436,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2744,(R Z7104 u83 83),Z2744,Z2744⟩,⟨Z3633,(R (R Z7534 u82 82) u118 118),Z3633,Z3633⟩⟩,⟨⟨Z1005,Z4486,Z1005,Z1005⟩,⟨Z1842,(R Z6393 u82 82),Z1842,Z1842⟩,⟨Z3005,(R (R Z7217 u74 74) u83 83),Z3005,Z3005⟩,⟨Z3828,(R (R (R Z7689 u37 37) u89 89) u101 101),Z3828,Z3828⟩⟩⟩,⟨⟨⟨Z255,Z4070,(R (R Z7807 u37 37) u101 101),Z255⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z4690,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2205,(R Z6811 u83 83),Z2205,Z2205⟩,⟨Z3255,(R Z7331 u83 83),Z3255,Z3255⟩⟩,⟨⟨Z478,Z4222,Z478,Z478⟩,⟨(R u21 Z1480 21),Z5060,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨(R u49 Z2500 49),(R Z6989 u89 89),(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3463,(R Z7443 u89 89),Z3463,Z3463⟩⟩,⟨⟨Z671,Z4368,Z671,Z671⟩,⟨(R u96 Z1644 96),Z5658,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R Z2813 u51 51),(R (R Z7146 u37 37) u101 101),(R Z2813 u51 51),(R Z2813 u51 51)⟩,⟨Z3683,(R Z7551 u82 82),Z3683,Z3683⟩⟩,⟨⟨(R u21 Z1051 21),Z4531,(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨(R (R (R (R Z1971 u101 101) u104 104) u110 110) u118 118),(R (R Z6601 u37 37) u101 101),(R (R (R (R Z1971 u101 101) u104 104) u110 110) u118 118),(R (R (R (R Z1971 u101 101) u104 104) u110 110) u118 118)⟩,⟨(R Z3051 u115 115),(R (R Z7247 u74 74) u89 89),(R Z3051 u115 115),(R Z3051 u115 115)⟩,⟨Z3862,(R (R (R Z7709 u37 37) u89 89) u101 101),Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3886,Z7738,(R u65 Z22 65)⟩,⟨(R (R (R Z1143 u82 82) u85 85) u118 118),Z4579,(R (R (R Z1143 u82 82) u85 85) u118 118),(R (R (R Z1143 u82 82) u85 85) u118 118)⟩,⟨(R u48 Z2044 48),Z6747,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3119,(R (R Z7273 u74 74) u118 118),Z3119,Z3119⟩⟩,⟨⟨Z300,Z4110,Z300,Z300⟩,⟨(R (R Z1359 u74 74) u82 82),Z4738,(R (R Z1359 u74 74) u82 82),(R (R Z1359 u74 74) u82 82)⟩,⟨(R u48 Z2253 48),(R (R Z6848 u37 37) u101 101),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3333,Z7368,Z3333,Z3333⟩⟩,⟨⟨(R Z560 u67 67),Z4263,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u32 Z1533 32),Z5197,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R (R Z2649 u50 50) u51 51),(R Z7044 u74 74),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3515,(R (R (R Z7490 u82 82) u83 83) u89 89),Z3515,Z3515⟩⟩,⟨⟨(R u111 Z763 111),Z4426,(R u111 Z763 111),(R u111 Z763 111)⟩,⟨Z1751,Z6133,Z1751,Z1751⟩,⟨(R u113 Z2924 113),(R (R (R Z7180 u37 37) u74 74) u101 101),(R u113 Z2924 113),(R u113 Z2924 113)⟩,⟨Z3756,(R (R (R Z7589 u37 37) u83 83) u101 101),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z4002,Z7766,(R (R Z163 u2 2) u3 3)⟩,⟨(R (R Z1196 u83 83) u85 85),Z4626,(R (R Z1196 u83 83) u85 85),(R (R Z1196 u83 83) u85 85)⟩,⟨Z2134,(R Z6768 u89 89),Z2134,Z2134⟩,⟨Z3155,(R Z7294 u83 83),Z3155,Z3155⟩⟩,⟨⟨Z335,Z4150,Z335,Z335⟩,⟨(R (R Z1410 u83 83) u89 89),Z4906,(R (R Z1410 u83 83) u89 89),(R (R Z1410 u83 83) u89 89)⟩,⟨(R (R Z2346 u101 101) u110 110),(R Z6887 u82 82),(R (R Z2346 u101 101) u110 110),(R (R Z2346 u101 101) u110 110)⟩,⟨Z3392,Z7385,Z3392,Z3392⟩⟩,⟨⟨(R (R (R Z617 u74 74) u80 80) u108 108),Z4294,(R (R (R Z617 u74 74) u80 80) u108 108),(R (R (R Z617 u74 74) u80 80) u108 108)⟩,⟨(R u32 Z1576 32),Z5271,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R Z2678 u115 115),(R (R Z7082 u82 82) u83 83),(R Z2678 u115 115),(R Z2678 u115 115)⟩,⟨Z3572,(R (R Z7518 u82 82) u89 89),Z3572,Z3572⟩⟩,⟨⟨Z941,Z4459,Z941,Z941⟩,⟨(R (R Z1815 u67 67) u115 115),(R Z6295 u82 82),(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨Z2984,(R (R (R Z7204 u74 74) u82 82) u89 89),Z2984,Z2984⟩,⟨Z3795,(R Z7614 u83 83),Z3795,Z3795⟩⟩⟩,⟨⟨⟨Z194,Z4051,Z7795,Z194⟩,⟨(R u96 Z1232 96),Z4666,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2162,(R Z6797 u82 82),Z2162,Z2162⟩,⟨Z3222,(R Z7316 u82 82),Z3222,Z3222⟩⟩,⟨⟨Z385,Z4200,Z385,Z385⟩,⟨(R u96 Z1445 96),Z4939,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 (R u111 Z2433 111) 112),(R (R (R Z6951 u37 37) u82 82) u101 101),(R u112 (R u111 Z2433 111) 112),(R u112 (R u111 Z2433 111) 112)⟩,⟨Z3437,(R (R Z7412 u83 83) u89 89),Z3437,Z3437⟩⟩,⟨⟨Z651,Z4332,Z651,Z651⟩,⟨(R u96 Z1608 96),Z5440,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2754,(R Z7124 u89 89),Z2754,Z2754⟩,⟨Z3642,(R Z7538 u82 82),Z3642,Z3642⟩⟩,⟨⟨Z1014,Z4494,Z1014,Z1014⟩,⟨Z1848,(R Z6425 u83 83),Z1848,Z1848⟩,⟨(R (R Z3020 u51 51) u57 57),(R (R Z7223 u74 74) u83 83),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩,⟨Z3832,(R Z7694 u89 89),Z3832,Z3832⟩⟩⟩,⟨⟨⟨Z267,Z4076,(R (R (R Z7811 u37 37) u101 101) u118 118),Z267⟩,⟨Z1311,Z4710,Z1311,Z1311⟩,⟨(R Z2214 u47 47),(R Z6816 u83 83),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7347 u89 89),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z512,Z4231,Z512,Z512⟩,⟨(R u21 Z1486 21),Z5065,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨(R u113 Z2509 113),Z7000,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3488,(R (R Z7453 u37 37) u101 101),Z3488,Z3488⟩⟩,⟨⟨Z694,Z4382,Z694,Z694⟩,⟨(R u96 Z1652 96),Z5721,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R Z2834 u115 115),(R (R Z7150 u37 37) u101 101),(R Z2834 u115 115),(R Z2834 u115 115)⟩,⟨Z3703,(R (R Z7557 u82 82) u118 118),Z3703,Z3703⟩⟩,⟨⟨(R u21 Z1058 21),Z4542,(R u21 Z1058 21),(R u21 Z1058 21)⟩,⟨Z1977,(R (R (R Z6609 u37 37) u101 101) u118 118),Z1977,Z1977⟩,⟨Z3077,(R (R Z7252 u74 74) u118 118),Z3077,Z3077⟩,⟨Z3868,(R (R Z7713 u89 89) u118 118),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3971,(R (R (R Z7743 u37 37) u101 101) u118 118),(R u65 Z30 65)⟩,⟨Z1148,Z4588,Z1148,Z1148⟩,⟨(R u48 Z2050 48),(R (R Z6751 u74 74) u83 83),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R Z3131 u57 57),(R Z7277 u74 74),(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨Z314,Z4116,Z314,Z314⟩,⟨Z1371,Z4751,Z1371,Z1371⟩,⟨(R u48 Z2260 48),(R (R Z6857 u37 37) u101 101),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3351,(R (R (R Z7372 u37 37) u101 101) u118 118),Z3351,Z3351⟩⟩,⟨⟨Z567,Z4270,Z567,Z567⟩,⟨(R u96 Z1547 96),Z5208,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2665,(R Z7052 u74 74),Z2665,Z2665⟩,⟨Z3522,(R (R Z7494 u82 82) u83 83),Z3522,Z3522⟩⟩,⟨⟨(R u111 Z768 111),Z4436,(R u111 Z768 111),(R u111 Z768 111)⟩,⟨Z1760,Z6155,Z1760,Z1760⟩,⟨(R u113 Z2936 113),(R Z7184 u74 74),(R u113 Z2936 113),(R u113 Z2936 113)⟩,⟨Z3761,(R Z7594 u83 83),Z3761,Z3761⟩⟩⟩,⟨⟨⟨Z179,Z4014,(R (R Z7772 u37 37) u101 101),Z179⟩,⟨Z1201,Z4635,Z1201,Z1201⟩,⟨Z2139,Z6775,Z2139,Z2139⟩,⟨Z3163,Z7301,Z3163,Z3163⟩⟩,⟨⟨(R Z348 u67 67),Z4166,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u32 Z1414 32),Z4913,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u48 Z2352 48),Z6900,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3412,(R Z7390 u118 118),Z3412,Z3412⟩⟩,⟨⟨Z627,Z4303,Z627,Z627⟩,⟨(R u32 Z1580 32),Z5350,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u49 (R u21 Z2688 21) 49),(R Z7089 u82 82),(R u49 (R u21 Z2688 21) 49),(R u49 (R u21 Z2688 21) 49)⟩,⟨Z3614,(R (R (R Z7523 u37 37) u82 82) u101 101),Z3614,Z3614⟩⟩,⟨⟨Z989,Z4466,Z989,Z989⟩,⟨Z1820,(R (R Z6317 u37 37) u101 101),Z1820,Z1820⟩,⟨Z2989,(R (R Z7208 u74 74) u82 82),Z2989,Z2989⟩,⟨Z3813,(R Z7620 u83 83),Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4056,(R (R Z7799 u37 37) u101 101),(R u1 Z205 1)⟩,⟨(R u96 Z1241 96),Z4674,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R (R (R Z2185 u74 74) u108 108) u110 110),(R Z6802 u82 82),(R (R (R Z2185 u74 74) u108 108) u110 110),(R (R (R Z2185 u74 74) u108 108) u110 110)⟩,⟨(R Z3235 u47 47),(R (R Z7321 u83 83) u89 89),(R Z3235 u47 47),(R Z3235 u47 47)⟩⟩,⟨⟨(R (R Z405 u80 80) u104 104),Z4206,(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,⟨(R u96 Z1452 96),Z4959,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 (R u111 Z2437 111) 112),(R (R Z6960 u83 83) u89 89),(R u112 (R u111 Z2437 111) 112),(R u112 (R u111 Z2437 111) 112)⟩,⟨Z3447,(R Z7421 u83 83),Z3447,Z3447⟩⟩,⟨⟨Z658,Z4342,Z658,Z658⟩,⟨(R u32 Z1631 32),Z5495,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨Z2787,(R (R Z7129 u37 37) u101 101),Z2787,Z2787⟩,⟨Z3651,(R (R (R Z7542 u37 37) u82 82) u101 101),Z3651,Z3651⟩⟩,⟨⟨(R (R Z1036 u82 82) u83 83),Z4503,(R (R Z1036 u82 82) u83 83),(R (R Z1036 u82 82) u83 83)⟩,⟨(R (R Z1866 u104 104) u108 108),(R (R (R Z6503 u37 37) u89 89) u101 101),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨Z3028,(R (R Z7238 u74 74) u89 89),Z3028,Z3028⟩,⟨Z3848,(R Z7701 u89 89),Z3848,Z3848⟩⟩⟩,⟨⟨⟨Z276,Z4082,(R (R Z7815 u37 37) u101 101),Z276⟩,⟨Z1315,Z4718,Z1315,Z1315⟩,⟨Z2229,(R (R (R Z6831 u37 37) u89 89) u101 101),Z2229,Z2229⟩,⟨Z3318,(R Z7351 u89 89),Z3318,Z3318⟩⟩,⟨⟨Z531,Z4238,Z531,Z531⟩,⟨(R (R Z1513 u85 85) u89 89),Z5072,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u113 Z2517 113),(R (R Z7010 u37 37) u101 101),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3495,(R (R Z7461 u37 37) u101 101),Z3495,Z3495⟩⟩,⟨⟨(R (R (R Z719 u74 74) u80 80) u110 110),Z4392,(R (R (R Z719 u74 74) u80 80) u110 110),(R (R (R Z719 u74 74) u80 80) u110 110)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5977 u83 83),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2839 u115 115),Z7159,(R Z2839 u115 115),(R Z2839 u115 115)⟩,⟨Z3708,(R Z7561 u82 82),Z3708,Z3708⟩⟩,⟨⟨(R u21 (R Z1065 u17 17) 21),Z4551,(R u21 (R Z1065 u17 17) 21),(R u21 (R Z1065 u17 17) 21)⟩,⟨(R (R Z2001 u37 37) u47 47),(R (R Z6723 u37 37) u101 101),(R (R Z2001 u37 37) u47 47),(R (R Z2001 u37 37) u47 47)⟩,⟨Z3087,(R (R (R Z7257 u37 37) u74 74) u101 101),Z3087,Z3087⟩,⟨Z3874,(R (R Z7718 u89 89) u118 118),Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3978,(R (R Z7747 u37 37) u101 101),(R u65 Z62 65)⟩,⟨(R u21 Z1160 21),Z4598,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R (R Z2108 u9 9) u57 57),(R (R (R Z6756 u37 37) u74 74) u101 101),(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨Z3135,(R (R Z7283 u74 74) u118 118),Z3135,Z3135⟩⟩,⟨⟨(R Z321 u3 3),Z4123,(R Z321 u3 3),(R Z321 u3 3)⟩,⟨Z1376,Z4771,Z1376,Z1376⟩,⟨Z2314,(R (R Z6861 u37 37) u101 101),Z2314,Z2314⟩,⟨Z3359,(R (R Z7376 u37 37) u101 101),Z3359,Z3359⟩⟩,⟨⟨Z574,Z4276,Z574,Z574⟩,⟨(R u96 Z1557 96),Z5235,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2670,(R Z7057 u89 89),Z2670,Z2670⟩,⟨Z3553,(R (R Z7498 u82 82) u83 83),Z3553,Z3553⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4444,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1765,(R (R (R Z6201 u37 37) u74 74) u101 101),Z1765,Z1765⟩,⟨Z2962,(R (R Z7188 u74 74) u82 82),Z2962,Z2962⟩,⟨Z3765,(R Z7603 u83 83),Z3765,Z3765⟩⟩⟩,⟨⟨⟨Z184,Z4026,Z7779,Z184⟩,⟨(R u32 Z1210 32),Z4647,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2143,(R Z6782 u89 89),Z2143,Z2143⟩,⟨Z3182,Z7306,Z3182,Z3182⟩⟩,⟨⟨Z353,Z4182,Z353,Z353⟩,⟨(R u32 Z1424 32),Z4921,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u48 Z2362 48),(R (R Z6912 u74 74) u118 118),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3424,Z7395,Z3424,Z3424⟩⟩,⟨⟨(R Z639 u9 9),Z4312,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u96 Z1600 96),Z5432,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u113 Z2718 113),(R Z7097 u83 83),(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3618,(R Z7528 u82 82),Z3618,Z3618⟩⟩,⟨⟨Z993,Z4471,Z993,Z993⟩,⟨Z1825,(R (R Z6357 u82 82) u89 89),Z1825,Z1825⟩,⟨Z2994,(R (R Z7212 u74 74) u82 82),Z2994,Z2994⟩,⟨Z3823,(R Z7629 u83 83),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4064,(R (R (R Z7803 u37 37) u101 101) u118 118),(R u65 Z225 65)⟩,⟨(R u96 Z1247 96),Z4683,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2192,(R (R Z6807 u83 83) u89 89),Z2192,Z2192⟩,⟨Z3250,(R Z7326 u83 83),Z3250,Z3250⟩⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z4212,(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨Z1466,Z4985,Z1466,Z1466⟩,⟨(R u48 Z2464 48),(R Z6982 u89 89),(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨Z3456,(R Z7438 u89 89),Z3456,Z3456⟩⟩,⟨⟨Z667,Z4354,Z667,Z667⟩,⟨(R u32 Z1639 32),Z5593,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨Z2797,Z7138,Z2797,Z2797⟩,⟨Z3660,(R (R Z7547 u82 82) u118 118),Z3660,Z3660⟩⟩,⟨⟨(R u21 Z1044 21),Z4516,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1936,(R (R Z6537 u37 37) u101 101),Z1936,Z1936⟩,⟨Z3044,(R (R Z7242 u74 74) u89 89),Z3044,Z3044⟩,⟨Z3855,(R (R (R Z7705 u37 37) u89 89) u101 101),Z3855,Z3855⟩⟩⟩,⟨⟨⟨Z287,Z4094,Z7828,Z287⟩,⟨Z1328,Z4726,Z1328,Z1328⟩,⟨(R u111 Z2233 111),(R Z6836 u89 89),(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨Z3322,Z7359,Z3322,Z3322⟩⟩,⟨⟨(R Z537 u3 3),Z4246,(R Z537 u3 3),(R Z537 u3 3)⟩,⟨Z1519,Z5122,Z1519,Z1519⟩,⟨(R u113 Z2550 113),(R (R Z7015 u37 37) u101 101),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3501,(R (R Z7465 u37 37) u101 101),Z3501,Z3501⟩⟩,⟨⟨Z724,Z4400,Z724,Z724⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6029,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2865,Z7168,Z2865,Z2865⟩,⟨Z3719,(R (R Z7578 u83 83) u89 89),Z3719,Z3719⟩⟩,⟨⟨(R u21 Z1096 21),Z4562,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨Z2022,(R Z6735 u83 83),Z2022,Z2022⟩,⟨(R (R Z3101 u108 108) u128 128),(R (R (R Z7265 u37 37) u74 74) u101 101),(R (R Z3101 u108 108) u128 128),(R (R Z3101 u108 108) u128 128)⟩,⟨Z3878,(R Z7722 u89 89),Z3878,Z3878⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17),Z3883,(R Z7732 u89 89),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17)⟩,⟨Z1113,Z4574,Z1113,Z1113⟩,⟨(R u48 Z2038 48),Z6742,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3108,(R (R (R Z7270 u37 37) u74 74) u101 101),Z3108,Z3108⟩⟩,⟨⟨Z295,Z4103,Z7842,Z295⟩,⟨(R (R Z1356 u74 74) u89 89),Z4735,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R u48 Z2247 48),(R Z6843 u118 118),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3327,(R Z7365 u118 118),Z3327,Z3327⟩⟩,⟨⟨Z548,Z4258,Z548,Z548⟩,⟨(R u32 Z1530 32),Z5176,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2646,(R Z7037 u74 74),Z2646,Z2646⟩,⟨Z3510,Z7476,Z3510,Z3510⟩⟩,⟨⟨(R Z748 u47 47),Z4414,(R Z748 u47 47),(R Z748 u47 47)⟩,⟨(R (R Z1737 u2 2) u50 50),Z6105,(R (R Z1737 u2 2) u50 50),(R (R Z1737 u2 2) u50 50)⟩,⟨(R (R Z2891 u104 104) u128 128),(R (R Z7177 u74 74) u89 89),(R (R Z2891 u104 104) u128 128),(R (R Z2891 u104 104) u128 128)⟩,⟨Z3737,(R (R Z7584 u83 83) u89 89),Z3737,Z3737⟩⟩⟩,⟨⟨⟨Z159,Z3990,(R Z7761 u118 118),Z159⟩,⟨Z1184,Z4615,Z1184,Z1184⟩,⟨Z2130,(R Z6763 u74 74),Z2130,Z2130⟩,⟨Z3152,(R Z7291 u74 74),Z3152,Z3152⟩⟩,⟨⟨Z329,Z4138,Z329,Z329⟩,⟨(R (R Z1407 u83 83) u89 89),Z4782,(R (R Z1407 u83 83) u89 89),(R (R Z1407 u83 83) u89 89)⟩,⟨(R u111 Z2334 111),Z6873,(R u111 Z2334 111),(R u111 Z2334 111)⟩,⟨Z3385,Z7381,Z3385,Z3385⟩⟩,⟨⟨(R (R (R Z613 u74 74) u80 80) u108 108),Z4286,(R (R (R Z613 u74 74) u80 80) u108 108),(R (R (R Z613 u74 74) u80 80) u108 108)⟩,⟨Z1572,Z5242,Z1572,Z1572⟩,⟨(R Z2675 u115 115),Z7066,(R Z2675 u115 115),(R Z2675 u115 115)⟩,⟨Z3561,(R (R Z7515 u82 82) u89 89),Z3561,Z3561⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4454,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1796,Z6285,Z1796,Z1796⟩,⟨Z2973,(R Z7196 u74 74),Z2973,Z2973⟩,⟨Z3774,(R (R (R Z7609 u37 37) u83 83) u101 101),Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z4043,Z7791,(R Z189 u67 67)⟩,⟨(R u32 Z1219 32),Z4660,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2156,(R (R Z6793 u82 82) u83 83),Z2156,Z2156⟩,⟨(R (R (R Z3208 u110 110) u118 118) u128 128),(R (R (R Z7312 u37 37) u82 82) u101 101),(R (R (R Z3208 u110 110) u118 118) u128 128),(R (R (R Z3208 u110 110) u118 118) u128 128)⟩⟩,⟨⟨Z378,Z4196,Z378,Z378⟩,⟨(R u32 Z1432 32),Z4927,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 (R u111 Z2430 111) 112),(R (R Z6938 u37 37) u101 101),(R u112 (R u111 Z2430 111) 112),(R u112 (R u111 Z2430 111) 112)⟩,⟨Z3433,(R (R Z7406 u82 82) u118 118),Z3433,Z3433⟩⟩,⟨⟨Z647,Z4324,Z647,Z647⟩,⟨(R u96 Z1605 96),Z5437,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2748,(R Z7105 u83 83),Z2748,Z2748⟩,⟨Z3637,(R Z7535 u82 82),Z3637,Z3637⟩⟩,⟨⟨Z1008,Z4488,Z1008,Z1008⟩,⟨Z1843,(R Z6397 u82 82),Z1843,Z1843⟩,⟨Z3006,(R (R (R (R Z7219 u37 37) u74 74) u83 83) u101 101),Z3006,Z3006⟩,⟨Z3829,(R Z7691 u89 89),Z3829,Z3829⟩⟩⟩,⟨⟨⟨Z261,Z4071,(R (R (R Z7808 u37 37) u101 101) u118 118),Z261⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z4692,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2209,(R Z6812 u83 83),Z2209,Z2209⟩,⟨(R u111 Z3256 111),(R Z7344 u89 89),(R u111 Z3256 111),(R u111 Z3256 111)⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z4226,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨(R u21 Z1483 21),Z5061,(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57),(R (R Z6993 u37 37) u101 101),(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57)⟩,⟨Z3464,Z7444,Z3464,Z3464⟩⟩,⟨⟨Z676,Z4370,Z676,Z676⟩,⟨(R u96 Z1645 96),Z5661,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2821,(R (R (R Z7147 u37 37) u101 101) u118 118),Z2821,Z2821⟩,⟨Z3684,(R Z7553 u82 82),Z3684,Z3684⟩⟩,⟨⟨(R u21 Z1052 21),Z4534,(R u21 Z1052 21),(R u21 Z1052 21)⟩,⟨(R (R (R Z1972 u101 101) u104 104) u110 110),(R (R Z6603 u37 37) u101 101),(R (R (R Z1972 u101 101) u104 104) u110 110),(R (R (R Z1972 u101 101) u104 104) u110 110)⟩,⟨Z3052,(R Z7248 u74 74),Z3052,Z3052⟩,⟨Z3863,(R (R (R Z7710 u37 37) u89 89) u101 101),Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3919,Z7740,(R u65 Z23 65)⟩,⟨(R (R (R Z1144 u82 82) u85 85) u118 118),Z4582,(R (R (R Z1144 u82 82) u85 85) u118 118),(R (R (R Z1144 u82 82) u85 85) u118 118)⟩,⟨(R u48 Z2045 48),(R Z6748 u74 74),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3121,(R Z7274 u74 74),Z3121,Z3121⟩⟩,⟨⟨Z308,Z4111,Z308,Z308⟩,⟨Z1360,Z4740,Z1360,Z1360⟩,⟨(R u48 Z2254 48),Z6850,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3335,Z7369,Z3335,Z3335⟩⟩,⟨⟨(R Z562 u67 67),Z4264,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u32 Z1534 32),Z5198,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R (R Z2650 u50 50) u51 51),(R (R (R Z7045 u37 37) u74 74) u101 101),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3517,(R (R Z7491 u82 82) u83 83),Z3517,Z3517⟩⟩,⟨⟨Z764,Z4430,Z764,Z764⟩,⟨Z1752,(R (R Z6137 u37 37) u101 101),Z1752,Z1752⟩,⟨(R u113 Z2927 113),(R Z7181 u74 74),(R u113 Z2927 113),(R u113 Z2927 113)⟩,⟨Z3758,(R Z7590 u83 83),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z4006,(R (R Z7769 u37 37) u101 101),(R (R Z164 u2 2) u3 3)⟩,⟨(R (R Z1197 u83 83) u85 85),Z4628,(R (R Z1197 u83 83) u85 85),(R (R Z1197 u83 83) u85 85)⟩,⟨Z2135,Z6770,Z2135,Z2135⟩,⟨Z3156,(R Z7296 u89 89),Z3156,Z3156⟩⟩,⟨⟨Z336,Z4154,Z336,Z336⟩,⟨(R Z1411 u83 83),Z4907,(R Z1411 u83 83),(R Z1411 u83 83)⟩,⟨(R u48 Z2349 48),(R (R Z6893 u37 37) u101 101),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3394,Z7386,Z3394,Z3394⟩⟩,⟨⟨Z618,Z4298,Z618,Z618⟩,⟨(R u32 Z1577 32),Z5314,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2681,(R (R Z7084 u82 82) u89 89),Z2681,Z2681⟩,⟨Z3591,(R (R Z7520 u82 82) u89 89),Z3591,Z3591⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4460,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R (R Z1817 u67 67) u115 115),Z6311,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨Z2985,(R (R Z7205 u74 74) u82 82),Z2985,Z2985⟩,⟨Z3799,(R Z7615 u83 83),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4052,Z7796,(R u1 Z195 1)⟩,⟨(R u96 Z1235 96),Z4668,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2170,(R (R (R Z6798 u37 37) u82 82) u101 101),Z2170,Z2170⟩,⟨(R Z3232 u47 47),(R Z7317 u82 82),(R Z3232 u47 47),(R Z3232 u47 47)⟩⟩,⟨⟨Z391,Z4202,Z391,Z391⟩,⟨(R u96 Z1446 96),Z4940,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 (R u111 Z2434 111) 112),(R (R Z6954 u82 82) u118 118),(R u112 (R u111 Z2434 111) 112),(R u112 (R u111 Z2434 111) 112)⟩,⟨Z3439,(R Z7413 u83 83),Z3439,Z3439⟩⟩,⟨⟨Z652,Z4334,Z652,Z652⟩,⟨Z1624,Z5442,Z1624,Z1624⟩,⟨(R Z2756 u50 50),(R Z7125 u89 89),(R Z2756 u50 50),(R Z2756 u50 50)⟩,⟨Z3644,(R (R (R Z7539 u37 37) u82 82) u101 101),Z3644,Z3644⟩⟩,⟨⟨Z1015,Z4496,Z1015,Z1015⟩,⟨Z1854,(R Z6433 u83 83),Z1854,Z1854⟩,⟨(R (R Z3021 u51 51) u57 57),(R (R Z7224 u74 74) u83 83),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩,⟨Z3842,(R (R (R Z7697 u37 37) u89 89) u101 101),Z3842,Z3842⟩⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4078,(R (R Z7812 u37 37) u101 101),(R Z270 u2 2)⟩,⟨Z1312,Z4711,Z1312,Z1312⟩,⟨(R u111 Z2226 111),(R Z6817 u83 83),(R u111 Z2226 111),(R u111 Z2226 111)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7348 u89 89) u118 118),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z518,Z4232,Z518,Z518⟩,⟨Z1489,Z5067,Z1489,Z1489⟩,⟨(R u113 Z2510 113),(R (R Z7001 u37 37) u101 101),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3489,Z7454,Z3489,Z3489⟩⟩,⟨⟨Z695,Z4384,Z695,Z695⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),Z5723,(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩,⟨(R Z2835 u115 115),(R (R Z7151 u37 37) u101 101),(R Z2835 u115 115),(R Z2835 u115 115)⟩,⟨Z3704,(R (R Z7558 u82 82) u118 118),Z3704,Z3704⟩⟩,⟨⟨(R u21 Z1062 21),Z4543,(R u21 Z1062 21),(R u21 Z1062 21)⟩,⟨Z1996,(R (R Z6613 u37 37) u101 101),Z1996,Z1996⟩,⟨Z3078,(R Z7254 u74 74),Z3078,Z3078⟩,⟨Z3869,(R Z7714 u89 89),Z3869,Z3869⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3974,(R (R Z7744 u37 37) u101 101),(R u65 Z31 65)⟩,⟨(R u21 Z1149 21),Z4590,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨Z2083,(R (R Z6753 u74 74) u89 89),Z2083,Z2083⟩,⟨Z3132,(R (R Z7278 u74 74) u118 118),Z3132,Z3132⟩⟩,⟨⟨Z315,Z4118,Z315,Z315⟩,⟨Z1372,Z4768,Z1372,Z1372⟩,⟨(R u48 Z2261 48),(R (R (R Z6858 u37 37) u101 101) u118 118),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3352,(R (R Z7373 u37 37) u101 101),Z3352,Z3352⟩⟩,⟨⟨Z568,Z4272,Z568,Z568⟩,⟨(R u96 Z1548 96),Z5209,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2666,Z7053,Z2666,Z2666⟩,⟨Z3524,(R (R Z7495 u82 82) u83 83),Z3524,Z3524⟩⟩,⟨⟨(R Z771 u80 80),Z4438,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1761,(R (R Z6183 u74 74) u83 83),Z1761,Z1761⟩,⟨Z2946,(R Z7185 u74 74),Z2946,Z2946⟩,⟨Z3762,(R Z7595 u83 83),Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z180,Z4016,(R (R Z7773 u37 37) u101 101),Z180⟩,⟨(R u32 Z1203 32),Z4642,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2140,Z6776,Z2140,Z2140⟩,⟨Z3179,(R Z7302 u118 118),Z3179,Z3179⟩⟩,⟨⟨(R Z349 u67 67),Z4170,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u32 Z1418 32),Z4915,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u48 Z2359 48),(R (R Z6903 u74 74) u82 82),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3417,Z7392,Z3417,Z3417⟩⟩,⟨⟨Z628,Z4306,Z628,Z628⟩,⟨(R u32 Z1581 32),Z5357,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u49 Z2692 49),(R (R Z7090 u82 82) u118 118),(R u49 Z2692 49),(R u49 Z2692 49)⟩,⟨Z3615,(R Z7524 u82 82),Z3615,Z3615⟩⟩,⟨⟨Z990,Z4467,Z990,Z990⟩,⟨Z1821,(R (R Z6319 u37 37) u101 101),Z1821,Z1821⟩,⟨Z2990,(R (R Z7209 u74 74) u82 82),Z2990,Z2990⟩,⟨Z3820,(R (R Z7625 u83 83) u118 118),Z3820,Z3820⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z4058,(R (R Z7800 u37 37) u101 101),(R u21 (R u1 Z206 1) 21)⟩,⟨(R u96 Z1242 96),Z4676,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R (R Z2187 u74 74) u110 110),(R Z6803 u82 82),(R (R Z2187 u74 74) u110 110),(R (R Z2187 u74 74) u110 110)⟩,⟨(R Z3236 u47 47),(R Z7323 u83 83),(R Z3236 u47 47),(R Z3236 u47 47)⟩⟩,⟨⟨(R u65 Z443 65),Z4207,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u96 Z1456 96),Z4962,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u111 Z2453 111),(R (R (R Z6963 u37 37) u83 83) u101 101),(R u111 Z2453 111),(R u111 Z2453 111)⟩,⟨Z3451,(R Z7422 u83 83),Z3451,Z3451⟩⟩,⟨⟨Z660,Z4344,Z660,Z660⟩,⟨(R u32 Z1634 32),Z5588,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨Z2790,Z7133,Z2790,Z2790⟩,⟨Z3654,(R (R (R Z7543 u37 37) u82 82) u101 101),Z3654,Z3654⟩⟩,⟨⟨(R (R Z1037 u82 82) u83 83),Z4506,(R (R Z1037 u82 82) u83 83),(R (R Z1037 u82 82) u83 83)⟩,⟨(R (R Z1869 u104 104) u108 108),(R Z6525 u89 89),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨Z3031,(R (R Z7239 u74 74) u89 89),Z3031,Z3031⟩,⟨Z3849,(R Z7702 u89 89),Z3849,Z3849⟩⟩⟩,⟨⟨⟨Z277,Z4086,(R (R Z7816 u37 37) u101 101),Z277⟩,⟨Z1316,Z4719,Z1316,Z1316⟩,⟨Z2230,(R Z6832 u89 89),Z2230,Z2230⟩,⟨Z3319,Z7353,Z3319,Z3319⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4239,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R (R Z1514 u85 85) u89 89),Z5075,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u113 Z2518 113),(R (R (R Z7011 u37 37) u101 101) u118 118),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3496,(R (R Z7462 u37 37) u101 101),Z3496,Z3496⟩⟩,⟨⟨(R (R (R Z720 u74 74) u80 80) u110 110),Z4394,(R (R (R Z720 u74 74) u80 80) u110 110),(R (R (R Z720 u74 74) u80 80) u110 110)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5997 u37 37) u101 101),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2840,(R Z7163 u118 118),Z2840,Z2840⟩,⟨Z3710,(R Z7562 u82 82),Z3710,Z3710⟩⟩,⟨⟨(R u21 (R Z1067 u17 17) 21),Z4554,(R u21 (R Z1067 u17 17) 21),(R u21 (R Z1067 u17 17) 21)⟩,⟨(R Z2002 u47 47),(R Z6726 u118 118),(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨Z3093,(R Z7259 u74 74),Z3093,Z3093⟩,⟨Z3875,(R Z7719 u89 89),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3982,(R Z7749 u118 118),(R u65 Z65 65)⟩,⟨(R u21 Z1161 21),Z4602,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R (R Z2109 u9 9) u57 57),(R Z6757 u74 74),(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨Z3139,(R (R Z7284 u74 74) u118 118),Z3139,Z3139⟩⟩,⟨⟨(R Z322 u3 3),Z4124,(R Z322 u3 3),(R Z322 u3 3)⟩,⟨Z1380,Z4773,Z1380,Z1380⟩,⟨(R (R Z2316 u37 37) u47 47),(R (R Z6862 u37 37) u101 101),(R (R Z2316 u37 37) u47 47),(R (R Z2316 u37 37) u47 47)⟩,⟨Z3372,Z7377,Z3372,Z3372⟩⟩,⟨⟨Z588,Z4278,Z588,Z588⟩,⟨(R u96 Z1558 96),Z5236,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2671,Z7058,Z2671,Z2671⟩,⟨Z3555,(R (R Z7499 u82 82) u83 83),Z3555,Z3555⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4446,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1770,(R Z6227 u74 74),Z1770,Z1770⟩,⟨Z2965,(R Z7192 u74 74),Z2965,Z2965⟩,⟨Z3767,(R (R (R Z7605 u37 37) u83 83) u101 101),Z3767,Z3767⟩⟩⟩,⟨⟨⟨Z185,Z4028,Z7780,Z185⟩,⟨(R u32 Z1212 32),Z4650,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2144,Z6783,Z2144,Z2144⟩,⟨Z3184,(R (R Z7307 u82 82) u83 83),Z3184,Z3184⟩⟩,⟨⟨Z354,Z4183,Z354,Z354⟩,⟨(R u32 Z1425 32),Z4922,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2363 48),(R Z6914 u74 74),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3427,Z7397,Z3427,Z3427⟩⟩,⟨⟨(R Z640 u9 9),Z4314,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u96 Z1601 96),Z5433,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2737,(R (R (R Z7099 u37 37) u83 83) u101 101),Z2737,Z2737⟩,⟨Z3619,(R (R (R Z7531 u37 37) u82 82) u101 101),Z3619,Z3619⟩⟩,⟨⟨Z996,Z4474,Z996,Z996⟩,⟨Z1826,(R Z6365 u82 82),Z1826,Z1826⟩,⟨Z2996,(R (R Z7213 u74 74) u82 82),Z2996,Z2996⟩,⟨Z3824,(R Z7630 u83 83),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4066,(R (R Z7804 u37 37) u101 101),(R u65 Z231 65)⟩,⟨Z1255,Z4684,Z1255,Z1255⟩,⟨Z2198,(R Z6808 u83 83),Z2198,Z2198⟩,⟨(R u111 Z3251 111),(R Z7328 u83 83),(R u111 Z3251 111),(R u111 Z3251 111)⟩⟩,⟨⟨Z471,Z4214,Z471,Z471⟩,⟨(R u21 Z1471 21),Z5057,(R u21 Z1471 21),(R u21 Z1471 21)⟩,⟨(R u48 Z2467 48),(R (R (R Z6984 u37 37) u89 89) u101 101),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3458,(R (R Z7439 u89 89) u118 118),Z3458,Z3458⟩⟩,⟨⟨Z668,Z4358,Z668,Z668⟩,⟨(R u32 Z1640 32),Z5603,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨Z2807,Z7141,Z2807,Z2807⟩,⟨Z3675,(R Z7548 u82 82),Z3675,Z3675⟩⟩,⟨⟨(R u21 Z1045 21),Z4522,(R u21 Z1045 21),(R u21 Z1045 21)⟩,⟨Z1941,(R Z6549 u118 118),Z1941,Z1941⟩,⟨(R Z3046 u115 115),(R (R (R Z7243 u74 74) u89 89) u118 118),(R Z3046 u115 115),(R Z3046 u115 115)⟩,⟨Z3856,(R (R (R Z7706 u37 37) u89 89) u101 101),Z3856,Z3856⟩⟩⟩,⟨⟨⟨Z288,Z4098,Z7830,Z288⟩,⟨Z1330,Z4727,Z1330,Z1330⟩,⟨(R u111 Z2234 111),(R Z6837 u89 89),(R u111 Z2234 111),(R u111 Z2234 111)⟩,⟨Z3323,Z7361,Z3323,Z3323⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4247,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1520 32),Z5127,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u113 Z2551 113),(R Z7022 u118 118),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3503,(R (R Z7466 u37 37) u101 101),Z3503,Z3503⟩⟩,⟨⟨Z735,Z4402,Z735,Z735⟩,⟨Z1712,(R Z6045 u82 82),Z1712,Z1712⟩,⟨Z2866,Z7169,Z2866,Z2866⟩,⟨Z3721,(R (R Z7579 u83 83) u89 89),Z3721,Z3721⟩⟩,⟨⟨(R u21 Z1100 21),Z4564,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R u111 Z2023 111),(R Z6737 u89 89),(R u111 Z2023 111),(R u111 Z2023 111)⟩,⟨(R (R Z3103 u108 108) u128 128),(R (R (R Z7266 u37 37) u74 74) u101 101),(R (R Z3103 u108 108) u128 128),(R (R Z3103 u108 108) u128 128)⟩,⟨Z3879,(R (R Z7724 u89 89) u118 118),Z3879,Z3879⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3884,(R (R Z7733 u37 37) u101 101),(R u65 Z20 65)⟩,⟨Z1114,Z4575,Z1114,Z1114⟩,⟨(R u48 Z2039 48),Z6744,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3109,(R (R (R Z7271 u37 37) u74 74) u101 101),Z3109,Z3109⟩⟩,⟨⟨Z296,Z4106,(R Z7848 u118 118),Z296⟩,⟨(R (R (R Z1357 u74 74) u82 82) u89 89),Z4736,(R (R (R Z1357 u74 74) u82 82) u89 89),(R (R (R Z1357 u74 74) u82 82) u89 89)⟩,⟨(R u48 Z2248 48),Z6845,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3328,Z7366,Z3328,Z3328⟩⟩,⟨⟨Z550,Z4259,Z550,Z550⟩,⟨(R u32 Z1531 32),Z5194,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2647,(R (R Z7040 u74 74) u83 83),Z2647,Z2647⟩,⟨Z3512,(R Z7481 u118 118),Z3512,Z3512⟩⟩,⟨⟨(R Z749 u47 47),Z4418,(R Z749 u47 47),(R Z749 u47 47)⟩,⟨Z1749,(R Z6115 u82 82),Z1749,Z1749⟩,⟨(R (R (R Z2892 u104 104) u118 118) u128 128),(R Z7178 u74 74),(R (R (R Z2892 u104 104) u118 118) u128 128),(R (R (R Z2892 u104 104) u118 118) u128 128)⟩,⟨Z3739,(R (R Z7585 u83 83) u89 89),Z3739,Z3739⟩⟩⟩,⟨⟨⟨Z160,Z3994,(R Z7762 u118 118),Z160⟩,⟨Z1194,Z4618,Z1194,Z1194⟩,⟨Z2131,(R Z6765 u82 82),Z2131,Z2131⟩,⟨Z3153,(R Z7292 u74 74),Z3153,Z3153⟩⟩,⟨⟨Z330,Z4142,Z330,Z330⟩,⟨(R (R Z1408 u83 83) u89 89),Z4800,(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,⟨(R u111 Z2337 111),Z6882,(R u111 Z2337 111),(R u111 Z2337 111)⟩,⟨Z3386,Z7382,Z3386,Z3386⟩⟩,⟨⟨(R (R (R Z614 u74 74) u80 80) u108 108),Z4288,(R (R (R Z614 u74 74) u80 80) u108 108),(R (R (R Z614 u74 74) u80 80) u108 108)⟩,⟨(R u32 Z1573 32),Z5247,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R Z2676 u115 115),(R (R Z7074 u37 37) u101 101),(R Z2676 u115 115),(R Z2676 u115 115)⟩,⟨Z3564,(R (R Z7516 u82 82) u89 89),Z3564,Z3564⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4455,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R Z1812 u115 115),Z6287,(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨Z2979,(R (R Z7197 u74 74) u118 118),Z2979,Z2979⟩,⟨Z3793,(R (R (R Z7610 u37 37) u83 83) u101 101),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),Z4046,Z7792,(R Z190 u67 67)⟩,⟨(R u32 Z1221 32),Z4662,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2158,(R (R Z6795 u82 82) u89 89),Z2158,Z2158⟩,⟨(R (R (R Z3210 u110 110) u118 118) u128 128),(R Z7313 u82 82),(R (R (R Z3210 u110 110) u118 118) u128 128),(R (R (R Z3210 u110 110) u118 118) u128 128)⟩⟩,⟨⟨Z379,Z4198,Z379,Z379⟩,⟨(R u96 Z1440 96),Z4929,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 (R u111 Z2431 111) 112),Z6945,(R u112 (R u111 Z2431 111) 112),(R u112 (R u111 Z2431 111) 112)⟩,⟨Z3434,(R Z7407 u82 82),Z3434,Z3434⟩⟩,⟨⟨Z648,Z4326,Z648,Z648⟩,⟨(R u96 Z1606 96),Z5438,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2749,(R (R (R Z7120 u37 37) u89 89) u101 101),Z2749,Z2749⟩,⟨Z3639,(R Z7536 u82 82),Z3639,Z3639⟩⟩,⟨⟨Z1010,Z4490,Z1010,Z1010⟩,⟨Z1844,(R Z6413 u83 83),Z1844,Z1844⟩,⟨Z3009,(R (R Z7220 u74 74) u83 83),Z3009,Z3009⟩,⟨Z3830,(R (R Z7692 u89 89) u118 118),Z3830,Z3830⟩⟩⟩,⟨⟨⟨Z262,Z4072,(R (R (R Z7809 u37 37) u101 101) u118 118),Z262⟩,⟨Z1307,Z4702,Z1307,Z1307⟩,⟨(R Z2211 u47 47),(R Z6814 u83 83),(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨(R Z3259 u128 128),(R (R (R Z7345 u37 37) u89 89) u101 101),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4228,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u21 Z1484 21),Z5062,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨(R u113 Z2507 113),(R Z6996 u118 118),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3465,(R (R Z7445 u37 37) u101 101),Z3465,Z3465⟩⟩,⟨⟨Z678,Z4374,Z678,Z678⟩,⟨(R u96 Z1648 96),Z5662,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2822,(R (R Z7148 u37 37) u101 101),Z2822,Z2822⟩,⟨Z3697,(R Z7555 u82 82),Z3697,Z3697⟩⟩,⟨⟨(R u21 Z1056 21),Z4536,(R u21 Z1056 21),(R u21 Z1056 21)⟩,⟨(R (R (R (R Z1974 u101 101) u104 104) u110 110) u118 118),(R (R Z6605 u37 37) u101 101),(R (R (R (R Z1974 u101 101) u104 104) u110 110) u118 118),(R (R (R (R Z1974 u101 101) u104 104) u110 110) u118 118)⟩,⟨Z3054,(R (R (R Z7249 u37 37) u74 74) u101 101),Z3054,Z3054⟩,⟨Z3864,(R (R (R Z7711 u37 37) u89 89) u101 101),Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3923,(R (R Z7741 u37 37) u101 101),(R u65 Z28 65)⟩,⟨(R (R Z1145 u85 85) u118 118),Z4583,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨(R u48 Z2047 48),(R Z6749 u74 74),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R Z3127 u57 57),(R Z7275 u74 74),(R Z3127 u57 57),(R Z3127 u57 57)⟩⟩,⟨⟨Z309,Z4114,Z309,Z309⟩,⟨Z1362,Z4743,Z1362,Z1362⟩,⟨(R u48 Z2255 48),Z6855,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3337,(R (R Z7370 u37 37) u101 101),Z3337,Z3337⟩⟩,⟨⟨(R Z564 u67 67),Z4266,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u32 Z1535 32),Z5200,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z7049 u74 74),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3519,(R (R Z7492 u82 82) u83 83),Z3519,Z3519⟩⟩,⟨⟨(R u111 Z765 111),Z4432,(R u111 Z765 111),(R u111 Z765 111)⟩,⟨Z1756,(R (R Z6139 u37 37) u101 101),Z1756,Z1756⟩,⟨(R u113 Z2930 113),(R Z7182 u74 74),(R u113 Z2930 113),(R u113 Z2930 113)⟩,⟨Z3759,(R (R Z7592 u83 83) u118 118),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z4010,(R (R Z7770 u37 37) u101 101),(R (R Z165 u2 2) u3 3)⟩,⟨(R Z1198 u85 85),Z4630,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2136,(R (R Z6771 u37 37) u101 101),Z2136,Z2136⟩,⟨Z3157,Z7298,Z3157,Z3157⟩⟩,⟨⟨Z346,Z4158,Z346,Z346⟩,⟨(R (R Z1412 u83 83) u89 89),Z4909,(R (R Z1412 u83 83) u89 89),(R (R Z1412 u83 83) u89 89)⟩,⟨(R u48 Z2350 48),(R Z6896 u118 118),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3395,Z7387,Z3395,Z3395⟩⟩,⟨⟨Z621,Z4299,Z621,Z621⟩,⟨(R u32 Z1578 32),Z5343,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u49 Z2682 49),(R (R (R Z7087 u37 37) u82 82) u101 101),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3596,(R (R Z7521 u82 82) u89 89),Z3596,Z3596⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4462,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1818,Z6313,Z1818,Z1818⟩,⟨Z2986,(R (R Z7206 u74 74) u82 82),Z2986,Z2986⟩,⟨Z3800,(R Z7616 u83 83),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4054,(R (R Z7797 u37 37) u101 101),(R u1 Z199 1)⟩,⟨(R u96 Z1236 96),Z4670,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R (R Z2183 u108 108) u110 110),(R Z6799 u82 82),(R (R Z2183 u108 108) u110 110),(R (R Z2183 u108 108) u110 110)⟩,⟨Z3233,(R Z7318 u82 82),Z3233,Z3233⟩⟩,⟨⟨(R (R Z403 u80 80) u104 104),Z4203,(R (R Z403 u80 80) u104 104),(R (R Z403 u80 80) u104 104)⟩,⟨(R u96 Z1450 96),Z4946,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 (R u111 Z2435 111) 112),(R Z6955 u82 82),(R u112 (R u111 Z2435 111) 112),(R u112 (R u111 Z2435 111) 112)⟩,⟨Z3443,(R (R (R Z7415 u37 37) u83 83) u101 101),Z3443,Z3443⟩⟩,⟨⟨Z653,Z4336,Z653,Z653⟩,⟨(R u32 Z1629 32),Z5450,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R Z2757 u50 50),(R Z7126 u89 89),(R Z2757 u50 50),(R Z2757 u50 50)⟩,⟨Z3647,(R (R (R Z7540 u37 37) u82 82) u101 101),Z3647,Z3647⟩⟩,⟨⟨Z1034,Z4498,Z1034,Z1034⟩,⟨Z1860,(R Z6497 u89 89),Z1860,Z1860⟩,⟨(R (R Z3023 u51 51) u57 57),(R (R Z7225 u74 74) u83 83),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩,⟨Z3845,(R Z7698 u89 89),Z3845,Z3845⟩⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4079,(R (R Z7813 u37 37) u101 101),(R Z272 u2 2)⟩,⟨Z1313,Z4714,Z1313,Z1313⟩,⟨(R u111 Z2227 111),(R Z6829 u89 89),(R u111 Z2227 111),(R u111 Z2227 111)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7349 u89 89),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z519,Z4234,Z519,Z519⟩,⟨Z1502,Z5069,Z1502,Z1502⟩,⟨(R u113 Z2515 113),(R Z7004 u118 118),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3491,Z7455,Z3491,Z3491⟩⟩,⟨⟨Z697,Z4386,Z697,Z697⟩,⟨Z1659,Z5800,Z1659,Z1659⟩,⟨(R Z2836 u115 115),Z7154,(R Z2836 u115 115),(R Z2836 u115 115)⟩,⟨Z3706,(R (R Z7559 u82 82) u118 118),Z3706,Z3706⟩⟩,⟨⟨(R u21 (R Z1063 u17 17) 21),Z4546,(R u21 (R Z1063 u17 17) 21),(R u21 (R Z1063 u17 17) 21)⟩,⟨(R (R Z1998 u37 37) u47 47),(R Z6673 u118 118),(R (R Z1998 u37 37) u47 47),(R (R Z1998 u37 37) u47 47)⟩,⟨Z3080,(R Z7255 u74 74),Z3080,Z3080⟩,⟨Z3870,(R Z7715 u89 89),Z3870,Z3870⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3975,(R (R Z7745 u37 37) u101 101),(R u65 Z32 65)⟩,⟨(R u21 Z1151 21),Z4594,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨Z2084,(R Z6754 u74 74),Z2084,Z2084⟩,⟨Z3133,(R Z7280 u74 74),Z3133,Z3133⟩⟩,⟨⟨Z316,Z4119,Z316,Z316⟩,⟨Z1374,Z4769,Z1374,Z1374⟩,⟨Z2295,(R (R Z6859 u37 37) u101 101),Z2295,Z2295⟩,⟨Z3355,(R (R Z7374 u37 37) u101 101),Z3355,Z3355⟩⟩,⟨⟨Z569,Z4274,Z569,Z569⟩,⟨(R u96 Z1549 96),Z5222,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2668,(R Z7054 u82 82),Z2668,Z2668⟩,⟨Z3525,(R (R (R Z7496 u82 82) u83 83) u118 118),Z3525,Z3525⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4439,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1762,(R Z6193 u74 74),Z1762,Z1762⟩,⟨Z2958,(R Z7186 u74 74),Z2958,Z2958⟩,⟨Z3763,(R (R (R Z7597 u37 37) u83 83) u101 101),Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z181,Z4018,(R (R Z7774 u37 37) u101 101),Z181⟩,⟨(R u32 Z1206 32),Z4643,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2141,Z6777,Z2141,Z2141⟩,⟨Z3180,Z7303,Z3180,Z3180⟩⟩,⟨⟨(R Z351 u67 67),Z4172,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u32 Z1419 32),Z4917,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2360 48),(R Z6908 u74 74),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3418,Z7393,Z3418,Z3418⟩⟩,⟨⟨Z634,Z4307,Z634,Z634⟩,⟨(R u32 Z1582 32),Z5423,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u49 (R u21 Z2694 21) 49),(R Z7091 u82 82),(R u49 (R u21 Z2694 21) 49),(R u49 (R u21 Z2694 21) 49)⟩,⟨Z3616,(R Z7525 u82 82),Z3616,Z3616⟩⟩,⟨⟨Z991,Z4468,Z991,Z991⟩,⟨Z1822,(R (R Z6349 u82 82) u83 83),Z1822,Z1822⟩,⟨Z2991,(R (R (R Z7210 u74 74) u82 82) u118 118),Z2991,Z2991⟩,⟨Z3821,(R Z7627 u83 83),Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z211 1) 21),Z4059,(R (R Z7801 u37 37) u101 101),(R u21 (R u1 Z211 1) 21)⟩,⟨(R u96 Z1244 96),Z4678,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R (R (R Z2188 u74 74) u108 108) u110 110),(R Z6804 u82 82),(R (R (R Z2188 u74 74) u108 108) u110 110),(R (R (R Z2188 u74 74) u108 108) u110 110)⟩,⟨Z3248,(R (R (R Z7324 u37 37) u83 83) u101 101),Z3248,Z3248⟩⟩,⟨⟨(R u65 Z447 65),Z4210,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u96 Z1457 96),Z4971,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2462 48),(R (R Z6966 u83 83) u118 118),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3452,(R Z7435 u89 89),Z3452,Z3452⟩⟩,⟨⟨Z665,Z4346,Z665,Z665⟩,⟨(R u32 Z1636 32),Z5591,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2795,Z7136,Z2795,Z2795⟩,⟨Z3656,(R (R (R Z7544 u37 37) u82 82) u101 101),Z3656,Z3656⟩⟩,⟨⟨(R (R Z1038 u82 82) u83 83),Z4510,(R (R Z1038 u82 82) u83 83),(R (R Z1038 u82 82) u83 83)⟩,⟨(R (R Z1870 u104 104) u108 108),Z6533,(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨Z3032,(R (R (R (R Z7240 u37 37) u74 74) u89 89) u101 101),Z3032,Z3032⟩,⟨Z3852,(R Z7703 u89 89),Z3852,Z3852⟩⟩⟩,⟨⟨⟨Z284,Z4088,(R (R Z7817 u37 37) u101 101),Z284⟩,⟨Z1317,Z4722,Z1317,Z1317⟩,⟨Z2231,(R Z6833 u89 89),Z2231,Z2231⟩,⟨Z3320,(R (R Z7354 u37 37) u101 101),Z3320,Z3320⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4242,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R (R Z1517 u85 85) u89 89),Z5089,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨(R u113 Z2519 113),(R (R Z7013 u37 37) u101 101),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3498,(R (R (R Z7463 u37 37) u101 101) u118 118),Z3498,Z3498⟩⟩,⟨⟨(R (R Z721 u80 80) u110 110),Z4396,(R (R Z721 u80 80) u110 110),(R (R Z721 u80 80) u110 110)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5999 u37 37) u101 101),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2841,(R Z7166 u118 118),Z2841,Z2841⟩,⟨Z3712,(R Z7563 u82 82),Z3712,Z3712⟩⟩,⟨⟨(R u21 (R Z1068 u17 17) 21),Z4556,(R u21 (R Z1068 u17 17) 21),(R u21 (R Z1068 u17 17) 21)⟩,⟨(R u111 Z2020 111),Z6732,(R u111 Z2020 111),(R u111 Z2020 111)⟩,⟨(R (R Z3099 u108 108) u128 128),(R Z7262 u74 74),(R (R Z3099 u108 108) u128 128),(R (R Z3099 u108 108) u128 128)⟩,⟨Z3876,(R Z7720 u89 89),Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3984,Z7751,(R u65 Z68 65)⟩,⟨(R u21 Z1164 21),Z4604,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z2110,(R Z6758 u74 74),Z2110,Z2110⟩,⟨Z3141,(R Z7287 u74 74),Z3141,Z3141⟩⟩,⟨⟨(R Z323 u3 3),Z4126,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨Z1385,Z4777,Z1385,Z1385⟩,⟨(R Z2318 u47 47),Z6870,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3378,(R Z7378 u118 118),Z3378,Z3378⟩⟩,⟨⟨Z590,Z4279,Z590,Z590⟩,⟨(R u96 Z1559 96),Z5237,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2672,(R (R Z7060 u37 37) u101 101),Z2672,Z2672⟩,⟨Z3557,(R (R Z7512 u82 82) u89 89),Z3557,Z3557⟩⟩,⟨⟨Z894,Z4448,Z894,Z894⟩,⟨(R (R Z1788 u3 3) u51 51),(R Z6237 u82 82),(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨(R (R Z2968 u50 50) u57 57),(R Z7193 u74 74),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩,⟨Z3769,(R (R (R Z7606 u37 37) u83 83) u101 101),Z3769,Z3769⟩⟩⟩,⟨⟨⟨Z186,Z4034,Z7784,Z186⟩,⟨(R u32 Z1215 32),Z4652,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2145,(R (R Z6785 u37 37) u101 101),Z2145,Z2145⟩,⟨Z3191,(R (R Z7309 u82 82) u89 89),Z3191,Z3191⟩⟩,⟨⟨Z374,Z4186,Z374,Z374⟩,⟨(R u32 Z1426 32),Z4923,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2364 48),(R Z6916 u74 74),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3428,(R Z7402 u82 82),Z3428,Z3428⟩⟩,⟨⟨(R Z644 u9 9),Z4318,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u96 Z1602 96),Z5434,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2742,(R Z7101 u83 83),Z2742,Z2742⟩,⟨Z3620,(R Z7532 u82 82),Z3620,Z3620⟩⟩,⟨⟨Z999,Z4478,Z999,Z999⟩,⟨Z1828,(R (R (R Z6369 u37 37) u82 82) u101 101),Z1828,Z1828⟩,⟨Z2997,(R (R Z7214 u74 74) u82 82),Z2997,Z2997⟩,⟨Z3825,(R Z7632 u83 83),Z3825,Z3825⟩⟩⟩,⟨⟨⟨Z247,Z4067,(R (R Z7805 u37 37) u101 101),Z247⟩,⟨(R (R Z1275 u9 9) u17 17),Z4686,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨Z2203,(R Z6809 u83 83),Z2203,Z2203⟩,⟨(R u111 Z3253 111),(R Z7329 u83 83),(R u111 Z3253 111),(R u111 Z3253 111)⟩⟩,⟨⟨Z472,Z4216,Z472,Z472⟩,⟨(R u21 Z1474 21),Z5058,(R u21 Z1474 21),(R u21 Z1474 21)⟩,⟨(R u48 Z2469 48),(R (R Z6987 u89 89) u118 118),(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3460,(R Z7441 u89 89),Z3460,Z3460⟩⟩,⟨⟨Z669,Z4362,Z669,Z669⟩,⟨(R u32 Z1642 32),Z5610,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R Z2810 u51 51),Z7144,(R Z2810 u51 51),(R Z2810 u51 51)⟩,⟨Z3680,(R Z7549 u82 82),Z3680,Z3680⟩⟩,⟨⟨(R u21 Z1046 21),Z4526,(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨Z1943,(R (R Z6569 u37 37) u101 101),Z1943,Z1943⟩,⟨(R Z3047 u115 115),(R (R Z7244 u74 74) u89 89),(R Z3047 u115 115),(R Z3047 u115 115)⟩,⟨Z3860,(R (R (R (R Z7707 u37 37) u89 89) u101 101) u118 118),Z3860,Z3860⟩⟩⟩,⟨⟨⟨Z289,Z4099,(R Z7834 u118 118),Z289⟩,⟨Z1333,Z4730,Z1333,Z1333⟩,⟨Z2235,(R Z6838 u89 89),Z2235,Z2235⟩,⟨Z3324,(R (R Z7362 u37 37) u101 101),Z3324,Z3324⟩⟩,⟨⟨Z541,Z4250,Z541,Z541⟩,⟨(R u32 Z1521 32),Z5132,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u113 Z2556 113),(R Z7027 u118 118),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3505,(R (R Z7467 u37 37) u101 101),Z3505,Z3505⟩⟩,⟨⟨Z736,Z4406,Z736,Z736⟩,⟨Z1723,Z6065,Z1723,Z1723⟩,⟨Z2873,(R Z7173 u74 74),Z2873,Z2873⟩,⟨Z3722,(R (R (R (R Z7580 u37 37) u83 83) u89 89) u101 101),Z3722,Z3722⟩⟩,⟨⟨(R u21 Z1101 21),Z4566,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R (R Z2026 u101 101) u104 104),Z6738,(R (R Z2026 u101 101) u104 104),(R (R Z2026 u101 101) u104 104)⟩,⟨(R (R Z3104 u108 108) u128 128),(R (R (R (R Z7267 u37 37) u74 74) u101 101) u118 118),(R (R Z3104 u108 108) u128 128),(R (R Z3104 u108 108) u128 128)⟩,⟨Z3880,(R Z7727 u89 89),Z3880,Z3880⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3885,(R Z7736 u118 118),(R u65 Z21 65)⟩,⟨(R (R Z1142 u82 82) u85 85),Z4578,(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨(R u48 Z2041 48),Z6745,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3115,(R Z7272 u74 74),Z3115,Z3115⟩⟩,⟨⟨Z298,Z4107,Z7852,Z298⟩,⟨(R (R (R Z1358 u74 74) u82 82) u89 89),Z4737,(R (R (R Z1358 u74 74) u82 82) u89 89),(R (R (R Z1358 u74 74) u82 82) u89 89)⟩,⟨(R u48 Z2249 48),Z6847,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3331,Z7367,Z3331,Z3331⟩⟩,⟨⟨(R Z559 u67 67),Z4262,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u32 Z1532 32),Z5196,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2648,(R (R Z7042 u74 74) u89 89),Z2648,Z2648⟩,⟨Z3514,Z7488,Z3514,Z3514⟩⟩,⟨⟨Z761,Z4422,Z761,Z761⟩,⟨Z1750,(R Z6119 u83 83),Z1750,Z1750⟩,⟨(R u113 Z2921 113),(R Z7179 u74 74),(R u113 Z2921 113),(R u113 Z2921 113)⟩,⟨Z3741,(R (R Z7586 u83 83) u89 89),Z3741,Z3741⟩⟩⟩,⟨⟨⟨Z161,Z3998,Z7763,Z161⟩,⟨(R (R Z1195 u83 83) u85 85),Z4622,(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨Z2133,(R Z6766 u83 83),Z2133,Z2133⟩,⟨Z3154,(R Z7293 u82 82),Z3154,Z3154⟩⟩,⟨⟨Z334,Z4146,Z334,Z334⟩,⟨(R Z1409 u89 89),Z4904,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨Z2340,Z6883,Z2340,Z2340⟩,⟨Z3388,Z7384,Z3388,Z3388⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4290,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u32 Z1575 32),Z5248,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R Z2677 u115 115),Z7081,(R Z2677 u115 115),(R Z2677 u115 115)⟩,⟨Z3566,(R (R (R Z7517 u82 82) u89 89) u118 118),Z3566,Z3566⟩⟩,⟨⟨(R (R Z909 u2 2) u50 50),Z4458,(R (R Z909 u2 2) u50 50),(R (R Z909 u2 2) u50 50)⟩,⟨(R (R Z1814 u67 67) u115 115),(R Z6293 u82 82),(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨Z2983,(R (R (R Z7202 u74 74) u82 82) u83 83),Z2983,Z2983⟩,⟨Z3794,(R (R (R Z7611 u37 37) u83 83) u101 101),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R Z191 u67 67),Z4050,Z7794,(R Z191 u67 67)⟩,⟨(R u96 Z1229 96),Z4664,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2159,(R Z6796 u82 82),Z2159,Z2159⟩,⟨Z3211,(R (R Z7315 u82 82) u118 118),Z3211,Z3211⟩⟩,⟨⟨Z380,Z4199,Z380,Z380⟩,⟨(R u96 Z1444 96),Z4931,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 (R u111 Z2432 111) 112),(R Z6950 u82 82),(R u112 (R u111 Z2432 111) 112),(R u112 (R u111 Z2432 111) 112)⟩,⟨Z3436,(R Z7408 u82 82),Z3436,Z3436⟩⟩,⟨⟨Z650,Z4330,Z650,Z650⟩,⟨(R u96 Z1607 96),Z5439,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2750,(R Z7122 u89 89),Z2750,Z2750⟩,⟨Z3641,(R Z7537 u82 82),Z3641,Z3641⟩⟩,⟨⟨Z1011,Z4492,Z1011,Z1011⟩,⟨Z1847,(R (R (R Z6417 u37 37) u83 83) u101 101),Z1847,Z1847⟩,⟨Z3018,(R (R Z7221 u74 74) u83 83),Z3018,Z3018⟩,⟨Z3831,(R Z7693 u89 89),Z3831,Z3831⟩⟩⟩,⟨⟨⟨Z263,Z4074,(R (R (R Z7810 u37 37) u101 101) u118 118),Z263⟩,⟨Z1309,Z4706,Z1309,Z1309⟩,⟨(R Z2212 u47 47),(R Z6815 u83 83),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7346 u89 89),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4230,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨Z1485,Z5063,Z1485,Z1485⟩,⟨(R u113 Z2508 113),Z6997,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3467,Z7451,Z3467,Z3467⟩⟩,⟨⟨Z692,Z4378,Z692,Z692⟩,⟨(R u96 Z1649 96),Z5666,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2823,(R (R Z7149 u37 37) u101 101),Z2823,Z2823⟩,⟨Z3699,(R Z7556 u82 82),Z3699,Z3699⟩⟩,⟨⟨(R u21 Z1057 21),Z4538,(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨(R (R (R Z1976 u104 104) u110 110) u118 118),(R (R Z6607 u37 37) u101 101),(R (R (R Z1976 u104 104) u110 110) u118 118),(R (R (R Z1976 u104 104) u110 110) u118 118)⟩,⟨Z3075,(R Z7251 u74 74),Z3075,Z3075⟩,⟨Z3866,(R Z7712 u89 89),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3927,(R (R Z7742 u37 37) u101 101),(R u65 Z29 65)⟩,⟨(R (R (R Z1146 u82 82) u85 85) u118 118),Z4586,(R (R (R Z1146 u82 82) u85 85) u118 118),(R (R (R Z1146 u82 82) u85 85) u118 118)⟩,⟨(R u48 Z2048 48),(R (R Z6750 u74 74) u82 82),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R Z3130 u57 57),(R Z7276 u74 74),(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨Z310,Z4115,Z310,Z310⟩,⟨Z1363,Z4747,Z1363,Z1363⟩,⟨(R u48 Z2259 48),(R (R Z6856 u37 37) u101 101),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3339,(R (R Z7371 u37 37) u101 101),Z3339,Z3339⟩⟩,⟨⟨Z565,Z4268,Z565,Z565⟩,⟨(R u96 Z1546 96),Z5202,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z7050 u74 74),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3521,(R (R (R (R Z7493 u37 37) u82 82) u83 83) u101 101),Z3521,Z3521⟩⟩,⟨⟨(R u111 Z766 111),Z4434,(R u111 Z766 111),(R u111 Z766 111)⟩,⟨Z1759,Z6153,Z1759,Z1759⟩,⟨(R u113 Z2933 113),(R (R Z7183 u74 74) u118 118),(R u113 Z2933 113),(R u113 Z2933 113)⟩,⟨Z3760,(R Z7593 u83 83),Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z178,Z4012,(R (R (R Z7771 u37 37) u101 101) u118 118),Z178⟩,⟨(R (R Z1200 u83 83) u85 85),Z4634,(R (R Z1200 u83 83) u85 85),(R (R Z1200 u83 83) u85 85)⟩,⟨Z2138,Z6773,Z2138,Z2138⟩,⟨Z3158,(R (R Z7299 u37 37) u101 101),Z3158,Z3158⟩⟩,⟨⟨(R Z347 u67 67),Z4162,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨Z1413,Z4910,Z1413,Z1413⟩,⟨(R u48 Z2351 48),Z6897,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3397,(R Z7389 u118 118),Z3397,Z3397⟩⟩,⟨⟨Z622,Z4302,Z622,Z622⟩,⟨(R u32 Z1579 32),Z5345,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u49 Z2686 49),(R Z7088 u82 82),(R u49 Z2686 49),(R u49 Z2686 49)⟩,⟨Z3613,(R Z7522 u82 82),Z3613,Z3613⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4464,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1819,Z6315,Z1819,Z1819⟩,⟨Z2988,(R (R (R (R Z7207 u37 37) u74 74) u82 82) u101 101),Z2988,Z2988⟩,⟨Z3810,(R Z7619 u83 83),Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z4055,(R (R (R Z7798 u37 37) u101 101) u118 118),(R u21 (R u1 Z200 1) 21)⟩,⟨(R u96 Z1238 96),Z4672,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R (R (R Z2184 u74 74) u108 108) u110 110),(R Z6800 u82 82),(R (R (R Z2184 u74 74) u108 108) u110 110),(R (R (R Z2184 u74 74) u108 108) u110 110)⟩,⟨(R Z3234 u47 47),(R Z7319 u82 82),(R Z3234 u47 47),(R Z3234 u47 47)⟩⟩,⟨⟨(R (R Z404 u80 80) u104 104),Z4204,(R (R Z404 u80 80) u104 104),(R (R Z404 u80 80) u104 104)⟩,⟨(R u96 Z1451 96),Z4953,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 (R u111 Z2436 111) 112),(R Z6956 u82 82),(R u112 (R u111 Z2436 111) 112),(R u112 (R u111 Z2436 111) 112)⟩,⟨Z3446,(R (R Z7418 u83 83) u118 118),Z3446,Z3446⟩⟩,⟨⟨Z654,Z4338,Z654,Z654⟩,⟨(R u32 Z1630 32),Z5455,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R Z2759 u50 50),Z7128,(R Z2759 u50 50),(R Z2759 u50 50)⟩,⟨Z3649,(R (R (R (R Z7541 u37 37) u82 82) u101 101) u118 118),Z3649,Z3649⟩⟩,⟨⟨Z1035,Z4502,Z1035,Z1035⟩,⟨(R (R Z1865 u104 104) u108 108),(R (R (R Z6501 u37 37) u89 89) u101 101),(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨(R (R Z3025 u51 51) u57 57),(R (R Z7226 u74 74) u83 83),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩,⟨Z3847,(R Z7699 u89 89),Z3847,Z3847⟩⟩⟩,⟨⟨⟨Z275,Z4080,(R (R Z7814 u37 37) u101 101),Z275⟩,⟨Z1314,Z4715,Z1314,Z1314⟩,⟨(R u111 Z2228 111),(R Z6830 u89 89),(R u111 Z2228 111),(R u111 Z2228 111)⟩,⟨Z3317,(R Z7350 u89 89),Z3317,Z3317⟩⟩,⟨⟨Z522,Z4236,Z522,Z522⟩,⟨Z1508,Z5070,Z1508,Z1508⟩,⟨(R u113 Z2516 113),(R (R Z7009 u37 37) u101 101),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3493,Z7460,Z3493,Z3493⟩⟩,⟨⟨Z705,Z4390,Z705,Z705⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5973 u82 82),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2838 u115 115),Z7156,(R Z2838 u115 115),(R Z2838 u115 115)⟩,⟨Z3707,(R (R Z7560 u82 82) u118 118),Z3707,Z3707⟩⟩,⟨⟨(R u21 (R Z1064 u17 17) 21),Z4550,(R u21 (R Z1064 u17 17) 21),(R u21 (R Z1064 u17 17) 21)⟩,⟨(R (R Z1999 u37 37) u47 47),(R Z6720 u89 89),(R (R Z1999 u37 37) u47 47),(R (R Z1999 u37 37) u47 47)⟩,⟨Z3082,(R Z7256 u74 74),Z3082,Z3082⟩,⟨Z3873,(R Z7716 u89 89),Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3976,(R (R Z7746 u37 37) u101 101),(R (R u65 Z34 65) u67 67)⟩,⟨(R u21 Z1159 21),Z4596,(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨(R (R Z2107 u9 9) u57 57),(R Z6755 u74 74),(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨Z3134,(R Z7282 u74 74),Z3134,Z3134⟩⟩,⟨⟨Z320,Z4122,Z320,Z320⟩,⟨Z1375,Z4770,Z1375,Z1375⟩,⟨Z2301,(R (R Z6860 u37 37) u101 101),Z2301,Z2301⟩,⟨Z3357,(R (R Z7375 u37 37) u101 101),Z3357,Z3357⟩⟩,⟨⟨Z573,Z4275,Z573,Z573⟩,⟨(R u96 Z1556 96),Z5224,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2669,(R Z7055 u83 83),Z2669,Z2669⟩,⟨Z3536,(R (R Z7497 u82 82) u83 83),Z3536,Z3536⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4442,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1763,(R Z6195 u74 74),Z1763,Z1763⟩,⟨Z2959,(R Z7187 u74 74),Z2959,Z2959⟩,⟨Z3764,(R Z7598 u83 83),Z3764,Z3764⟩⟩⟩,⟨⟨⟨Z182,Z4022,(R (R Z7775 u37 37) u101 101),Z182⟩,⟨(R u32 Z1209 32),Z4646,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2142,Z6778,Z2142,Z2142⟩,⟨Z3181,Z7305,Z3181,Z3181⟩⟩,⟨⟨(R Z352 u67 67),Z4175,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u32 Z1420 32),Z4920,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u48 Z2361 48),(R (R (R Z6909 u37 37) u74 74) u101 101),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3420,Z7394,Z3420,Z3420⟩⟩,⟨⟨Z638,Z4310,Z638,Z638⟩,⟨(R u96 Z1599 96),Z5431,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u49 (R u21 Z2699 21) 49),(R (R Z7096 u83 83) u89 89),(R u49 (R u21 Z2699 21) 49),(R u49 (R u21 Z2699 21) 49)⟩,⟨Z3617,(R Z7527 u82 82),Z3617,Z3617⟩⟩,⟨⟨Z992,Z4470,Z992,Z992⟩,⟨Z1824,(R (R Z6351 u82 82) u83 83),Z1824,Z1824⟩,⟨Z2993,(R (R Z7211 u74 74) u82 82),Z2993,Z2993⟩,⟨Z3822,(R Z7628 u83 83),Z3822,Z3822⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4062,(R (R Z7802 u37 37) u101 101),(R u65 Z221 65)⟩,⟨(R u96 Z1245 96),Z4682,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2189,(R Z6805 u82 82),Z2189,Z2189⟩,⟨(R u111 Z3249 111),(R Z7325 u83 83),(R u111 Z3249 111),(R u111 Z3249 111)⟩⟩,⟨⟨(R u65 Z450 65),Z4211,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u96 Z1458 96),Z4979,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2463 48),(R Z6967 u83 83),(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3454,(R (R (R Z7436 u37 37) u89 89) u101 101),Z3454,Z3454⟩⟩,⟨⟨Z666,Z4350,Z666,Z666⟩,⟨(R u32 Z1637 32),Z5592,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨Z2796,(R (R Z7137 u37 37) u101 101),Z2796,Z2796⟩,⟨Z3658,(R (R (R Z7545 u37 37) u82 82) u101 101),Z3658,Z3658⟩⟩,⟨⟨(R (R Z1039 u82 82) u83 83),Z4514,(R (R Z1039 u82 82) u83 83),(R (R Z1039 u82 82) u83 83)⟩,⟨Z1924,Z6535,Z1924,Z1924⟩,⟨Z3035,(R (R Z7241 u74 74) u89 89),Z3035,Z3035⟩,⟨Z3854,(R Z7704 u89 89),Z3854,Z3854⟩⟩⟩,⟨⟨⟨Z286,Z4090,(R Z7824 u118 118),Z286⟩,⟨Z1327,Z4723,Z1327,Z1327⟩,⟨(R u111 Z2232 111),(R (R Z6834 u89 89) u118 118),(R u111 Z2232 111),(R u111 Z2232 111)⟩,⟨Z3321,Z7355,Z3321,Z3321⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4243,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R (R Z1518 u85 85) u89 89),Z5116,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨(R (R u113 Z2521 113) u115 115),(R (R Z7014 u37 37) u101 101),(R (R u113 Z2521 113) u115 115),(R (R u113 Z2521 113) u115 115)⟩,⟨Z3500,(R (R Z7464 u37 37) u101 101),Z3500,Z3500⟩⟩,⟨⟨(R (R (R Z723 u74 74) u80 80) u110 110),Z4398,(R (R (R Z723 u74 74) u80 80) u110 110),(R (R (R Z723 u74 74) u80 80) u110 110)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6005,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2864,Z7167,Z2864,Z2864⟩,⟨Z3716,(R Z7566 u82 82),Z3716,Z3716⟩⟩,⟨⟨Z1095,Z4558,Z1095,Z1095⟩,⟨(R u111 Z2021 111),(R Z6734 u82 82),(R u111 Z2021 111),(R u111 Z2021 111)⟩,⟨(R Z3100 u128 128),(R Z7264 u74 74),(R Z3100 u128 128),(R Z3100 u128 128)⟩,⟨Z3877,(R Z7721 u89 89),Z3877,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z3986,(R Z7754 u118 118),Z141⟩,⟨Z1167,Z4606,Z1167,Z1167⟩,⟨Z2113,(R Z6761 u74 74),Z2113,Z2113⟩,⟨Z3145,(R Z7288 u74 74),Z3145,Z3145⟩⟩,⟨⟨(R Z326 u3 3),Z4130,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨Z1396,Z4778,Z1396,Z1396⟩,⟨(R (R Z2319 u37 37) u47 47),Z6871,(R (R Z2319 u37 37) u47 47),(R (R Z2319 u37 37) u47 47)⟩,⟨Z3380,Z7379,Z3380,Z3380⟩⟩,⟨⟨Z591,Z4280,Z591,Z591⟩,⟨(R u96 Z1560 96),Z5239,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2673,Z7061,Z2673,Z2673⟩,⟨Z3559,(R (R Z7513 u82 82) u89 89),Z3559,Z3559⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4450,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R (R Z1789 u3 3) u51 51),Z6257,(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨(R (R Z2970 u50 50) u57 57),(R (R (R Z7194 u37 37) u74 74) u101 101),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,⟨Z3771,(R (R (R (R Z7607 u37 37) u83 83) u101 101) u118 118),Z3771,Z3771⟩⟩⟩,⟨⟨⟨Z187,Z4035,Z7786,Z187⟩,⟨(R u32 Z1216 32),Z4654,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2146,Z6787,Z2146,Z2146⟩,⟨(R (R (R Z3205 u110 110) u118 118) u128 128),(R Z7310 u82 82),(R (R (R Z3205 u110 110) u118 118) u128 128),(R (R (R Z3205 u110 110) u118 118) u128 128)⟩⟩,⟨⟨Z375,Z4190,Z375,Z375⟩,⟨(R u32 Z1430 32),Z4924,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u112 (R u111 Z2428 111) 112),(R Z6921 u89 89),(R u112 (R u111 Z2428 111) 112),(R u112 (R u111 Z2428 111) 112)⟩,⟨Z3430,(R (R (R Z7403 u37 37) u82 82) u101 101),Z3430,Z3430⟩⟩,⟨⟨Z645,Z4320,Z645,Z645⟩,⟨(R u96 Z1603 96),Z5435,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2743,(R Z7103 u83 83),Z2743,Z2743⟩,⟨Z3632,(R Z7533 u82 82),Z3632,Z3632⟩⟩,⟨⟨Z1002,Z4482,Z1002,Z1002⟩,⟨Z1834,(R (R Z6381 u82 82) u118 118),Z1834,Z1834⟩,⟨Z2999,(R (R (R Z7216 u74 74) u83 83) u89 89),Z2999,Z2999⟩,⟨Z3826,(R Z7688 u89 89),Z3826,Z3826⟩⟩⟩,⟨⟨⟨Z250,Z4068,(R (R Z7806 u37 37) u101 101),Z250⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z4687,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2204,(R (R (R Z6810 u37 37) u83 83) u101 101),Z2204,Z2204⟩,⟨(R u111 Z3254 111),(R Z7330 u83 83),(R u111 Z3254 111),(R u111 Z3254 111)⟩⟩,⟨⟨Z475,Z4218,Z475,Z475⟩,⟨(R u21 Z1477 21),Z5059,(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨(R u48 (R Z2471 u47 47) 48),(R Z6988 u89 89),(R u48 (R Z2471 u47 47) 48),(R u48 (R Z2471 u47 47) 48)⟩,⟨Z3462,(R Z7442 u89 89),Z3462,Z3462⟩⟩,⟨⟨Z670,Z4366,Z670,Z670⟩,⟨(R u96 Z1643 96),Z5612,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R Z2812 u51 51),(R (R Z7145 u37 37) u101 101),(R Z2812 u51 51),(R Z2812 u51 51)⟩,⟨Z3682,(R Z7550 u82 82),Z3682,Z3682⟩⟩,⟨⟨(R u21 Z1050 21),Z4530,(R u21 Z1050 21),(R u21 Z1050 21)⟩,⟨Z1950,(R (R Z6571 u37 37) u101 101),Z1950,Z1950⟩,⟨(R Z3049 u115 115),(R (R Z7245 u74 74) u89 89),(R Z3049 u115 115),(R Z3049 u115 115)⟩,⟨Z3861,(R (R (R Z7708 u37 37) u89 89) u101 101),Z3861,Z3861⟩⟩⟩,⟨⟨⟨Z293,Z4100,Z7837,Z293⟩,⟨(R (R (R Z1354 u74 74) u82 82) u89 89),Z4733,(R (R (R Z1354 u74 74) u82 82) u89 89),(R (R (R Z1354 u74 74) u82 82) u89 89)⟩,⟨(R Z2239 u108 108),(R (R Z6840 u37 37) u101 101),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3325,Z7363,Z3325,Z3325⟩⟩,⟨⟨Z544,Z4254,Z544,Z544⟩,⟨(R u32 Z1522 32),Z5158,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2628,(R Z7030 u118 118),Z2628,Z2628⟩,⟨Z3506,Z7468,Z3506,Z3506⟩⟩,⟨⟨(R Z746 u47 47),Z4410,(R Z746 u47 47),(R Z746 u47 47)⟩,⟨(R (R Z1735 u2 2) u50 50),(R Z6081 u118 118),(R (R Z1735 u2 2) u50 50),(R (R Z1735 u2 2) u50 50)⟩,⟨(R (R (R Z2887 u104 104) u118 118) u128 128),(R (R Z7174 u74 74) u82 82),(R (R (R Z2887 u104 104) u118 118) u128 128),(R (R (R Z2887 u104 104) u118 118) u128 128)⟩,⟨Z3733,(R (R Z7581 u83 83) u89 89),Z3733,Z3733⟩⟩,⟨⟨(R u21 Z1102 21),Z4568,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u48 Z2032 48),Z6739,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z3105,(R (R (R Z7268 u37 37) u74 74) u101 101),Z3105,Z3105⟩,⟨Z3881,(R Z7728 u89 89),Z3881,Z3881⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36214 ok36214)
