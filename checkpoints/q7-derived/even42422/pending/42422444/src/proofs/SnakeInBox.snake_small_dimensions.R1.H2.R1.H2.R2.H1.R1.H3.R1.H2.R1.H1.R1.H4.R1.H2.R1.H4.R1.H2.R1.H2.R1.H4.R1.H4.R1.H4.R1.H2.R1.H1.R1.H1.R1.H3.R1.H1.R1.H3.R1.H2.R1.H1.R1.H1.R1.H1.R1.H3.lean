import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s21408 : Store4 := (node (node (node (node (node (node (lf 1138821) (lf 909811792090447880) (lf 1138821) (lf 1138821)) (node (lf 65424633159703) (lf 1125984577425539098) (lf 65424633159703) (lf 65424633159703)) (lf 137453651968154) (lf 1134996725959720976)) (node (node (lf 9346855575561) (lf 891789696731217932) (lf 9346855575561) (lf 9346855575561)) (node (lf 4228341791) (lf 108856349179942) (lf 4228341791) (lf 4228341791)) (lf 69276749652014) (lf 954855490918711336)) (node (node (lf 1302559) (lf 1044913185855258638) (lf 1302559) (lf 1302559)) (node (lf 1663051) (lf 9224281871739832057924) (lf 1663051) (lf 1663051)) (lf 68177976049722) (lf 1116994973108994106)) (node (node (lf 4228243495) (lf 84665750994966) (lf 4228243495) (lf 4228243495)) (lf 981901281160872082) (lf 3440961) (lf 78073982926862))) (node (node (node (lf 319503) (lf 111055640772616) (lf 319503) (lf 319503)) (node (lf 12416639157) (lf 1098962979258777626) (lf 12416639157) (lf 12416639157)) (lf 8523604055) (lf 954852741401444376)) (node (node (lf 99516339658901) (lf 1107962482066243596) (lf 99516339658901) (lf 99516339658901)) (node (lf 1564861) (lf 1044943972181000230) (lf 1564861) (lf 1564861)) (lf 68727597867093) (lf 981879287706239020)) (node (node (lf 2953117733) (lf 9003083042754686468110) (lf 2953117733) (lf 2953117733)) (node (lf 5167996941) (lf 8781695129655400267858) (lf 5167996941) (lf 5167996941)) (lf 139105000128700) (lf 1080976071694614604)) (node (node (lf 3288702993) (lf 130849265975318) (lf 3288702993) (lf 3288702993)) (lf 134154714497220) (lf 3391835) (lf 130849265991713))) (node (node (node (lf 13624369291) (lf 1044942872669356040) (lf 13624369291) (lf 13624369291)) (node (lf 67623924949019) (lf 108856349081636) (lf 67623924949019) (lf 67623924949019)) (lf 66528037642313) (lf 954852741669879836)) (node (node (lf 5838921751) (lf 78068681195534) (lf 5838921751) (lf 5838921751)) (node (lf 117111747322053) (lf 1108013059601661990) (lf 117111747322053) (lf 117111747322053)) (lf 2023543) (lf 1135002774548742190)) (node (node (lf 57727112224777) (lf 81366410887188) (lf 57727112224777) (lf 57727112224777)) (lf 13893198023) (lf 3482023) (lf 1135024764781297750)) (node (node (lf 32439284441139) (lf 115454224252950) (lf 32439284441139) (lf 32439284441139)) (lf 135254360342726) (lf 3424633) (lf 78067741605896))) (node (node (node (lf 7527046286980976582788) (lf 639588115450806284) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 8389107765) (lf 945863679390810148) (lf 8389107765) (lf 8389107765)) (lf 16846282987) (lf 954852741804097566)) (node (node (lf 120409073885339) (lf 882783596853886990) (lf 120409073885339) (lf 120409073885339)) (node (lf 117661167575234) (lf 1098987168514752562) (lf 117661167575234) (lf 117661167575234)) (lf 113643749955258445950812216) (lf 918834390481076278)) (node (node (lf 4094009381) (lf 1098959680723795988) (lf 4094009381) (lf 4094009381)) (lf 1974477) (lf 3408159) (lf 7896107270340352737310)) (node (node (lf 134702591025301) (lf 1107996566926999574) (lf 134702591025301) (lf 134702591025301)) (lf 51133398278219) (lf 734172510832263184) (lf 1098959680723648520)))) (node (node (node (node (lf 1335435) (lf 107756703219720) (lf 1335435) (lf 1335435)) (node (lf 16510337207) (lf 909811792090546202) (lf 16510337207) (lf 16510337207)) (lf 8389369947) (lf 756694357796782104)) (node (node (lf 9731956877) (lf 1071933684510392332) (lf 9731956877) (lf 9731956877)) (node (lf 8523341879) (lf 130849266090022) (lf 8523341879) (lf 8523341879)) (lf 131957436268718) (lf 1116985077504344104)) (node (node (lf 86441664369572614550798350) (lf 8781532962685419290638) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 6040420427) (lf 8560199086184591867974) (lf 6040420427) (lf 6040420427)) (lf 138555311341754) (lf 918844288233209928)) (node (node (lf 7449468943) (lf 1044919782924828694) (lf 7449468943) (lf 7449468943)) (lf 48933972369429) (lf 3547567) (lf 135247849332758))) (node (node (node (lf 581671) (lf 134148203528200) (lf 581671) (lf 581671)) (node (lf 12416622761) (lf 9224254827052323602458) (lf 12416622761) (lf 12416622761)) (lf 8523603999) (lf 1116982327987077144)) (node (node (lf 117110136348821) (lf 9076842996352382992396) (lf 117110136348821) (lf 117110136348821)) (node (lf 1548465) (lf 945866977925742630) (lf 1548465) (lf 1548465)) (lf 68177573347380) (lf 94568939765804)) (node (node (lf 3154452519) (lf 81366410772500) (lf 3154452519) (lf 3154452519)) (lf 13758980237) (lf 69827243663455) (lf 954876381639639118)) (node (node (lf 7583703057) (lf 107756703236118) (lf 7583703057) (lf 7583703057)) (lf 1761367) (lf 3440993) (lf 76968364179464))) (node (node (node (lf 42334217707533) (lf 1071965570347876360) (lf 42334217707533) (lf 42334217707533)) (node (lf 138001528610971) (lf 130849265991716) (lf 138001528610971) (lf 138001528610971)) (lf 65978214719560) (lf 1116982328255512604)) (node (node (lf 84628054252200188107194376) (lf 1125977980355657742) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 7822338331541218279556) (lf 1126030756914511910) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 69826975031351) (lf 900818892459933748)) (node (node (lf 12349472937) (lf 909808493555646484) (lf 12349472937) (lf 12349472937)) (lf 13893165199) (lf 3440913) (lf 1117024659922944112)) (node (node (lf 3892756531) (lf 135247849472022) (lf 3892756531) (lf 3892756531)) (lf 135254360342726) (lf 3391869) (lf 1071934784021839880))) (node (node (node (lf 43433863553039) (lf 9076437672385918910476) (lf 43433863553039) (lf 43433863553039)) (node (lf 12685107381) (lf 909835981346619428) (lf 12685107381) (lf 12685107381)) (lf 8389533741) (lf 1116982328389730334)) (node (node (lf 8043618171440365453450) (lf 1071934784022020110) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 40136939708425) (lf 1071967769371164722) (lf 40136939708425) (lf 40136939708425)) (lf 136905775554745) (lf 981884785264377910)) (node (node (lf 368653) (lf 1044916484390141972) (lf 368653) (lf 368653)) (lf 1974417) (lf 3522847) (lf 7896107283534492270646)) (node (node (lf 134152768102548) (lf 1126015363751493654) (lf 134152768102548) (lf 134152768102548)) (lf 50033349713947) (lf 783715955024183312) (lf 2550317064)))) (node (node (node (node (lf 10000375941) (lf 127550328438792) (lf 10000375941) (lf 10000375941)) (node (lf 3825655833) (lf 1098962979258679322) (lf 3825655833) (lf 3825655833)) (lf 6241820701) (lf 878297595049787416)) (node (node (lf 14161191059) (lf 76969169698828) (lf 14161191059) (lf 14161191059)) (node (lf 12819325111) (lf 909834881834975270) (lf 12819325111) (lf 12819325111)) (lf 1974385) (lf 810742501865848876)) (node (node (lf 12751986842) (lf 8560199055398266290190) (lf 12751986842) (lf 12751986842)) (node (lf 8043708269824413548682) (lf 9076743949046417866822) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 138004414546106) (lf 981894680869027912)) (node (node (lf 130854635831471) (lf 1125984577425457174) (lf 130854635831471) (lf 130854635831471)) (lf 64327135158293) (lf 3539273) (lf 2550431777))) (node (node (node (lf 40133852274697) (lf 108856349179912) (lf 40133852274697) (lf 40133852274697)) (node (lf 16711622825) (lf 9002902905366661087258) (lf 16711622825) (lf 16711622825)) (lf 1876131) (lf 756694358065217564)) (node (node (lf 7822230220957683957892) (lf 666610813532012558) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1630403) (lf 1126010965704917030) (lf 1630403) (lf 1630403)) (lf 136905641074869) (lf 900815593925050414)) (node (node (lf 1384489) (lf 945837291111366676) (lf 1384489) (lf 1384489)) (lf 61028197556295) (lf 115457138711704186634616894) (lf 1135020366734786638)) (node (node (lf 16174686383) (lf 127550328455190) (lf 16174686383) (lf 16174686383)) (lf 65427317907539) (lf 3539297) (lf 909804095508938760))) (node (node (node (lf 95118293082253) (lf 1098989367538040840) (lf 95118293082253) (lf 95118293082253)) (node (lf 137451705688218) (lf 108856349179940) (lf 137451705688218) (lf 137451705688218)) (lf 136904835899593) (lf 783715955963707422)) (node (node (lf 1269787) (lf 7453178238191565750286) (lf 1269787) (lf 1269787)) (node (lf 1630279) (lf 891820483057057842) (lf 1630279) (lf 1630279)) (lf 136905775308983) (lf 963869287243235380)) (node (node (lf 3959808045) (lf 1098959680723779604) (lf 3959808045) (lf 3959808045)) (lf 131405532717199) (lf 3408153) (lf 138549404876924)) (node (node (lf 64325524299827) (lf 1044942872669356054) (lf 64325524299827) (lf 64325524299827)) (lf 5973401625) (lf 3359103) (lf 81366276538376))) (node (node (node (lf 113810124972175) (lf 7305577262904345001996) (lf 113810124972175) (lf 113810124972175)) (node (lf 12685058205) (lf 945866977925742628) (lf 12685058205) (lf 12685058205)) (lf 8322416684) (lf 783718705078321192)) (node (node (lf 85837127663781805736280084) (lf 909805195020779534) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 57729259970569) (lf 1044950569250865202) (lf 57729259970569) (lf 57729259970569)) (lf 136905708437688) (lf 100066497904694)) (node (node (lf 11812577420) (lf 8560181044298291658772) (lf 11812577420) (lf 11812577420)) (lf 5772050515) (lf 3375413) (lf 9298113888429124780108)) (node (node (lf 65424767508519) (lf 1126035154961088534) (lf 65424767508519) (lf 65424767508519)) (lf 104576584825608357357961242) (lf 900809545336029200) (lf 111055640641544)))) (node (node (node (node (lf 188425) (lf 137447141048328) (lf 188425) (lf 188425)) (node (lf 8120639541) (lf 891797393312727066) (lf 8120639541) (lf 8120639541)) (lf 6376087631) (lf 878304192119652376)) (node (node (lf 46731190542357) (lf 945832893064986636) (lf 46731190542357) (lf 46731190542357)) (node (lf 12819292319) (lf 1098986069003108390) (lf 12819292319) (lf 12819292319)) (lf 16175194289) (lf 918828892922937388)) (node (node (lf 270365) (lf 9224317870850037137422) (lf 270365) (lf 270365)) (node (lf 1679437) (lf 9076743951245441122378) (lf 1679437) (lf 1679437)) (lf 114852675792889672658288700) (lf 109962102554696)) (node (node (lf 3288719405) (lf 108856349065238) (lf 3288719405) (lf 3288719405)) (lf 134704470319301) (lf 3391829) (lf 107756703219745))) (node (node (node (lf 10403029131) (lf 130849266089992) (lf 10403029131) (lf 10403029131)) (node (lf 4094124083) (lf 9002920919765170602010) (lf 4094124083) (lf 4094124083)) (lf 16443580645) (lf 837759151358033948)) (node (node (lf 47832447000599) (lf 9002677718788222386190) (lf 47832447000599) (lf 47832447000599)) (node (lf 46734412161093) (lf 1108000964973576230) (lf 46734412161093) (lf 46734412161093)) (lf 1135043461982748884) (lf 963865988708352046)) (node (node (lf 57727112241189) (lf 1107966880112623636) (lf 57727112241189) (lf 57727112241189)) (lf 61028197556239) (lf 1056893) (lf 1080980469741125716)) (node (node (lf 11879653521) (lf 137447141064726) (lf 11879653521) (lf 11879653521)) (lf 65426781003799) (lf 3482023) (lf 1098955282677071880))) (node (node (node (lf 7526974222789667537028) (lf 1108013059601661960) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 4094124061) (lf 130849266090020) (lf 4094124061) (lf 4094124061)) (lf 1117024664621449416) (lf 878304192522305566)) (node (node (lf 49481915809819) (lf 9002704740385986658318) (lf 49481915809819) (lf 49481915809819)) (node (lf 47284235075655) (lf 909835981346619442) (lf 47284235075655) (lf 47284235075655)) (lf 2039929) (lf 1135006073083625524)) (node (node (lf 475182) (lf 909808493555662868) (lf 475182) (lf 475182)) (lf 1695945) (lf 3522841) (lf 9298077833243826683932)) (node (node (lf 31339638464533) (lf 945864778902454294) (lf 31339638464533) (lf 31339638464533)) (lf 8120901705) (lf 3473791) (lf 909808493555515400))) (node (node (node (lf 927828394321764490) (lf 9224065668171392303116) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 16980091037) (lf 1126015363751493668) (lf 16980091037) (lf 16980091037)) (lf 69826572574799) (lf 837761900606865448)) (node (node (lf 86321998758028) (lf 1098956382188912654) (lf 86321998758028) (lf 86321998758028)) (node (lf 128106595147973) (lf 1108013059601662002) (lf 128106595147973) (lf 128106595147973)) (lf 69827377979483) (lf 954865386523361338)) (node (node (lf 1433647) (lf 9002920916466635718676) (lf 1433647) (lf 1433647)) (lf 120410819158163) (lf 3391803) (lf 666609719321985036)) (node (node (lf 30239992635415) (lf 909811792090529818) (lf 30239992635415) (lf 30239992635415)) (lf 138003407855771) (lf 963859940119330832) (lf 135247849242632))))) (node (node (node (node (node (lf 1204357) (lf 1044919782924828680) (lf 1204357) (lf 1204357)) (node (lf 12752191671) (lf 84665751093274) (lf 12752191671) (lf 12752191671)) (lf 1126020317460381850) (lf 89619862372368)) (node (node (lf 10035244966473436872716) (lf 909804095509135372) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 8523341883) (lf 111055640870950) (lf 8523341883) (lf 8523341883)) (lf 61580100878382) (lf 963862690173468712)) (node (node (lf 17044242358287) (lf 1071934784022134798) (lf 17044242358287) (lf 17044242358287)) (node (lf 50033081294923) (lf 9224317900536851087428) (lf 50033081294923) (lf 50033081294923)) (lf 69277487677498) (lf 1135009371618508858)) (node (node (lf 3154436111) (lf 891797393312530454) (lf 3154436111) (lf 3154436111)) (lf 981902380672499858) (lf 3473729) (lf 1071934784021995534))) (node (node (node (lf 581647) (lf 115454224154632) (lf 581647) (lf 581647)) (node (lf 12416639145) (lf 1107970178647736346) (lf 12416639145) (lf 12416639145)) (lf 6376054815) (lf 963859940656201752)) (node (node (lf 117108525703317) (lf 1098955282677383180) (lf 117108525703317) (lf 117108525703317)) (node (lf 1564857) (lf 1071965570347876390) (lf 1564857) (lf 1564857)) (lf 66528305913909) (lf 1080958479508570156)) (node (node (lf 3489988645) (lf 9076870019049658892302) (lf 3489988645) (lf 3489988645)) (node (lf 6241755205) (lf 9003056058540317540434) (lf 6241755205) (lf 6241755205)) (lf 16980590780) (lf 1117004868713644108)) (node (node (lf 7583703085) (lf 135247849357334) (lf 7583703085) (lf 7583703085)) (lf 117112082825364) (lf 3490139) (lf 135247849472033))) (node (node (node (lf 1155085) (lf 1071964470836232200) (lf 1155085) (lf 1155085)) (node (lf 8254873627) (lf 111055640772644) (lf 8254873627) (lf 8254873627)) (lf 66528037642281) (lf 963859940924637212)) (node (node (lf 84626873552489231146975240) (lf 891790796242731022) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 125908377215173) (lf 1126027458379579430) (lf 125908377215173) (lf 125908377215173)) (lf 69827109511255) (lf 95668451393582)) (node (node (lf 57728185999369) (lf 81367216193556) (lf 57728185999369) (lf 57728185999369)) (lf 16040714443) (lf 3514795) (lf 117658683949142)) (node (node (lf 31889461510195) (lf 127550328553494) (lf 31889461510195) (lf 31889461510195)) (lf 14430126278) (lf 3449251) (lf 78067875823624))) (node (node (node (lf 1171471) (lf 639588116256112652) (lf 1171471) (lf 1171471)) (node (lf 4094009373) (lf 1044942872669356068) (lf 4094009373) (lf 4094009373)) (lf 16040943819) (lf 963859941058854942)) (node (node (lf 120409073901723) (lf 891790796242845710) (lf 120409073901723) (lf 120409073901723)) (node (lf 117661570228418) (lf 1126008766681628722) (lf 117661570228418) (lf 117661570228418)) (lf 113643749955258445145505848) (lf 927841589735833654)) (node (node (lf 3020201997) (lf 1107966880112754708) (lf 3020201997) (lf 3020201997)) (lf 1679505) (lf 3440927) (lf 1116985075021316136)) (node (node (lf 134702859460757) (lf 1126010965704917014) (lf 134702859460757) (lf 134702859460757)) (lf 67626206978123) (lf 734173610343907344) (lf 1107966880112607240)))) (node (node (node (node (lf 1335443) (lf 108856349065224) (lf 1335443) (lf 1335443)) (node (lf 1515577) (lf 945840589646381082) (lf 1515577) (lf 1515577)) (lf 6241869853) (lf 774708756306296856)) (node (node (lf 11879456911) (lf 1098955282677268492) (lf 11879456911) (lf 11879456911)) (node (lf 4228243487) (lf 135247849472038) (lf 4228243487) (lf 4228243487)) (lf 1080995317913600174) (lf 1134999476013858856)) (node (node (lf 86441664369572614550765582) (lf 8560181040999756775438) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 6040436811) (lf 9224281872839343685702) (lf 6040436811) (lf 6040436811)) (lf 138555311210682) (lf 927851485340483656)) (node (node (lf 91277957943850287122137102) (lf 1071941381091704854) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 51132995625029) (lf 3375433) (lf 84664811528218))) (node (node (node (lf 2751668233) (lf 135247849373704) (lf 2751668233) (lf 2751668233)) (node (lf 12416622745) (lf 7453376403172240179226) (lf 12416622745) (lf 12416622745)) (lf 778329) (lf 1134996726496591896)) (node (node (lf 6641530511650192507012) (lf 9076870017950147264524) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1515697) (lf 1044946171204288550) (lf 1515697) (lf 1515697)) (lf 139104933028053) (lf 810743601377476654)) (node (node (lf 3691323431) (lf 81367216078868) (lf 3691323431) (lf 3691323431)) (lf 13758931085) (lf 69826975227967) (lf 981897979403911246)) (node (node (lf 11879702701) (lf 108856349081622) (lf 11879702701) (lf 11879702701)) (lf 65426915254355) (lf 3473761) (lf 76969169485832))) (node (node (node (lf 42334217805837) (lf 1126008766681628680) (lf 42334217805837) (lf 42334217805837)) (node (lf 104466222637210) (lf 134148203528228) (lf 104466222637210) (lf 104466222637210)) (lf 65978214719528) (lf 89620667678748)) (node (node (lf 1253524) (lf 693632410356760590) (lf 1253524) (lf 1253524)) (node (lf 8412634141899923931268) (lf 1108019656671526950) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 69277286588502) (lf 918833290969448500)) (node (node (lf 127555698294953) (lf 945837291111481364) (lf 127555698294953) (lf 127555698294953)) (lf 16040714383) (lf 3457297) (lf 1135039058432458864)) (node (node (lf 1482805) (lf 137447141163030) (lf 1482805) (lf 1482805)) (lf 5973401685) (lf 3416479) (lf 1098956382188716040))) (node (node (node (lf 5301985295) (lf 666609713080860684) (lf 5301985295) (lf 5301985295)) (node (lf 12685107373) (lf 1044943972181000228) (lf 12685107373) (lf 12685107373)) (lf 7583932461) (lf 1134996726899245086)) (node (node (lf 8043618172539877081226) (lf 78068681326606) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 57730333745223) (lf 1098989367538040882) (lf 57730333745223) (lf 57730333745223)) (lf 136905775456441) (lf 1080963977066709046)) (node (node (lf 3020201997) (lf 1098959680723894292) (lf 3020201997) (lf 3020201997)) (lf 1080977173958426768) (lf 3424553) (lf 7600959380553625829434)) (node (node (lf 134153036538004) (lf 1108013059601661974) (lf 134153036538004) (lf 134153036538004)) (lf 67626072694811) (lf 810737552788455440) (lf 3355623432)))) (node (node (node (node (lf 13221601413) (lf 130849265975304) (lf 13221601413) (lf 13221601413)) (node (lf 8120639543) (lf 1107970178647638042) (lf 8120639543) (lf 8120639543)) (lf 8389369933) (lf 810737553325326360)) (node (node (lf 14161240211) (lf 882782497342275596) (lf 14161240211) (lf 14161240211)) (node (lf 12819325103) (lf 945863679390810150) (lf 12819325103) (lf 12819325103)) (lf 7584211049) (lf 819749701120606252)) (node (node (lf 104464276209806) (lf 8781559984283183562766) (lf 104464276209806) (lf 104464276209806)) (node (lf 8634004080183119200394) (lf 8781695123058330501190) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 2072701) (lf 1080973872671359048)) (node (node (lf 130853696299150) (lf 2550431766) (lf 130853696299150) (lf 130853696299150)) (lf 64327135043605) (lf 3359055) (lf 8657354788))) (node (node (node (lf 40134926016521) (lf 111055640870920) (lf 40134926016521) (lf 40134926016521)) (node (lf 16711622809) (lf 9224263834251578359834) (lf 16711622809) (lf 16711622809)) (lf 1925283) (lf 774708756574732316)) (node (node (lf 30238650343447) (lf 7748299121773691174926) (lf 30238650343447) (lf 30238650343447)) (node (lf 1663171) (lf 1044950569250865190) (lf 1663171) (lf 1663171)) (lf 139104664461525) (lf 918829992434565166)) (node (node (lf 26940786663461) (lf 1044916484389912596) (lf 26940786663461) (lf 26940786663461)) (lf 43435743043599) (lf 115457138711704186097745982) (lf 113260637438030)) (node (node (lf 11879686313) (lf 130849265991702) (lf 11879686313) (lf 11879686313)) (lf 52232641470487) (lf 3375473) (lf 945832893064773640))) (node (node (node (lf 112711552868493) (lf 1044950569250865160) (lf 112711552868493) (lf 112711552868493)) (node (lf 1548349) (lf 111055640870948) (lf 1548349) (lf 1548349)) (lf 136905372803273) (lf 810737553727979550)) (node (node (lf 32437673631771) (lf 7748326143371455447054) (lf 32437673631771) (lf 32437673631771)) (node (lf 47834058006599) (lf 909834881834975282) (lf 47834058006599) (lf 47834058006599)) (lf 16645021910) (lf 981883685752750132)) (node (node (lf 3892690988) (lf 81367216209940) (lf 3892690988) (lf 3892690988)) (lf 131405532684431) (lf 3424537) (lf 7527046280379342618640)) (node (node (lf 29140480991253) (lf 1107993268392067094) (lf 29140480991253) (lf 29140480991253)) (lf 5973385289) (lf 3383707) (lf 81366410756104))) (node (node (node (lf 113811198713999) (lf 9002677717688710758412) (lf 113811198713999) (lf 113811198713999)) (node (lf 16980091061) (lf 1071967769371164708) (lf 16980091061) (lf 16980091061)) (lf 7516815404) (lf 878297596123529256)) (node (node (lf 85837127663781805736280076) (lf 945833992576614414) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12101460469257547055112) (lf 1108000964973576242) (lf 12101460469257547055112) (lf 12101460469257547055112)) (lf 136905708339384) (lf 900822190994817082)) (node (node (lf 103365905588364) (lf 9002902902068126203924) (lf 103365905588364) (lf 103365905588364)) (lf 6040485971) (lf 3391797) (lf 76974471086088)) (node (node (lf 65424767508503) (lf 84664945770522) (lf 65424767508503) (lf 65424767508503)) (lf 104576584825608357357895706) (lf 918823943845543952) (lf 127550328324104)))) (node (node (node (node (lf 319497) (lf 3355754504) (lf 319497) (lf 319497)) (node (lf 3825541145) (lf 909811792090644506) (lf 3825541145) (lf 3825541145)) (lf 8523604059) (lf 900809545872900120)) (node (node (lf 46732801155093) (lf 1044912086343532556) (lf 46732801155093) (lf 46732801155093)) (node (lf 12819226783) (lf 1107993268392067110) (lf 12819226783) (lf 12819226783)) (lf 16175145137) (lf 927836092177694764)) (node (node (lf 270361) (lf 8781695092272004923406) (lf 270361) (lf 270361)) (node (lf 5167996997) (lf 8781695125257353756746) (lf 5167996997) (lf 5167996997)) (lf 139105067245757) (lf 927853684363739212)) (node (node (lf 3288719401) (lf 111055640756246) (lf 3288719401) (lf 3288719401)) (lf 117112149942421) (lf 3424599) (lf 107760797122596))) (node (node (node (lf 13624254603) (lf 134148203626504) (lf 13624254603) (lf 13624254603)) (node (lf 4228341811) (lf 9224281848650087874586) (lf 4228341811) (lf 4228341811)) (lf 15638241477) (lf 900809546141335580)) (node (node (lf 3691241495) (lf 693632409685639182) (lf 3691241495) (lf 3691241495)) (node (lf 5100863557) (lf 1126015363751493670) (lf 5100863557) (lf 5100863557)) (lf 1135043461982748852) (lf 981880387217866798)) (node (node (lf 57727649128487) (lf 693635709831168020) (lf 57727649128487) (lf 57727649128487)) (lf 61028197523471) (lf 1056889) (lf 116559172321364)) (node (node (lf 16174686377) (lf 107756703334422) (lf 16174686377) (lf 16174686377)) (lf 65426780905495) (lf 3506545) (lf 666610811518697480))) (node (node (node (lf 7527046280383705464964) (lf 1099009158747635720) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8389107771) (lf 135247849472036) (lf 8389107771) (lf 8389107771)) (lf 1117024664621449384) (lf 900809546275553310)) (node (node (lf 102815008792731) (lf 9224065669270903930894) (lf 102815008792731) (lf 102815008792731)) (node (lf 118211393167559) (lf 945864778902454322) (lf 118211393167559) (lf 118211393167559)) (lf 66528440393833) (lf 98966986276916)) (node (node (lf 1417261) (lf 945837291111497748) (lf 1417261) (lf 1417261)) (lf 1974479) (lf 3391773) (lf 9298113862040845713436)) (node (node (lf 64324987297813) (lf 1044943972181000214) (lf 64324987297813) (lf 64324987297813)) (lf 5973286937) (lf 3506559) (lf 945837291111350280))) (node (node (node (lf 927837190414786698) (lf 76968364376076) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 1564735) (lf 1071984262045827108) (lf 1564735) (lf 1564735)) (lf 69826572574767) (lf 900812295390167080)) (node (node (lf 103364630364308) (lf 1125977980355788814) (lf 103364630364308) (lf 103364630364308)) (node (lf 15638012103) (lf 1108019656671526962) (lf 15638012103) (lf 15638012103)) (lf 69827377979451) (lf 963872585778118714)) (node (node (lf 3288719399) (lf 9003056024455457079316) (lf 3288719399) (lf 3288719399)) (lf 120410953375891) (lf 3522875) (lf 76968230133772)) (node (node (lf 65424633258023) (lf 1071941381091786778) (lf 65424633258023) (lf 65424633258023)) (lf 138003407790235) (lf 981874338628845584) (lf 137447140933640))))) (node (node (node (node (node (lf 1335429) (lf 2550431752) (lf 1335429) (lf 1335429)) (node (lf 135252682408119) (lf 882790193923670042) (lf 135252682408119) (lf 135252682408119)) (lf 6241869909) (lf 734172511369134104)) (node (node (lf 10035244966473436872712) (lf 945832893064970252) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 4228309039) (lf 115454224252966) (lf 4228309039) (lf 4228309039)) (lf 132507191861423) (lf 981877088682983464)) (node (node (lf 86441664234464075638292494) (lf 1098956382189010958) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 49483258363979) (lf 8781695121958818873412) (lf 49483258363979) (lf 49483258363979)) (lf 139105067032763) (lf 102265521160250)) (node (node (lf 7449468967) (lf 909811792090447894) (lf 7449468967) (lf 7449468967)) (lf 1744981) (lf 3506497) (lf 1071934785297694734))) (node (node (node (lf 319511) (lf 127550328455176) (lf 319511) (lf 319511)) (node (lf 12416639129) (lf 7453367395972985421850) (lf 12416639129) (lf 12416639129)) (lf 8523604047) (lf 981874339165716504)) (node (node (lf 117110136316053) (lf 1125976880844259340) (lf 117110136316053) (lf 117110136316053)) (node (lf 1564849) (lf 1098987168514752550) (lf 1564849) (lf 1564849)) (lf 68727329169461) (lf 1116987276527599660)) (node (node (lf 3490021413) (lf 9224443971639603740686) (lf 3490021413) (lf 3490021413)) (node (lf 5167947789) (lf 9076870068527682142312) (lf 5167947789) (lf 5167947789)) (lf 16980541628) (lf 1135019267223158860)) (node (node (lf 3288670225) (lf 137447141048342) (lf 3288670225) (lf 3288670225)) (lf 134154714497172) (lf 3375457) (lf 666609712007053320))) (node (node (node (lf 24740957921293) (lf 909835981346619400) (lf 24740957921293) (lf 24740957921293)) (node (lf 94905178124558541550665754) (lf 115454224154660) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 62129453998121) (lf 981874339434151964)) (node (node (lf 84628054252200188107210772) (lf 909805195020648462) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 125907571875973) (lf 1099009158747635750) (lf 125907571875973) (lf 125907571875973)) (lf 69827109511223) (lf 819754099167117364)) (node (node (lf 89464347826477860678582280) (lf 882786895388770324) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 13893197967) (lf 3547567) (lf 1135026963804553306)) (node (node (lf 3624304691) (lf 130849266090006) (lf 3624304691) (lf 3624304691)) (lf 16510542034) (lf 3473785) (lf 78068681129992))) (node (node (node (lf 25840603766799) (lf 8781289767206029213708) (lf 25840603766799) (lf 25840603766799)) (node (lf 8389107757) (lf 1098986069003108388) (lf 8389107757) (lf 8389107757)) (lf 16846250187) (lf 981874339568369694)) (node (node (lf 6862900449933387776138) (lf 909805195020763150) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1646665) (lf 945866977925742642) (lf 1646665) (lf 1646665)) (lf 113643749955257345633878072) (lf 954863187500105782)) (node (node (lf 368677) (lf 1125981278890672148) (lf 368677) (lf 368677)) (lf 1974473) (lf 3473695) (lf 6862999537914772619308)) (node (node (lf 103366442524820) (lf 1044950569250865174) (lf 103366442524820) (lf 103366442524820)) (lf 52232909905995) (lf 756694357259911184) (lf 84664140349448)))) (node (node (node (node (lf 1597587) (lf 111055640756232) (lf 1597587) (lf 1597587)) (node (lf 3825655861) (lf 1044919782924927002) (lf 3825655861) (lf 3825655861)) (lf 6241820749) (lf 878296495538143256)) (node (node (lf 96766755192972) (lf 1107962482066227212) (lf 96766755192972) (lf 96766755192972)) (node (lf 8523341871) (lf 137447141163046) (lf 8523341871) (lf 8523341871)) (lf 131957436039342) (lf 92369916510248)) (node (node (lf 105014032031887) (lf 8781541969884674048014) (lf 105014032031887) (lf 105014032031887)) (node (lf 120410416455883) (lf 8560235114981610897478) (lf 120410416455883) (lf 120410416455883)) (lf 1135045110511911098) (lf 954873083104755784)) (node (node (lf 131403519221903) (lf 1098962979258581014) (lf 131403519221903) (lf 131403519221903)) (lf 64327135158341) (lf 3424585) (lf 891797393312587802))) (node (node (node (lf 4899151881) (lf 137447141064712) (lf 4899151881) (lf 4899151881)) (node (lf 16711622837) (lf 8560181047596826542106) (lf 16711622837) (lf 16711622837)) (lf 12987084340327049003040) (lf 89620399243288)) (node (node (lf 7822122132367603810436) (lf 666610811652964366) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 104466222612656) (lf 1071967769371164710) (lf 104466222612656) (lf 104466222612656)) (lf 139104933028021) (lf 819750800632234030)) (node (node (lf 3691372583) (lf 891794094777614356) (lf 3691372583) (lf 3691372583)) (lf 112713499443340) (lf 115457138711704186634747998) (lf 1080977171206242382)) (node (node (lf 11879702697) (lf 111055640772630) (lf 11879702697) (lf 11879702697)) (lf 65426915254343) (lf 3490145) (lf 882782497342062600))) (node (node (node (lf 41784394776589) (lf 1044946171204288520) (lf 41784394776589) (lf 41784394776589)) (node (lf 137451705696443) (lf 135247849373732) (lf 137451705696443) (lf 137451705696443)) (lf 61579698176040) (lf 756694358199435294)) (node (node (lf 12349284500) (lf 693632410490978318) (lf 12349284500) (lf 12349284500)) (node (lf 8412670170696942895236) (lf 1126034055449444390) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 65978684325942) (lf 927840490224205876)) (node (node (lf 15570698409) (lf 1044916484390027284) (lf 15570698409) (lf 15570698409)) (lf 131405532717255) (lf 3490065) (lf 131952335110256)) (node (node (lf 31339638579237) (lf 891820483057057814) (lf 31339638579237) (lf 31339638579237)) (lf 5973401673) (lf 3506557) (lf 81365337014280))) (node (node (node (lf 43433863667727) (lf 666609713215078412) (lf 43433863667727) (lf 43433863667727)) (node (lf 12685107357) (lf 1071965570347876388) (lf 12685107357) (lf 12685107357)) (lf 8389238829) (lf 89620801896478)) (node (node (lf 15944730714125) (lf 882783596853903374) (lf 15944730714125) (lf 15944730714125)) (node (lf 48933166964745) (lf 1107996566926999602) (lf 48933166964745) (lf 48933166964745)) (lf 136905641238713) (lf 1116992774085738550)) (node (node (lf 103365905588364) (lf 7453376399873705295892) (lf 103365905588364) (lf 103365905588364)) (lf 1728595) (lf 3522857) (lf 8855337977568157040698)) (node (node (lf 31339772796967) (lf 1108019656671526934) (lf 31339772796967) (lf 31339772796967)) (lf 67626072629275) (lf 819744752043212816) (lf 107756703105032)))) (node (node (node (node (lf 13221666949) (lf 134148203511816) (lf 13221666949) (lf 13221666949)) (node (lf 3825639465) (lf 1125984577425555482) (lf 3825639465) (lf 3825639465)) (lf 6241755165) (lf 819744752580083736)) (node (node (lf 1220629) (lf 891789696731234316) (lf 1220629) (lf 1220629)) (node (lf 12819325087) (lf 1044942872669356070) (lf 12819325087) (lf 12819325087)) (lf 13577380161132323209264) (lf 837764099630121004)) (node (node (lf 12751986830) (lf 9224281842053018107918) (lf 12751986830) (lf 12751986830)) (node (lf 8634058123378647646346) (lf 9076843028238220197958) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 8389615733) (lf 1117002669690388552)) (node (node (lf 130854635823246) (lf 3355738134) (lf 130854635823246) (lf 130854635823246)) (lf 102762974726248130400632852) (lf 3457359) (lf 3355738145))) (node (node (node (lf 40134926082057) (lf 115454224252936) (lf 40134926082057) (lf 40134926082057)) (node (lf 9150418326558640242840) (lf 7748542322750639390746) (lf 9150418326558640242840) (lf 9150418326558640242840)) (lf 1597603) (lf 810737553593761820)) (node (node (lf 47830836387863) (lf 8559955861018387841038) (lf 47830836387863) (lf 47830836387863)) (node (lf 1728707) (lf 1071972167417741350) (lf 1728707) (lf 1728707)) (lf 139104664330421) (lf 927837191689322542)) (node (node (lf 31338833174565) (lf 1071938082556788756) (lf 31338833174565) (lf 31338833174565)) (lf 61029271330891) (lf 115457138711701987074490430) (lf 963886879429279828)) (node (node (lf 11879686289) (lf 134148203528214) (lf 11879686289) (lf 11879686289)) (lf 65426781003847) (lf 3408241) (lf 1044912086343319560))) (node (node (node (lf 112711552966797) (lf 1071984262045827080) (lf 112711552966797) (lf 112711552966797)) (node (lf 4094124085) (lf 115454224252964) (lf 4094124085) (lf 4094124085)) (lf 136905372803241) (lf 819744752982736926)) (node (node (lf 50029859676187) (lf 8559982882616152113166) (lf 50029859676187) (lf 50029859676187)) (node (lf 5839069255) (lf 1044942872669356082) (lf 5839069255) (lf 5839069255)) (lf 16645021878) (lf 1080962877555081268)) (node (node (lf 376876) (lf 882786895388786708) (lf 376876) (lf 376876)) (lf 1071970524325265550) (lf 3473689) (lf 7822176175558769311768)) (node (node (lf 64324987412517) (lf 1126007667169984534) (lf 64324987412517) (lf 64324987412517)) (lf 8120901717) (lf 3408255) (lf 81367216062472))) (node (node (node (lf 113811198828687) (lf 76968364261388) (lf 113811198828687) (lf 113811198828687)) (node (lf 12684992669) (lf 1098993765584617508) (lf 12684992669) (lf 12684992669)) (lf 8322121772) (lf 810740302842593320)) (node (node (lf 85837127663781805736230924) (lf 1044913185855160334) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 12101532535098123534344) (lf 1126015363751493682) (lf 12101532535098123534344) (lf 12101532535098123534344)) (lf 136905574121656) (lf 918836589504331834)) (node (node (lf 12617883788) (lf 7748542319452104507412) (lf 12617883788) (lf 12617883788)) (lf 6040502355) (lf 3506485) (lf 2416189448)) (node (node (lf 34638307680295) (lf 84665751076890) (lf 34638307680295) (lf 34638307680295)) (lf 138003407855819) (lf 927831143100301328) (lf 130849265860616)))) (node (node (node (node (lf 581641) (lf 107756703236104) (lf 581641) (lf 581641)) (node (lf 8120639529) (lf 945840589646479386) (lf 8120639529) (lf 8120639529)) (lf 6376087583) (lf 918823944382414872)) (node (node (lf 46732801187861) (lf 1071933684510408716) (lf 46732801187861) (lf 46732801187861)) (node (lf 860289795624386718) (lf 909835981346619430) (lf 860289795624386718) (lf 860289795624386718)) (lf 132507124957360) (lf 954857689941966892)) (node (node (lf 270353) (lf 9003056021156922195982) (lf 270353) (lf 270353)) (node (lf 42336231399437) (lf 9076843030437243453514) (lf 42336231399437) (lf 42336231399437)) (lf 16980590836) (lf 954875282128011340)) (node (node (lf 7583703087) (lf 115454224138262) (lf 7583703087) (lf 7583703087)) (lf 134704470319253) (lf 3490135) (lf 3355754529))) (node (node (node (lf 10403045515) (lf 135247849472008) (lf 10403045515) (lf 10403045515)) (node (lf 3959840795) (lf 3355754532) (lf 3959840795) (lf 3959840795)) (lf 16443547845) (lf 918823944650850332)) (node (node (lf 5838725143) (lf 78067741671438) (lf 5838725143) (lf 5838725143)) (node (lf 5637734469) (lf 1071984262045827110) (lf 5637734469) (lf 5637734469)) (lf 1117027413064843444) (lf 1080959579020197934)) (node (node (lf 57727112241161) (lf 7453178241490100633620) (lf 57727112241161) (lf 57727112241161)) (lf 12322920488879339945998) (lf 1056881) (lf 1080981569252753494)) (node (node (lf 16174686353) (lf 108856349179926) (lf 16174686353) (lf 16174686353)) (lf 103367511432038939215052822) (lf 3539313) (lf 78066802081800))) (node (node (node (lf 7527046286980976582794) (lf 5682236762817187397644) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 4094074925) (lf 137447141163044) (lf 4094074925) (lf 4094074925)) (lf 1080992018976014504) (lf 918823944785068062)) (node (node (lf 120407194837147) (lf 78067876003854) (lf 120407194837147) (lf 120407194837147)) (node (lf 963883583378350274) (lf 1044943972181000242) (lf 963883583378350274) (lf 963883583378350274)) (lf 66528440295513) (lf 837769597188259894)) (node (node (lf 3288703013) (lf 1044916484390043668) (lf 3288703013) (lf 3288703013)) (lf 1695889) (lf 3490077) (lf 7379517371482252951582)) (node (node (lf 93091568025198314593337364) (lf 1126008766681628694) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 8120901657) (lf 3539327) (lf 1044916484389896200))) (node (node (node (lf 927837191354310794) (lf 76969169682444) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 4228341815) (lf 1108013059601661988) (lf 4228341815) (lf 4228341815)) (lf 62129856700463) (lf 918826693899681832)) (node (node (lf 103364630364300) (lf 891790796242960398) (lf 103364630364300) (lf 103364630364300)) (node (lf 15638012101) (lf 8781541999571487998020) (lf 15638012101) (lf 15638012101)) (lf 68727731871803) (lf 981886984287633466)) (node (node (lf 3288719375) (lf 84664811470870) (lf 3288719375) (lf 3288719375)) (lf 981902380739748034) (lf 3375425) (lf 693632416597884942)) (node (node (lf 65424633258007) (lf 1098962979258662938) (lf 65424633258007) (lf 65424633258007)) (lf 120410617757850) (lf 1080953530431176720) (lf 84664945688584))))) (node (node (node (node (node (lf 1204363) (lf 3355738120) (lf 1204363) (lf 1204363)) (node (lf 16510288055) (lf 891797393312628762) (lf 16510288055) (lf 16510288055)) (lf 6241869901) (lf 734173610880778264)) (node (node (lf 10035244966473436856328) (lf 1044912086343516172) (lf 10035244966473436856328) (lf 10035244966473436856328)) (node (lf 4228309023) (lf 127550328553510) (lf 4228309023) (lf 4228309023)) (lf 131957436268750) (lf 1080956280485314600)) (node (node (lf 86441664369572614550798358) (lf 7453367389375915655182) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 5235114059) (lf 9076843027138708570180) (lf 5235114059) (lf 5235114059)) (lf 138555311341786) (lf 918844286085726280)) (node (node (lf 7449600047) (lf 945840589646282774) (lf 7449600047) (lf 7449600047)) (lf 48933972369477) (lf 3522881) (lf 81366276644884))) (node (node (node (lf 581655) (lf 130849265991688) (lf 581655) (lf 581655)) (node (lf 16711622839) (lf 7748515301152875118618) (lf 16711622839) (lf 16711622839)) (lf 6375989279) (lf 1080953530968047640)) (node (node (lf 117108525670533) (lf 8781541968785162420236) (lf 117108525670533) (lf 117108525670533)) (node (lf 1548473) (lf 1107994367903711270) (lf 1548473) (lf 1548473)) (lf 68177774944340) (lf 1135001675037114412)) (node (node (lf 30239724216359) (lf 81366276554772) (lf 30239724216359) (lf 30239724216359)) (lf 13758980293) (lf 69827243729007) (lf 112161125810252)) (node (node (lf 7583703081) (lf 3355754518) (lf 7583703081) (lf 7583703081)) (lf 134154714382484) (lf 3408225) (lf 76968229961736))) (node (node (node (lf 42333143965709) (lf 1044943972181000200) (lf 42333143965709) (lf 42333143965709)) (node (lf 138001394393243) (lf 127550328455204) (lf 138001394393243) (lf 138001394393243)) (lf 66527500509225) (lf 1080953531236483100)) (node (node (lf 84628054252200188107210760) (lf 1071934784021905422) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 8412670172896167502018) (lf 1108016358136594470) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 66528440148023) (lf 837768497676632116)) (node (node (lf 89464347826477860678565896) (lf 891794094777729044) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 16040714439) (lf 3375377) (lf 119857707204698)) (node (node (lf 3892740147) (lf 134148203626518) (lf 3892740147) (lf 3892740147)) (lf 16510542022) (lf 3506553) (lf 1044913185854963720))) (node (node (node (lf 43432789811215) (lf 9002650696090946486284) (lf 43432789811215) (lf 43432789811215)) (node (lf 8389107741) (lf 1107993268392067108) (lf 8389107741) (lf 8389107741)) (lf 8389533773) (lf 1080953531370700830)) (node (node (lf 8043492070650799079562) (lf 1044913185855143950) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 57729259987013) (lf 1044946171204288562) (lf 57729259987013) (lf 57729259987013)) (lf 136905775554793) (lf 963870386754863158)) (node (node (lf 499757) (lf 909808493555761172) (lf 499757) (lf 499757)) (lf 1646737) (lf 3490079) (lf 1080959576537169966)) (node (node (lf 134153036562613) (lf 1108000964973576214) (lf 134153036562613) (lf 134153036562613)) (lf 67626072694859) (lf 774708755769425936) (lf 2416099336)))) (node (node (node (node (lf 873787397950750852) (lf 115454224138248) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 3825655849) (lf 1071941381091803162) (lf 3825655849) (lf 3825655849)) (lf 8389369941) (lf 783715955561054232)) (node (node (lf 10403094675) (lf 1125976880844144652) (lf 10403094675) (lf 10403094675)) (node (lf 8523341855) (lf 891820483057057830) (lf 8523341855) (lf 8523341855)) (lf 131407344681134) (lf 783720904101576748)) (node (node (lf 10671571086) (lf 7748542316153569624078) (lf 10671571086) (lf 10671571086)) (node (lf 129207314800843) (lf 8781596043866528170054) (lf 129207314800843) (lf 129207314800843)) (lf 1135045110511911098) (lf 963880282359513160)) (node (node (lf 104465417232526) (lf 1107970178647539734) (lf 104465417232526) (lf 104465417232526)) (lf 46734814781461) (lf 3457353) (lf 891797397272313882))) (node (node (node (lf 22541666230281) (lf 107756703334408) (lf 22541666230281) (lf 22541666230281)) (node (lf 12416524441) (lf 8781541976481743814682) (lf 12416524441) (lf 12416524441)) (lf 1925349) (lf 734173611149213724)) (node (node (lf 7822230218758660702340) (lf 666610812592488462) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1614019) (lf 1107996566926999590) (lf 1614019) (lf 1614019)) (lf 136905641205973) (lf 837765199141748782)) (node (node (lf 29689901285415) (lf 909808493555531796) (lf 29689901285415) (lf 29689901285415)) (lf 1695823) (lf 115457138711704186634747966) (lf 1117005968225271886)) (node (node (lf 11879702673) (lf 115454224154646) (lf 11879702673) (lf 11879702673)) (lf 65426915254295) (lf 3514795) (lf 891789696731021320))) (node (node (node (lf 41784394874893) (lf 1071967769371164680) (lf 41784394874893) (lf 41784394874893)) (node (lf 137451571470490) (lf 137447141064740) (lf 137451571470490) (lf 137451571470490)) (lf 65977744687144) (lf 774708756708950046)) (node (node (lf 1507481) (lf 7305604285601620901902) (lf 1507481) (lf 1507481)) (node (lf 8412670172895966150788) (lf 1126035154961088550) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 69277219209270) (lf 954862087988478004)) (node (node (lf 15570763945) (lf 1071938082556903444) (lf 15570763945) (lf 15570763945)) (lf 113813078204559) (lf 3522833) (lf 136350381621368)) (node (node (lf 33538661834789) (lf 909834881834975254) (lf 33538661834789) (lf 33538661834789)) (lf 8120901719) (lf 3539325) (lf 693635708220506120))) (node (node (node (lf 96217938927759) (lf 666609714020384780) (lf 96217938927759) (lf 96217938927759)) (node (lf 12685058221) (lf 1107994367903711268) (lf 12685058221) (lf 12685058221)) (lf 8322416716) (lf 774711505823563816)) (node (node (lf 85835946946058649289785356) (lf 891790796242862094) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 57729259986953) (lf 1126010965704917042) (lf 57729259986953) (lf 57729259986953)) (lf 136905708437736) (lf 1135007172595253302)) (node (node (lf 12617908397) (lf 7748524305053594992660) (lf 12617908397) (lf 12617908397)) (lf 50033618231379) (lf 3359023) (lf 900822188511789114)) (node (node (lf 31339772796951) (lf 1126034055449444374) (lf 31339772796951) (lf 31339772796951)) (lf 104576584825608357357961290) (lf 837759150552727568) (lf 108856348950536)))) (node (node (node (node (lf 122889) (lf 135247849357320) (lf 122889) (lf 122889)) (node (lf 3825639449) (lf 882790193923768346) (lf 3825639449) (lf 3825639449)) (lf 8389369885) (lf 837759151089598488)) (node (node (lf 29139004497941) (lf 909804095509151756) (lf 29139004497941) (lf 29139004497941)) (node (lf 12819292335) (lf 1071964470836232230) (lf 12819292335) (lf 12819292335)) (lf 16175194345) (lf 900814494413422636)) (node (node (lf 270367) (lf 8781596013080202592270) (lf 270367) (lf 270367)) (node (lf 8634058124478159274122) (lf 9076870049835984470086) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 8389615677) (lf 1135017068199903304)) (node (node (lf 1450033) (lf 107756703219734) (lf 1450033) (lf 1450033)) (lf 102762974726248130400518164) (lf 3375445) (lf 8657453092))) (node (node (node (lf 9597722763) (lf 127550328553480) (lf 9597722763) (lf 9597722763)) (node (lf 1531963) (lf 8560199061995336056858) (lf 1531963) (lf 1531963)) (lf 128658162860194) (lf 819744752848519196)) (node (node (lf 3691192343) (lf 8781316789903305113614) (lf 3691192343) (lf 3691192343)) (node (lf 1613893) (lf 1098993765584617510) (lf 1613893) (lf 1613893)) (lf 134705544077493) (lf 954858789453594670)) (node (node (lf 22542605918217) (lf 1098959680723664916) (lf 22542605918217) (lf 22542605918217)) (lf 52232104534031) (lf 1056895) (lf 981901277938794580)) (node (node (lf 16174686381) (lf 135247849373718) (lf 16174686381) (lf 16174686381)) (lf 47834326425623) (lf 3457393) (lf 1071933684510195720))) (node (node (node (lf 6346382602072256233604) (lf 1099005860212703240) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 4094124077) (lf 127550328553508) (lf 4094124077) (lf 4094124077)) (lf 136904835670185) (lf 837759151492251678)) (node (node (lf 50031738724379) (lf 8781343811501069385742) (lf 50031738724379) (lf 50031738724379)) (node (lf 5839118407) (lf 1126007667169984562) (lf 5839118407) (lf 5839118407)) (lf 16577642678) (lf 1116991674574110772)) (node (node (lf 475180) (lf 891794094777745428) (lf 475180) (lf 475180)) (lf 1695949) (lf 3490073) (lf 7822338307344378200092)) (node (node (lf 64324987412501) (lf 909835981346619414) (lf 64324987412501) (lf 64324987412501)) (lf 5973385241) (lf 3441023) (lf 891794094777597960))) (node (node (node (lf 783713206245908618) (lf 693631311784656908) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 16980091053) (lf 1108000964973576228) (lf 16980091053) (lf 16980091053)) (lf 1957999) (lf 819747502097350696)) (node (node (lf 86322065875085) (lf 1071934784022036494) (lf 86322065875085) (lf 86322065875085)) (node (lf 13490512069) (lf 1099005860212703282) (lf 13490512069) (lf 13490512069)) (lf 2056315) (lf 927843788759089210)) (node (node (lf 103365905588364) (lf 8560199058696801173524) (lf 103365905588364) (lf 103365905588364)) (lf 120410953392339) (lf 3359035) (lf 8657354760)) (node (node (lf 34638307680279) (lf 891797393312612378) (lf 34638307680279) (lf 34638307680279)) (lf 120410684874907) (lf 954852740864573456) (lf 134148203397128)))) (node (node (node (node (lf 188431) (lf 108856349081608) (lf 188431) (lf 188431)) (node (lf 8120639513) (lf 1044919782925025306) (lf 8120639513) (lf 8120639513)) (lf 6376054863) (lf 927831143637172248)) (node (node (lf 46182978224149) (lf 1098955282677284876) (lf 46182978224149) (lf 46182978224149)) (node (lf 96718788214909369626001440) (lf 945864778902454310) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 2007157) (lf 963864889196724268)) (node (node (lf 29140078370853) (lf 9076842997451894620174) (lf 29140078370853) (lf 29140078370853)) (node (lf 6241755211) (lf 9076870052035007725642) (lf 6241755211) (lf 6241755211)) (lf 139105000128700) (lf 963882481382768716)) (node (node (lf 3288703017) (lf 127550328438806) (lf 3288703017) (lf 3288703017)) (lf 134704470204565) (lf 3359067) (lf 107756703236129))) (node (node (node (lf 13624270987) (lf 137447141163016) (lf 13624270987) (lf 13624270987)) (node (lf 8254873651) (lf 107756703236132) (lf 8254873651) (lf 8254873651)) (lf 1908841) (lf 927831143905607708)) (node (node (lf 47832447049751) (lf 78067875889166) (lf 47832447049751) (lf 47832447049751)) (node (lf 5637767237) (lf 1099005860212703270) (lf 5637767237) (lf 5637767237)) (lf 1135041811574325428) (lf 1116988376039227438)) (node (node (lf 57728185999397) (lf 9002704743684521541652) (lf 57728185999397) (lf 57728185999397)) (lf 12322920488879339913230) (lf 3449251) (lf 1117010366271782998)) (node (node (lf 8855234388183685070992) (lf 111055640870934) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 135804116164807) (lf 3375481) (lf 693632409685573640))) (node (node (node (lf 7527046286980775231620) (lf 639588115316588556) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 4094074909) (lf 891820483057057828) (lf 4094074909) (lf 4094074909)) (lf 1117020815994978472) (lf 927831144039825438)) (node (node (lf 120407060603027) (lf 78068681310222) (lf 120407060603027) (lf 120407060603027)) (node (lf 113263121064130) (lf 1071965570347876402) (lf 113263121064130) (lf 113263121064130)) (lf 66528440295481) (lf 900819991971561526)) (node (node (lf 401453) (lf 1071938082556919828) (lf 401453) (lf 401453)) (lf 1679561) (lf 3359007) (lf 8043618172535514284062)) (node (node (lf 93091568025198314593222676) (lf 945866977925742614) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 1794139) (lf 734170311808974864) (lf 1071938082556772360))) (node (node (node (lf 1187857) (lf 882782497342259212) (lf 1187857) (lf 1187857)) (node (lf 4228341807) (lf 107756703334438) (lf 4228341807) (lf 4228341807)) (lf 69826438094895) (lf 927833893154439208)) (node (node (lf 103364630315148) (lf 909805195020877838) (lf 103364630315148) (lf 103364630315148)) (node (lf 127556839325892) (lf 7748542345840383574084) (lf 127556839325892) (lf 127556839325892)) (lf 69827243499579) (lf 1080966176089964602)) (node (node (lf 7449485359) (lf 84664945688598) (lf 7449485359) (lf 7449485359)) (lf 963886882651390098) (lf 3408193) (lf 78073982910478)) (node (node (lf 65425170161703) (lf 1107970178647621658) (lf 65425170161703) (lf 65425170161703)) (lf 137453652033690) (lf 1116982327450206224) (lf 891797393312530440))))))
set_option maxRecDepth 524288 in
private def p21408 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2dd618d82be8b2705a4190847480d701ac2c94b6196ee0cbc1834b4785b20c1c172831905952cbe0fe89b0964f00e404780f701d11e5e19083068af70c6c15d406b82ca01ac0aa815702f208dc2bd879715111e76230850d091e0f7c5a2457b876a0ee44d583b107560ea40b2815502ae09fc5a5812509ee09543ce8b77065e0c2c1f483e1048a15ec21645d3839604922e5c3e906e901ae035816502ae0704092406b82ca01ac0aa45c385122d8217ac3db05e916e608c8b7481df046407745b187ae2e2a2adc4110ab516be29d8b968b57046c5ce458980722e52272c53b09c9138e29d84e281e7046407940f1823203c2298c5370a6114ce29b85328a5b14dc296452f8a6e14ba270c53b09c1021e08e80868107047404140c982360322062c11b0189030e08d80c2818f046c06345198a7214622bdc5890af5168e2d785a28b3b16bc2ce45678b5e159a2cac5b90b29166e2e1859a8b1b170c2c645a18b9616822bcc5cb0af1167e2e9859e885b16c421645a98b5610b22d3c5a9085916962d3842c8b0b1694216429f8b0a0a7a2c1c583053d2bc61578b2e820b045c0824107822e041a084c1170211021608e80848217045c0854a73823a2e62165c2af05950c4e159831285930abc16442cf855e0b3a1bfc2b506fd0df615a837c94b314f459342c7855e0b1a170c2b105c10b7e15882de87030ad41c04383856a0e0a18bc2b3062d0c461598310862b0acc18a4581828a15ae14f85810b8615aa52ac5130a1d01ae0e481c503aa074c03581c50396072411b8ac514aa0dc42668375070a13641ef84bd085e144252ac3b9136501ae11b817902ca2f14035476389220cbc2454587853e10b43b1858680d70c2c0358b468b2728f452484610b26056411b858b0ba30dd41ef85108b2729242c981fd1325164e0bc81c9046e05443cb858b8772264a0c0c1810b162b9c5d48a528b1707ec2e88bc914e629c459c82370042164c472858b06e917462e8818302f229cc53888e5167208dc0a8858b0f2f2f141ba458b87520ed41718a6883032e840c08af1175229520c0c1810b161e560b281548b17295c52c8159046e055401480210036164c2c54181830217460b28bb88303060c0c0817b14ae296446f8bcb06ea174410089948ba3296423087970f2a133c26684df07be0f942888533046e17440ab85d302ce15f62be829e97970ea41da82e314a12f260978155023e07125e0c29f0b12161a5d0cbbd17822e845e1c02513392e865de8b39046e2f0c0148021003600942c589a10b270f7c23085108b170dd41b9830906160ec41d5831f063611ac19f85950b2616e42e985ab0b160bcc224877517412f0e59c8237177a2f0c5e3c02513412f0e0aa817908c22f0c5e2c3df0a1b1184286851308e2124424442e385620b8a5e1c18306ea0c2418583b1076a0eac18d832f067e164c2e9858b02f2006c09482f3089a124424542e386a60b8a5e0cbbd177f00944cf4bbd82ca2eee0aa8bb9825204825a3c37506162ee41d883b5067e2d1c2cb4bb986120dd41b9831f06360eac1cb4ba98272059409045b383922ea41ba419587ce0c2a0c9c193054a06522b7c5b30ba615ba5dbc24103912ed626d84cc894f14542534bb382ca055a5d8c3df06e92ebe2938502975b0fac1ba4bab83f207225d4c4c90a05164618c83068ab30fb418442f581920bd42c88558974f00c40d08045172112ce2598436974b09e429144958a7a1252290c4b50a412e8e11280cc974314ec1ea842c973f0f4c15c82f2973b0f4405a80c481eb0474023841501e92e6e15a8091073a0e020a3c21d028d16462c48590971702642088b8a8b7716ec2a6c5af0a992e660d4808296ff00e45bf4b978236087c1ee80c50aae13922aec5cd0b5e15722b4c2b1086d15162a285688ab70f5408c821f013203242ad80f09717046c5c545538b86154a5cac011011e003a5c9c581053d2e4608d80c9010e2e3e2a985c30a91155e2e385af0aad2dee0478b7a8a9710b404185ab0a8315042a54b8d8b66157e2e9855e971703242ad80f497130ea41b84b87870a0af25c2c3e706e9153e2a2854e8ab7156c2e585508b6f15042db458f8b72163a2b6c5450ad92e0e01d800e8b93172c2e44b818a8a15625bfc093001d1d4e01e80ea81030c740b180810ea51d7e081875e96fb024c5bdc03d001d2de60ed812496ef0ac41714b758b5a03d25b9c03900b52dbe2168b6f0a612dc62168b5116df2d6c2d24b6d86fe0ff25b5c2ab16d30a8c0c7457f8afe0a7a5b3c49309050b3615782cc96bb2d7414f4b658562003a5b1c1f912c52d5e01c80568ec715142d845c18a6e14ec3b1453f8a7e17022d6c42d0ab6172c2d340ef96ae03ba2ccc5cb0b31150e2a185ad08592d8610684c916bf0a7c5a88b5d8afa2d6e2e985d08ae7172c2b94b5983be0a7c2b985cb0afd2d5e2ae829f0a8616125aac23d14fd15de2e9857696a7118421b42dd85620b7229ac537084a14d25a8c5370a692d3e2e5855a969b14f424a829f0b6e16e42c14b4b8a7214f42384b498b662d1e2e98592968b0cbc1854b4383aa04925a0c38d06e52cfe1d48374967b08f459c4b3b871a0afa59cc1fb03912cde0ea81c6966b075c0e34b33806e01ea598c31906112cbe0098b2a965b08f40e44b2b806e003a594c18502b12c9e0d384450929) (ReplayFast.packedGroup 6 0x1ee63c5879f00262bc421882ca8f3f1e945bc87b88f171f2c5bc87ba8f0f05e428643ab97160eaa1c4c39b07320e223bdc093141e08f454447638026048444d81410f51164615a838306fa002c161843689bf0ec4035831f17522c3401389e4876305941d88b8b09be2ef454b44df88760be416f832f060e137c2258c0c8af7006440e450b88760be45ff82df000a12061978591059511be0fd87ea87cb2d5450243e19526226421d82f900260b2a1d8cb8b075605942258ba910a90eae55e8bdb104d0e265628b7912bd0c7e5598bdb10450b7621e82ca85b307f40e4421d82d221f20ffc31b132e006440441f386620c1a0f8c9990032202a0bfc99f003220420a1c493089901ae0f9814300d605fc27b83b1178e061416c85cb06120c1c0aa815907be057c0b48167046e162c29e8479099e07ec0ff81f1048a15dc10e857d178a1e2c3bd8b270f0d0b661d48b6114d907ce035814302fe0c6c0ecc01b101105fe0b28157046e05fc0c3c30908ea0f7c285417f82ca01ac0aa81850896050c1d8831b108501ae0a183b109ee01ac52487910f2628fc18d8ba1066a0c244c983e107720dc41c3838d0b4e150c29f85cd02fe124c23c84cf099607cc272417f88e611bc0b3851880d7050c0b2806b02aa304418d817f151e0cc45cb417f82ca055418d879f0642224c18f8157046e05fc0c38b4b07ca0b642e58a0503b225545d88b2683b30dc4092838903b209542c342d987ca0ea41d58bfd16ed050e1d8814305b215ec16e8763090229b25a1c1af032129b6183833117c51d8e16e8bd88ba3124c184815908de0f7c11b850a8b530bdc16f42dd85ba06140ac823709020c1c184832f07be162c2498479099e08044cf858f85f20b7a2c5c46f0a17144c2854481830a05542358bef09050b761d481850ba20b742498bbe85bb0ea42418481065e130c16e801b05ca1124408457b85b215ec0148a6c8af70b641b6818b08760be416f832f060e0c6419082cb0026222216cc16502aa061416c844b0a5700a442444df88760c6419082cb08e3004c3db444b826e048216cc16502aa06141b682d908760be416f832f060e0c6419082cb0026048409b87b685b305940aa818503170c045fb41438762062c0a18c0084b70c6419082cb002621ea0a1c3b10316162c16882b70286304c5234143876229241f287930f22124c16c844b04b60bcc0af816706120f840a143e587ca0cd4185444b89ba11241e9837085e7124c12d82d902be059c18f814285b3061c295848084b7124c0ab815508e211cc13f817f0826096c0a1c5870b52137c2c784490896050c179418b82ca0b64217857b02ae055413f8bf9087e1d8c0c58c1106320c845a188950026303e17e82ca97f305940aa806b0ec630441908c1916870cc45a38013003a1ea23b1c3b5077226aa2bdc2d9085e1d8c5a1876302ca01ac0aa8c1106320c842bd801906e21ea41c28aa380260b3a2b7c89b17b61ea216ccbf902ca303c0ab815504fe307421f843b0316304418c832106e20e1416782c700260b9460b889483172a8c1ba82d908e6008c0ce84950ade062a16ccc0d06060b9416c4c1d9832306e013801d0fd130665508bdb103d305e19882d8981f2fe46078c1388762d0e17c82df065e2d0a608c30708fa11ca607c06b02ca055c11b857b06ea0f7c00c8825092629542384c0d86320c841658c0b802622725f9c16517e52fe61dc83b513561d8e1dc83a90ba215ee4d8856b97b61fa21d8cbf9076230340128c1118261d8c0b3815f171613dc0ac80211816172c21f8c0f05be0b940a381fb03fe07c412285770af608763cd87990af9051e09784cf099a006c29b8283043a051c3ba856a98232e2c1da83a9004230444cc4c13804a304a60ac567053d304e0148b8b030605e44cc8461181e123a3b1c025171611843b1831b132d30465bb8c0f865e0d4c5d088e0981b2fe41d88025180a2e2c605c029133130260fd8994980f14fc2eb4c0585f2300e1a382de97c7006c40545d185f20b821d8c3b117c61744600ca41004e264a5cbcba1172d2fbe18183748ba3059423085d102ad2f8e1d88bf917162f8c16f832f174228fc5f182df065e10ec5a14be385ca0be42bd8a3e971705943cec15702aa08dc0bc879c96870c1c18c8be3058d16d652c85190b9216d21d8cbf908c20ed41d583b1180229045c58bef151d2a965408b4315492fbe21d816517fe001417e82cd05960e1418c837307be2fba600c3a905c22ddc17c8bfd865e2ff40b2830b1716055c0aa8b4b024a04841f0879f04aa09fc0cd82150b0d2ffe157843b086d2ff65d08a3e97f7269c11e897e97f311dc035847706020db45fbc4f703012fd60b4832117e72fbc1ef830897e305940924bef82ae11d411b8a5497db0c6c5f5c307065e2fa616f82e50af52f9e17887fe97cb0c6c59d4be3870a0dc25f0c31b17bf0fa41844249848e09225eec1d70389092612482ac97b705945ea4bd9876a0ee44cc4bd786360e3c15f4bd5828204825c5c31b17160afa5e9c5cb17a30c2c1d48b94968b2d1416f4bcf85ca0aea5e6c35305bd1d8e0aa830708e605e43b14bcb84ee14925e4c1d303892f161c78370977307540e24ba186360c1a5cec5430bb52e6617282de8ba308dc2e84b97951e009c4d44491889212442434b95865e2dda5c5c36f0611)) (q (ReplayFast.packedGroup 6 0x1486139852091ff00fc1a7831285e70d9417948fd91fa23fc19c833b15b123fe574833315bd23f648188fd066223fa5ccc2f105752b5656e82e915a92e5e27a84d4972b0c4c5c5c35f05bd2dfe14c811496fb0a5408a4b79836609ac1564b6f87ea0c525b0c29501c604422c8c4d10b212d761bb83c496ab025c1e880c48aff09f4106857e969709dc2914b4984660332128c43108b5093e05880ad0456033a0f5c24f054209420f4c1eb054e07a20a9c46908f6054a5a3c39106e52d16214828f16dd2cfe147853296672d6c2994b3181260fe40734b2786ee0ff2586c4330a112b16219850701c6142255fc21f07ba138c2e2c4950b6e1712182c305065e2cfc5bb4aa582ae11b42804aa3892a16ec0424a8f89aa0f12536c46d0249297e5cc82bc8edf00e407b805e8edb1114090476b8eda1dac23c876e949700c45c845bf876a0dc2293c5bf16b614c2265c5270995291e11f8158940b0c6415d49e586ee0e824cbc6870d1a11ec33849578d8611e435e489f830a055244ac1630241224e11f81c8910b03e407e8271015d21ee24984728fbf0fe404983808f970894102438980360e223dccbd712511e7617282e08f3700644114799852a092a3c5c9c5004a2a223b1c3f901260e0a2e8c2690495162e15a8b7e8a170ad45be44df87f2144226ec26f03560ab2267c77b0a110cfe19f8b490929113e26d844e892307ec097448182d205521f2c38d12c10f86190831b11250ec61748802871300943f7437985e21fba19ac01b0fdd0bce1ad82de85872d74299425b87d22f4a0ffc01b0f9107c624581bd00f5061e503808f12ad05fe1ef8372828f005c40f406b903e00644d5406187262dd202ec1690099013e1b882e507520b82009c05d009e051c035801302fe0c1c184833107be297c5ba838500c20e020bfc05d02fd0186049806080bb013c0a3806b0026061c0aa815902d208dc0f8830706120cc419c83df11c6220452081ff0126017428541ff95e210cc28841f188d6120c19881f0830f013c0a38013030a30020bfc01303fd051e0358013009e05fc0a3830706120cbc1ef818702b208dc2c5847904b60b0c1c183a9099e0804604425b97d228fa0c3c30907be06141d887cb147d051e0bf804f00260c6c51f818502b205540af816708d6120c1978335030e2ddc4cb83a90402051a0c3c31b0f321e6c168818682ff013c009825b05e60c1c2e8832f0b1e05fa179c04f04b6055423583e509050b0e04980250a15096e027806b002605e40c2818911ba0ec412d830718220cbc0b4887b01122cca12dc32110f62bc421882f704b5061e16f82f305ca1374224406b802601ac522801300d62f0a009c04f002605940aa8c110636061409ac57b1351004e1bc804f02ca05540c28157030e0e240b2815502ca304419083190312061409a843b00260cc418583df07020e0c1cd839907522d1c002801d0f15004e44a801309bd04d60b28c1106420c640c4818502ca1d8c60c833106160f7c1c0838307360e641d48135168e2f6c16187b8830f0de4027816502aa06140ab81870713024c5fd80190ffa08f440d418782ca05546088321063206140b2818708760be42408491002600541cc8125113e076c436418782ca1d8c1c48bdb030e0e6c1cc87d316f220a21c4c79d07120e644ae8b79157d0de6027816502aa06140358379009e05940aa8c1106360c8418c818500d60f8418f444b8636112a3e5c3810f3f0e145ba479d87020f7c17b8b4480c3266402ec9f703b22942000c061000201723c3c3470b511dee13985248b6b2e541854591844e13c20c0c18100b114ae1a3850d85f60b7a240c43b05f2120416f4471859a0d7c16742098dce081e10482a3040d013e2388029009d142e4be8b3d132912461c082c707be2cc20c0c27502dd013e2388181009e2f8a238c181009e3002225c30907be0e041c282be8763024c4f98993147a07660fe8b2c83032fb41d8804f0301062e1cc82cc830306045e381d90896300c2308bf50a160c645df82e50316124426d879d08d6113409e88150f4e10f41cc8aa28317118419782db06160f7c2c8418180d6298418084f703160c1c19782df05f206020c5c06b06320c844428013031610ec17c82ca8763013c52483b117da28fa1d8c06b148a11846028a4717ea21ec009879d0762112e18383e5865e16a21d8c31908d6300c172844909b6292c21e8399059d0eae26d849087130e6c0c3c2f70591013e27b8165009e0c6c184847508e60aec15f81250242101413084a50b6904d655f812503aa2a1a027c06b076204d41d581650712055c0aa827f02f6013c0c38b8b00522bf20c3c16502ae08dc22583e508e2143418c81868a1b10ec167839b07321f7c5bc885a87cb10ec15a846117e610dc18c8005181d0e2603583b1026a0eac0b28389152e055c0aa823702f214340b2815707f20f921c4c16508762e2c1c481570ef60e041ef830906320c8460582ce89bf10ec167839915490eae5de8379953e007441141358762059426f83ab08960de4295404f82ca0c840278593024211cc08c8267027204d45a6437982ca05540c18157046e11845f98bf506320de40b2844b175221021bcc46102f2112c3c383df06160cbc1bc848a8f171e2c578879e86f30d941bc82c9058e000c00a843d0f710de61cd839906f2) (q (ReplayFast.packedGroup 6 0x2f9450f417f827e037c5f2896a827f037c09f80df0f22120c06f87d90b8e05fa3ecc42f003e31e44824791885e10e4573801f18f224022e3c34f02bf007c612413f98d210bc0af8ae1071a04fc56c4483803220ca0afcc6908722b7206fc0df17ae037c18d815f0b8e120c3c88793804a27ca3c8c08f0f1f00944a0448381be120c3c6c31b0ed9057e24180df06362f84634876d02bd120e06f8be5004a037c3c7878d0636120a3c7c0df17ca0094047895d0f1b10e425445c787d20c12254c0191051120e5ef8a0c82bf251c04789f681bf10bc00380df071a057c15f8319178e0f7c18a8c69009e12a459a823f1615057e0af80df071a1e74634896d011e28ac624837083df00644224167852e063a0afc0df071a315a06fcc6901be316c0af804f14d1057e63880de809f0e3c0278c5e827f001c60e40df81be04fc623823d1756290a09fc0df085e311c09f8143090608f463781c9038e2ca40af816703ee07bc3c8879316b1120e524823d175504fe634823d1756290206fc8b501be04fc1d9c9f9011e252209fc13f011e2f6c400413f97b61f6206fcc69000e037c09f89f7076627ec249848307be0dd41d483b905c227fc172844909b2134a241c493085e0c5c197834f0906232a09fcc69085e001c04789471846253c09f83df11a904fe249842f062e0cbc1a78483115d037e06f813f0b8e124c01288b907be0dd41d483b905c20b9422484d909a6284a2e3c3b3085e1db418c88ff003e29c21d9c42f0287001c611413f98d2001c3c6878f11720f7c4388a2f092630841c3838b06ea0ee41d9876d0572150c0a184490b8e04fa438c42f000e1db418c831306a2007c5c440df90e2037a46ac37507522fba438c42f000e0d045ca40df811e31a400180071172037c3b68319064a21c402f815b17aa1f5a45cc42f000e0c5418c876d82ca1db245acc69085e25dc45a8439117228c400f8c7911b122e621c8c69085e001c04789731842007c63c88b8916b31a421788b5145a007c63c88d4916b31a4217808f12e2007c45a8c7991fe0d3c5c54c7795ca02444b34b4787fa14424e0c9c101262602495c9c1012224aa4b5c969087225aa50fca210872287a254c1d7072210bc5a384a916692fc6494808f12fd29c645b808f11ad28e62928508946b25f4049899c92f329c404989f892ef25e40478976927b16642ab80c6926724cc048808f146924ce4ba80931279172e499808f13110b5e1f4830b05ae172a497c92f011e261251bc9270122267209fc13f09c125e651c8439146d25de4bc843912ed2e060ea8bf08b9f00a44d345cd871e0af416a83708a2b0fac28a45a38b4617322decb810b9d15b60e98872828b29640a2856d0b7931d61fd831698e7074c0914c63803a318a52ac1d30fb912a611b83df14aa12a256bca29047a2b5a638c1d317e131be11e815698db0b9c41b4a6d871a29b2635c2e7102105fe1c6817e98d300740148c67804e1fa2632ca57027a28f2631c0270fd5318609c881c985304e43f44b8998522e223b6c76d057511365ea844d0575317e1c782bc813f076c1c9809e90970064425476d8eda11ca62ec027003a1fda62dc38f18ad316614d811082ff001c217817e889b11ac2264c57800e308262ac2ab054e05ba629c1b502dd31460db81bd00b5313e1ff8316989b015c1b1805e84df09bc0b74c4b84d2079a624c23d01820722623c23d176531160708c4098870a441564c4184da03ea61fc23d166d30f618d81f28ab30c6c2ac4c3b91a2235c19888ce9873230411e88ba986f0e9c1bf4c3585360452619c90303aa2482536c1d514d93096612801b186300943de4c25917e00643e141ff83fe23da5ecc8f70052243228ac515048214025c4cc2511dd2dbe00880ae8f3b2e243ce43f587ea2f645b74c2f804a23023cec79d057930b6012899094db0afc53684a8985708fc5d94c298052009c45f4c278482071a612c0251185308e1a68b94984310bc60e4c1f819e02aa0bfc17f062d22e61c6838f117130761b982bf07be2fde18c8314977f046c5fb45c38a6e170a1cbc3d7072d2e9e08e8bbe968b045c5a242f582360bd22c1c27d0b05169e08e85a68aff09542bf449587b62e9a164c357059106760ce849496ab085c5aa459987ba16620bac41702e9053e21e8015073e0b320a6c14f055605320a3c023028d3066230848695d30f745744bc5807e2f123b7c0110edd2dbe2328b6e982f0a640884c13846613d2164c35905960b2421e83a4981b0a94155820298170f6422084e2981309cc28f49118356063a2c1c255041a160a24ac47d0929242e485891b06622442602c2ab055207922ccc21f09c50e5e04c80c9072e16642a84c0182c604921c1c3bf07052efe10d8bbe97ff10e4273845897fb10e4273845a86130f9c1844b3f88522cfa0bbc04302ed12b62568524977f00bc0d28bbf01912fee021808697f315042c14bf78166084460a810a94cb2fdc4a8838f14c92fde1c6839112892fd611580a50199120e0c4848297e708b425884f497df0b841ac8b7697d30c545ecc357062d2f4e0b88698978f0e3c1b94bc5869e01e25dfc55317252ea6214828f021105d61338518805b027c01682bc82e305c41548174974306a424a4b8f843e0f740638b8f0109169e20685a695d3087c27041478042051a56fc3eb06e5) (ReplayFast.packedGroup 6 0x9c00e41ef88ca1f6206cc46518e9007600e80c101222f5c0f7401d812200742ba40c18f26001a00ec027000e124c232809100322f844224007800e007404885b313b900760138501000f024406080d9137a00741c7800717ae26fc1b8837307520ed41ef82bf057a272418c82e505ce0c444e184d3061e136425389c681b303642e6801c81b303040488c2b1331030601380c10122171a060c01d071e03041b8401d8b9603643af801d0a2d1d7e01385cb81220364120857580321ffc04787d68183030444942419306023c49640d98482024406c89dd004e0364280c0911095090601385b301b3036412085cf076e2eb2120c57504820fac03085008aeb0fac5a08c5d01b302442ba80d91379140628083728aeb02440bf8575135514061c281c70b9614022d9c0291371167600c881a8aeb31245d64483845e033a16dc3e717a22e1205bc3e91561024604882db016e0184006800b09061efc49b878b0aea05940ab802504862a322bac38d134d120e0488bed09050b6e16d809301220db443842db85b6024446a89c0876707f4407437b83f207f455c4305874614a2048c0b718e2024216dc04f01230ecc16d8091000e0c141b6892b003e22c41a782df16ee0b941bd8574860b0ecc16d836d06090b6e1d988c305b6124e0058061001a10da1c6c165113d0c165f68c7685b7124c5f083b30b3a119416d8019107e03661f58243175a02f406c42db88ca118c05b83b300c227144e583eb071a090c56f8bad138e2ebc1d4830513922ddc16d89c28b3b0ecc24144938766124c2d94449804223221d9c4490766009405b83b317da24bc0b2889f0b390ece0058061001a0ecc21b449397da124c05b8165113e00942ce4493804a24ba224cc47016d0b6e18784e705b6134a1d9c0b717da0ecc2328c2b142a023c4b24305870a0594249876d024a0ae40e5830508910ece4ac808f14110c3e1ad8bfe860b136425e40b7860a28f440c823d1326018405b83b301a2003400587bf149e07ac1f58437175a0ea45bb834f061e043c3af88dc90330c1405b804f11711e4611f88188f1b005c3f445b392a6023c50143b38b661e345f683b28b6702dc5f083051485167600388af0a290e361c68ade8a8b15142ee4575940a0c42294c4e70979145e3e6808f0fc9145649a808f1315140e01088c4860b1e3418280250a2a140c3c84515800e22bc4d045038f1a00944ca80b7060a0b443c989a507d614541208adf184e2edc5d685b30a0614041c3820d0a52145c0ef83bd0b3a15d23c9c061001a002c3df43058f1a02dc012899b06360c141f487908f1b013c05bc78d016e26723c7c3a309791e3604f80b7816e28dc05b80910f1d02de03080b70f1a24dc3c989a0928f1fd400d89b2926f00340058463086d1e4e05b801910251e363c68793146924ce44989908f271e340498792860300641804801847e285205bc0b71001249e4d3837d80361faa180c025103502de005800d00c20c043df837d016d0c063c68093060221c643889c08997132c4bf88ad80361f92265c025085f00643fe43018f1a25e418d809300c228d4456830103fa2f740e289fd03962dd415d838505ca10bc25e82e1140213641d484ca915b0efc4564905936e23fe00d87f891b30064012882a8f1b2fb43c6817f1485230e46a892a918324d4012895e916700944ef48af88c6308a1bec00b001a01841df843705c22ddc172830f170e0df2456cbcf05c1203e4c781f91425172e28985ca9003265400c88068907120c4df478d97da294a05bc78d100228d405b81fd1125200611e82d91672264a3dfc465086d1e36180817f1499172e0e584be885f004c4bc81d913350c0653b809313fd02de500809314f1018663480b700c20c0449689bd011e04fc4c14301860231a403080b718e226f2180cc6900c202dc4cc414393560084461413f988e266205bc0b700c22fb44df813f118200844d340b78f7e0184180878d016e172c21c8b81131a023c49b40b78f7e0184180878d085e001c3b68319063624bc09f814306260cbc400808f115a02dc49a4801917602dc4c547bf80c20c043c68791924e023c4be478d98e2013c180806114690c060bf8c4700c2264a0bfc23d039204b40ac40df988e266a030c02500c231a45208bed003e018463488dd148204fc52140b783122d9a04fc019101d01863c680df00c202dc048809f02fd037e00f80df013e0064419813f0f89037e04f8790816f037c46a809f8f1a027c0498c3f003e22bc00c80b717da200205bc13f0f7d027e3c68c3f0f1a22bc04f8bed01be31c4499409f8f1a007c45780df060204fc4698bb9116602dc04f48af987e31a400c87ff01be31a4049808f18e225ba3c6c8d917da22bc3c68482915f236400f878d115d23663c8878d988e1e3246ac02515091e3601288d511b2284421c878d1419236606f8093156e10e43c68ab291ab31a446a8093140e282409f801f1199235606f8c6915522a7c09f801f11e522ce047809312ea04fc45948b993e6023c4a048b5854a05ba3ecc3fb0629037e06f8bd70fb104fe2178c7881bf037c09f87d90636250c0478bdf13e904fe09f878d0fb31f6445a80df090522d606f801f115f00942178c7911d521c60128a028fb3037c3c8cc690b8f0094540417f804a254a09fc0df027e0c6c0bf808f17be)))) (q (q (ReplayFast.packedGroup 6 0xae454a8841026e298a12cc2a7055605bc00e84ed06ce062c16f84e9086608c41168227054e0a8c3c8825904960fe43ef89fd8956141a12cc2a3054e089c116823109da13a400e836705be062c3c8843304b20fe43ef84ab0a1d1e4612687910d8a19d436386c9006a161c3b28981027227360fd8858930308fc41647918f2219dc33d867903820bbc4178c6d10610bbe56a82ef05e22b424a2c80714a20bbc52b47918f221a5436e86f3023e00d44038837902e07ec40247918f220b7401a81c10d2e047c63247918b0e047c34981c10ecb206c09c88368b0f1e44403425986ce08c41168227054e03ec12c863b0c6a18c431b86390c6600d40e0811f100d096608d84ed003a0d9c118822d044e082c12c8765012e026436286750d8e1b2434886cf033e09f41ed84ab0db214e420b85868ecb062c4a287650cea1b1c36480350f9e08f43ea418b800a10c40c547658eca1ca45b5806f139a047c33b8679130219324e6c6930d2a193c4c0c1c10166034c4c047658eca047c34986950d2e049c0e0803510351d9633781510cf11ca6338811f0d1d00761b1801c861f07e40fd893885bb19dc01a86de803b13a4276849f000a10c4118822d044e08cc10582a706ce0b2c16f82dd0782007430a86130c36187431086230c3e0ae41698765139a07e4568401d85be10c400282cb061e007439486c8803b0de44fd803500390c3e16f8431000a0b2c28b8729061e190c07f8051004e1d724fdc67701721a0a4edc69b05a61a7a394c6df0cf61c3c38680b913ee026c394894493331a5c04d811f12891d764cc82d30cfe1d7434d49998d061a7c3aec035023e1f9a1e4c3c90f9a0de43ae47cd8f9a1b9c05986628f9b02d405c865486f327341bc89da8ebb0f243ae867b0e1e27dc4cc81370fdd1ca609b87cc861f27ec169867f0e360c3c39449fb8d061cd438f830f806a0ae418746438c76190c169863e8c83026c04b864093f3010c0b680ff0c16012c30249f7935626dc1da89ae92ab1824093860e8ecb28fc4aa81d314fd096612c826304be1d9211dc23b085208f411f8545820e151429849f38a7a069c2be49dd884610a43a149c58946086427049c1804a2412073c00b001207ac14980e6934b07e435649a186060dca4cdc31d086d26560d6818e931700c401786c90cea115e22b814c813b027404d860492fb0014004843306520c4c1ae805892db25b434845cb886207a411585ca92f7002c00280090dfa035432c497988620d7c1b08458928b25044a287d1129a0bc409e867a8c030bfc22089791012202c173860092f3110409e8a3f05e2180638a84430e2511063438689088219ea137c005001610c4137816f01560a9c13b81490c021c5c25d86d90d1600cc3f049778e0a11fc357497582d221aa457c8af12e9252e5328a6114ea0e4c4a5497594ba08f4500497182ca1a424b7c16b06422f4a4b5c3ed12d525b634e809d0c6525ae12186fc927f24fc0e98a2092d306cc0a4495f92be074c0ed8af692bf25ec0ea896892b309dc4a8c1b702dd09ae002800904d605c46298058914b01640b84879835606422aec55d02e921de43b88a5047a21e243bc243047e21da43fc16510fe0c6c441488f8dea1c9c27d8169111d253e010810a911f059444749498e3a026430e4047808a011c34c43f388320fca2e8c2950ba124de0a6866f0c161a9434e800b000a10c434884bd015e128c04d87e112a205044bd4935904a21640fd8836925f06a4042439b802a0e6c23840e781ce09b4126483b84f203ea3f0c7e1100e20540eb87d08fc31f8441d81db0fa91f860ea81d30fc1215e42b881103aa20da495c357181d243e1ab82ca91ab119463c470986b20d9460c44378e0e1c2421b48d38a6e0a245c948c98746230e1df8bee8ed3060c3474761846e071a3aec7610ed202d43ae4761817202cc3b048b982921172458c8f111ee0cc447748af848608fc4fa489785460a840f24611884a14dc0d4847916bd077610681c103b90b761d182dd0749168605180cc87e70c0c20385a50b420fca306c6190c1a003c30581510c1d183630681510c21186630b8619001d168e2d185188cb3195c32c800e90e30ae43eb484b844a033a422c28b021120fe1108c42903310e41ce837f0a520f1a3ffc0fd01551f66469890f07da24623ebc7d70fb20fa41f58b008fb32c0c1f68afe8faf28a451383e714491efe5488325112d1e4e5648a0f07da2ab205bc0b71576282c1f68aa8816f02dc1f583e7141102de05b8a148f170c34200476d941e040c4d943e587ca2a4c54c839112a90f963b683e512b51db61c9838f156d1d7e12a82150af9173614b81b10559172e25c827303c9171e3928bd308d21c822e1c45f08b206ec0a445b3844605222bac431045208b422f45178d921b3416986d08a2b05ac34b450188d21c9226cc2970405129e0c181891569124e35e868f08d21b021fac287177d0e5e21085c2861f10441cb42d78a6e2d12120c46507e907be02081ee81b3010406c413f8456079a06fc2b116550306135824a80c30064415401d804a207a006c0191059001e030800d0016001c5a9801d01be030409f85cd125e30f428a413f8122037c00e824101822f5c4eb40df827e024400e80df137904fe06f801d0b9d037e00e813f000e124c23282d701bd04fe048813f003b) (q (ReplayFast.packedGroup 6 0x13b422e867b06d22662276c6710cfe0024219836706be0bec2f2807b062601a447e88f703f6248a274c4e90a560f1a274c6090cee1a0c4fd83c109921a321e0c9c9134607544f642ff86ba0d642f281df806219ea00ec1df0462007415382ab06b60d5c17ac16f058319f412cc68708d619ba0efc3c1003a13a4276849f045a089c119820b05460bfc1ae835906b6096429c81df058215520bbc539081217b436f86eb034a0f6c2228811023e074c349817717210b062048573078e1b7c37582d1088a0bd40e9881083bf0d741ac8539081210c4002835705960d6c5f782c10aaa074c0e787cd022a01d42b986e70dd61ab41e8847b03bd15ce0fe81f9105515562aa87f287e30fc449a855598521f9a1f8c3d707e2264c20fc14113610fc609b883285ff1b14309835d06b20d6c29c86c905fe1b521e0c227046213b4274801d0d1a0d741ac835b04b214e438c874d0de20bfe22289348583205c40285a303f61b7a12cc01d06ae0d7411983f10c39077e29c80c90aa215542b985b703be096436f8a590dd5096629c89350fca04e42f886b10eee0a145d3401d8462007412c867f084a1a3212cc01d045a096436684250db509661518233044e08b427684e9003a0bfc15388370582109412c42c18812002c00286e303821f8c37b80ab0496038406d872b083a197a12cc231003a082c11982ff106e10ac0048433054e0aac12c836706be180c1608313034a02545c880c9008615540b68541010a018c19b806916d61ca44064259803a107c113823109da13a41058233045a0bfc41b800b000a0a9c15583c10de21f8c057839f04b10f261bb84be87830b7c276822709d2007411982ff106e1024002843106d20d8c16583c10fc61b7c37585a3088a29521e0c01d05be082c119822d093e13a417f800b000a0a9c1558095015e0e741e0816f07921c3a41bc035005e20d4212860306ce1c6241ac70b06ce17d2419c13d03f629f21ebcc65026e050454342ff8c3e1094316401d84660a9c15582ff003a0f5a405c0330c35007611982ff003a177c1f8861d046218241168613044e185427484ed023e0d7c16f861b006620dc4a247e38fc610222dcc941027a25321f8c2330462182411686130016001400482a705560c641f884ab015e18844fc816f0c16016c08f80ff013a21aa1f8c2a7055618ac23683d782de182a17fc01d046208b411982a705560fc417f86750bca202c0b6866f04ba0d7c33e804907ae12ac236868a87af19d40058005015e1a0407f83d70136103431887790b71202e11882ff003a0fc4405835f0cf9202e0028009054e0aac18c883285ff0bfc1f8801d000a002415382ab005e202c1af883382de016a405c16d10160d7c2f9480b8bce0d943c8c46b0bf90bfe1f8801d09d213b40058005045a08cc16080af073a0e7c17f83c517dd1c9634c888f0e491d9637486d303821bf22dfc13910190b0627484ed046208b4113820b054e0aac16084ab0b7e19dc33a86810fc6026c3ea45bf881216fc3f187650dca026c3ee81390fa116fe20486c50bd61e4436781a510561f4c1eb81fd0132031c31a855501fe15045fd42c1800a10c40048433097e0b041cc835f06ca0c4c0b7805b0b7e102440587910d960f84410480b8fc61b8437784670dd516fe345867d08ce1a1a160c385001210cc1d182c1062616fc33b86750cfe19f43f18835134220ca3f1c76503f61f8c40b4765900a074c3e945bf874610242d4880b1056207c40287d310460f040e983b50da10fc600e84e909da00142188231045a089c16f83f1059a0e7c0c583850b7e1b7c33d85390eca24d44058139100d16fe2df8035133300c42f245bf85be1d94405883d106216fc41a480b8f22202c3f181d30cee04e43ee480b8052202a3c8c6c50cea24d40fd8139102d1d9616f882b103e16fc41143f185be007427484ed046208b4113879107e226643b286770bca00c42d18935105e074c3f187d2905f20bc17388308fc7074c0fd87e293331b1433a85391412168c3f289cd10491f9609c881d05ce207a3b2c5391412168c0e987dd0e2304e43e945a3901631ac40443f189da08c411682270dbe19ec364853907e21bcc0e084098eca201a1f8c22d0d9208c433d84ed054e0aac151824b049a0fc4255870d02de26621f8c4f701a21b2424f8431097e1c5c1d1826106da0fe438884090b460fc23c8c01d09d213b4118822d044e08cc10582a7055609660058005015e0e7404a82df093e0f040b782588ebb19fc33d82d30d0514e601780350be10de63fd87f112d61f9212cc2df04b214e4364851706f114e616f83c90dbe1a5c38785f1023e02e401787e687930f6c01a80c90aa215cc1bc89db023e09740ef4379806a202c40f813905e9096616f8378803b13a4276800b000a08c4116822704660a9c15582a3003a02bc055839d073e12ac1b382df140a0da41b183c102de09641bcc6750cf627ec3ae837884b30b7c0b7879107920964370869308d61baa1e4c6910d9611ac36a425985be10cc1e4850f04961dbc06d8258879310cc004831305be0ff43b780dd04b302343e683c900c61d7434b87170cb609740cf853907e900762768231046600741b3818b04b2182450084ab140928264a282ef0ec92816315836906c6189c233861c94030d9c30d862106d20d8c313861d088a) (ReplayFast.packedGroup 6 0x3dc5ab404187ee01041a0831085f30be441f492d80f2316403d4771826e05044ae4759925a1d6449c475b8282257a3acc3b512611d5e2108998881f1d6c3ab840f08221d623abc75b0eae105c3b8475b881a104c20a875a938b091c28449a1823a150a4cdc1410fc9266629b8b70895b09cc256498b823e20224aac5390e21253604b80990d9d25160dd814a90131f742d182f105d229aa3eec80914c604f451f47118fba1c443e8492b8f4e1ed409c87a8858714dc161475587a60f6c3aa4233846613ca451c7e9004e207a179c88b05e6209a445c137027221522b6c88b0ada228a441c1651105234e29b828316661d7a064c03501911576147853081e71574079488f86c23062442c399070122061a085a8879314141e4485b86b20d9c03c4851868a0c4a41fc43b12560b7a15ac2b516a515fe0d5816e8af309540e0857f0af209121f2c3e5026e252a41ec2110172031206ac0d501e120de1498b78906709a441f482f859216a2414c2a10552063a406c58f05f2203240ac1ad16d20522406c015121d0ec640682e7076120365f38a2c90170aa415581e68ff3022402c43bf93c20efc4eb47f7873a1f7a2c6c885015913be1ce837e89c710842c64177884205da257c461091111be25784ee883708bc0a4426788360a242628531180e138a079c41704ce03ca187c30f08de24a23f1cba9171a2e823bbc3db0062085c04b8b908b772e842dd892e8b4f12ac27a4281850204222c6c4c30a610f5625584f085df0f544e242318466033a116c5a70b1a2e7a113c23309e105de2648530827705940b4888080570aa40a4401d80560d641168227003a1b14119861500560bbc218823104160a9c155835d06b611740bb401d80560bbc00e8431046208b4119835d06b20d6c22e8775027617ac36a8777088a1b223bbc1a5104a0b7409386aa8eeb14e440585de88df07f45b141f783ee11bc3fc461d834e067c351460d8d6a1cb423d87328a6b002c00280090c19145e40d85730fd107de2b982011079030e12a82610e0500ae177822d0466030c0158613131600d42f583670d91030e11882ef003a00142188009086608b406186cd0eea0b7c36481f706d20d8c36a845d06260b2c36584451082211c42682b90a2e0c0c36789e50da507de119822d0462030c30987750d920f6c36682270d8a0bbc00e820b05560a8c2f5861d034a2dac0c8806308ee160404284ef0812151c2a484c116b6154c06381f70a6a1b6a3bac22d0186089c36282ef08660aac151836706ca187424381908c3b17ac36680090d5601ec09380690f850b7615582a316d606440318477154500ae219802b05ba13ae1b2848685bb00ac119822704620bbc16e82a7054616041eb81c109d51606218849708b913ae27580350a721bcc1b48c19049913ae00580050012186c30c8033049a177c1b48c1883a310cc247402b8466089c11882ef05ba007415582a30322074401583d703820bcc27585810c3a183c30d847d0066189c1b485de8c3b00d429c86b106d211f438945818c3e00d438544eb85e60f5c004836700f613ac276c60f005e17a2275c18909d3237459b88f885e72af40a08a48805708cc11882ef05560a8c0c8822705ba0744004843309d20d9c1af82fb00f60c4c179802b0bbd0bce017861f05e6183a274c431001210cc22e82df06d20d8429c807b0626187c30785df05e701a445842dd8c2a0b7401783670bd907464aa8127006a00bc35883670bd1030e17982ef003a089c15582a30186074436182ff03210bce00e82f305de049c11380c30de1114e219849709150bce274881a83a31bc409dc40909d207e42aa40c3803a1f8404a82ef000a10c40048433044e08cc10582a705560a8c2298857081213a409c813b0eea20540e880c309da121c1b4836106ca0bcc0b783130596016c40685a31012266c3d340c388ee06440c2860f0d5a07e44698553018513a641481d51009114e29b801d0fc2025417782270466082c15582a3087e0bfc0c884ed08a61ad4371861f050a066c093811b103620a40e8858088a714dc177801d044e08cc153847f08f2183c35686bd05120da422985e90d6214941ed86c104c22e9a17fc433092e121a177c01d046208b4113823305560a8c33a82ef05fe13bc275867f09d20644338868d08fe13b640984ed107113ae17f8231003a10c41ac835b08ba13ba17fc2ef045a08c433a82330c12007410582a705560bfc1ae835906b60d5c2f2867b0d0e0b043f083db035205b404a804317210bfe17f84eb05de08b41188675003a1a3442b867f000a10c4219836906c60d9c343848705960b7c33d84790b4620bc276c1d510b50bfe118867f09d60bbc1168675003a002c0028431001210cc113823305560a8c3f08857015e0bfc30e836106ca0c4c33e82cb05be19ec1d085a3105e0ddc0ea86850606214217fc60913f61f9c3f581d50fed0bbe11882330c1208b433a8227003a0a9c15582a305fe13b427582ef06ce0d9430ec6870bca19fc00484330d1a121c23c81910ce201ec0348c3311d10bbe30482ff0cfe046c33b800508620b7c33d83db006217941b483630d0e19f4165853d05de070433c824b049a034427b83f30d0a0fe4295c3c309ad13b611882330c120bfc33f822d0cea089c33b801d08620aac15184ef09d20644338868d08fe))) (q (ReplayFast.packedGroup 6 0x293450980e50b26228407b8bc912c5042e005837f1632002c1bf8ab907be00a42da8b10820f10cc28883fb01ae03d45098025131d03d611e82070db9038608c89dd01ae10cc27b80e1020e142407a86f10dce15742eb85db0bba2d6c29f85670dba08ec0808bf50d8a09541478537022e08f45d480630216082c1178b6b178205f44c5410b97ea1b140058009019a0f5405186ed01ca0f3c10c89ff03aa1382083c0e10232035c05ec4f7040e1b9c05e89dd040e1bc42ae85db0ace0a3c4db854502160344031818302f61ab2070c11901ae0a1c0ce8743017e26dc0f681cd01c2034408386a902ca268a083c9b701820a8c15282930d86049c0a4868c81c308dc3a189dd131e041c2b085630b9214fc0e3849f01c212ac170874e81c310cc27b85070ea203840ba864a838f0f040e341cd8016002421985090e0a070411e81cd0db5067627b81cf03390b861e784e0839f0e1405980bf03f2188c5268bf50da2074c0ea830f15960e741b8837a833b27742ae85db0ace0a1c4a789b682f70a4c414824a8233035c27b86630cda081c32a8289099205dc2eb855305de0e4408c86070f9a0f44108883d018e26dc4d18095026e074c3268653045209a40f2411981ae19b408c866105de0e4433184f7040e195414481770bba132429b8bf50ca605ec0fc819d17de2a9a0bdc2070caa08343c489b71346073c5e0817b02ba04cc328864f0c9a08bc41b419d8cc6081c32a84c903f20edc52682e103a60754187839d03390e4633182070caa132417ac9c115150bbe33184f70cda035c1038655051205dc2ee84c90232198429b800b000a002421985090cb20bbc3e6860717ea194c12a820d03821e8c5458a5b1782065c099841b0c990bbe0058009000a196410386551392070411e8653039b263c25a81e90152039208cc66d0cc6035c005838506fe073408c866506de081c170c6630caa13245798ab903f2279a0e6c66d0cc6035c21984f70a1219ac0e6801d0ee2195414484c902ee17542eb85c90aa60b8424f84a51896194a170c7710caa19ac1e583850862067425f826902ea07943178095014220f430341cd8cd60e143318431097219a425084c3033b2bec565820713da07e432a411980160e141bf8663079619b429b842101ae001400484f70a0a1964141819d0cd2130c27185d70bb614fc2a982ef0ca6046430382070f9a2ba410f89e70722031208cc3850b96028431781190822150a0cec66d0cc6035c0ce84c9040e19520cec4ad0ca6002c00480050a0a196406b80f50caa07044e487cd0462181a07ac20701af002c002800909ee130426b84d3003a255c0ce80d70cc619b4210853701ea19841e581cd0a0a196414185310bb60d5c32e835d081a26842f141cd8866073207ac0d70cda198c210819d12ae134c00e84d7098210cc0e684ab0a6e12b4329800b000a10c400484f70a0a0d5c32c83590cba0b2c141825506b60d741d385310cce178c04a85d50bba06a408e8b4f178203d410b862f0146181a06bc4d3003a135c26c80d685030d0c1a2819281af134c00e84d701ae09ee150820281af035c269895708fe06741ab84d309ae0d6c00e8c0d02960bd206bc19d06b6067426984d7003a080c148835905c209ec606813112ae12bc4ee8117095a1304002843109ee11741ab835d0b4e0b2c06b828102de14dc2ae871d16b611ec4c544af86b612ba23fc4e70a490a06002843105961c9c38c873b057221020cec4d3003a135c219819d039b1d5c288419d89a6255c25684d70982002c0028009086613dc28289e504f60a9414b848f00fa073432c86630cda197c3298651084214c423f85d90b6e0674326819b11a61e0c0c187a0833b00740a5843f08aa067433341cd803a05244ee81170866123c25681cd0e861c1439986db0d1a1b0c0cd806d05021d7c2af810b016a08c431642818efe1e043c2811f113d073608b85370aba176c5ad856713f2262c036847f050223a447b89030d8e19e40e78133039a15f24c5c6ab0ce2262c0d3819f0d7a2564347428180da11fc140823d120527e637b86cd0cfe1ad40cd875e93cb134c00e89998406135a4c5c6af0ebe19c24bdc3bd0b36158a4abc4d3003a135c21985090eaf0a44101438b81c20e2a2a2c9dd051e15123a5c4930e6a11ec351473588d611b43a5471f8e4e1aa423687508e0f1c1c359471d8d0e1c4c351898b0da91836306895708fe11f43a64423892e108a383c68f08da1b022fbc865064a2422211c4af18320d2c0c7426b81820384135438b84da092a191c32510fe24ac01985e685af1c7432e82d70e4d035e26082e1000a10c4167800b06fe0c8c38340d392f6035c069866486470b8421185f707160c8c38e438b85720f4c1c5865d0e3e1c9c08b87568bef2c841738b0e86470ae439a85f70e760f3408e83230ead1c1e57e8029152d108e383870d0be2196c3878719081a047421183cb1331278629e853b0e912106404884113af050409b8a949083257c42049cd852614224afc7e50b451d9e14282890ecd24e6093847d11ed1dc6148820481db1ed407688028e231f0c413833b103d16e638887710b7124c6032891a85af0f4c16b410182020ea43e680bf0c2916663ee8c611081155e2cc83dd0aae031243dc16910bd075e2b681d703aa21aa41fc32110f50516222814487ef) (q (ReplayFast.packedGroup 6 0x10c4165845917de0c3c218845909a61042063c4d317de028400284310866031c1b3836306ba11641658487029a0eec306830f08231a3434486830882130c59243bb85362d0a187c2f30c0229ea063c0a1018e10c4219814d08b20d64243813308220b2608a820985460a940a440f581ea1d0c26286e682670a6c16440c789a62fbc004843309ee031c1ac835f090e0c4c1dd81330d1a179434386830cfe19f421081a9098611e42968b17163e1764199830e8267031c1ac83bb04a2134c099874d0e7a17f431384c3034a00bc1048817027220aa099c0c706b20eec219848705ca094426981a7088611b4104862d0266107c30f4209805e0822236c6030bf220d4261841f88f22c921ddc433090e09443a787490bfe18a4344872f005e11e420940c7883e031c1dac2dd0e92111438a42dd8886111c38940c7883e1dd412884d310b2031c099c6230c5a130c31440c7902220940998bef108e134c42c8935014208243a4873f0bfe1bb41dd8299040a031c16e81830209082642c82090c06130c2fc420990b224d41048bef108e028407a83bb076a0a645c7885300c61d8c089441f84a2134c34686890bca1a0c30484410cf6130c01888588837087c2ab4417909a16fc41044139026222c41344118862002403d8359039f11640a640c7843606940428b8f0a921cfc2a981cf018d0b4e311861b05a6182a1f7c6890bca182433e868507ba0fba206c9db0d2d10163198691012e182a023c04b008e18ca025c405008a012a202c5e1009218f21fdc16512e90fce2f681c10bdd0fbe08e83f287a312ac29243cf85d204dc5504395886603741ca404b8be6011e023804b0bcd0ede0b883b70e610f2e2e383938e6a0e4a1e0c5e70062182a1dec35705810ee6319864302750ede3a086a705a61c5a0dbc00906d20d6c002836108620d94165843306262fbc62881b70376126c1bd83af03e61a5c1c8843683e700cc42088090fca24ac1798847109a0c940f943af8d0619bc33f82d30cf50eb60d88190872b036c28743938d46119c35341af86d206ba1c8c04910fd0dee2fc85e70bea17c4169c2d302750dce2e284e4817317e42f685e50bbe02e40a9427d84ea22920eec5ed0bd617bc12a81dc848b1b8439086f506e61b2a0d7c43306ba06bc037848a83bb09f40ee81c10ae215dc12243738a7a0dbe13e8578867b1a942358722835f10cc1ae81af09150c3e2a0859501060c8419e42f583ea2fe2177c1370b750b861a58009086601ec1b4848a859306b40c8417d82fa22fa130c2610ca201a42f1426180da019c2f4423b886210cc38b843708da1a5a119c01d08aa2512113c00900ee0d7403e4219806624aa0e7c3cf079a1c520e6c005001210cc1d182c9064e0c4a0e3c1710d2506be0d7818e83870ba433d419d837205220bec185118d05ee0048191032606bc03c4175802626b20a9c55502ea054a080c1010f9a181a0bac137083d054e2aa8993027a267a08cc431097a001416681191296202438641198b7210c425e8005059a0464364875b0fc1046621884bd141221040e986cf0dae0e4c1c784471645042e218845f06ca094206bc0d7027a050446e41078306062455e40d791ce04dc47a40bf81ae02fc47540d78306062454440bf830a240a05ec97f03f6263a050c43301ae028405e80bf0e86081c37384c50e7e041c36884ad0ec21422083c2070dce07f40fd8993001610cc0e086fb03a6075418789b509de26bc0838bb10a0d041e4c980090866144c282801302ca26b45fb8474820b1b0c26186be817f02f4050811913ba035c10380f501c2041408384c9021602fc24f81530a0a12ac37486e507960dbc20281750b2e0e5404a809b169218520bac4f70b3e004c1f74153840e03d407081070992042c0e580bf093e0a3c00e89dd086210cc27b8507097e1bbc5f7826102a605ec0668c450202185431b81750b7a2d520bdc49f001613bc0bd4153846e15842b385c90bb61464299815308261bac1b086e082f70e141ef84c9051e081c27b817d0b920dcc0bd83af075a27620bec20702ea18dc0518101129e27da0bdc095099214dc08b85510b4a105c31b80a30c2a085c2d5410b899208dc0e14107840e03d4070801d00161bc40fd81fd02161b6c62584b106fe041a085c9930016074c0ea830f136a13bc083cbef13ed041605080d7040e03d407080bd0866142425681050de21c140e086da820b028406b820701ea03842198bef0a1212b408c800b099202fc255837f0462081c37286c5001600140808615015e026c3ac40bf803a13c205ec0a1017e02f41dd85ce817b02fc050811901ae2fbc05e40f58986131c37840e18e9e132437640bd840e002c4de80bd077204043788adb09860dfc3768bf50466089c40c8b48817f028406b8c63040e1b9c5f780bd937a080454040bb86d2121a050c0a101ae0bd2050c11901ae028405e811901ae02ec48240a181c204644ee80d709ee03d4050880f017e26dc11e86fb0e0a1be41e5855d0bae166c01483bc817f02fc11e86fa8143035c00580e1023203d400480e501421bec05f89048143070448280b3017e188c36880a11692172a07ac10701ae03d455780e10866144408583df02322774596810481eb035c4e080f4820b0dd41b98025004200a41e5897b020903d606b800b086603d428485130012) (ReplayFast.packedGroup 6 0x36c0db8047183e16e420283cd09aa10cc004835906be0c4c1b283c705ee21fc393871b08f21c820dbc3ef0cfd06be219810f16fa137a0b6c35f06ca0d6400280090e1205dc03d810f022a0b7430682a100b205b402387b7003622720bbc29b032103d60048b7f0532303407a83590e120d9c0c8807a81eb012c60b820705ba0a641018225000a088c0bb82a709a203446068b7f0862002427b845f09b20f0c12083f90fbe149424f839902de0cb402f80f506b60d741de8047036d03d6218845f09c20da40d783bb067e03d2270c0050012017c218845f008e06dc33f85c107dd0cb6002800906c6015c19644d986920b7a264c00b000a092c1368269015512762188149029a06ec22c4469806a00c433a819d0bd51156302860b008a177a221c11d0236177a0dac009036a06ac03d44358866146c4e241f1801210cc0c681f0882709e429243e5813a253430941df8eea17940ef8608876f001400580af0dae184c33a86910d9e18d41f282630ab50ebe04e85b90d121a042f286310946011443943738862117c30486750cf611042f2803110ad0cfe306830e81eb007410586090cfe19bc34486870882068c1ee837305560a8c23b847d032219c2050c6270c1611a4315409d813a190431040818d221b5423486d880970284005800508620024025835b06c20da41b282cb010203d415182a7003a05dc4a8852500b6130c023826b0452044405587630f1d09ae5f7810b075e06de3ba892a81eb012c1b4800506ca02040db836108620b2c219800906b60c4c5f780a1029203d413589590a36016c15682d309860ebc14d8539008e123c3d887ad0f5e30f43db426b81ea127c02581b706d200141b2808102920d84219800906b62fbc05084f70a12141c14a838b04d6016402383b905a60edc1d7853901e61eac62387a681eb012c0db800506ca02040a4836108620b2c219800906b60c4c0508435001603d42848507052a0924625838b16da02ac1d340f586d200141b2836108620b2c1ad8bef001600244ac85250ef6016c129827905a60ebc05580470772086c29c85b1074e1f843674081809606dc1b0836906b602840048413088611544ac8525054209e402380f5092e020207ac00506c200241b4805b06ca0d6c5f7894518260ebc26980f501c20cfa22ac0a1086614245b085068887104c02581b7086600241b0835b0626002c22185090a0e09241fe84ef0199110e209804b036e0da41b080a1000a00244ac851b0886016c26141b7893206da221c36106d2254402380050012016c219835b055a0a6414d84d7091e01ec24e844308aa0384450802110d1110e00580050216033425684ab0161104e025836506d20d841ad8bef0142001400482ab054e0074112822f02de134c070810b00b60ebc0bb85250986011c19fc88d114204e44544177854e0a8c21985090a0e038c1254081832201ec08a404b8862020400e804b06ce05dc0ce845c85a70b4c30f41778142020400e8176867b0bcc2098a49027a29ea025c0a101020074025843f02ef05dc2794213855206420bbc33d09ad012e025835f06ae0c640508081042600745f78005086200240bb8329067e015c20a842110f21174306807b082d10862198b790366142413b82ac882f246c58d8b1306660c1a20ac2a111690cfe1af83570142002416e833f00f6043a19fc0a105ba0204109801d001610c4219829b032204cc154845d01f61e6427a84ef168d05de025835f01420204109801d086205dc14d813308ba2664279417781422fbc109804b06ae0d7c0bb817106f6002403d833f008a0ee416e80fd0542044a19fc60d0d521a7c351869b0d2e1a3c21081a913b601a419f417782e205dc099860d114e0f34206417782e210c422e83af110e1ed409b889a809702840408213003a13dc20b84d709e613c422181710986011c0258177079b0594444417797de05c4023804b02761324306835909b21d3439e85fd0e261c8437587670c8e14dc210811d079a05dc20a8b9c89b311ac393847b0d651326004843309720c4c4418331098f1cb4236c46b0e35012e26b86a90d3e1a8c34984c9115611b423c84b90d35011e02580470d31130e21982dd01fa146c136850888870014218800900b6016413a82dd02de0a940d981ab022611741ac807a882f020400e80a1067b0a6410142dd8866037406d8510818f00141ac800900b605341de8775018e105a109c4330912121c1a58c34818f20444b787b48103028400284310866134c06380f501c2084c244848706960d0c14d835706b20d740c78911059611640d6808108820b7419e874881030014004805b14fa21644548b1d123e0204583441f8e5e110c39642138142134c06380f501c2107c27b82130c1a0a6c0c882ab019d104658a80291581084e26980f501c2104420f8bef06ae0d6410984b980ea064a109c43108b2001416580e109a6084c5608a9b154e0b9c250c7190e2611fe23d86b08427001421882cb01c2134c109847f14ce29bc17381850d61084e218845901c2134c57c81850d861ae435f86bd0d5a1ac4210821303ea149c605447f88621164002800902721104117814b0366016c2368029027511b635486a308f61a3a20fcbef162e00a456340f585321f2a070c0f501c21cfa208c35d07761834208822f033910461b1800506ce))))) (q (q (q (ReplayFast.packedGroup 6 0x10c42ba85c281b720446008c470f6a03dc401408780ae0b7404340c785be0f0a056c43108b20dac0a683bd076a031a043c057015a09e4025800b000a0024219883b010e03f45b781110a222c9c194841500b502b602b8433072a1424043c2950992310202bc0af000a03d400584310012021c021805900ae02b405580e3034a12fc1b0809d000a002c05580ed032e06cc06d41a5809610cc19583a306ee141a071c0ad00120014043805700b20c6402180af01ea10c4219895904ee2f2c0b78197036606ac22e80db09560ca4195835705be06d4245860d061e110420b40db88621174002800b015602742dc86090cee19ec2f287550422292a056c009000a021c02b80af001602b428984ad04de2f2c06d8c04815b2b140d240a18ba21422043c0af0096002c00284310866028407185d1010e07a42c680ad0a1e056e1bb8b2707420c9c16540ad81c61dec043c0e3015e0014043815b01ea002c21880090866073425684b5036e0b340568361008e0d6c1fd831310fe252431e41cd8142038c0d2c5d1161903c61ad83610625038e043800b000a02ac07180f081db10c40b9845901da053411a41738862071a071c17301c602bc07a8431034a06dc0e3c01d117213d20d2c04b02e6001400580ab014202bc07a8431086606dc25585090a0e0f240e68b2682e7001400580ab014202bc0258431001210cc0b9835b06c20c4c1658b27074e069425d851b0f3214420d2c04b086600241b0835b06262c9c4fe4173800a002c055808701e302741fd40ef875e19d2071c0a101c503b6218849d08be16e41b9408782e2021a071c2a50221021e04380a1015e001407a800b08621a4c34b85e70c660f0410883db01c603bc33781a501da02542c68b91008e0d840db845d17e503b63378697086207a407880990d3a12c422f86a5088e03b2078c7cf0faa311c3e840e38016001405584050d221f540e08156810f028405780f50c2a03c42ef86050886011407180ef0c121dd4107808681df002c0028229093a05244058c0509621632071c5df0c0a01140d0815b000a110c00580ab0c2607c43ba860901c6052415182a7003a044c3cc862900c6185c29d80830a82160a071c2a9035a1e6429a40a1815e001407a800b01a205cc00e80ff0156038c30a85df0c0a184c106825f038e056c0d0804503e21dd43048233029206b431382a90c1e14f414280ef013a0f4405041c781c603c60b8860a81c7001400580af02e603fc05580f501c62b1407881dd095602740e341dd803a10c427a81dd12b225a422e41dd8d2e1a441e087e0838f139c0b8814d12aa19ba078c04b003a0f543ef83c481c7007422180e30d921b1431a85eb08d2084402280878ee6021a071c01d01a2071c071863b008a17c2071c15b008e0d5c1b0825d042e001400580ab08860c141ed80e30062011416782f50c7e191c0fa81fb0c22192a071c25d01a217842fe85f5012e14f419f83f301c617ec20584190b5a03c20e3c25d042e001400580ab03ba0c140f88035006217942f08149012e065c0e341f1859e1e9c0e987a483bb097410b86df0c7617c404b81a1038f1de419f886d03ea03ba0b9c0af000a03d400581dd038e087c24e814d03760a9c114843f02e602ac12281f10e2a186c36f863b0be21b240228097067e0cb443641f181ea02bc0ee81c7043e1274114814d087e06ec1538173048a098c31485ff0c9207c436b81a10eed098e07a80af000a13dc06881dd038e087c24e820b0452053421f81bb054e05cc1228305001602ac221853b07b2098c1db85df0c2606841b7861701c61894133862c876f00c42f085eb012e0cfc196886d02c6250219fc86f02c6250a196c1f903f6106a182c6150bda18dc36280970929098e17a82cf07b214ec22182630bbe021c30242f5900a058c3d442cf900e058c3d5426383f207ec49e4245800a002c05586930d4a1a5c20286910c160f043e887d30faa07540fc85ae843f110c34486770cf618242f286310a76087c018808702e219ba043c2630342011404387a905ea1eaa0e3c0af086204c43ba845f1256071c0f884470c7617c402281710d2d07c62ff8649008a05c435241c7815e10c4098845f0eea24ac07a881102c6071c05784310262117c3ba812b1049077605780f5036f10c422c814d02e206dc33d86090cde17942208631006201143da41b782e210c422c87750c3a10244958455076a20940b486a50d461a4c0fd8abf02d2227a0b6c69b0d4611e4354413382e221941e68769113903fe2568ac481b712d405640af809603d40b682a505520aac08880af03ca079c3fb83c5019e13540058005096212b41ca80ac815f0014004804b06be05b41ac82a5022a06d402d843103e201ec099811105560aa400580af019e0b745628c1f0a4a12ac3ef82cf078a0c1406d809d813a0f9431a40db8b720fec33740af86ca2784002800906be05b41ac82a5022a06d402d843303e201ec099811101a20aac1548197062603d400584f7019e110c06d8245036e0e5407f8525012a02bc24f81dd073e0e44348869506de1a4a0dbc04b019e042c002800906be016c068800b086203a460f83f907860f1417b88c90f1e24dc1d783b681b7012c0b682ab019e0d64152811503e2002403d813302160d944f0800506be06d402d811101a203d400584f701c6) (ReplayFast.packedGroup 6 0x109c29d822f07ea183a0ccc0bf03aa068a0aec00900ae01f402886ab0d9a194c36286910dae06cc08b8287084e066429d88450abe05842be415b80be0154068800900ae01f40288c4b049206e40de815b02ba068c0d981d50daa1b3436289390ce906ce0e688e8834706cc490415d8d1e194435a86ad0d5619c435e8117050e109c106825d13e6157c084415b91be02fc39486aa80bf015406c800900ae01f407f805f00a604e61b382de80bf015c0db80ff00aa002403e800b00be08dc0e080e5048a07a440580f70119017e02f8158810f014434781a306d21af202fc057036e015406c805109ee0624142805f010e197c327819902721934093820f0f422ab4524833702c20b0c336413980a2015c32780ff09ee06e4124820b003a08bc11486690c0e091429d811b04ba15f45ad81390cd9021e0c48057036e03fc02a8051086201b434d8369010e092400e815b029a0d9c22c415b886219fc22d8127083e2af2043c18901fe06e4405867f048a049c08f8a4880bf021c32b405580ae017c02a80e386d203fa043c06d0ded0156004805700fa014407180550012015c03e8051010e056c12f868f0ca21ad43568427050e045c12b823d119a232c3be810903da057460a425f847a06144664251824e048a0adc6af030a13a2071c8df017e036e0b2868e80bf017c004805700fa183406d405f80aa015c21880ff06ce038c02f801d09ea0a7422e81b90559017e02b805100aa03fc1b3805f0862073a02fc43108b206dc0f8805f048a09443bd849281c7015421980e3020f09cc28440e3854e012c02a805701fe0d9c002843108661424306851102b609e4071405f820e1abc39481c114ad015602b805100aa097c02f860c835706ac07686aa80bf002403e800504c2017c1b480ff008e218c433885f187e2172130c005001209b407e836900b5097e02a83610c190156004805700fa01541b180ff01b7235c06d8902848b1aac366806d0ca5021e06d88d680ab002402b807d048a1494004805700fa01542198313048a092c1518c4b054a001421882cb00a2012c2838b2701c603f402d836902e6021a122c051000a0024154826d00be04cc046804681c7002c00280b1019a038a02ac05100ae09141368054848b015c028824b0546312c122825f06be012c004843306262c9c292850684bf0024028800b000a02c407e835f06ce016a122c0fb00ab0d7c004807d000a017c1b380ff008e2192028c05506ce01420f2c1fb03fa26ca0dbc6550dc601b4356405391fa02fc35a405182e20154028835d011207940c94051800a05c402a805308620b2c02b8433048a0da4028823308ba0d7416f848b04a21ac435e86711012111442083cf036d09460c4833d0cfe01b4326424580ae089a028c00500a610c4165805108660da41ae897d05be122c5ec821f0d621ad445882330ce21174057813d12bd08ce218814d12d2007422c421f85be081410f822d05d20614476422d830a23ba10fc71308fa1c2a102c1850f8507d620a887883e30ed422041e5886624444e68959090d03ce35886bf088e19c202ac05512b209dc079857f086612220e6c18511b906ce0c288f881e701544ac843101e606cc1ac8277039a11720d9c0f3087e015413b895900ae002403c819301fe183447488f7120610540b78bcb055606cc5fe8205124607ec2f686eb05de19da079c05504ee03cc0e6c1b302dd03ce20a81cd01e601544ac805710f2030402b800900ee0d6419e835703ca035c0c485e900661ac20f2c00508620b2c0048077036e0ed400e85a703ba199c2fe87210e261d3439c842912be14dc1e982d104590776222847f0e3106de0db80ae839b01544ac8057001210cc20a8181122212220dbc021104906061a5807882732cfc2978669098a1952079c05504ee25640b880430bca15fc34381a900ae193427b867100ca020c2a38b5b132e2cfc34640ed91ea061448d405582e20014004805506c231440c040c1801201e40c9833d01da035c05787c102721f0a02ac1710086015c2188009086613dc20a81b700aa0d7c1ab80791222122c0e6801d0a12108430680c108ba034419e84f50d1618c424f80f2839b0d5c219848b12f205340d241b782e21054002800900b206be2198507071614220d5c90111ce075448e41a581160944004807701da0444338868708fa19fa088c3b5015d03fe130865f0bea019435a40f58cae17bc03286ae81db09840c486b481b7248461f88e8815f035c3e3408b8862117404583b505e629ea045c43108ba002403b864d0bca19c4220893080af022c087805701b6012c1b382df015e0fe41e140db86ba015a057c08b08662df4288408789aa10cc24782df0862116430680868117015c037807101ea002c0028431001210cc1b3836306d2022c04484d905c20b2c189860d015e00740b984c301b60ab414a8509046212b425580ab01c7027446040db809610c4219851b086a1424283826907920ff2057c43108b21354043c14d061e1a3433b868908821314208405781ea012c0578057010e1364050c4d5078d021e02b804b01ea06bc5474057846210cc043805701fe12b40504057815e001404380e3029a077c02b8271039603d400480ed0546079c0f284d50986105402d836101b619dc220893481b710241da80da81db015c16e811081c7)) (q (ReplayFast.packedGroup 6 0x15c02a8179044e014402980050012011c172836706be03fc02d81b30116036423e869b106a012438d408b922625bc099404780ca015c02a8179044e011c028805300960ea404d80ab08d6022c0bc80ff00da0d8c32e40ab80960ea402b8051008e014c02a8065013605e405580ff06c611b2055c05300ae01540bc82270366012c023805100ca0ea40b2809b85be05e411380050862193c34b869b00da11f4489890d01360d8c2f380ab12120b340c5838506e2245a055c2e905ce16ea04dc00508620b2c34c831b1211019602b805502f2089c0288053000a10c40048065013602ac1b2835b06d20b2c16f80ff00b606cc0b286990d3617dc0c288b0815705e411380050862002433386a30e4202ac1ac835d0596016c1c885fc81571cb4036808a813705e4113835706c20d8c35180ff011705940d9406580a20154029805700960024120805f06ae022a02fc179044e0014218800908660c4c1ac835d06b60b2c02d86670d4617f43908065009203642fb405580a2012c004843300aa017c120809b01e21af204dc68f01361ad41ab816081370024219832f0626022e1af80c680bf014402a868f00a6015c02f836306d205ca02fc2270d1e017c1ab835f0d6a03fc16f816511d2239419888e280bf17a434780050862002402d86b307220b2c17e814c80ab056c029c057001210cc029808d06b612240d68b6b02960d64023804b18062ffc1e3405380ae10cc243848f0012023417f8b6b1289011e029804700ae01540048433011a022c02f408d869602ec0c0408b8526265202ac053008e023415082a9054e108c0a5405380aa014c21981e704e6312c284405380aa08ac02b8053008e007426a820b03d2025423b84f7011610ac04d864d0cd219b432a8607098a1094144852f0cbe175c1ac85530192196a04dc22b084e10a4399868d0de218b41ac80b30aea0fc2045c055008e0a8c40584330116018c0c7805e811713dc023847700aa014c0f4809504160074115809b054e0a8c219808b01a2092c267409b80aa08ac02b8053008e082c23b805109ee193c326866d0caa181c0cf828902360b0c132877b0cd5022e045810917520a1c378408b8ac6159c2a985db167e1d3c378862d01660f74062405580aa0d64023805100ae0024219835f10b60d9424588290a4a0e4c34c85010e41015602a808a811b10cc51c408b808e012c601808b003a0282045c0470096300c1e38581172d0156023843300aa0a5c02fc48906b6123a02ac05500160014425805f0155020e1ae835706b602b202fc413035d01560238005086201541d382cb06ae223a02ac04b1746011c60184310b22117c02a86750d121824340809b09462584014897280ab2e8c60185b9023202743ef883b035d011e02a82a70a4a015c02a82ab05460644113804b008e1644111810b044a0a9c0298051001600140048433035e14240558c4d0496023459883a5013a24dc2dc80ee80ab011c60680470866015415682911471015613d804680a710cc40582211066041c0f3404780a20014004805300be011c1ae805a808f022c023880b00a9011e025805100a6017c041808b008e00141ac84310596015c0058009086602c41d083771662144414982130495011e1ae8047000a0d6421882cb03d206841d381a305021b2c43f896c8347075c2b681db10f906860f4804710de21ac0eb897083331a3c0b9c6bd02c311ac35940d983120614430408b8106017c029805100ae0364045835d06b606fa045c35b06b210c422e817303e20d74023808b110e0e3444d40d980a60d64218814d01b205840a440d980ae0024029835d00ee017c0418051008e00141ac8431059610cc27b82a505520aac0dd849d09e2149409984c10a12092c598823b07421c7c207874b05ad020e0298083029a066406c814883330d642188161803a0d6c22c415b835a05241518190827f060c52440878c9e01942f3408380a60d642188087010613d4088c35b08b9020e029835d00be0d6402880570862002422f80d900aa01dc041827104f21c1c1ad81f1011606240d5408380be014c1ac805100ae03f40f7808280ab10cc02a819081b30a941548525035d021e02f805306b2014402b82a305560a9c00e819101fa07bc1ae80838862117c004807706b602b40f8808b010e14940d581890e0d017e1ab805380ae10cc029817b00ab0a8429289cc80a7014402b800900fa0154068805f00a6036434786510d6a1ab42f48287084e068408485650a82020c0b181cc81b3017c02a805700a2036411b800900fa07540d940d9801201f40d981990346002c072815b01b2021c29a817d02c202cc0a8864e81b31b1c0a88690810f09c409f405380be015406c800900ae01f4028800b010e03ac07283df06ce0b7c0298111037a06ca088c3670d5a1abc0e086ab04e2079c1148575003a19c41b48110837b0d9c16f819902b60944458830b11e105760c2890882b71a4c0a886dc810f002402b807d00aa017c0688237048e056c105801d037a057409f81cd010e07560d18161801201f459b80be810f002402b807d039a014434786510d6a1ab404386bf0c1e109c29d816107e9073646e88df0366269445e41bd846e002402b807d00be06f40d98158837b056c00e805f0012015c03e805103321a3c32886b50d5a021c35f872904ba) (q (ReplayFast.packedGroup 6 0x36c04c80d9008e002c1ff837f02761b0c27d86c1020a12ac28e410581b61ae406c84d3020a090c511413b850200aa06dc09900560364023800508620ffc1bb84710276036c3c58359050206620cfc4c5151505b6218845908be12140ad40db81b2011c0de816d0d8613ec3608b4b01b505b60238099001200ac219831306be06f406c83ff086200141bb84710276011c16f8161001210cc189832906c20d8c062887702e2121c17382e902d61a8c2f3819302da018c2dd41998d661adc15c86b0829f011c04c8bef02c206f4015830d06be0ca4062887702e205ac4ed40c5808e0ca443b81710a290266015800908662fa2015c0d9008e07ac0158199013206fc062896b143103161a48347017e064c36186bb09fe1aba04cc199008e0314200819e8057011c0158403018a068c0148098818b011c20181eb1436053c06286fc8133036402381eb035e1bf40b082df05f6053404c84090d0900ae01580d9008e07ac0df8199033e068437b86fd07da0c0c50c8b8b0de9068e06c804703d625ac50141a180160e041c2804714be05820cfc04703d6002c5418ad9029e0e0c4df820715da080436e4199837e036402381eb033225ac0148a82833300a4501414f81b2090c50d402b8056036402381eb142e06cc569402b808e00ac5298401034100ae02381a3080600ac0cf4099829a0f5c342402b81b206bc02381eb0dfa02640a781990da60734023851f04ee00ac0eb4199808e07ac37e8c090399053e02381eb0dfa03641cf814f0e8e13ec3a28b4b0d42066436981e30a45066621881cb023e12f422b8684813303640d7819901321b4c0ea864501f60aa415382750292075e350811f0d09075604b80cb0c49026602381eb0dfa03640ea87370e8e13ec3a2883b095a19142e580990c4907560238521039b1d1427d874683470364023800508620e6c238839903d206fc0cf81a3033106fe0238400837b011c45741b3880225aa0d7c3e707da28720d5c02902c1068e0d181ab0da613f428e86d88357066406c804703d6076c4b5893e8347036402381eb0dfa1b1c1f681db1441068606c804703d6002c2188a1b04861bf4062839b110a259c0f48aeb03b61b1a0cfc0d9008e07ac4fa896b14a5066606c804703d625ac49d40d9808e0364546419183120614478418186d201ea0b9c047056905be13e816e82c3058411e824315c5058650c823f146504e601f81391259057e17b82c706ae16a20aec03f10a1052e2cc89d70fb9051e4d487ed027a274209fcad70277090c11f8a1682670d3416f846309d5046e2e9805482330c6c23a4107808e2d4a078c31d17d5003e3398671001d03be1598b8281db30340b340e380322012063c017018d036601289ca81af057c06b88bf00361ef206bc021003e1e3206ac0250a050326012837c818f30bc47540c5818a2bd41f68ae4818b0fa41f58aee817b12a44da40bb80c226da058c025139d02be057815d11d902be0c18189152d02b608e861081070d64041408b876602f2015c2a70055021e20580d480cb00441fb405f88a211ba02bc43b1019015621c852880a3000c17c404b90820f3c404404780a2015c002800900aa011c025806506d20d9402d82df00be193c34d80670bcd01961b0804b808e3064045404780aa018c025804700a20d641ad8357010e0014218835705960d6c22e835d0012016c1a3834300ca19bc34b869901570c8c4204065800a002402d805f804604ea02ac04b008e01440028431001201541ac835d06b60d5c02d845d059601941a3834b00bd0196218835b08ba01940c986710d7a1ac422280ae80cb0014218835705960d6c22e835d0012016c1a2834900ca19bc34b81f30bcd0196002843105961174004805b058201941c8879080cb001421882cb086610dc0f985f280ab019402a808b8096011c028805708620024045835f06c6117403c80c1032619c2045c4310012021c03c885b09b2022422e808b0cde05b419e408b8866002418984c70862117400282cb011619f4390872708f20cf2045c43108ba0964235887f0e260c9442040878326066202ac0650096014402b800508620024219836906ca0d8403c82cb0626064c02a4065911e3064004805700ca0da40c04065808e01442198065090d01f60b2887a80cb0024002843106ca0da424b82df0596016c02fc08702ca19bc34b80af01ae257a02ac0050012016c34786b3072217a2025c43302f2012c247800900ae05e4025807d00aa06cc02380510862017c1b0835f06c6117406081650cdd017e0028431001210cc189805f00b60d9c1b482df0596087c5ec405f836605e4002843100ca022c16582fd040a2f6c076404b80aa05e4023805100ae012c1d48005086200242198359044e0d741ad835700b6117416584af01da01941208be900be0f7c05681dd132d021e470887b11c61f04174869680ab05e402b8055010e0d1c0a340878866038c24540558136014402b81650c9e021c036835d0d35014e5d981b2808f01540bc805300ae012c1d480090866089c023824117d20f7c05580ad030a0dd447940ad86ea245a055c0090482012c1d48375094d026e0c4813e808f015c02a8179044e0144029800508620024023835906ba0d5c02d82cb00ca021c0c48169079901960bc81b3011603640b5869906420c94483404780ca) (ReplayFast.packedGroup 6 0x1bd402481f50d29014e08e83db006210b42a7892e808b01140218179182e089a022c045008e07ac09686dc808b011c0f5870502f2010c02284010dfa1e4c4bb847b0dee0d6c37f4045801210cc0ae83450275010e02381eb001600140048043021e025430c865901021b74059804503261abc0be818903061db2022c0450686014a040c04500a60d0c04a804703d603b4357804501020d643798053000a10c4004843306ae0c5416586f507fe0ddc05782b90df102060218045008e07ac087808106b2025437d80870de60b540a14095808e02040b080270151021e00580050012021c30c408b8f9a0404311408180a60d040224053808a06fc021835906ba014c40a81df0102011c0f5882d0ffa25ac4104081808a014c0c9834706b20d740df80430056011c0f580ed010207e40d586dc810f1bec05a86588103001402381eb00160024054837900cf186437980310bdd014e087804506b210c4002835705960d6c1ae81bf0056011c0f5800b086612241aa80670706081c029808b0dba1ab404e809880cf0204087804506b210c4002835705960d740df804703d6014c04a86af030a019a029c02b008e07ac11e80970de9010e087804300a60a04022404380a6010c02280870146008404c40a3808e07ac051408780860114015804703d6236c466823f0d5e06141a188d680a7010c022804703d6002c0028009037e014c04386590dfa1abc08b841d0516029446888db021223343be83e30abe061446b834706b2233c1ae835b0de616142f786ff05da0bac2dd40a580a6011c0f58087008a028e1ae80f4810f011c0218086813b08fc0c188da80a7010c02280470326014c1a381610052026601580471001014e0c98045090a011c41481eb0dfe014c02381eb008a0d5c37a4053808e119c291870280870114015804703d6002c0028431047a014c0df86fd06ba0d641ab86f305961bd408780d30c72010c07a882901f6028c1c088710df1010e02381eb005608f40298045037e1bf41ae835b0dfe0d64218800506ae0b2c37a810f0016002432c841d01a618e420385ef035214f408e846b0d2a09d407d80fd0146010c1c086f90a961f5c1c387d8812f064c35780f5015e0c6c0364053821e00ac11e804703d601141a182810d5e0d7407a8052808b00ac022823d008a02560238087805608fc46d80211429011602381eb001210cc37b80450626021c357832906c605c42f7869500d201f2043c43300120114189819306c2121a022c1bf008901b60c88912808b011402381eb0dfa1bdc0058009000a043c32c84270e0a01b4147819310522dac04c84770dba02742ea8b4f012e03341c0809517360294051851f0d8e18e40618086813b011c0f586fd0056002c2998b5109f213040fd84c50e0602dc38083d50701019e02381eb0306019a04cc433032620a45b585cd090d01b602381eb0dee10cc357848f12ee01b4033c8d7122625ac4924045808a011c0f5800b000a002404c80670c32027420086fc813b011c0f586f70016002408780050cb20274357806d07be035406c86dd016603144b588c481b3011c0f586f70016002408780050cb21abc0368433040e0e0c2478977187625ac48940d58dee1abc0368047086623ec0c2848f124902761ef800b0012011c0f5810f000a196407686dd0166031404e844913710316015800b130a022c45d83330706260a04ec04703d625ac06a89ac80cf02640878045013a02a406280ed0056011c11e823f1476236c50a81f90dc6195418180670dc20d8c2f640c581520f7c087802b008e002c11e823f1476236c50a81f9030606dc35a820707060ccc0b040a9805608f40158047047e264204ec099021e011404e8c39037e1cac33280a900da1aea054c4330326121c5b588290056011c0f581b10b9a063c3b288971736079a04ec045008e100404c810f008a00ac00584330e56189433280b30dd2081c606838302ce123c35d806d047a30ea04cc045021e025e0408047080607ac00580050012025c37e8659013202741f683eb1165027604e83e91232040c4f4409d922a040c4f14099808e07ac20186fd010230b404c8025130d02661f380251309025e040802b008e08f411f8c2c8103011c201802b03d602dc37e823d1001011602380090866313c2198009062e0c4c02381eb08620c9c1af832906c20d8c16f809901f201141bb808108ba077c04b85a3013a04fc0a58678813b00ac62383b0812f011c0f586f3018a161a040c431029a205422c8453003a05241528c050226027407f860d116d011607c836302e20b7c1b0800b06fe043c1698c370772011400e84ab096202040a68149102a114c60680ff0f9a1834463408182e2077c04080970fa600843dd40998866002418b831306be00141b1832902e20b7c005858d06ee0e7408782d301321ffc15082a9054e20a4101814901fe1f340ef87bc813305c416f8361086202a440583b9038e01160b8836305be0dec1b08979029a09ac0ef81f1008a1034423402b81b205e404c802b0012036c186810502770d8c03d41058056026406d830d01b205e4219848f017d036e06c802b001210cc189815d068602fa06cc02b008e07ac004843301b20414189832901b5041602381eb01b204ec35740db82e21a540b2821c81b3036c06c8009005610cc0a7831281b3)))) (q (q (ReplayFast.packedGroup 6 0xbc0a6801d008e03040a9803502ee00c41558c0d019e01241af82df03be027420481f1014213cc27a81f90a5620144c0818b13361daa024c01d006a064c0bb81b5008e0aa40158005008b2dcc0294035803a1832017c14d00460074015804700160024219836706c60c4c03a808902e200bc30683bb006201c2017c433029a008c1b38009003a0d8c1898075011205c40424023803a00240bc8023008a01ec044836302e200bc01a814d058100d6011800902f2007403d8045010500be011800902f2007403d8367008a0b8430684310262021a011c179003a011c0118453017e012c031807300d200d404d806d06ce00bc07f813716fa2b2411f804880db012c00e806d00ee0b2407f407788620da4040406d886211741b481de805f0074004843306ce0d7c07f8313022a08240174035804601a4031803480d300742864063803a05e43068189003a05e40118453000a10c4004843306ca0d8418982cb00d9012e0678231045e042a024c01d0dee01a42f74035803a05e4011845302fa009c486402380920d9c0bc8023006a022c00e860d00ed01260bc8023006a022c0a6801d00920d8c0ef80cf04620a8c08a81a48093007416f8179004600d4045814d000a10c416580af0096018a01ac08b029a00ac0058005086200241b2836906c2077c16580cf04620a8c0468225022a03ac26a803516ba0122045c01d03a1008e0bc801d0866022c039848b06ca008a039c827004a1fd2011c01d05be01cc40f80230f85022e0c48204805f00bc2f24085867a0b02041c36708621174040c4590372020a017c01d005e1ad433884ed10920ccc427402f803a01a430f867f005e060c41340778326007400580050012053419e85e50cfe003c03481fe80eb064c218845d003a0b7c35a86bd0d6219c422280679216019c58d83331625019e19d83391611012600e800900f210c400282cb05be03040248067015d01b600e82df00da01d410280af06620ba43854075845a243201ac01d01fe002403c8b7700160014060800f0eba08b401a403180620074149817702f500c6023803080cf1a0433d82b90cf9012e219848905e20ba4589804b132d018e21984890862117433d84a1067900d6057833d006a1f24178867a8093001421882cd00160024358800f0332210201ac33d10aa2c140e18b1280630a94154824c803b0d6400e8483003a212c0188231003900c601a84d70862117c070835b03e22b0401289ea803b0074024819d003a012401a8149181a135c00e804902920a9402382a9049a30340dd8197029a10fc24e8969012e00d4015806300623014256806506ae0f2a031c00500160024031809900de019c04c844304aa01d40a883c080eb1c64387871308f60e5a031c4430d5a185436e86f10dd6085c13f825508f62d32018c6c50d92184c2f5803101310076024801d08620d6c0e740538a460f2a024c06301ae0124029801d04060a5c1134049806a0124031c35d086204440ef80d700c600d40158009017201d403b810d09ae077c2218047013219dc35686f10c2a10240cd821b0a6e0a34042854d053e094c12682390db901d606b803500ea0d6c26b808b013202843f94073830630c201ac03501ad01c60728ba5079501be358860f006217a201ac035181a16cc01a820709a2212c029c43108be0d6c1ae81f103be027201ac07300de00d40bc8431000a243c01580470012020404a8349044e0d2c1ad835706ba0434029814d029225a427382a900b6147c126807080a710c422e81df013a0284451843108ba02740bc812700a619ec4cb82e71085028636f8677088a1baa04ec825004a1fca04cc1f70a2d01be037807386920f1a037c01d09a900d603986b100de020430780990d5a00d404e801d0452023435f86ab0d5e070436184d5033d00d6358800b000a10c4004800f006a0d6c35e845d088a209204ec04702920a9415481b9049a17a435780311302206a04cc207181a13442d986b1001600142188009001e117c0798035104901be014806e80e701bc014807300de020404b81df18cd025e0a681ad02da020e00e81488103212c04b407187261c92037c08100e2020c04c8351086631e4039806f012e207c0ad81de81330f7c197834906162a72041c0750056002c041875280e30204358806f0d5a025c30783491356207c05980310ca201c42f44097846202561a480a0811b011c0464081800a10c4037834b06b60d5c1a4835d078e0b2c04a815b09aa08c404081df00a5025635886ad0bd2135402982310062183a046c2a3054e0932041c04700ea039a037c20710961344218834506b60d241ae808308b208cc0ef806e810310c435686df0c2a17b40ad80310cee11744af884680df07c44234053906207e43f740438d0e1a3423c867e8057010c0548025008600ac11e8098808b00241ad81808087011402182e10102010c03a806f00a502060048045008610cc0464049840e0a64269801d0405011602381eb008a1abc218870500921bdc040836906ce1bfc0ad84790cf2021e22e833c810301240218053801224b2024c04703d6011435787050a6e010c031800b000a00241a2835906ba0d6c1ab84b908021bcc2f786ff0dea196437e811d0352101c147842900a6185c024854b14e60f642a387010abe007408480d30c720f4c2d086f88093) (q (ReplayFast.packedGroup 6 0x2f6c543401580160052018c32f009a055403f81790062035a01cc7d3003224a201bc00b00810046028841501ae0114047805301ee00e40088049006e02241d0805903c20d5c26e803080a7023c07b801118aa307a028c06506c61dba024c011049d011e00c801e8083009c5404031807a01ea00fc9ab0062007c4d8856b132500c64d489ab001626bc4c987e9006226b4006831b02ca2e644d88023167626d2018cc2b009226e200fc0d700a2163c1a789ad005601cc43a400180aa010402a801f056201bc06b80310002006c00c89ad0f7226a2000c039069e0b7c194836710b60c440298000803f002c41187e9103a001c00f87c3008e31c43e94055983601aa014c02900160e22029c133069e2f1403d829b10f1002623280088093235406b4037806e0cac3fc4043856e0f8201ac00b105d00b60b583250099005e0a082f1089900561e28b76801b2ef405d802d002a163c1978013006a006c0ca800c802b00d400a81d318e607140a08b2e802b004c016801700360b6c15888fb12ca00540248074802f005c01ac01300360b6c416402d977a04d400d82b1005a096c265879d071e00d40218beb00320c7443a40438062259411f83e7154a0c2201ac2b10fa603c401887a8805b04d401a801b0562096c265802d00860f845f540438062004c4b14035802620aa016c1d3071e00b200dc00b00362674005809f0037010c029801b0069014e00582b11046016c3d9803100d9010e005806f148a002c5e14035801600644d7400b9186002a00ec821003226b2006c0191371002e02980d7003a2f34172800d006a269c4e489c30016271c227813d0fd5002e09989bf0016021a01ac301001b007406b8bcd06a600d4006804300aa017c4f8823f02b205e41b2848c80bf07ec06b82e307522f34266878705ca224c0e289d513de128c15e4055804a010e01a800d01ae007417183a90266010c4d6878717da26a2021c06103fa13344498ac309b62b32006c03501ae00745e68353001a010c01e836700f605e4012801b148e1fea021c01d006a04cc006800b01ae0db41688025008601c44e989f10ab2263a021c1fb167a24ca006c00b026600344d48bed135900d606b801d179a0b943c3803500be015401e80430fbe02441c28237004a0af459c89d280ab017c06b82e30752009447f81fb167208f402a405f81ae1e1c2308bcd05ca0d4c033805f007a010c048823700f9019e4db89b1075626d202fc0d700c204cc17183a900be004c555405f83fa07245da823d142100d600e8207006a132c0458bbd00cd00d60b980d7179a1f7c02f80348117007409984cb047a01f40ba89b680fb0b64030403588c21f7c1fc817301ae00f45e6835305621fdc01a84b706ce032c287814d00f608d40c6824880cf0094033401d80820072006c00d00c1010603e80d6803b007449380250b3a00760468947011a2414045808d00820072048c09307f21f7c07480a7074d01060c284910036291c0a387fb00821f7c1c28b750fe10076045808d1352010400e408b811a022c4c7817f136d022e0458b3d1159022e4d4808b003b00744d6408d811a024404a8025159e224c00c8572812b0094006404181ae01041af84d8801b07f4449800c81231f7c1c280d709b2009417282bd0af5023646c802503b210ba045c0d7069e04e2000c0dd0001014e02980d6810f2fb44dd4085834e0512041c00d1371020606387c5003e1faa03ec3490b5101e65de8077803600943f3407584b6132a036c06d0fb501ce197879680e30b8c1df89de80df311c265406980d20712036c1d318e604ac0e2405b82c6016a034c12b02450116008804480cf2cf44d140638052035c5de846518f22f8a002c0110009016e0908129090101564c78989176a2632029c2fb09b1012e0138a06808f00440234005800a03ba024c00516f5011e00280de808b00142c54043800a142a01ac005096500c60028588805f00145b2402b800a2bc2011c79f023500860a8812e803b0244225400f870a0152004c0050011002e21e839902bd002621c8568800b00740028431001210cc005800f06ca0da41b0849906260b2c017805b0042008c190832501621efa011c021001e0da41b0800b093200bc0b4869880430014007836900120d840058499005e016c24b814d06ca10c421980210be619f410c843680430014007836900120d840058499005e016c24b814d06ca10c4165801d08660c4c16f887f0d2e02ac337400f803a10cc243800b803a00ac023800508620024005800f004211741b3835f0046064c03c810d02ee21e41548044804700740058431001e008422e83670096008c33884ed0c1a01ca010c00f001610fc0ad802106ce01da010c0230d7a007401580d1001208242f4807b022a194407f860d0fc61b0a007c00b009601a4011801d00560014004836506d20d8424d800f0d6a01ec0378711005e2dcc347802100f900be002800902dd002e011801d000a10c40048433029a002c1b2836906c20b7c1658313001e1ad42f486710d6201ec019895f00cd003e1b4801d005600240c983ad021a01e2005c14d00460074015800b000a00240178035067a003c2f2867f0d0e064c0188079021a19e4346817710f20a0c1558c0d0cde033c33b846b04ae182433e821106be02b40ef81e5107100d60a6801d0086) (ReplayFast.packedGroup 4 0x32007c1250396035c1a7879d001e0052004c06f0007059400180830012009c0ab400980aa00b4448802f0022013c4a9400380aa00bc00180bd17ca00742328c790101000e02a802d1122059415b8003003a0c6c009803500462a2a001c009000500be005802d150a002c017402d82d200b41928125057611cc0908215010a00cc02e402d864a05a402a802d003a30443ca402d81ae00fc1a7848102f201ec03f802c8007000c031803b007a119409a803712ba2f6c3e9403d8016018c18f402f98e2311c017403182c60c8462383070062132a014c38900d500661688019003d009e11f82431405002e01480270016207c00c803c804f009c01ecc69003e002c19a4037871e307201ac81b17322a1a002c3210f51000e0018004805f00bc5054007800e0462017c8990022256a015c00300550096001803d005d001e01182bf024a129405e4003804a010400380450af6011402080e3008e000c01a808f00de00da023c045008e00dc5208c4718e2061a01bc0450b3a0102012c041004a01240208037004e002c52040378092012c01b804080970124049800b0082311c0254049808201143cd4047804e0102022c025008301e4020401f803e269a020c993134e311c6388bf080030104000816505a215bc44a82f3107e011c41240419036))) (q (ReplayFast.packedGroup 2 0x7400f800506a6000402b859d006231c44364005983600a4003801d001201d460d80290012001c00e858f00020b7c01582af004a0b1408380830612006400240098016306c014801b1509001e60d88810051000e0018c7100720024001802f14da02f402a8165005a00443d480171136003c00e8043000e) (q (ReplayFast.packedGroup 1 0x840e44009800600040028069025a07040ac400780022eec001400581920006000800380ee038c4c940018002000c09a400181ae306c014802b000e) (ReplayFast.packedGroup 0 0x180050002001c0348009023e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21408 : (runProg 6 (evenMask 217) (s21408,get4 s21408 0) p21408).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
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
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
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
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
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
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [15] 0 0 (by decide))
  have Z5979 := (m.poolC false [3, 18] [63] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6111 := (m.poolC false [6, 12] [63] 0 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [63] 0 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [15] 0 0 (by decide))
  have Z6285 := (m.poolC false [10, 58] [15] 0 0 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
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
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  intro h3 h9 h21 h50 h51 h54 h57 h68 h75 h82 h83 h85 h89 h104 h110 h115 h118 h121 h127
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u32 := Z1625
  have u96 := Z1626
  have u40 := (R u104 Z2030 104)
  have u48 := Z2454
  have u112 := Z2455
  have u111 := (R u112 (R u104 Z2474 104) 112)
  have u108 := (R u112 (R u104 Z2481 104) 112)
  have u128 := (R u112 (R u104 Z2484 104) 112)
  have u80 := (R u112 (R u104 Z2485 104) 112)
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u54 (R u49 (R u21 Z2688 21) 49) 54)
  have u177 := (R (R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53) u57 57)
  have u193 := (R u177 Z3765 177)
  have u195 := (R u177 Z3767 177)
  have u197 := (R u177 Z3769 177)
  have u199 := (R u177 Z3771 177)
  have u200 := (R u199 Z3823 199)
  have u186 := (R Z3847 u200 200)
  have u198 := (R u197 Z3854 197)
  have u187 := (R Z3855 u200 200)
  have u194 := (R u193 Z3866 193)
  have u196 := (R u195 Z3868 195)
  have u189 := (R Z3869 u198 198)
  have u134 := (R Z3372 u194 194)
  have u138 := (R Z3412 u194 194)
  have u141 := (R Z3445 u198 198)
  have u146 := (R Z3488 u194 194)
  have u147 := (R Z3500 u196 196)
  have u149 := (R Z3521 u198 198)
  have u153 := (R Z3559 u200 200)
  have u162 := (R Z3632 u194 194)
  have u163 := (R Z3644 u196 196)
  have u165 := (R Z3665 u198 198)
  have u169 := (R Z3703 u200 200)
  have u180 := (R Z3793 u194 194)
  have u182 := (R Z3810 u194 194)
  have u183 := (R Z3820 u196 196)
  have good : Claims4 f s21408 := ⟨⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z6785 u68 68),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1380,(R Z7410 u82 82),Z1380,Z1380⟩,(R (R Z2345 u110 110) u111 111),Z4042⟩,⟨⟨Z354,(R Z6950 u82 82),Z354,Z354⟩,⟨(R u32 Z1575 32),(R (R Z7579 u83 83) u89 89),(R u32 Z1575 32),(R u32 Z1575 32)⟩,(R (R (R Z2809 u51 51) u53 53) u183 183),Z4286⟩,⟨⟨Z724,(R Z7122 u89 89),Z724,Z724⟩,⟨Z1871,Z7747,Z1871,Z1871⟩,(R (R (R Z3130 u53 53) u57 57) u189 189),Z4542⟩,⟨⟨(R u21 Z1159 21),(R (R Z7296 u75 75) u89 89),(R u21 Z1159 21),(R u21 Z1159 21)⟩,(R Z2134 u121 121),Z3616,(R Z6119 u83 83)⟩⟩,⟨⟨⟨(R u3 (R u1 Z100 1) 3),(R (R Z6810 u68 68) u83 83),(R u3 (R u1 Z100 1) 3),(R u3 (R u1 Z100 1) 3)⟩,⟨(R u96 Z1440 96),(R Z7441 u89 89),(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R u48 Z2407 48),Z4094⟩,⟨⟨Z497,(R Z6969 u83 83),Z497,Z497⟩,⟨(R u96 Z1643 96),(R Z7599 u83 83),(R u96 Z1643 96),(R u96 Z1643 96)⟩,Z2958,Z4350⟩,⟨⟨(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),Z7167,(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R u54 Z1934 54),Z7819,(R u54 Z1934 54),(R u54 Z1934 54)⟩,(R (R Z3207 u110 110) u128 128),Z4606⟩,⟨⟨(R u32 Z1215 32),(R (R Z7316 u75 75) u82 82),(R u32 Z1215 32),(R u32 Z1215 32)⟩,(R (R Z2183 u108 108) u110 110),Z3735,(R Z6433 u83 83)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z6842 u68 68),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1485,(R (R Z7492 u82 82) u83 83),Z1485,Z1485⟩,Z2645,Z4162⟩,⟨⟨(R u3 Z532 3),(R (R Z7057 u75 75) u89 89),(R u3 Z532 3),(R u3 Z532 3)⟩,⟨Z1749,(R Z7621 u83 83),Z1749,Z1749⟩,Z2999,Z4414⟩,⟨⟨Z1005,(R (R Z7202 u82 82) u83 83),Z1005,Z1005⟩,(R u104 Z2004 104),Z3335,Z4686⟩,⟨⟨Z1255,(R (R Z7346 u75 75) u89 89),Z1255,Z1255⟩,(R (R Z2236 u108 108) u111 111),Z3860,(R (R Z6734 u68 68) u82 82)⟩⟩,⟨⟨⟨Z299,(R Z6888 u83 83),Z299,Z299⟩,⟨(R u32 Z1532 32),(R Z7524 u82 82),(R u32 Z1532 32),(R u32 Z1532 32)⟩,(R u113 Z2718 113),Z4226⟩,⟨⟨Z654,(R Z7085 u82 82),Z654,Z654⟩,⟨(R (R Z1815 u67 67) u115 115),(R Z7702 u89 89),(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,Z3075,Z4478⟩,⟨⟨(R u21 Z1100 21),(R Z7224 u83 83),(R u21 Z1100 21),(R u21 Z1100 21)⟩,(R u112 (R u104 Z2070 104) 112),Z3462,Z5271⟩,⟨⟨Z1349,(R Z7375 u75 75),Z1349,Z1349⟩,Z2300,Z3978,(R Z6761 u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z6796 u68 68) u82 82),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R (R Z1412 u75 75) u83 83) u89 89),(R Z7415 u83 83),(R (R (R Z1412 u75 75) u83 83) u89 89),(R (R (R Z1412 u75 75) u83 83) u89 89)⟩,(R u48 Z2351 48),Z4058⟩,⟨⟨(R u104 Z383 104),(R Z6955 u82 82),(R u104 Z383 104),(R u104 Z383 104)⟩,⟨(R u32 Z1579 32),(R (R Z7584 u83 83) u89 89),(R u32 Z1579 32),(R u32 Z1579 32)⟩,(R (R Z2835 u115 115) u127 127),Z4302⟩,⟨⟨Z748,Z7133,Z748,Z748⟩,⟨(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),Z7770,(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165)⟩,(R (R Z3153 u121 121) u127 127),Z4556⟩,⟨⟨(R u21 Z1164 21),(R Z7301 u75 75),(R u21 Z1164 21),(R u21 Z1164 21)⟩,Z2140,Z3620,(R Z6285 u75 75)⟩⟩,⟨⟨⟨(R u3 (R u1 Z104 1) 3),(R (R Z6815 u68 68) u83 83),(R u3 (R u1 Z104 1) 3),(R u3 (R u1 Z104 1) 3)⟩,⟨(R u96 Z1450 96),Z7452,(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R u48 Z2411 48),Z4110⟩,⟨⟨Z504,Z7025,Z504,Z504⟩,⟨(R u96 Z1649 96),(R Z7605 u83 83),(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R (R (R Z2971 u50 50) u57 57) u186 186),(R Z4366 u127 127)⟩,⟨⟨(R u3 Z942 3),(R (R Z7175 u75 75) u83 83),(R u3 Z942 3),(R u3 Z942 3)⟩,(R u104 Z1954 104),Z3225,Z4622⟩,⟨⟨(R u32 Z1221 32),(R (R Z7322 u75 75) u83 83),(R u32 Z1221 32),(R u32 Z1221 32)⟩,Z2189,Z3760,(R (R Z6718 u68 68) u83 83)⟩⟩,⟨⟨⟨Z263,(R Z6852 u68 68),Z263,Z263⟩,⟨Z1508,(R (R Z7497 u82 82) u83 83),Z1508,Z1508⟩,(R (R (R Z2649 u50 50) u51 51) u180 180),Z4178⟩,⟨⟨Z591,(R Z7067 u75 75),Z591,Z591⟩,⟨Z1760,(R Z7629 u83 83),Z1760,Z1760⟩,Z3018,Z4430⟩,⟨⟨(R (R (R Z1036 u68 68) u82 82) u83 83),(R Z7207 u82 82),(R (R (R Z1036 u68 68) u82 82) u83 83),(R (R (R Z1036 u68 68) u82 82) u83 83)⟩,(R u104 Z2010 104),Z3394,Z4710⟩,⟨⟨(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),(R (R Z7351 u75 75) u89 89),(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153)⟩,(R (R Z2241 u75 75) u111 111),Z3874,(R Z6744 u68 68)⟩⟩,⟨⟨⟨Z310,Z6899,Z310,Z310⟩,⟨(R u96 Z1546 96),(R Z7531 u82 82),(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R u54 Z2749 54),Z4242⟩,⟨⟨Z669,(R Z7091 u82 82),Z669,Z669⟩,⟨Z1822,(R Z7708 u89 89),Z1822,Z1822⟩,Z3082,Z4494⟩,⟨⟨(R u54 (R u21 Z1105 21) 54),(R Z7242 u89 89),(R u54 (R u21 Z1105 21) 54),(R u54 (R u21 Z1105 21) 54)⟩,(R u112 (R u104 Z2076 104) 112),Z3467,Z5666⟩,⟨⟨(R (R Z1357 u82 82) u89 89),(R Z7382 u75 75),(R (R Z1357 u82 82) u89 89),(R (R Z1357 u82 82) u89 89)⟩,Z2313,Z3994,(R (R (R Z6766 u68 68) u75 75) u83 83)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),(R (R Z6800 u68 68) u82 82),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u32 Z1419 32),(R Z7420 u83 83),(R u32 Z1419 32),(R u32 Z1419 32)⟩,(R u48 Z2361 48),Z4068⟩,⟨⟨(R u65 Z441 65),(R (R Z6960 u83 83) u89 89),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u96 Z1599 96),(R Z7589 u83 83),(R u96 Z1599 96),(R u96 Z1599 96)⟩,Z2840,Z4318⟩,⟨⟨(R (R (R Z773 u75 75) u80 80) u111 111),Z7146,(R (R (R Z773 u75 75) u80 80) u111 111),(R (R (R Z773 u75 75) u80 80) u111 111)⟩,⟨Z1919,Z7780,Z1919,Z1919⟩,(R (R Z3157 u121 121) u127 127),Z4570⟩,⟨⟨(R (R Z1196 u83 83) u85 85),(R Z7306 u75 75),(R (R Z1196 u83 83) u85 85),(R (R Z1196 u83 83) u85 85)⟩,Z2146,Z3660,(R (R Z6349 u82 82) u83 83)⟩⟩,⟨⟨⟨Z159,(R (R Z6830 u68 68) u89 89),Z159,Z159⟩,⟨(R u96 Z1457 96),Z7458,(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R u113 Z2510 113),Z4126⟩,⟨⟨Z510,(R Z7042 u89 89),Z510,Z510⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z7611 u83 83),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z2988,Z4382⟩,⟨⟨Z989,(R Z7181 u75 75),Z989,Z989⟩,Z1989,Z3234,Z4642⟩,⟨⟨(R u96 Z1236 96),(R (R Z7326 u75 75) u83 83),(R u96 Z1236 96),(R u96 Z1236 96)⟩,Z2201,Z3764,(R Z6723 u68 68)⟩⟩,⟨⟨⟨Z287,(R Z6860 u68 68),Z287,Z287⟩,⟨(R (R Z1518 u85 85) u89 89),(R (R Z7513 u82 82) u89 89),(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,Z2668,Z4198⟩,⟨⟨Z618,Z7074,Z618,Z618⟩,⟨Z1765,(R Z7688 u89 89),Z1765,Z1765⟩,Z3035,Z4446⟩,⟨⟨(R u21 Z1044 21),(R Z7212 u82 82),(R u21 Z1044 21),(R u21 Z1044 21)⟩,Z2019,Z3433,(R Z4730 u127 127)⟩,⟨⟨Z1314,(R Z7356 u75 75),Z1314,Z1314⟩,(R u48 Z2249 48),Z3880,(R (R Z6750 u68 68) u82 82)⟩⟩,⟨⟨⟨Z335,Z6908,Z335,Z335⟩,⟨(R u96 Z1557 96),(R Z7539 u82 82),(R u96 Z1557 96),(R u96 Z1557 96)⟩,(R (R u54 (R (R Z2756 u50 50) u53 53) 54) u182 182),Z4258⟩,⟨⟨Z694,(R Z7099 u83 83),Z694,Z694⟩,⟨Z1834,(R Z7712 u89 89),Z1834,Z1834⟩,(R (R Z3101 u108 108) u128 128),(R Z4510 u127 127)⟩,⟨⟨(R (R (R Z1144 u82 82) u85 85) u118 118),Z7259,(R (R (R Z1144 u82 82) u85 85) u118 118),(R (R (R Z1144 u82 82) u85 85) u118 118)⟩,(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),Z3563,Z5800⟩,⟨⟨Z1369,(R Z7397 u75 75),Z1369,Z1369⟩,Z2318,Z4010,(R (R Z6771 u68 68) u75 75)⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z90 1) 3),(R (R Z6805 u68 68) u82 82),(R u3 (R u1 Z90 1) 3),(R u3 (R u1 Z90 1) 3)⟩,⟨(R u32 Z1426 32),(R Z7435 u89 89),(R u32 Z1426 32),(R u32 Z1426 32)⟩,(R u48 Z2403 48),Z4080⟩,⟨⟨Z472,(R Z6964 u83 83),Z472,Z472⟩,⟨(R u96 Z1604 96),(R Z7594 u83 83),(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R u104 Z2876 104),Z4334⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z7157,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1924,Z7801,Z1924,Z1924⟩,Z3181,(R Z4586 u127 127)⟩,⟨⟨(R u32 Z1203 32),(R (R Z7311 u75 75) u82 82),(R u32 Z1203 32),(R u32 Z1203 32)⟩,Z2170,Z3708,(R Z6361 u82 82)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z6835 u68 68) u89 89),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u21 Z1471 21),Z7465,(R u21 Z1471 21),(R u21 Z1471 21)⟩,(R u113 Z2550 113),Z4146⟩,⟨⟨Z522,Z7050,Z522,Z522⟩,⟨Z1723,(R Z7616 u83 83),Z1723,Z1723⟩,(R Z2993 u121 121),Z4398⟩,⟨⟨Z993,(R Z7186 u75 75),Z993,Z993⟩,Z1993,(R u48 (R u32 Z3280 32) 48),Z4658⟩,⟨⟨(R u96 Z1244 96),(R (R Z7331 u75 75) u83 83),(R u96 Z1244 96),(R u96 Z1244 96)⟩,Z2205,Z3830,(R Z6728 u68 68)⟩⟩,⟨⟨⟨Z295,(R Z6872 u68 68),Z295,Z295⟩,⟨(R u32 Z1522 32),(R (R Z7518 u82 82) u89 89),(R u32 Z1522 32),(R u32 Z1522 32)⟩,(R Z2675 u115 115),Z4212⟩,⟨⟨(R (R (R Z644 u5 5) u9 9) u141 141),Z7079,(R (R (R Z644 u5 5) u9 9) u141 141),(R (R (R Z644 u5 5) u9 9) u141 141)⟩,⟨(R (R (R Z1786 u33 33) u51 51) u163 163),(R Z7697 u89 89),(R (R (R Z1786 u33 33) u51 51) u163 163),(R (R (R Z1786 u33 33) u51 51) u163 163)⟩,Z3052,Z4462⟩,⟨⟨(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149),(R Z7219 u83 83),(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149)⟩,(R u112 (R u104 Z2061 104) 112),Z3439,Z5163⟩,⟨⟨Z1321,(R Z7363 u75 75),Z1321,Z1321⟩,(R u48 Z2259 48),Z3884,(R Z6756 u68 68)⟩⟩,⟨⟨⟨(R Z348 u67 67),Z6945,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u96 Z1561 96),(R Z7551 u82 82),(R u96 Z1561 96),(R u96 Z1561 96)⟩,Z2795,Z4270⟩,⟨⟨(R (R Z719 u80 80) u110 110),(R Z7104 u83 83),(R (R Z719 u80 80) u110 110),(R (R Z719 u80 80) u110 110)⟩,⟨Z1847,(R Z7721 u89 89),Z1847,Z1847⟩,Z3108,Z4526⟩,⟨⟨Z1148,Z7269,Z1148,Z1148⟩,Z2116,Z3591,Z6035⟩,⟨⟨Z1374,(R Z7403 u82 82),Z1374,Z1374⟩,Z2340,Z4026,(R (R Z6777 u68 68) u75 75)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z6787 u68 68),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R (R Z1407 u75 75) u83 83) u89 89),(R (R Z7412 u83 83) u89 89),(R (R (R Z1407 u75 75) u83 83) u89 89),(R (R (R Z1407 u75 75) u83 83) u89 89)⟩,(R Z2346 u110 110),(R Z4046 u127 127)⟩,⟨⟨(R Z377 u40 40),(R Z6951 u82 82),(R Z377 u40 40),(R Z377 u40 40)⟩,⟨(R u32 Z1576 32),(R (R Z7580 u83 83) u89 89),(R u32 Z1576 32),(R u32 Z1576 32)⟩,(R (R (R Z2810 u51 51) u53 53) u183 183),Z4290⟩,⟨⟨Z735,(R Z7124 u89 89),Z735,Z735⟩,⟨Z1873,Z7753,Z1873,Z1873⟩,(R (R (R Z3131 u53 53) u57 57) u189 189),Z4546⟩,⟨⟨(R u21 Z1160 21),(R Z7298 u75 75),(R u21 Z1160 21),(R u21 Z1160 21)⟩,(R Z2135 u121 121),Z3617,Z6153⟩⟩,⟨⟨⟨(R u3 (R u1 Z101 1) 3),(R (R Z6811 u68 68) u83 83),(R u3 (R u1 Z101 1) 3),(R u3 (R u1 Z101 1) 3)⟩,⟨(R u96 Z1444 96),(R Z7442 u89 89),(R u96 Z1444 96),(R u96 Z1444 96)⟩,(R u48 Z2408 48),Z4098⟩,⟨⟨Z498,(R Z6989 u89 89),Z498,Z498⟩,⟨(R u96 Z1644 96),(R Z7601 u83 83),(R u96 Z1644 96),(R u96 Z1644 96)⟩,Z2962,Z4354⟩,⟨⟨(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),Z7168,(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R u54 Z1941 54),Z7820,(R u54 Z1941 54),(R u54 Z1941 54)⟩,(R (R (R Z3208 u110 110) u118 118) u128 128),Z4610⟩,⟨⟨(R u32 Z1216 32),(R (R Z7318 u75 75) u82 82),(R u32 Z1216 32),(R u32 Z1216 32)⟩,(R (R Z2184 u108 108) u110 110),Z3739,(R Z6525 u89 89)⟩⟩,⟨⟨⟨Z247,(R Z6844 u68 68),Z247,Z247⟩,⟨(R u21 Z1486 21),(R (R Z7493 u82 82) u83 83),(R u21 Z1486 21),(R u21 Z1486 21)⟩,Z2646,Z4166⟩,⟨⟨Z586,(R Z7059 u75 75),Z586,Z586⟩,⟨Z1752,(R Z7622 u83 83),Z1752,Z1752⟩,Z3005,(R Z4418 u127 127)⟩,⟨⟨Z1009,(R (R Z7204 u82 82) u89 89),Z1009,Z1009⟩,(R u104 Z2006 104),Z3337,(R Z4690 u127 127)⟩,⟨⟨(R (R (R Z1275 u9 9) u17 17) u153 153),(R (R Z7347 u75 75) u89 89),(R (R (R Z1275 u9 9) u17 17) u153 153),(R (R (R Z1275 u9 9) u17 17) u153 153)⟩,(R (R (R Z2237 u75 75) u108 108) u111 111),Z3861,(R (R Z6735 u68 68) u83 83)⟩⟩,⟨⟨⟨Z300,(R Z6890 u89 89),Z300,Z300⟩,⟨(R u32 Z1533 32),(R Z7525 u82 82),(R u32 Z1533 32),(R u32 Z1533 32)⟩,(R u113 Z2719 113),Z4230⟩,⟨⟨Z660,(R Z7086 u82 82),Z660,Z660⟩,⟨(R (R Z1817 u67 67) u115 115),(R Z7704 u89 89),(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,Z3077,Z4482⟩,⟨⟨(R u21 Z1101 21),(R Z7225 u83 83),(R u21 Z1101 21),(R u21 Z1101 21)⟩,(R u112 (R u104 Z2071 104) 112),Z3463,(R Z5416 u127 127)⟩,⟨⟨Z1352,(R Z7376 u75 75),Z1352,Z1352⟩,Z2303,Z3982,(R Z6762 u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z6797 u68 68) u82 82),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1413,(R Z7416 u83 83),Z1413,Z1413⟩,(R u48 Z2352 48),Z4062⟩,⟨⟨(R u104 Z389 104),(R Z6956 u82 82),(R u104 Z389 104),(R u104 Z389 104)⟩,⟨(R u32 Z1580 32),(R (R Z7586 u83 83) u89 89),(R u32 Z1580 32),(R u32 Z1580 32)⟩,(R Z2836 u115 115),Z4306⟩,⟨⟨Z749,Z7139,Z749,Z749⟩,⟨(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),Z7775,(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165)⟩,(R (R Z3154 u121 121) u127 127),Z4558⟩,⟨⟨Z1173,(R Z7303 u75 75),Z1173,Z1173⟩,Z2141,Z3652,(R Z6293 u82 82)⟩⟩,⟨⟨⟨(R u3 Z149 3),(R (R Z6816 u68 68) u83 83),(R u3 Z149 3),(R u3 Z149 3)⟩,⟨(R u96 Z1451 96),Z7453,(R u96 Z1451 96),(R u96 Z1451 96)⟩,(R u48 Z2457 48),Z4114⟩,⟨⟨Z506,Z7032,Z506,Z506⟩,⟨(R u96 Z1652 96),(R Z7606 u83 83),(R u96 Z1652 96),(R u96 Z1652 96)⟩,Z2984,Z4370⟩,⟨⟨(R u3 Z944 3),(R (R Z7177 u75 75) u89 89),(R u3 Z944 3),(R u3 Z944 3)⟩,(R u104 Z1963 104),Z3229,Z4630⟩,⟨⟨(R u96 Z1229 96),(R (R Z7323 u75 75) u83 83),(R u96 Z1229 96),(R u96 Z1229 96)⟩,Z2192,Z3761,(R (R Z6720 u68 68) u89 89)⟩⟩,⟨⟨⟨Z267,(R Z6855 u68 68),Z267,Z267⟩,⟨(R (R Z1513 u85 85) u89 89),(R (R Z7498 u82 82) u83 83),(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,(R (R (R Z2650 u50 50) u51 51) u180 180),(R Z4186 u127 127)⟩,⟨⟨(R (R (R (R Z613 u68 68) u75 75) u80 80) u108 108),(R Z7068 u82 82),(R (R (R (R Z613 u68 68) u75 75) u80 80) u108 108),(R (R (R (R Z613 u68 68) u75 75) u80 80) u108 108)⟩,⟨Z1761,(R Z7630 u83 83),Z1761,Z1761⟩,(R (R (R Z3020 u51 51) u57 57) u187 187),Z4434⟩,⟨⟨(R (R Z1037 u82 82) u83 83),(R Z7208 u82 82),(R (R Z1037 u82 82) u83 83),(R (R Z1037 u82 82) u83 83)⟩,(R u104 Z2013 104),Z3395,Z4714⟩,⟨⟨Z1307,(R (R Z7352 u75 75) u89 89),Z1307,Z1307⟩,(R u48 Z2243 48),Z3875,(R Z6745 u68 68)⟩⟩,⟨⟨⟨(R u3 Z319 3),(R Z6903 u82 82),(R u3 Z319 3),(R u3 Z319 3)⟩,⟨(R u96 Z1547 96),(R Z7533 u82 82),(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R u54 Z2750 54),Z4246⟩,⟨⟨Z670,(R (R Z7096 u83 83) u89 89),Z670,Z670⟩,⟨Z1826,(R Z7709 u89 89),Z1826,Z1826⟩,Z3087,Z4498⟩,⟨⟨(R u54 Z1114 54),(R Z7245 u89 89),(R u54 Z1114 54),(R u54 Z1114 54)⟩,(R u104 Z2079 104),Z3510,Z5709⟩,⟨⟨(R (R Z1358 u82 82) u89 89),(R Z7386 u75 75),(R (R Z1358 u82 82) u89 89),(R (R Z1358 u82 82) u89 89)⟩,Z2314,Z3998,(R (R (R Z6768 u68 68) u75 75) u89 89)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),(R (R Z6802 u68 68) u82 82),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u32 Z1420 32),(R Z7421 u83 83),(R u32 Z1420 32),(R u32 Z1420 32)⟩,(R u48 Z2362 48),Z4070⟩,⟨⟨(R u65 Z450 65),(R Z6961 u83 83),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u96 Z1600 96),(R Z7590 u83 83),(R u96 Z1600 96),(R u96 Z1600 96)⟩,(R u54 Z2841 54),Z4322⟩,⟨⟨(R (R Z774 u80 80) u111 111),Z7148,(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨Z1920,Z7783,Z1920,Z1920⟩,Z3158,Z4574⟩,⟨⟨(R (R Z1197 u83 83) u85 85),(R (R (R Z7307 u75 75) u82 82) u83 83),(R (R Z1197 u83 83) u85 85),(R (R Z1197 u83 83) u85 85)⟩,Z2156,Z3680,(R (R Z6351 u82 82) u83 83)⟩⟩,⟨⟨⟨Z160,(R (R Z6831 u68 68) u89 89),Z160,Z160⟩,⟨(R u96 Z1458 96),Z7460,(R u96 Z1458 96),(R u96 Z1458 96)⟩,(R u113 Z2517 113),Z4130⟩,⟨⟨Z518,Z7046,Z518,Z518⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z7612 u83 83),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z2989,Z4386⟩,⟨⟨Z990,(R Z7182 u75 75),Z990,Z990⟩,Z1990,Z3235,(R Z4646 u127 127)⟩,⟨⟨(R u96 Z1238 96),(R (R Z7328 u75 75) u83 83),(R u96 Z1238 96),(R u96 Z1238 96)⟩,Z2202,Z3826,(R Z6724 u68 68)⟩⟩,⟨⟨⟨Z289,(R Z6863 u68 68),Z289,Z289⟩,⟨Z1519,(R (R Z7514 u82 82) u89 89),Z1519,Z1519⟩,Z2671,Z4202⟩,⟨⟨Z621,Z7075,Z621,Z621⟩,⟨Z1770,(R Z7689 u89 89),Z1770,Z1770⟩,(R (R (R Z3046 u115 115) u121 121) u127 127),Z4450⟩,⟨⟨(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149),(R (R Z7216 u83 83) u89 89),(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149),(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149)⟩,Z2022,Z3434,Z4804⟩,⟨⟨Z1315,(R Z7360 u75 75),Z1315,Z1315⟩,(R u48 Z2253 48),Z3881,(R (R Z6751 u68 68) u83 83)⟩⟩,⟨⟨⟨Z336,Z6914,Z336,Z336⟩,⟨(R u96 Z1558 96),(R Z7542 u82 82),(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R (R u54 (R (R Z2757 u50 50) u53 53) 54) u182 182),Z4260⟩,⟨⟨Z695,(R Z7100 u83 83),Z695,Z695⟩,⟨(R Z1840 u40 40),(R Z7716 u89 89),(R Z1840 u40 40),(R Z1840 u40 40)⟩,(R (R Z3103 u108 108) u128 128),Z4514⟩,⟨⟨(R (R Z1145 u85 85) u118 118),Z7262,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),Z3564,(R Z5955 u68 68)⟩,⟨⟨Z1370,(R (R Z7398 u82 82) u83 83),Z1370,Z1370⟩,Z2319,Z4014,(R (R Z6773 u68 68) u75 75)⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z91 1) 3),(R (R (R Z6807 u68 68) u83 83) u89 89),(R u3 (R u1 Z91 1) 3),(R u3 (R u1 Z91 1) 3)⟩,⟨(R u32 Z1430 32),(R Z7436 u89 89),(R u32 Z1430 32),(R u32 Z1430 32)⟩,(R u48 Z2404 48),Z4082⟩,⟨⟨Z475,(R Z6965 u83 83),Z475,Z475⟩,⟨(R u96 Z1606 96),(R Z7595 u83 83),(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R u104 Z2885 104),Z4338⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z7159,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u54 Z1930 54),Z7804,(R u54 Z1930 54),(R u54 Z1930 54)⟩,Z3191,Z4590⟩,⟨⟨(R u32 Z1206 32),(R (R Z7312 u75 75) u82 82),(R u32 Z1206 32),(R u32 Z1206 32)⟩,Z2171,Z3719,(R Z6363 u82 82)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z6836 u68 68) u89 89),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u21 Z1477 21),Z7467,(R u21 Z1477 21),(R u21 Z1477 21)⟩,(R u113 Z2551 113),Z4150⟩,⟨⟨(R u3 Z529 3),(R Z7053 u75 75),(R u3 Z529 3),(R u3 Z529 3)⟩,⟨(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),(R Z7617 u83 83),(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162)⟩,(R Z2994 u121 121),Z4402⟩,⟨⟨Z996,(R Z7191 u89 89),Z996,Z996⟩,Z1996,(R u48 (R u32 Z3283 32) 48),(R Z4670 u127 127)⟩,⟨⟨(R u96 Z1245 96),(R (R Z7343 u75 75) u89 89),(R u96 Z1245 96),(R u96 Z1245 96)⟩,Z2209,Z3831,(R Z6731 u68 68)⟩⟩,⟨⟨⟨Z296,(R Z6878 u68 68),Z296,Z296⟩,⟨(R u32 Z1523 32),(R (R Z7520 u82 82) u89 89),(R u32 Z1523 32),(R u32 Z1523 32)⟩,(R Z2676 u115 115),Z4214⟩,⟨⟨Z647,Z7081,Z647,Z647⟩,⟨Z1796,(R Z7698 u89 89),Z1796,Z1796⟩,Z3054,(R Z4466 u127 127)⟩,⟨⟨Z1095,(R Z7220 u83 83),Z1095,Z1095⟩,(R u112 (R u104 Z2064 104) 112),Z3452,Z5176⟩,⟨⟨Z1327,(R Z7364 u75 75),Z1327,Z1327⟩,(R u48 Z2260 48),Z3885,(R Z6757 u68 68)⟩⟩,⟨⟨⟨(R Z349 u67 67),(R (R Z6946 u82 82) u83 83),(R Z349 u67 67),(R Z349 u67 67)⟩,⟨Z1572,(R Z7553 u82 82),Z1572,Z1572⟩,Z2796,Z4274⟩,⟨⟨(R (R Z720 u80 80) u110 110),(R Z7106 u83 83),(R (R Z720 u80 80) u110 110),(R (R Z720 u80 80) u110 110)⟩,⟨(R u104 Z1850 104),(R Z7730 u89 89),(R u104 Z1850 104),(R u104 Z1850 104)⟩,Z3109,Z4530⟩,⟨⟨(R u21 Z1149 21),Z7280,(R u21 Z1149 21),(R u21 Z1149 21)⟩,Z2122,Z3596,(R Z6045 u82 82)⟩,⟨⟨Z1375,(R Z7407 u82 82),Z1375,Z1375⟩,Z2341,Z4030,(R (R Z6778 u68 68) u75 75)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z6793 u68 68) u82 82) u83 83),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1408 u83 83) u89 89),(R Z7413 u83 83),(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,(R u48 Z2349 48),Z4050⟩,⟨⟨(R Z378 u40 40),(R Z6952 u82 82),(R Z378 u40 40),(R Z378 u40 40)⟩,⟨(R u32 Z1577 32),(R (R Z7581 u83 83) u89 89),(R u32 Z1577 32),(R u32 Z1577 32)⟩,Z2823,Z4294⟩,⟨⟨Z746,(R Z7125 u89 89),Z746,Z746⟩,⟨(R (R (R Z1892 u33 33) u53 53) u165 165),Z7755,(R (R (R Z1892 u33 33) u53 53) u165 165),(R (R (R Z1892 u33 33) u53 53) u165 165)⟩,Z3141,(R Z4550 u127 127)⟩,⟨⟨(R u21 Z1161 21),(R Z7299 u75 75),(R u21 Z1161 21),(R u21 Z1161 21)⟩,Z2136,Z3618,Z6155⟩⟩,⟨⟨⟨(R u3 (R u1 Z102 1) 3),(R (R Z6812 u68 68) u83 83),(R u3 (R u1 Z102 1) 3),(R u3 (R u1 Z102 1) 3)⟩,⟨(R u96 Z1445 96),Z7445,(R u96 Z1445 96),(R u96 Z1445 96)⟩,(R u48 Z2409 48),Z4102⟩,⟨⟨Z501,(R Z6991 u89 89),Z501,Z501⟩,⟨(R u96 Z1645 96),(R Z7602 u83 83),(R u96 Z1645 96),(R u96 Z1645 96)⟩,Z2965,Z4358⟩,⟨⟨(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),Z7169,(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R u54 Z1943 54),Z7838,(R u54 Z1943 54),(R u54 Z1943 54)⟩,(R (R (R Z3210 u110 110) u118 118) u128 128),Z4614⟩,⟨⟨(R u32 Z1218 32),(R (R Z7319 u75 75) u82 82),(R u32 Z1218 32),(R u32 Z1218 32)⟩,(R (R Z2185 u108 108) u110 110),Z3758,(R Z6714 u68 68)⟩⟩,⟨⟨⟨Z261,(R Z6848 u68 68),Z261,Z261⟩,⟨Z1489,(R (R Z7494 u82 82) u83 83),Z1489,Z1489⟩,Z2647,Z4170⟩,⟨⟨Z588,(R Z7060 u75 75),Z588,Z588⟩,⟨Z1754,(R Z7627 u83 83),Z1754,Z1754⟩,Z3006,Z4422⟩,⟨⟨Z1014,(R Z7205 u82 82),Z1014,Z1014⟩,(R u104 Z2007 104),Z3339,Z4702⟩,⟨⟨(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),(R (R Z7349 u75 75) u89 89),(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153)⟩,(R (R (R Z2238 u75 75) u108 108) u111 111),Z3862,(R (R Z6737 u68 68) u89 89)⟩⟩,⟨⟨⟨Z308,Z6897,Z308,Z308⟩,⟨(R u32 Z1534 32),(R Z7528 u82 82),(R u32 Z1534 32),(R u32 Z1534 32)⟩,(R u113 Z2724 113),Z4234⟩,⟨⟨Z665,(R Z7087 u82 82),Z665,Z665⟩,⟨Z1818,(R Z7705 u89 89),Z1818,Z1818⟩,Z3078,Z4486⟩,⟨⟨(R u54 (R u21 Z1102 21) 54),(R Z7226 u83 83),(R u54 (R u21 Z1102 21) 54),(R u54 (R u21 Z1102 21) 54)⟩,(R u112 (R u104 Z2073 104) 112),Z3464,Z5432⟩,⟨⟨(R (R Z1354 u82 82) u89 89),(R Z7377 u75 75),(R (R Z1354 u82 82) u89 89),(R (R Z1354 u82 82) u89 89)⟩,Z2306,Z3986,(R (R Z6764 u68 68) u75 75)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z6798 u68 68) u82 82),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u32 Z1414 32),(R Z7417 u83 83),(R u32 Z1414 32),(R u32 Z1414 32)⟩,(R u48 Z2359 48),Z4064⟩,⟨⟨(R (R Z400 u68 68) u80 80),(R Z6957 u82 82),(R (R Z400 u68 68) u80 80),(R (R Z400 u68 68) u80 80)⟩,⟨(R u32 Z1581 32),(R (R Z7587 u83 83) u89 89),(R u32 Z1581 32),(R u32 Z1581 32)⟩,(R (R Z2838 u115 115) u127 127),(R Z4310 u127 127)⟩,⟨⟨Z764,Z7141,Z764,Z764⟩,⟨Z1899,Z7776,Z1899,Z1899⟩,(R Z3155 u127 127),Z4562⟩,⟨⟨Z1184,(R Z7304 u75 75),Z1184,Z1184⟩,Z2144,Z3654,Z6313⟩⟩,⟨⟨⟨(R u3 Z150 3),(R (R Z6817 u68 68) u83 83),(R u3 Z150 3),(R u3 Z150 3)⟩,⟨(R u96 Z1452 96),Z7455,(R u96 Z1452 96),(R u96 Z1452 96)⟩,(R u48 (R Z2471 u40 40) 48),(R Z4118 u127 127)⟩,⟨⟨Z507,(R Z7037 u75 75),Z507,Z507⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),(R Z7608 u83 83),(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩,Z2985,Z4374⟩,⟨⟨(R u3 Z953 3),(R Z7179 u75 75),(R u3 Z953 3),(R u3 Z953 3)⟩,(R (R Z1975 u110 110) u118 118),Z3232,Z4634⟩,⟨⟨(R u96 Z1232 96),(R (R Z7324 u75 75) u83 83),(R u96 Z1232 96),(R u96 Z1232 96)⟩,Z2197,Z3762,(R Z6721 u68 68)⟩⟩,⟨⟨⟨(R (R (R Z270 u2 2) u5 5) u134 134),(R Z6857 u68 68),(R (R (R Z270 u2 2) u5 5) u134 134),(R (R (R Z270 u2 2) u5 5) u134 134)⟩,⟨(R (R Z1514 u85 85) u89 89),(R (R Z7499 u82 82) u83 83),(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,(R (R (R Z2651 u50 50) u51 51) u180 180),Z4190⟩,⟨⟨(R (R (R Z614 u75 75) u80 80) u108 108),(R Z7069 u83 83),(R (R (R Z614 u75 75) u80 80) u108 108),(R (R (R Z614 u75 75) u80 80) u108 108)⟩,⟨Z1762,(R Z7631 u83 83),Z1762,Z1762⟩,(R (R (R Z3023 u51 51) u57 57) u187 187),Z4438⟩,⟨⟨(R (R (R Z1038 u68 68) u82 82) u83 83),(R Z7209 u82 82),(R (R (R Z1038 u68 68) u82 82) u83 83),(R (R (R Z1038 u68 68) u82 82) u83 83)⟩,Z2015,Z3397,(R Z4718 u127 127)⟩,⟨⟨Z1309,(R Z7353 u75 75),Z1309,Z1309⟩,(R u48 Z2247 48),Z3878,(R (R Z6748 u68 68) u75 75)⟩⟩,⟨⟨⟨Z320,(R Z6904 u83 83),Z320,Z320⟩,⟨(R u96 Z1548 96),(R Z7535 u82 82),(R u96 Z1548 96),(R u96 Z1548 96)⟩,(R u54 Z2754 54),(R Z4250 u127 127)⟩,⟨⟨Z676,(R Z7097 u83 83),Z676,Z676⟩,⟨Z1827,(R Z7710 u89 89),Z1827,Z1827⟩,Z3093,Z4502⟩,⟨⟨(R (R Z1142 u82 82) u85 85),Z7257,(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,Z2083,Z3515,Z5713⟩,⟨⟨Z1362,(R Z7395 u75 75),Z1362,Z1362⟩,Z2315,Z4002,(R (R Z6769 u68 68) u75 75)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),(R (R Z6803 u68 68) u82 82),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u32 Z1424 32),(R Z7422 u83 83),(R u32 Z1424 32),(R u32 Z1424 32)⟩,(R u48 Z2363 48),Z4074⟩,⟨⟨Z459,(R Z6962 u83 83),Z459,Z459⟩,⟨(R u96 Z1601 96),(R Z7591 u83 83),(R u96 Z1601 96),(R u96 Z1601 96)⟩,(R Z2865 u40 40),Z4326⟩,⟨⟨(R (R (R Z775 u75 75) u80 80) u111 111),Z7151,(R (R (R Z775 u75 75) u80 80) u111 111),(R (R (R Z775 u75 75) u80 80) u111 111)⟩,⟨Z1922,Z7785,Z1922,Z1922⟩,(R u54 Z3163 54),Z4578⟩,⟨⟨(R (R Z1200 u83 83) u85 85),(R (R (R Z7309 u75 75) u82 82) u89 89),(R (R Z1200 u83 83) u85 85),(R (R Z1200 u83 83) u85 85)⟩,Z2159,Z3684,(R (R Z6357 u82 82) u89 89)⟩⟩,⟨⟨⟨Z161,(R (R Z6832 u68 68) u89 89),Z161,Z161⟩,⟨Z1463,Z7461,Z1463,Z1463⟩,(R u113 Z2520 113),Z4138⟩,⟨⟨Z519,Z7047,Z519,Z519⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z7614 u83 83),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z2991,Z4390⟩,⟨⟨Z991,(R Z7184 u75 75),Z991,Z991⟩,Z1991,Z3236,Z4650⟩,⟨⟨(R u96 Z1241 96),(R (R Z7329 u75 75) u83 83),(R u96 Z1241 96),(R u96 Z1241 96)⟩,Z2203,Z3827,(R Z6725 u68 68)⟩⟩,⟨⟨⟨Z293,(R Z6870 u68 68),Z293,Z293⟩,⟨(R u32 Z1520 32),(R (R Z7515 u82 82) u89 89),(R u32 Z1520 32),(R u32 Z1520 32)⟩,Z2672,Z4206⟩,⟨⟨Z622,Z7076,Z622,Z622⟩,⟨(R u3 Z1774 3),(R Z7691 u89 89),(R u3 Z1774 3),(R u3 Z1774 3)⟩,(R (R (R Z3047 u115 115) u121 121) u127 127),Z4454⟩,⟨⟨(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149),(R Z7217 u83 83),(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149)⟩,(R Z2029 u111 111),Z3436,Z4945⟩,⟨⟨Z1316,(R Z7361 u75 75),Z1316,Z1316⟩,(R u48 Z2254 48),Z3882,(R (R Z6753 u68 68) u89 89)⟩⟩,⟨⟨⟨Z346,(R (R Z6919 u75 75) u83 83),Z346,Z346⟩,⟨(R u96 Z1559 96),(R Z7549 u82 82),(R u96 Z1559 96),(R u96 Z1559 96)⟩,(R (R u54 (R (R Z2759 u50 50) u53 53) 54) u182 182),Z4262⟩,⟨⟨Z697,(R Z7101 u83 83),Z697,Z697⟩,⟨(R Z1843 u40 40),(R Z7717 u89 89),(R Z1843 u40 40),(R Z1843 u40 40)⟩,(R (R Z3104 u108 108) u128 128),Z4518⟩,⟨⟨(R (R (R Z1146 u82 82) u85 85) u118 118),Z7265,(R (R (R Z1146 u82 82) u85 85) u118 118),(R (R (R Z1146 u82 82) u85 85) u118 118)⟩,(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),Z3569,(R (R Z5973 u68 68) u82 82)⟩,⟨⟨Z1371,(R (R Z7400 u82 82) u89 89),Z1371,Z1371⟩,Z2338,Z4018,(R (R Z6775 u68 68) u75 75)⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z92 1) 3),(R (R Z6808 u68 68) u83 83),(R u3 (R u1 Z92 1) 3),(R u3 (R u1 Z92 1) 3)⟩,⟨(R u32 Z1431 32),(R Z7437 u89 89),(R u32 Z1431 32),(R u32 Z1431 32)⟩,(R u48 Z2405 48),Z4086⟩,⟨⟨Z478,(R Z6967 u83 83),Z478,Z478⟩,⟨(R Z1624 u127 127),(R Z7597 u83 83),(R Z1624 u127 127),(R Z1624 u127 127)⟩,(R (R Z2888 u118 118) u128 128),Z4342⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z7160,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1931,Z7806,Z1931,Z1931⟩,(R (R (R Z3205 u110 110) u118 118) u128 128),Z4594⟩,⟨⟨(R u32 Z1210 32),(R (R Z7313 u75 75) u82 82),(R u32 Z1210 32),(R u32 Z1210 32)⟩,Z2172,Z3722,(R (R Z6405 u83 83) u89 89)⟩⟩,⟨⟨⟨(R u65 Z231 65),(R (R Z6837 u68 68) u89 89),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u21 Z1483 21),(R (R (R Z7490 u82 82) u83 83) u89 89),(R u21 Z1483 21),(R u21 Z1483 21)⟩,(R u113 Z2556 113),Z4154⟩,⟨⟨(R u3 Z530 3),(R (R Z7054 u75 75) u82 82),(R u3 Z530 3),(R u3 Z530 3)⟩,⟨(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),(R Z7619 u83 83),(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162)⟩,(R Z2996 u121 121),Z4406⟩,⟨⟨Z999,Z7194,Z999,Z999⟩,(R Z2001 u40 40),(R u48 (R u32 Z3284 32) 48),Z4678⟩,⟨⟨(R u96 Z1247 96),(R (R Z7344 u75 75) u89 89),(R u96 Z1247 96),(R u96 Z1247 96)⟩,Z2214,Z3832,(R (R Z6732 u68 68) u75 75)⟩⟩,⟨⟨⟨Z297,Z6886,Z297,Z297⟩,⟨(R u32 Z1530 32),(R (R Z7521 u82 82) u89 89),(R u32 Z1530 32),(R u32 Z1530 32)⟩,(R Z2677 u115 115),Z4218⟩,⟨⟨Z648,(R (R Z7082 u82 82) u83 83),Z648,Z648⟩,⟨(R Z1812 u115 115),(R Z7699 u89 89),(R Z1812 u115 115),(R Z1812 u115 115)⟩,Z3060,Z4470⟩,⟨⟨(R u21 Z1096 21),(R Z7221 u83 83),(R u21 Z1096 21),(R u21 Z1096 21)⟩,(R u112 (R u104 Z2065 104) 112),Z3456,Z5248⟩,⟨⟨Z1330,(R Z7369 u75 75),Z1330,Z1330⟩,(R u48 Z2261 48),Z3886,(R Z6758 u68 68)⟩⟩,⟨⟨⟨(R Z352 u67 67),(R (R Z6948 u82 82) u89 89),(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u32 Z1573 32),(R Z7555 u82 82),(R u32 Z1573 32),(R u32 Z1573 32)⟩,Z2797,Z4278⟩,⟨⟨(R (R Z721 u80 80) u110 110),(R Z7119 u89 89),(R (R Z721 u80 80) u110 110),(R (R Z721 u80 80) u110 110)⟩,⟨(R u104 Z1856 104),Z7737,(R u104 Z1856 104),(R u104 Z1856 104)⟩,Z3115,Z4534⟩,⟨⟨(R u21 Z1151 21),(R (R Z7293 u75 75) u82 82),(R u21 Z1151 21),(R u21 Z1151 21)⟩,(R Z2130 u121 121),Z3614,Z6111⟩,⟨⟨Z1376,(R Z7408 u82 82),Z1376,Z1376⟩,(R (R Z2343 u110 110) u111 111),Z4034,(R (R Z6780 u68 68) u83 83)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z6795 u68 68) u82 82) u89 89),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R (R Z1410 u75 75) u83 83) u89 89),(R Z7414 u83 83),(R (R (R Z1410 u75 75) u83 83) u89 89),(R (R (R Z1410 u75 75) u83 83) u89 89)⟩,(R u48 Z2350 48),Z4054⟩,⟨⟨(R Z379 u40 40),(R Z6953 u82 82),(R Z379 u40 40),(R Z379 u40 40)⟩,⟨(R u32 Z1578 32),(R (R Z7582 u83 83) u89 89),(R u32 Z1578 32),(R u32 Z1578 32)⟩,(R (R Z2834 u115 115) u127 127),Z4298⟩,⟨⟨Z747,Z7129,Z747,Z747⟩,⟨(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),Z7757,(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165)⟩,(R (R Z3152 u121 121) u127 127),Z4554⟩,⟨⟨(R u21 Z1163 21),(R Z7300 u75 75),(R u21 Z1163 21),(R u21 Z1163 21)⟩,Z2138,Z3619,(R Z6177 u82 82)⟩⟩,⟨⟨⟨(R u3 (R u1 Z103 1) 3),(R (R Z6814 u68 68) u83 83),(R u3 (R u1 Z103 1) 3),(R u3 (R u1 Z103 1) 3)⟩,⟨(R u96 Z1446 96),Z7446,(R u96 Z1446 96),(R u96 Z1446 96)⟩,(R u48 Z2410 48),Z4106⟩,⟨⟨Z503,Z7005,Z503,Z503⟩,⟨(R u96 Z1648 96),(R Z7603 u83 83),(R u96 Z1648 96),(R u96 Z1648 96)⟩,(R (R (R Z2967 u50 50) u57 57) u186 186),Z4362⟩,⟨⟨Z941,(R (R Z7174 u75 75) u82 82),Z941,Z941⟩,(R u104 Z1951 104),Z3222,(R Z4618 u127 127)⟩,⟨⟨(R u32 Z1219 32),(R (R (R Z7321 u75 75) u83 83) u89 89),(R u32 Z1219 32),(R u32 Z1219 32)⟩,(R (R Z2188 u108 108) u110 110),Z3759,(R (R Z6717 u68 68) u82 82)⟩⟩,⟨⟨⟨Z262,(R Z6850 u68 68),Z262,Z262⟩,⟨Z1502,(R (R Z7495 u82 82) u83 83),Z1502,Z1502⟩,Z2648,Z4174⟩,⟨⟨Z590,(R Z7064 u75 75),Z590,Z590⟩,⟨Z1759,(R Z7628 u83 83),Z1759,Z1759⟩,Z3009,Z4426⟩,⟨⟨Z1015,(R Z7206 u82 82),Z1015,Z1015⟩,(R u104 Z2009 104),Z3392,(R Z4706 u127 127)⟩,⟨⟨(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),(R (R Z7350 u75 75) u89 89),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153)⟩,(R (R (R Z2240 u75 75) u108 108) u111 111),Z3863,(R Z6742 u68 68)⟩⟩,⟨⟨⟨Z309,Z6898,Z309,Z309⟩,⟨(R u32 Z1535 32),(R Z7529 u82 82),(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R u54 Z2748 54),Z4238⟩,⟨⟨Z666,(R Z7089 u82 82),Z666,Z666⟩,⟨Z1821,(R Z7706 u89 89),Z1821,Z1821⟩,Z3080,Z4490⟩,⟨⟨(R u54 (R u21 Z1104 21) 54),(R Z7240 u89 89),(R u54 (R u21 Z1104 21) 54),(R u54 (R u21 Z1104 21) 54)⟩,(R u112 (R u104 Z2074 104) 112),Z3465,(R Z5583 u127 127)⟩,⟨⟨(R (R Z1355 u82 82) u89 89),(R Z7381 u75 75),(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,Z2312,Z3990,(R (R (R Z6765 u68 68) u75 75) u82 82)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u67 67),(R (R Z6799 u68 68) u82 82),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R u32 Z1418 32),(R Z7419 u83 83),(R u32 Z1418 32),(R u32 Z1418 32)⟩,(R u48 Z2360 48),Z4066⟩,⟨⟨(R u65 Z437 65),(R Z6958 u82 82),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u32 Z1582 32),(R Z7588 u83 83),(R u32 Z1582 32),(R u32 Z1582 32)⟩,(R (R Z2839 u115 115) u127 127),Z4314⟩,⟨⟨(R (R (R Z772 u75 75) u80 80) u111 111),Z7145,(R (R (R Z772 u75 75) u80 80) u111 111),(R (R (R Z772 u75 75) u80 80) u111 111)⟩,⟨Z1911,Z7778,Z1911,Z1911⟩,(R Z3156 u121 121),Z4566⟩,⟨⟨(R (R Z1195 u83 83) u85 85),(R Z7305 u75 75),(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,Z2145,Z3656,Z6315⟩⟩,⟨⟨⟨Z158,(R (R Z6829 u68 68) u89 89),Z158,Z158⟩,⟨(R u96 Z1456 96),Z7457,(R u96 Z1456 96),(R u96 Z1456 96)⟩,(R u113 Z2507 113),Z4122⟩,⟨⟨Z509,(R Z7039 u82 82),Z509,Z509⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z7610 u83 83),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,Z2986,Z4378⟩,⟨⟨(R (R (R Z958 u17 17) u51 51) u147 147),(R Z7180 u75 75),(R (R (R Z958 u17 17) u51 51) u147 147),(R (R (R Z958 u17 17) u51 51) u147 147)⟩,Z1977,Z3233,Z4638⟩,⟨⟨(R u96 Z1235 96),(R (R Z7325 u75 75) u83 83),(R u96 Z1235 96),(R u96 Z1235 96)⟩,Z2199,Z3763,(R Z6722 u68 68)⟩⟩,⟨⟨⟨(R (R (R Z272 u2 2) u5 5) u134 134),(R Z6859 u68 68),(R (R (R Z272 u2 2) u5 5) u134 134),(R (R (R Z272 u2 2) u5 5) u134 134)⟩,⟨(R (R Z1517 u85 85) u89 89),(R (R Z7500 u82 82) u83 83),(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,(R (R (R Z2652 u50 50) u51 51) u180 180),Z4194⟩,⟨⟨(R (R (R (R Z616 u68 68) u75 75) u80 80) u108 108),Z7073,(R (R (R (R Z616 u68 68) u75 75) u80 80) u108 108),(R (R (R (R Z616 u68 68) u75 75) u80 80) u108 108)⟩,⟨Z1763,(R Z7632 u83 83),Z1763,Z1763⟩,(R (R (R Z3025 u51 51) u57 57) u187 187),Z4442⟩,⟨⟨(R (R (R Z1039 u68 68) u82 82) u83 83),(R Z7211 u82 82),(R (R (R Z1039 u68 68) u82 82) u83 83),(R (R (R Z1039 u68 68) u82 82) u83 83)⟩,Z2016,Z3399,(R Z4726 u127 127)⟩,⟨⟨Z1312,(R Z7354 u75 75),Z1312,Z1312⟩,(R u48 Z2248 48),Z3879,(R Z6749 u68 68)⟩⟩,⟨⟨⟨Z334,(R Z6906 u89 89),Z334,Z334⟩,⟨(R u96 Z1556 96),(R Z7537 u82 82),(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R (R u54 (R (R Z2755 u50 50) u53 53) 54) u182 182),Z4254⟩,⟨⟨Z692,(R Z7098 u83 83),Z692,Z692⟩,⟨Z1828,(R Z7711 u89 89),Z1828,Z1828⟩,(R (R Z3099 u108 108) u128 128),Z4506⟩,⟨⟨(R (R (R Z1143 u82 82) u85 85) u118 118),Z7258,(R (R (R Z1143 u82 82) u85 85) u118 118),(R (R (R Z1143 u82 82) u85 85) u118 118)⟩,Z2084,Z3536,(R Z5716 u127 127)⟩,⟨⟨Z1363,(R Z7396 u75 75),Z1363,Z1363⟩,Z2316,Z4006,(R (R Z6770 u68 68) u75 75)⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z89 1) 3),(R (R Z6804 u68 68) u82 82),(R u3 (R u1 Z89 1) 3),(R u3 (R u1 Z89 1) 3)⟩,⟨(R u32 Z1425 32),(R Z7434 u89 89),(R u32 Z1425 32),(R u32 Z1425 32)⟩,(R u48 Z2364 48),Z4078⟩,⟨⟨Z471,(R Z6963 u83 83),Z471,Z471⟩,⟨(R u96 Z1603 96),(R Z7593 u83 83),(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R u104 Z2872 104),Z4330⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z7154,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1923,Z7792,Z1923,Z1923⟩,(R u54 Z3167 54),Z4582⟩,⟨⟨Z1201,(R (R Z7310 u75 75) u82 82),Z1201,Z1201⟩,Z2162,Z3707,(R (R Z6359 u82 82) u89 89)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z6833 u68 68) u89 89),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1466,Z7462,Z1466,Z1466⟩,(R (R (R u113 Z2521 113) u115 115) u121 121),Z4142⟩,⟨⟨(R u3 Z520 3),Z7049,(R u3 Z520 3),(R u3 Z520 3)⟩,⟨Z1712,(R Z7615 u83 83),Z1712,Z1712⟩,Z2992,Z4394⟩,⟨⟨Z992,(R Z7185 u75 75),Z992,Z992⟩,Z1992,(R u48 (R u32 Z3274 32) 48),Z4654⟩,⟨⟨(R u96 Z1242 96),(R (R Z7330 u75 75) u83 83),(R u96 Z1242 96),(R u96 Z1242 96)⟩,Z2204,Z3829,(R Z6727 u68 68)⟩⟩,⟨⟨⟨Z294,(R Z6871 u68 68),Z294,Z294⟩,⟨(R u32 Z1521 32),(R (R Z7516 u82 82) u89 89),(R u32 Z1521 32),(R u32 Z1521 32)⟩,Z2674,Z4210⟩,⟨⟨Z628,Z7078,Z628,Z628⟩,⟨(R u3 Z1783 3),(R Z7696 u89 89),(R u3 Z1783 3),(R u3 Z1783 3)⟩,(R (R (R Z3051 u115 115) u121 121) u127 127),Z4458⟩,⟨⟨(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149),(R Z7218 u83 83),(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149)⟩,(R u112 (R u104 Z2058 104) 112),Z3437,Z5158⟩,⟨⟨Z1317,(R Z7362 u75 75),Z1317,Z1317⟩,(R u48 Z2255 48),Z3883,(R Z6755 u68 68)⟩⟩,⟨⟨⟨(R Z347 u67 67),(R Z6935 u89 89),(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u96 Z1560 96),(R Z7550 u82 82),(R u96 Z1560 96),(R u96 Z1560 96)⟩,Z2787,Z4266⟩,⟨⟨Z702,(R Z7103 u83 83),Z702,Z702⟩,⟨(R u104 Z1845 104),(R Z7720 u89 89),(R u104 Z1845 104),(R u104 Z1845 104)⟩,Z3105,Z4522⟩,⟨⟨(R (R Z1147 u82 82) u118 118),Z7266,(R (R Z1147 u82 82) u118 118),(R (R Z1147 u82 82) u118 118)⟩,Z2110,Z3589,(R (R Z5979 u68 68) u83 83)⟩,⟨⟨Z1372,(R Z7402 u82 82),Z1372,Z1372⟩,Z2339,Z4022,(R (R Z6776 u68 68) u75 75)⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z99 1) 3),(R (R Z6809 u68 68) u83 83),(R u3 (R u1 Z99 1) 3),(R u3 (R u1 Z99 1) 3)⟩,⟨(R u32 Z1432 32),(R Z7438 u89 89),(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R u48 Z2406 48),Z4090⟩,⟨⟨(R (R (R Z483 u2 2) u9 9) u138 138),(R Z6968 u83 83),(R (R (R Z483 u2 2) u9 9) u138 138),(R (R (R Z483 u2 2) u9 9) u138 138)⟩,⟨(R u32 Z1642 32),(R Z7598 u83 83),(R u32 Z1642 32),(R u32 Z1642 32)⟩,Z2946,Z4346⟩,⟨⟨Z894,Z7161,Z894,Z894⟩,⟨(R u54 Z1932 54),Z7813,(R u54 Z1932 54),(R u54 Z1932 54)⟩,(R (R Z3206 u118 118) u128 128),Z4598⟩,⟨⟨(R u32 Z1212 32),(R (R Z7314 u75 75) u82 82),(R u32 Z1212 32),(R u32 Z1212 32)⟩,Z2182,Z3733,(R Z6409 u83 83)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z6838 u68 68) u89 89),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u21 Z1484 21),(R (R Z7491 u82 82) u83 83),(R u21 Z1484 21),(R u21 Z1484 21)⟩,Z2628,Z4158⟩,⟨⟨Z531,(R (R Z7055 u75 75) u83 83),Z531,Z531⟩,⟨(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),(R Z7620 u83 83),(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162)⟩,(R Z2997 u121 121),Z4410⟩,⟨⟨Z1004,Z7199,Z1004,Z1004⟩,(R Z2002 u40 40),Z3333,Z4682⟩,⟨⟨Z1250,(R (R Z7345 u75 75) u89 89),Z1250,Z1250⟩,Z2229,Z3858,(R Z6733 u68 68)⟩⟩,⟨⟨⟨Z298,(R Z6887 u82 82),Z298,Z298⟩,⟨(R u32 Z1531 32),(R Z7522 u82 82),(R u32 Z1531 32),(R u32 Z1531 32)⟩,(R Z2678 u115 115),Z4222⟩,⟨⟨Z651,(R (R Z7084 u82 82) u89 89),Z651,Z651⟩,⟨(R (R Z1814 u67 67) u115 115),(R Z7701 u89 89),(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,Z3061,Z4474⟩,⟨⟨(R u54 (R u21 Z1099 21) 54),(R Z7223 u83 83),(R u54 (R u21 Z1099 21) 54),(R u54 (R u21 Z1099 21) 54)⟩,(R u112 (R u104 Z2067 104) 112),Z3460,Z5263⟩,⟨⟨Z1333,(R Z7370 u75 75),Z1333,Z1333⟩,Z2295,Z3974,(R Z6760 u68 68)⟩⟩,⟨⟨⟨Z353,(R Z6949 u82 82),Z353,Z353⟩,⟨(R u32 Z1574 32),(R (R Z7578 u83 83) u89 89),(R u32 Z1574 32),(R u32 Z1574 32)⟩,Z2807,Z4282⟩,⟨⟨(R (R Z723 u80 80) u110 110),(R Z7120 u89 89),(R (R Z723 u80 80) u110 110),(R (R Z723 u80 80) u110 110)⟩,⟨(R (R Z1868 u68 68) u108 108),Z7741,(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,Z3121,Z4538⟩,⟨⟨(R u21 Z1152 21),(R (R Z7294 u75 75) u83 83),(R u21 Z1152 21),(R u21 Z1152 21)⟩,(R Z2133 u121 121),Z3615,(R Z6115 u82 82)⟩,⟨⟨Z1378,(R Z7409 u82 82),Z1378,Z1378⟩,(R (R Z2344 u110 110) u111 111),Z4038,(R Z6784 u68 68)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21408 ok21408)
