import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s24969 : Store4 := (node (node (node (node (node (node (lf 2113602) (lf 1116979577060089886) (lf 2113602) (lf 2113602)) (node (lf 3825639461) (lf 8855355988668131672116) (lf 3825639461) (lf 3825639461)) (node (lf 121510330785989) (lf 1126010968322555978) (lf 121510330785989) (lf 121510330785989)) (node (lf 14020102025499227553852) (lf 738675008532152346) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 26939175837705) (lf 8043483056850111528976) (lf 26939175837705) (lf 26939175837705)) (node (lf 4094074909) (lf 88519813005320) (lf 4094074909) (lf 4094074909)) (node (lf 121510733439131) (lf 9224110701968642834440) (lf 121510733439131) (lf 121510733439131)) (node (lf 3293463) (lf 7305793449980110340134) (lf 3293463) (lf 3293463))) (node (node (lf 990879889489084556) (lf 6346391615862070296604) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 125908377215173) (lf 909805198712061966) (lf 125908377215173) (lf 125908377215173)) (node (lf 1810649) (lf 7231817309306648477710) (lf 1810649) (lf 1810649)) (node (lf 3342663) (lf 135253218738246) (lf 3342663) (lf 3342663))) (node (node (lf 101716168335525) (lf 7527091324072197799966) (lf 101716168335525) (lf 101716168335525)) (node (lf 121509793849485) (lf 909817295487451172) (lf 121509793849485) (lf 121509793849485)) (node (lf 111225898279994892218925104) (lf 1126007667169984532) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (lf 3187075))) (node (node (node (lf 40134926082057) (lf 963864884029186092) (lf 40134926082057) (lf 40134926082057)) (node (lf 7986405399) (lf 9298140897932261146678) (lf 7986405399) (lf 7986405399)) (node (lf 103367511432038939215151126) (lf 135250735710316) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 9445881521099733975230) (lf 108861986488346) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1243022086335823893) (lf 9372026932528314974224) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 8523341883) (lf 1044923633363648520) (lf 8523341883) (lf 8523341883)) (node (lf 9224362949183415074970) (lf 7748542312855034740744) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3178789) (lf 9224281855247157641254) (lf 3178789) (lf 3178789))) (node (node (lf 86441664369572614550798350) (lf 6641602571436743295004) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 14430101703) (lf 111061479538708) (lf 14430101703) (lf 14430101703)) (node (lf 15369543845) (lf 107761669537806) (lf 15369543845) (lf 15369543845)) (node (lf 3227987) (lf 135254024044626) (lf 3227987) (lf 3227987))) (node (node (lf 1425580) (lf 8043681222930297585694) (lf 1425580) (lf 1425580)) (node (lf 114912858267791) (lf 91270270517286) (lf 114912858267791) (lf 114912858267791)) (node (lf 140204444672243) (lf 1108013059601661972) (lf 140204444672243) (lf 140204444672243)) (lf 3539327))) (node (node (node (lf 1207006484530069517) (lf 900819985864613942) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 8120639541) (lf 9372080998813587701818) (lf 8120639541) (lf 8120639541)) (node (lf 9076798002144061472918) (lf 738665108095533064) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3260675) (lf 7748515306650433257508) (lf 3260675) (lf 3260675))) (node (node (lf 84628054252200188107210760) (lf 7895918115857467949080) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 516157) (lf 747686058225090572) (lf 516157) (lf 516157)) (node (lf 16980353229) (lf 738667311950757900) (lf 16980353229) (lf 16980353229)) (node (lf 3457325) (lf 7748542345840383574084) (lf 3457325) (lf 3457325))) (node (node (lf 1319057) (lf 9371783744745506291740) (lf 1319057) (lf 1319057)) (node (lf 128107668906183) (lf 909815645481811990) (lf 128107668906183) (lf 128107668906183)) (node (lf 1117024664621449384) (lf 882787994900283412) (lf 1117024664621449384) (lf 1117024664621449384)) (lf 3490145)) (node (node (lf 1360121175547961358) (lf 9372080983420424912926) (lf 1360121175547961358) (lf 1360121175547961358)) (node (lf 7583965201) (lf 1157552660737228868) (lf 7583965201) (lf 7583965201)) (node (lf 136905775456441) (lf 7453232285785140805654) (lf 136905775456441) (lf 136905775456441)) (lf 1143993478645571600))) (node (node (node (lf 1215997190170869775) (lf 1080977167783411779) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 67624059232283) (lf 9372026969911710318676) (lf 67624059232283) (lf 67624059232283)) (node (lf 16711885013) (lf 6125012661583527231496) (lf 16711885013) (lf 16711885013)) (node (lf 3195149) (lf 9076707901557701165092) (lf 3195149) (lf 3195149))) (node (node (lf 102815008792731) (lf 9371765728147973521432) (lf 102815008792731) (lf 102815008792731)) (node (lf 2105529) (lf 1125988426924900364) (lf 2105529) (lf 2105529)) (node (lf 14967070879) (lf 135249326424076) (lf 14967070879) (lf 14967070879)) (node (lf 3440961) (lf 1107993268392394820) (lf 3440961) (lf 3440961))) (node (node (lf 161631296618535) (lf 7895963155152276619294) (lf 161631296618535) (lf 161631296618535)) (node (lf 12175328519691929477186) (lf 882794047985975322) (lf 12175328519691929477186) (lf 12175328519691929477186)) (node (lf 13429788191944845393964) (lf 1044925280483049492) (lf 13429788191944845393964) (lf 13429788191944845393964)) (lf 3482023)) (node (node (lf 11879702701) (lf 9372062974519473537064) (lf 11879702701) (lf 11879702701)) (node (lf 120410953392339) (lf 13288611910) (lf 120410953392339) (lf 120410953392339)) (node (lf 13946297033705294348346) (lf 7748542320551616135190) (lf 13946297033705294348346) (lf 13946297033705294348346)) (lf 837755297094647836)))) (node (node (node (node (lf 1630345) (lf 900812289283219496) (lf 1630345) (lf 1630345)) (node (lf 11363464596172608667668) (lf 8043618185729653817398) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 120960574963908) (lf 17248698450) (lf 120960574963908) (lf 120960574963908)) (node (lf 140754468946140) (lf 7748380193164053757978) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 82209907429036952849072140) (lf 7526983229984559317008) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12685107381) (lf 1157509775756574728) (lf 12685107381) (lf 12685107381)) (node (lf 138003676356819) (lf 91268592222216) (lf 138003676356819) (lf 138003676356819)) (node (lf 3473689) (lf 107763280150566) (lf 3473689) (lf 3473689))) (node (node (lf 1302559) (lf 7379409283991684235292) (lf 1302559) (lf 1302559)) (node (lf 125358017413317) (lf 88520216379406) (lf 125358017413317) (lf 125358017413317)) (node (lf 1777873) (lf 7748371179367729233934) (lf 1777873) (lf 1777873)) (node (lf 3490121) (lf 115462277578826) (lf 3490121) (lf 3490121))) (node (node (lf 97318121808009) (lf 9371765731446508404766) (lf 97318121808009) (lf 97318121808009)) (node (lf 936861435992506508) (lf 11007172644) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1153054011328954544) (lf 13288128532) (lf 1153054011328954544) (lf 1153054011328954544)) (lf 3342715))) (node (node (node (lf 13490069641) (lf 918829986596020270) (lf 13490069641) (lf 13490069641)) (node (lf 135802505322663) (lf 9372062982216054931510) (lf 135802505322663) (lf 135802505322663)) (node (lf 135804250415303) (lf 17249026170) (lf 135804250415303) (lf 135804250415303)) (node (lf 1056889) (lf 115459056353306) (lf 1056889) (lf 1056889))) (node (node (lf 47830836387863) (lf 6715317487938654404632) (lf 47830836387863) (lf 47830836387863)) (node (lf 4228243487) (lf 10805641224) (lf 4228243487) (lf 4228243487)) (node (lf 6241869853) (lf 115457848393736) (lf 6241869853) (lf 6241869853)) (node (lf 3309861) (lf 9224317884044176670758) (lf 3309861) (lf 3309861))) (node (node (lf 8191075032088930599054) (lf 8043564128240474112028) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 40136939708425) (lf 17247862804) (lf 40136939708425) (lf 40136939708425)) (node (lf 66528037642281) (lf 7748542316153569624078) (lf 66528037642281) (lf 66528037642281)) (node (lf 3391829) (lf 135255500439656) (lf 3391829) (lf 3391829))) (node (node (lf 59926672416781) (lf 7896134291938117009438) (lf 59926672416781) (lf 59926672416781)) (node (lf 13893197967) (lf 1107976778603741222) (lf 13893197967) (lf 13893197967)) (node (lf 136905775308983) (lf 6125012669280108625942) (lf 136905775308983) (lf 136905775308983)) (lf 756683906732064784))) (node (node (node (lf 112711552868493) (lf 1116992771199623222) (lf 112711552868493) (lf 112711552868493)) (node (lf 12416639157) (lf 9150548940839411433544) (lf 12416639157) (lf 12416639157)) (node (lf 8120901719) (lf 909801896485748744) (lf 8120901719) (lf 8120901719)) (node (lf 3326211) (lf 9076680879959936892964) (lf 3326211) (lf 3326211))) (node (node (lf 972878685320454294) (lf 7527028270378879615000) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 96718788214909369626001440) (lf 1157533965281181708) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6376087639) (lf 7305793435686459179020) (lf 6376087639) (lf 6376087639)) (node (lf 3195187) (lf 9076707919149887209540) (lf 3195187) (lf 3195187))) (node (node (lf 160532187676709) (lf 7896161312436369653788) (lf 160532187676709) (lf 160532187676709)) (node (lf 128106595131529) (lf 1157552657650221078) (lf 128106595131529) (lf 128106595131529)) (node (lf 9150666052578913616040) (lf 10066509844) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3195235)) (node (node (lf 11879702695) (lf 7896026211044618059816) (lf 11879702695) (lf 11879702695)) (node (lf 14027448465) (lf 1107993271278157892) (lf 14027448465) (lf 14027448465)) (node (lf 1153058409375531192) (lf 9076545764274534137878) (lf 1153058409375531192) (lf 1153058409375531192)) (lf 783709902542848024))) (node (node (node (lf 13892722831) (lf 1080981565829988419) (lf 13892722831) (lf 13892722831)) (node (lf 11585104751533025091610) (lf 9372026973210245202010) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 16711884953) (lf 7748326140072920563720) (lf 16711884953) (lf 16711884953)) (node (lf 3244303) (lf 115459727441956) (lf 3244303) (lf 3244303))) (node (node (lf 119857371906203) (lf 8043681219631762702360) (lf 119857371906203) (lf 119857371906203)) (node (lf 9445588753034933305504) (lf 1157507577135939598) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 14966972575) (lf 882783596853755918) (lf 14966972575) (lf 14966972575)) (node (lf 3547567) (lf 7748542346939895201862) (lf 3547567) (lf 3547567))) (node (node (lf 11745435815) (lf 6862963501421172195358) (lf 11745435815) (lf 11745435815)) (node (lf 13826097355) (lf 945844442769276954) (lf 13826097355) (lf 13826097355)) (node (lf 17114456239) (lf 891803990382395412) (lf 17114456239) (lf 17114456239)) (lf 3228023)) (node (node (lf 11879686313) (lf 8043618180232095678508) (lf 11879686313) (lf 11879686313)) (node (lf 119861130461395) (lf 1126008766681628705) (lf 119861130461395) (lf 119861130461395)) (node (lf 140204578857179) (lf 9076707893861119770646) (lf 140204578857179) (lf 140204578857179)) (lf 954848888547205148)))) (node (node (node (node (lf 1368215) (lf 1134999473396146216) (lf 1368215) (lf 1368215)) (node (lf 12349513892) (lf 8855337975369133785142) (lf 12349513892) (lf 12349513892)) (node (lf 48934106587159) (lf 141302814310504) (lf 48934106587159) (lf 48934106587159)) (node (lf 2089087) (lf 7305793443383040573466) (lf 2089087) (lf 2089087))) (node (node (lf 7674566190327676371080) (lf 7379454313390888255504) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 12685058221) (lf 1157516372826439688) (lf 12685058221) (lf 12685058221)) (node (lf 138003407855819) (lf 7748515291257270468616) (lf 138003407855819) (lf 138003407855819)) (node (lf 3244315) (lf 891803992932794406) (lf 3244315) (lf 3244315))) (node (node (lf 34636696870927) (lf 8043492070646436053020) (lf 34636696870927) (lf 34636696870927)) (node (lf 47834058006599) (lf 141297310679060) (lf 47834058006599) (lf 47834058006599)) (node (lf 1712289) (lf 7748380186566983991310) (lf 1712289) (lf 1712289)) (node (lf 3293515) (lf 9076843030437243453514) (lf 3293515) (lf 3293515))) (node (node (lf 6789194545579406164104) (lf 7822257243650597011486) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1695823) (lf 1157562554194542628) (lf 1695823) (lf 1695823)) (node (lf 137455464243410) (lf 111057922768916) (lf 137455464243410) (lf 137455464243410)) (lf 3473789))) (node (node (node (lf 110512261177481) (lf 981880382318731310) (lf 110512261177481) (lf 110512261177481)) (node (lf 1107986675685179542) (lf 8043708259921224646714) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 118211661586583) (lf 5682236760618164142088) (lf 118211661586583) (lf 118211661586583)) (node (lf 2105593) (lf 135250265948186) (lf 2105593) (lf 2105593))) (node (node (lf 1252047977422454807) (lf 8043483061248158040088) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 12819325103) (lf 1125988426656464904) (lf 12819325103) (lf 12819325103)) (node (lf 8389369885) (lf 9127690248) (lf 8389369885) (lf 8389369885)) (node (lf 3227943) (lf 135251071254566) (lf 3227943) (lf 3227943))) (node (node (lf 1318945) (lf 9371765730346996776988) (lf 1318945) (lf 1318945)) (node (lf 99135164195684672269221896) (lf 137449758998548) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 132506789388489) (lf 115458251046926) (lf 132506789388489) (lf 132506789388489)) (node (lf 3473751) (lf 1126035154961088620) (lf 3473751) (lf 3473751))) (node (node (lf 90673421238059478307602444) (lf 9298122870339612098590) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1712209) (lf 891820483057057825) (lf 1712209) (lf 1712209)) (node (lf 1117028513516011702) (lf 7231862349700968775702) (lf 1117028513516011702) (lf 1117028513516011702)) (lf 900799095143686160))) (node (node (node (lf 112161729937549) (lf 963880277192015939) (lf 112161729937549) (lf 112161729937549)) (node (lf 12416622745) (lf 9372026965513663807564) (lf 12416622745) (lf 12416622745)) (node (lf 8120901705) (lf 1107960283042840584) (lf 8120901705) (lf 8120901705)) (node (lf 3482023) (lf 8560181053094384680996) (lf 3482023) (lf 3482023))) (node (node (lf 32437673631771) (lf 7527046284777389129752) (lf 32437673631771) (lf 32437673631771)) (node (lf 1564833) (lf 1044923633632083980) (lf 1564833) (lf 1564833)) (node (lf 6376054863) (lf 108861046964236) (lf 6376054863) (lf 6376054863)) (node (lf 3326259) (lf 115461874925636) (lf 3326259) (lf 3326259))) (node (node (lf 98967590600869) (lf 9371909845535072895004) (lf 98967590600869) (lf 98967590600869)) (node (lf 8560262142083443769480) (lf 17248206870) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 68727060930667) (lf 891797393312530452) (lf 68727060930667) (lf 68727060930667)) (lf 3342691)) (node (node (lf 1433743) (lf 8043618178033072422952) (lf 1433743) (lf 1433743)) (node (lf 16174948553) (lf 945864784204152902) (lf 16174948553) (lf 16174948553)) (node (lf 69827377979451) (lf 7748515298953851863062) (lf 69827377979451) (lf 69827377979451)) (lf 963853888912908312))) (node (node (node (lf 13892968591) (lf 6198790635077291409424) (lf 13892968591) (lf 13892968591)) (node (lf 16845889723) (lf 9372081032898448162936) (lf 16845889723) (lf 16845889723)) (node (lf 67626341195803) (lf 7231862342004387381256) (lf 67626341195803) (lf 67626341195803)) (node (lf 3457297) (lf 127554355527716) (lf 3457297) (lf 3457297))) (node (node (lf 1286173) (lf 8043708241229526974488) (lf 1286173) (lf 1286173)) (node (lf 680003) (lf 738668412871671822) (lf 680003) (lf 680003)) (node (lf 778321) (lf 1044913185855012878) (lf 778321) (lf 778321)) (node (lf 3260741) (lf 9224281872839343685702) (lf 3260741) (lf 3260741))) (node (node (lf 26940786663461) (lf 6862972508620426952734) (lf 26940786663461) (lf 26940786663461)) (node (lf 59928551710789) (lf 10805788698) (lf 59928551710789) (lf 59928551710789)) (node (lf 139654084542638) (lf 91266713174036) (lf 139654084542638) (lf 139654084542638)) (lf 3342711)) (node (node (lf 16174686377) (lf 7600878309163263246382) (lf 16174686377) (lf 16174686377)) (node (lf 1744981) (lf 1044946171204288545) (lf 1744981) (lf 1744981)) (node (lf 1144052860663513306) (lf 1044917584170647574) (lf 1144052860663513306) (lf 1144052860663513306)) (lf 1144000075715338268)))) (node (node (node (node (lf 1122313) (lf 900814488306475052) (lf 1122313) (lf 1122313)) (node (lf 3825655847) (lf 7896161326730020814902) (lf 3825655847) (lf 3825655847)) (node (lf 47834326425623) (lf 1126027460996972648) (lf 47834326425623) (lf 47834326425623)) (node (lf 14093889002893308837950) (lf 107762474844186) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 29139004497941) (lf 9371765723749927010320) (lf 29139004497941) (lf 29139004497941)) (node (lf 16980091037) (lf 1157533965012746248) (lf 16980091037) (lf 16980091037)) (node (lf 9224371956933029675210) (lf 7453376393276635529224) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3440925) (lf 7748542329347709157414) (lf 3440925) (lf 3440925))) (node (node (lf 52228882882575) (lf 9371657643955939688476) (lf 52228882882575) (lf 52228882882575)) (node (lf 1468220762757849154) (lf 108856349040660) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 1990885) (lf 7305793436785970806798) (lf 1990885) (lf 1990885)) (node (lf 3457359) (lf 137452510462026) (lf 3457359) (lf 3457359))) (node (node (lf 8560118009301034123400) (lf 9150422816960100646942) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 12322848423588720590862) (lf 909818394999078950) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 66528440148023) (lf 14093533204) (lf 66528440148023) (lf 66528440148023)) (lf 3383707))) (node (node (node (lf 24740957921293) (lf 918833285130903604) (lf 24740957921293) (lf 24740957921293)) (node (lf 3825655833) (lf 9150566947541339553850) (lf 3825655833) (lf 3825655833)) (node (lf 9076798002144061571270) (lf 7748272096877392019464) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3195139) (lf 91270471270436) (lf 3195139) (lf 3195139))) (node (node (lf 14429905047) (lf 6862900447727854010392) (lf 14429905047) (lf 14429905047)) (node (lf 17114325175) (lf 141296639574028) (lf 17114325175) (lf 17114325175)) (node (lf 14832853149) (lf 9395404812) (lf 14832853149) (lf 14832853149)) (node (lf 3424553) (lf 891820485607211076) (lf 3424553) (lf 3424553))) (node (node (lf 270353) (lf 8043618171436002656284) (lf 270353) (lf 270353)) (node (lf 119310502125765) (lf 747686058896179222) (lf 119310502125765) (lf 119310502125765)) (node (lf 136905372803241) (lf 9530343438) (lf 136905372803241) (lf 136905372803241)) (lf 3375457)) (node (node (lf 11611185293) (lf 9298140884738121613342) (lf 11611185293) (lf 11611185293)) (node (lf 5436448841) (lf 909834887673495620) (lf 5436448841) (lf 5436448841)) (node (lf 13872528070710259286072) (lf 90170020102166) (lf 13872528070710259286072) (lf 13872528070710259286072)) (lf 981863889644314640))) (node (node (node (lf 25840603766799) (lf 1135017065582231619) (lf 25840603766799) (lf 25840603766799)) (node (lf 16711622809) (lf 9372081009808703979598) (lf 16711622809) (lf 16711622809)) (node (lf 14564384969) (lf 7453160220494521352200) (lf 14564384969) (lf 14564384969)) (node (lf 3178761) (lf 7748542328248197529636) (lf 3178761) (lf 3178761))) (node (node (lf 1270046982769180699) (lf 8043564126041450856472) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 1548449) (lf 9395511308) (lf 1548449) (lf 1548449)) (node (lf 8523603999) (lf 9076707888363561631756) (lf 8523603999) (lf 8523603999)) (node (lf 3473723) (lf 127556503011396) (lf 3473723) (lf 3473723))) (node (node (lf 125356406571173) (lf 9371927859933582409756) (lf 125356406571173) (lf 125356406571173)) (node (lf 58829979623499) (lf 1157562553255018518) (lf 58829979623499) (lf 58829979623499)) (node (lf 62129722466349) (lf 747687700647411732) (lf 62129722466349) (lf 62129722466349)) (lf 3285391)) (node (node (lf 7583703085) (lf 9371864816135868874792) (lf 7583703085) (lf 7583703085)) (node (lf 50033618231379) (lf 108862456561734) (lf 50033618231379) (lf 50033618231379)) (node (lf 69827243630683) (lf 9076680872263355498518) (lf 69827243630683) (lf 69827243630683)) (lf 774704902311346204))) (node (node (node (lf 9346855575561) (lf 7895891089861657165840) (lf 9346855575561) (lf 9346855575561)) (node (lf 4094124085) (lf 725156514947497992) (lf 4094124085) (lf 4094124085)) (node (lf 67626072629275) (lf 8560027915313891016712) (lf 67626072629275) (lf 67626072629275)) (node (lf 3293461) (lf 1125990074984267812) (lf 3293461) (lf 3293461))) (node (node (lf 85837127663781805736280076) (lf 9150566928849641881624) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1459212463588810818) (lf 891801246435426318) (lf 1459212463588810818) (lf 1459212463588810818)) (node (lf 1827033) (lf 7231799294908138962958) (lf 1827033) (lf 1827033)) (node (lf 3211591) (lf 1044943972449714246) (lf 3211591) (lf 3211591))) (node (node (lf 57727112241161) (lf 7896017198347805163550) (lf 57727112241161) (lf 57727112241161)) (node (lf 114912724082885) (lf 1157562553523453978) (lf 114912724082885) (lf 114912724082885)) (node (lf 62129722695729) (lf 891820483057057812) (lf 62129722695729) (lf 62129722695729)) (lf 3449251)) (node (node (lf 20535754804) (lf 9372026949020989390894) (lf 20535754804) (lf 20535754804)) (node (lf 12544200349672429731908) (lf 17248632906) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 1144052310303523002) (lf 137449020801046) (lf 1144052310303523002) (lf 1144052310303523002)) (lf 837756396606275614))))) (node (node (node (node (node (lf 1171593) (lf 774711499381112872) (lf 1171593) (lf 1171593)) (node (lf 3825639445) (lf 9371864822732938641460) (lf 3825639445) (lf 3825639445)) (node (lf 990910679573217476) (lf 1157552661676752978) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 14020102025499227422780) (lf 90170288537626) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 44533509398537) (lf 6198817656675055681552) (lf 44533509398537) (lf 44533509398537)) (node (lf 8389107765) (lf 141296371138568) (lf 8389107765) (lf 8389107765)) (node (lf 138003542139083) (lf 7231871349203642138632) (lf 138003542139083) (lf 138003542139083)) (node (lf 3326231) (lf 7453367402570055188518) (lf 3326231) (lf 3326231))) (node (node (lf 990895282853224602) (lf 6420178592157042720796) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 125908377247941) (lf 945844441963970574) (lf 125908377247941) (lf 125908377247941)) (node (lf 1810641) (lf 7453178238191565750286) (lf 1810641) (lf 1810641)) (node (lf 3375433) (lf 137452242026566) (lf 3375433) (lf 3375433))) (node (node (lf 128104447402149) (lf 7600878300367170224158) (lf 128104447402149) (lf 128104447402149)) (node (lf 114912724033677) (lf 945846092506480676) (lf 114912724033677) (lf 114912724033677)) (node (lf 16175145169) (lf 909835981346619412) (lf 16175145169) (lf 16175145169)) (lf 3219847))) (node (node (node (lf 1188989886728896521) (lf 1116987273641484332) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 65424633159703) (lf 9150666024534118629430) (lf 65424633159703) (lf 65424633159703)) (node (lf 119311441748167) (lf 141303753916524) (lf 119311441748167) (lf 119311441748167)) (node (lf 2105473) (lf 9224263834251578359834) (lf 2105473) (lf 2105473))) (node (node (lf 1243039680132513813) (lf 9372080975723843518480) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 4228309039) (lf 1157552656710696968) (lf 4228309039) (lf 4228309039)) (node (lf 9224371956382669815962) (lf 8560199052099731406856) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3195173) (lf 945847188461338662) (lf 3195173) (lf 3195173))) (node (node (lf 86441664369572614550765582) (lf 7822194192156302082076) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 117661570236615) (lf 111059332055060) (lf 117661570236615) (lf 117661570236615)) (node (lf 127558718357668) (lf 9224254820455253835790) (lf 127558718357668) (lf 127558718357668)) (node (lf 3277139) (lf 137453047332946) (lf 3277139) (lf 3277139))) (node (node (lf 1523884) (lf 7600977379558972555294) (lf 1523884) (lf 1523884)) (node (lf 122609439695047) (lf 141298385125414) (lf 122609439695047) (lf 122609439695047)) (node (lf 136905775538391) (lf 884756) (lf 136905775538391) (lf 136905775538391)) (lf 684626312694005776))) (node (node (node (lf 1207006484530167821) (lf 927841584031490102) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 3825541145) (lf 9371864833728054919240) (lf 3825541145) (lf 3825541145)) (node (lf 9076798001593970114710) (lf 747672307484491784) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3285391) (lf 8560172045895129923620) (lf 3285391) (lf 3285391))) (node (node (lf 84628054252200188107194376) (lf 8043492068447412797464) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 516153) (lf 1157516373094875148) (lf 516153) (lf 516153)) (node (lf 14832738461) (lf 90169349013516) (lf 14832738461) (lf 14832738461)) (node (lf 3457327) (lf 8560199085085080240196) (lf 3457327) (lf 3457327))) (node (node (lf 1351717) (lf 8043681221830785957916) (lf 1351717) (lf 1351717)) (node (lf 119310502125705) (lf 945844442500841494) (lf 119310502125705) (lf 119310502125705)) (node (lf 1080992018976014504) (lf 891795194289242132) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3514795)) (node (node (lf 11142112670088899641358) (lf 6715425583125804515368) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 14027448525) (lf 107760797450308) (lf 14027448525) (lf 14027448525)) (node (lf 1153058410315186392) (lf 7748380190965030502422) (lf 1153058410315186392) (lf 1153058410315186392)) (lf 711652308504789016))) (node (node (node (lf 1216014783430656015) (lf 1117005965339246659) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 4228341787) (lf 9150666042126304673878) (lf 4228341787) (lf 4228341787)) (node (lf 14564368537) (lf 7231817306008113594376) (lf 14564368537) (lf 14564368537)) (node (lf 3244301) (lf 9224281854147646013476) (lf 3244301) (lf 3244301))) (node (node (lf 120409073885339) (lf 8043618169236979400728) (lf 120409073885339) (lf 120409073885339)) (node (lf 1450145) (lf 88520215658510) (lf 1450145) (lf 1450145)) (node (lf 14967038159) (lf 137448349712396) (lf 14967038159) (lf 14967038159)) (node (lf 3473729) (lf 1126007667170312260) (lf 3473729) (lf 3473729))) (node (node (lf 161631833489447) (lf 8043537107742221467678) (lf 161631833489447) (lf 161631833489447)) (node (lf 12175328519692063694914) (lf 891801247240732698) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 17114734799) (lf 90167201529876) (lf 17114734799) (lf 17114734799)) (lf 3506545)) (node (node (lf 11879702697) (lf 9372080988917983051816) (lf 11879702697) (lf 11879702697)) (node (lf 133605361361107) (lf 17248600134) (lf 133605361361107) (lf 133605361361107)) (node (lf 13946306040904549089338) (lf 8560199059796312801302) (lf 13946306040904549089338) (lf 13946306040904549089338)) (lf 900805692213452828)))) (node (node (node (node (lf 1237135) (lf 927833887450095656) (lf 1237135) (lf 1237135)) (node (lf 103366442524836) (lf 9150422830154240180278) (lf 103366442524836) (lf 103366442524836)) (node (lf 120960776315076) (lf 1157560358258262098) (lf 120960776315076) (lf 120960776315076)) (node (lf 1153060609606779068) (lf 747682207786909722) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 82209907429036952849072136) (lf 7895918111459421437968) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 12685107373) (lf 738678858701897736) (lf 12685107373) (lf 12685107373)) (node (lf 122610245066907) (lf 9224119709167897591816) (lf 122610245066907) (lf 122610245066907)) (node (lf 3490073) (lf 9076680881059448520742) (lf 3490073) (lf 3490073))) (node (node (lf 17044242358287) (lf 7526983236581629083676) (lf 17044242358287) (lf 17044242358287)) (node (lf 125358554284229) (lf 10805690382) (lf 125358554284229) (lf 125358554284229)) (node (lf 2105561) (lf 90169483231246) (lf 2105561) (lf 2105561)) (node (lf 3539273) (lf 9076743951245441122378) (lf 3539273) (lf 3539273))) (node (node (lf 101716168319113) (lf 7379535385880762466334) (lf 101716168319113) (lf 101716168319113)) (node (lf 990906280989769868) (lf 17248321572) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 16846348531) (lf 1126008766681628692) (lf 16846348531) (lf 16846348531)) (lf 3391869))) (node (node (node (lf 11342651529) (lf 927837185984978990) (lf 11342651529) (lf 11342651529)) (node (lf 855785096552431766) (lf 9372080996614564446262) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 135804250415255) (lf 1157562559697469558) (lf 135804250415255) (lf 135804250415255)) (node (lf 1056881) (lf 9076743924857162055706) (lf 1056881) (lf 1056881))) (node (node (lf 47832447000599) (lf 6862891440528599253016) (lf 47832447000599) (lf 47832447000599)) (node (lf 8523341871) (lf 17248092168) (lf 8523341871) (lf 8523341871)) (node (lf 6241820749) (lf 9076743914961557405704) (lf 6241820749) (lf 6241820749)) (node (lf 3326245) (lf 1044926380263669798) (lf 3326245) (lf 3326245))) (node (node (lf 8191210140627843104918) (lf 8043591149838238384156) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 57729259986953) (lf 1318932) (lf 57729259986953) (lf 57729259986953)) (node (lf 62129453998121) (lf 8560199055398266290190) (lf 62129453998121) (lf 62129453998121)) (node (lf 3424597) (lf 137454523727976) (lf 3424597) (lf 3424597))) (node (node (lf 59926403915789) (lf 8043708244528061857822) (lf 59926403915789) (lf 59926403915789)) (node (lf 14966972615) (lf 1157560355305472038) (lf 14966972615) (lf 14966972615)) (node (lf 140204310192311) (lf 7231817313704694988822) (lf 140204310192311) (lf 140204310192311)) (lf 774698305241579536))) (node (node (node (lf 112711552966797) (lf 954865381221621818) (lf 112711552966797) (lf 112711552966797)) (node (lf 12416639145) (lf 9372026963314640552008) (lf 12416639145) (lf 12416639145)) (node (lf 5973401625) (lf 1044909887320129544) (lf 5973401625) (lf 5973401625)) (node (lf 3350935) (lf 9224254832549881741348) (lf 3350935) (lf 3350935))) (node (node (lf 7969822190145161576584) (lf 7895963151853741735960) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1564861) (lf 909815644810723340) (lf 1564861) (lf 1564861)) (node (lf 6376087631) (lf 107761535320076) (lf 6376087631) (lf 6376087631)) (node (lf 3227955) (lf 9224281871739832057924) (lf 3227955) (lf 3227955))) (node (node (lf 99517413531813) (lf 8043735265026314502172) (lf 99517413531813) (lf 99517413531813)) (node (lf 128107668906121) (lf 88520753250326) (lf 128107668906121) (lf 128107668906121)) (node (lf 8255283307) (lf 1107967979624251412) (lf 8255283307) (lf 8255283307)) (lf 3228003)) (node (node (lf 12819226791) (lf 8855256902879259574312) (lf 12819226791) (lf 12819226791)) (node (lf 14027432137) (lf 1157560357318737988) (lf 14027432137) (lf 14027432137)) (node (lf 2056315) (lf 9224119716864478986262) (lf 2056315) (lf 2056315)) (lf 819738699561877528))) (node (node (node (lf 96217938927759) (lf 1135024762163740739) (lf 96217938927759) (lf 96217938927759)) (node (lf 12685107355) (lf 9372081016405773746266) (lf 12685107355) (lf 12685107355)) (node (lf 1794139) (lf 8559982879317617229832) (lf 1794139) (lf 1794139)) (node (lf 3260687) (lf 9076743930354720194596) (lf 3260687) (lf 3260687))) (node (node (lf 981886983952629915) (lf 8855355973274968883224) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 565315) (lf 725164211931660302) (lf 565315) (lf 565315)) (node (lf 17114587295) (lf 891790796242714638) (lf 17114587295) (lf 17114587295)) (node (lf 3178821) (lf 909835983628353606) (lf 3178821) (lf 3178821))) (node (node (lf 12282355879) (lf 7527046288075924013086) (lf 12282355879) (lf 12282355879)) (node (lf 14631403723) (lf 1157540563290570778) (lf 14631403723) (lf 14631403723)) (node (lf 17047617742) (lf 909818389160312852) (lf 17047617742) (lf 17047617742)) (lf 3252619)) (node (node (lf 11879686289) (lf 9371864818334892130348) (lf 11879686289) (lf 11879686289)) (node (lf 133055269994707) (lf 1126008769299300422) (lf 133055269994707) (lf 133055269994707)) (node (lf 140204578857147) (lf 9224281846451064619030) (lf 140204578857147) (lf 140204578857147)) (lf 963856087936163868)))) (node (node (node (node (lf 1630359) (lf 783720897659125804) (lf 1630359) (lf 1630359)) (node (lf 12617949348) (lf 9150485880549023481910) (lf 12617949348) (lf 12617949348)) (node (lf 52232641470535) (lf 15570575464) (lf 52232641470535) (lf 52232641470535)) (node (lf 14093889002893577470014) (lf 7453367395972985421850) (lf 14093889002893577470014) (lf 14093889002893577470014))) (node (node (lf 7674638256168252850316) (lf 7527028265980833103888) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12685058205) (lf 882794046778015752) (lf 12685058205) (lf 12685058205)) (node (lf 120410684874907) (lf 107761266884616) (lf 120410684874907) (lf 120410684874907)) (node (lf 3277083) (lf 108862791794726) (lf 3277083) (lf 3277083))) (node (node (lf 52228882915343) (lf 8855148809891132719132) (lf 52228882915343) (lf 52228882915343)) (node (lf 12027664488512367419458) (lf 88521021014036) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 9445732885817342951584) (lf 747675610717143054) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3342667) (lf 13556875338) (lf 3342667) (lf 3342667))) (node (node (lf 8560118009301034123428) (lf 7896044219945569435678) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 43435743043599) (lf 882796797234806822) (lf 43435743043599) (lf 43435743043599)) (node (lf 2023543) (lf 13556596756) (lf 2023543) (lf 2023543)) (lf 3506557))) (node (node (node (lf 110512261243017) (lf 1080959575597277230) (lf 110512261243017) (lf 110512261243017)) (node (lf 9076653869361651826838) (lf 7896161328929044070458) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804116164759) (lf 7231763262812585050120) (lf 135804116164759) (lf 135804116164759)) (node (lf 2105585) (lf 137449289236506) (lf 2105585) (lf 2105585))) (node (node (lf 1252047979033067543) (lf 6198817661073102192664) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 12819325087) (lf 1157562552315494408) (lf 12819325087) (lf 12819325087)) (node (lf 14832853205) (lf 135249057988616) (lf 14832853205) (lf 14832853205)) (node (lf 3260711) (lf 137450094542886) (lf 3260711) (lf 3260711))) (node (node (lf 270367) (lf 7379535384781250838556) (lf 270367) (lf 270367)) (node (lf 99135754527527676485877768) (lf 725164212468531222) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 132506789388457) (lf 9076743918260092289038) (lf 132506789388457) (lf 132506789388457)) (node (lf 3539287) (lf 137455463252086) (lf 3539287) (lf 3539287))) (node (node (lf 11879686309) (lf 9371909846634584522782) (lf 11879686309) (lf 11879686309)) (node (lf 5436465225) (lf 891820489163980868) (lf 5436465225) (lf 5436465225)) (node (lf 1144050661371592886) (lf 7453223278585886048278) (lf 1144050661371592886) (lf 1144050661371592886)) (lf 918813493921603600))) (node (node (node (lf 112161730035853) (lf 981894675969933379) (lf 112161730035853) (lf 112161730035853)) (node (lf 16711622837) (lf 9372062994310682837068) (lf 16711622837) (lf 16711622837)) (node (lf 5973286937) (lf 6051207670890045292552) (lf 5973286937) (lf 5973286937)) (node (lf 3514795) (lf 891802893421166628) (lf 3514795) (lf 3514795))) (node (node (lf 50029859676187) (lf 7822194189957278826520) (lf 50029859676187) (lf 50029859676187)) (node (lf 2105535) (lf 1157552656979132428) (lf 2105535) (lf 2105535)) (node (lf 8523604055) (lf 9224263826554996965388) (lf 8523604055) (lf 8523604055)) (node (lf 3391797) (lf 9076743947946906239044) (lf 3391797) (lf 3391797))) (node (node (lf 1026919682631073957) (lf 8855419025868775440412) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 8560262142083443753096) (lf 1107974029086474262) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 68726792478765) (lf 909811792090447892) (lf 68726792478765) (lf 68726792478765)) (lf 3178861)) (node (node (lf 3288719401) (lf 7527172394363048755240) (lf 3288719401) (lf 3288719401)) (node (lf 14027399313) (lf 1157540566243360838) (lf 14027399313) (lf 14027399313)) (node (lf 68727732002907) (lf 8560172038198548529174) (lf 68727732002907) (lf 68727732002907)) (lf 1134990677303123992))) (node (node (node (lf 113811198828687) (lf 6420151563962208682000) (lf 113811198828687) (lf 113811198828687)) (node (lf 16845856923) (lf 88520216551438) (lf 16845856923) (lf 16845856923)) (node (lf 67626072694859) (lf 7305649318299359805448) (lf 67626072694859) (lf 67626072694859)) (node (lf 3490065) (lf 9224416962136467374116) (lf 3490065) (lf 3490065))) (node (node (lf 15944730714125) (lf 7896161310237346398232) (lf 15944730714125) (lf 15944730714125)) (node (lf 1613893) (lf 747686058359308302) (lf 1613893) (lf 1613893)) (node (lf 1056857) (lf 78072573493262) (lf 1056857) (lf 1056857)) (node (lf 3293509) (lf 8560235114981610897478) (lf 3293509) (lf 3293509))) (node (node (lf 31338833174565) (lf 7527055295275178770462) (lf 31338833174565) (lf 31338833174565)) (node (lf 42336231399437) (lf 1107974029354909722) (lf 42336231399437) (lf 42336231399437)) (node (lf 17047339182) (lf 11140382740) (lf 17047339182) (lf 17047339182)) (lf 3375481)) (node (node (lf 16174686353) (lf 8043618181331607306286) (lf 16174686353) (lf 16174686353)) (node (lf 48933972369477) (lf 1157552661139882058) (lf 48933972369477) (lf 48933972369477)) (node (lf 1144052860663513274) (lf 9076843001849941131286) (lf 1144052860663513274) (lf 1144052860663513274)) (lf 756691603313459230)))) (node (node (node (node (lf 22541666230281) (lf 918828887084392492) (lf 22541666230281) (lf 22541666230281)) (node (lf 4228309031) (lf 9371900852629469298742) (lf 4228309031) (lf 4228309031)) (node (lf 65426781003799) (lf 1157562558757945448) (lf 65426781003799) (lf 65426781003799)) (node (lf 17114816759) (lf 9076680874462378754074) (lf 17114816759) (lf 17114816759))) (node (node (lf 46731190542357) (lf 8043618164838932889616) (lf 46731190542357) (lf 46731190542357)) (node (lf 4228341815) (lf 909815644542287880) (lf 4228341815) (lf 4228341815)) (node (lf 8191345281055680184474) (lf 7748524298456525225992) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3490077) (lf 8560199068592405823526) (lf 3490077) (lf 3490077))) (node (node (lf 52231030431767) (lf 6715371533333206204444) (lf 52231030431767) (lf 52231030431767)) (node (lf 118211393167559) (lf 108862456250388) (lf 118211393167559) (lf 118211393167559)) (node (lf 1982692) (lf 7453367389375915655182) (lf 1982692) (lf 1982692)) (node (lf 3539279) (lf 9224480033421971603530) (lf 3539279) (lf 3539279))) (node (node (lf 8560118009301034107016) (lf 9297996769550045495326) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 114912858300615) (lf 945847192018108454) (lf 114912858300615) (lf 114912858300615)) (node (lf 69826975031351) (lf 1108000964973576212) (lf 69826975031351) (lf 69826975031351)) (lf 3441023))) (node (node (node (lf 42333143965709) (lf 1080962874132160564) (lf 42333143965709) (lf 42333143965709)) (node (lf 8120639543) (lf 9298140900131284402234) (lf 8120639543) (lf 8120639543)) (node (lf 8191327264458147414166) (lf 8559928836122088685576) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3219847) (lf 9224119724561060380708) (lf 3219847) (lf 3219847))) (node (node (lf 963870386419859607) (lf 7379409281792660979736) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 12819226783) (lf 725162012774154252) (lf 12819226783) (lf 12819226783)) (node (lf 14832804045) (lf 82472767504396) (lf 14832804045) (lf 14832804045)) (node (lf 3457321) (lf 108864805060676) (lf 3457321) (lf 3457321))) (node (node (lf 1319071) (lf 8855274910680699322396) (lf 1319071) (lf 1319071)) (node (lf 128106595147973) (lf 1157516373765963798) (lf 128106595147973) (lf 128106595147973)) (node (lf 132506789159081) (lf 135249460641806) (lf 132506789159081) (lf 132506789159081)) (lf 3408225)) (node (node (lf 12684992653) (lf 9371927861033094037534) (lf 12684992653) (lf 12684992653)) (node (lf 5436448785) (lf 945863684692525124) (lf 5436448785) (lf 5436448785)) (node (lf 113643749955258445145505848) (lf 9224110709665224228886) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 1080943082922860560))) (node (node (node (lf 43432789811215) (lf 1144024264971190339) (lf 43432789811215) (lf 43432789811215)) (node (lf 9150418326558640242840) (lf 8043744303011894837332) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 16711885015) (lf 7748308125674411048968) (lf 16711885015) (lf 16711885015)) (node (lf 3211529) (lf 8560199067492894195748) (lf 3211529) (lf 3211529))) (node (node (lf 1270064574955225115) (lf 6715425574329711493144) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 2105533) (lf 10805673996) (lf 2105533) (lf 2105533)) (node (lf 14967070935) (lf 115458116829196) (lf 14967070935) (lf 14967070935)) (node (lf 3350935) (lf 9076843027138708570180) (lf 3350935) (lf 3350935))) (node (node (lf 1368103) (lf 9372026939125384740892) (lf 1368103) (lf 1368103)) (node (lf 58829979639883) (lf 738678859909857306) (lf 58829979639883) (lf 58829979639883)) (node (lf 68726792233005) (lf 891802890870751252) (lf 68726792233005) (lf 68726792233005)) (lf 3408241)) (node (node (lf 3288670225) (lf 8855401018067335692328) (lf 3288670225) (lf 3288670225)) (node (lf 1522263958689046594) (lf 141300532609094) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 69827243630651) (lf 9224254824853300346902) (lf 69827243630651) (lf 69827243630651)) (lf 783712101566103580))) (node (node (node (lf 26939175854093) (lf 8043465042451602014224) (lf 26939175854093) (lf 26939175854093)) (node (lf 4094124077) (lf 1157502079175065608) (lf 4094124077) (lf 4094124077)) (node (lf 104576584825608357357895706) (lf 738665112927502344) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3162391) (lf 135250937036836) (lf 3162391) (lf 3162391))) (node (node (lf 85837127663781805736230924) (lf 9371927857734559154200) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1459212463857246274) (lf 1157533965415399438) (lf 1459212463857246274) (lf 1459212463857246274)) (node (lf 1827025) (lf 7305586271203111387150) (lf 1827025) (lf 1827025)) (node (lf 3227975) (lf 127556637229126) (lf 3227975) (lf 3227975))) (node (node (lf 57727112224777) (lf 8043591150937750011934) (lf 57727112224777) (lf 57727112224777)) (node (lf 114912724082829) (lf 747687708901818404) (lf 114912724082829) (lf 114912724082829)) (node (lf 13577380161132188991536) (lf 909834881834975252) (lf 13577380161132188991536) (lf 13577380161132188991536)) (lf 3473785)) (node (node (lf 20535787572) (lf 7896026217641687826484) (lf 20535787572) (lf 20535787572)) (node (lf 12544200349672429731860) (lf 1107996569813041226) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 2072701) (lf 7231862351899992031258) (lf 2072701) (lf 2072701)) (lf 900806791725080606))))) (node (node (node (node (node (lf 1237129) (lf 783718698635870248) (lf 1237129) (lf 1237129)) (node (lf 4094074917) (lf 9372026952319524274228) (lf 4094074917) (lf 4094074917)) (node (lf 120960776315090) (lf 141301337915474) (lf 120960776315090) (lf 120960776315090)) (node (lf 114852675792889672121417788) (lf 9224110711864247484442) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 82208726765350394861289480) (lf 6715326490739862650896) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 8389107757) (lf 725162012505718792) (lf 8389107757) (lf 8389107757)) (node (lf 121510733373595) (lf 7748380183268449107976) (lf 121510733373595) (lf 121510733373595)) (node (lf 3408153) (lf 7748515307749944885286) (lf 3408153) (lf 3408153))) (node (node (lf 8117414157133615939724) (lf 6715326497336932417564) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1026937276964864197) (lf 1044923633766301710) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 2105565) (lf 84671925010446) (lf 2105565) (lf 2105565)) (node (lf 3424585) (lf 8560235117180634153034) (lf 3424585) (lf 3424585))) (node (node (lf 128104984289447) (lf 8043600158137004769310) (lf 128104984289447) (lf 128104984289447)) (node (lf 121509793800333) (lf 1044925284308811812) (lf 121509793800333) (lf 121509793800333)) (node (lf 16175145137) (lf 1044943972181000212) (lf 16175145137) (lf 16175145137)) (lf 3277179))) (node (node (node (lf 1188989886728962057) (lf 810743594935025710) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 135802102669479) (lf 9372026953419035902006) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804250415315) (lf 137449758998636) (lf 135804250415315) (lf 135804250415315)) (node (lf 1056895) (lf 111061009776666) (lf 1056895) (lf 1056895))) (node (node (lf 1237015) (lf 5829873772398985314328) (lf 1237015) (lf 1237015)) (node (lf 4228309023) (lf 88519813726216) (lf 4228309023) (lf 4228309023)) (node (lf 6241869901) (lf 111059801817096) (lf 6241869901) (lf 6241869901)) (node (lf 3227941) (lf 115459861659686) (lf 3227941) (lf 3227941))) (node (node (lf 87421577519247) (lf 8043555121041219354652) (lf 87421577519247) (lf 87421577519247)) (node (lf 1646665) (lf 115459526115348) (lf 1646665) (lf 1646665)) (node (lf 1908841) (lf 8560181040999756775438) (lf 1908841) (lf 1908841)) (node (lf 3293523) (lf 15570141288) (lf 3293523) (lf 3293523))) (node (node (lf 1523886) (lf 8043699237328807100446) (lf 1523886) (lf 1523886)) (node (lf 13893198023) (lf 11141390374) (lf 13893198023) (lf 13893198023)) (node (lf 140204444672215) (lf 16509747220) (lf 140204444672215) (lf 140204444672215)) (lf 702640711203520528))) (node (node (node (lf 95118293082253) (lf 981884780365242422) (lf 95118293082253) (lf 95118293082253)) (node (lf 8120639529) (lf 8855365006862502707272) (lf 8120639529) (lf 8120639529)) (node (lf 1777753) (lf 882780298318872584) (lf 1777753) (lf 1777753)) (node (lf 3293443) (lf 882795694166409252) (lf 3293443) (lf 3293443))) (node (node (lf 119309428007063) (lf 6715371531134182948888) (lf 119309428007063) (lf 119309428007063)) (node (lf 516145) (lf 882794047046451212) (lf 516145) (lf 516145)) (node (lf 16980353181) (lf 9224110704167666089996) (lf 16980353181) (lf 16980353181)) (node (lf 3506479) (lf 909834884116725828) (lf 3506479) (lf 3506479))) (node (node (lf 160531650773029) (lf 8043699236229295472668) (lf 160531650773029) (lf 160531650773029)) (node (lf 128107668906181) (lf 1157540563022135318) (lf 128107668906181) (lf 128107668906181)) (node (lf 1117020815994978472) (lf 909809593067159572) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3539297)) (node (node (lf 11879702695) (lf 7379517376979811090472) (lf 11879702695) (lf 11879702695)) (node (lf 14027448521) (lf 13154656324) (lf 14027448521) (lf 14027448521)) (node (lf 1153058410315055288) (lf 747680008763654166) (lf 1153058410315055288) (lf 1153058410315055288)) (lf 756688304778575896))) (node (node (node (lf 1216014783430770703) (lf 1135023662652096579) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 67624193450011) (lf 9372026971011221946454) (lf 67624193450011) (lf 67624193450011)) (node (lf 16711885001) (lf 7305604282303086018568) (lf 16711885001) (lf 16711885001)) (node (lf 3326221) (lf 8560235096289913225252) (lf 3326221) (lf 3326221))) (node (node (lf 120409073901723) (lf 7527172385566955733016) (lf 120409073901723) (lf 120409073901723)) (node (lf 2105521) (lf 141296773791758) (lf 2105521) (lf 2105521)) (node (lf 17114587351) (lf 675618010907705358) (lf 17114587351) (lf 17114587351)) (node (lf 3506497) (lf 135253084520516) (lf 3506497) (lf 3506497))) (node (node (lf 161631833538599) (lf 9297915704756752678942) (lf 161631833538599) (lf 161631833538599)) (node (lf 120410416455883) (lf 1157533966220705818) (lf 120410416455883) (lf 120410416455883)) (node (lf 17114734767) (lf 11006148628) (lf 17114734767) (lf 17114734767)) (lf 3539313)) (node (node (lf 11879702673) (lf 7822230229749414133804) (lf 11879702673) (lf 11879702673)) (node (lf 133605361377491) (lf 1107994370789785670) (lf 133605361377491) (lf 133605361377491)) (node (lf 140204713140467) (lf 909809595349286934) (lf 140204713140467) (lf 140204713140467)) (lf 918820090991370268)))) (node (node (node (node (lf 1368207) (lf 1080956277062393896) (lf 1368207) (lf 1368207)) (node (lf 103366442524836) (lf 9297996782744185028662) (lf 103366442524836) (lf 103366442524836)) (node (lf 1761367) (lf 1157562557281550418) (lf 1761367) (lf 1761367)) (node (lf 1153060609606779068) (lf 9076545766473557393434) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 82209907429036952849055752) (lf 8043492064049366286352) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 12685107357) (lf 1157515273314795528) (lf 12685107357) (lf 12685107357)) (node (lf 138003676356811) (lf 7305793433487435923464) (lf 138003676356811) (lf 138003676356811)) (node (lf 3522841) (lf 9224254833649393369126) (lf 3522841) (lf 3522841))) (node (node (lf 34636696870935) (lf 7600770212876601507868) (lf 34636696870935) (lf 34636696870935)) (node (lf 125358554316997) (lf 1107974028549603342) (lf 125358554316997) (lf 125358554316997)) (node (lf 1777825) (lf 9076536752677232869390) (lf 1777825) (lf 1777825)) (node (lf 3195211) (lf 9224317903835385970762) (lf 3195211) (lf 3195211))) (node (node (lf 128105521160357) (lf 7527109338470707314718) (lf 128105521160357) (lf 128105521160357)) (node (lf 990904631520952460) (lf 1157560355171254308) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16577880275) (lf 945866977925742612) (lf 16577880275) (lf 16577880275)) (lf 3416479))) (node (node (node (lf 13490135177) (lf 954858784151855150) (lf 13490135177) (lf 13490135177)) (node (lf 1107989974287311014) (lf 8043681238323460374586) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 122609976631495) (lf 639585915219591176) (lf 122609976631495) (lf 122609976631495)) (node (lf 2105599) (lf 127553684439066) (lf 2105599) (lf 2105599))) (node (node (lf 47832447049751) (lf 7526974227183351070744) (lf 47832447049751) (lf 47832447049751)) (node (lf 8523341855) (lf 1107974028146950152) (lf 8523341855) (lf 8523341855)) (node (lf 8389369941) (lf 9076842994153359736840) (lf 8389369941) (lf 8389369941)) (node (lf 3162407) (lf 127554489745446) (lf 3162407) (lf 3162407))) (node (node (lf 8191210140627843104910) (lf 6863008536317934354460) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 57729259970569) (lf 2105364) (lf 57729259970569) (lf 57729259970569)) (node (lf 66527500509225) (lf 111060204470286) (lf 66527500509225) (lf 66527500509225)) (node (lf 3359063) (lf 16509747308) (lf 3359063) (lf 3359063))) (node (node (lf 11068316686594672459788) (lf 7896161313535881281566) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 122609439662223) (lf 1125991177113255974) (lf 122609439662223) (lf 122609439662223)) (node (lf 1144050661371822294) (lf 84672461881366) (lf 1144050661371822294) (lf 1144050661371822294)) (lf 783705504496336912))) (node (node (node (lf 94568470151309) (lf 963872580610580538) (lf 94568470151309) (lf 94568470151309)) (node (lf 16711622839) (lf 9372062992111659581512) (lf 16711622839) (lf 16711622839)) (node (lf 8120901717) (lf 74774038609928) (lf 8120901717) (lf 8120901717)) (node (lf 3416479) (lf 7453376408669798318116) (lf 3416479) (lf 3416479))) (node (node (lf 972878685320454280) (lf 8043537104443686584344) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 1564857) (lf 945844441829752844) (lf 1564857) (lf 1564857)) (node (lf 8523604059) (lf 7748524300655548481548) (lf 8523604059) (lf 8523604059)) (node (lf 3277107) (lf 8560235113882099269700) (lf 3277107) (lf 3277107))) (node (node (lf 125905692598437) (lf 8043744272225569259548) (lf 125905692598437) (lf 125905692598437)) (node (lf 8560262142083443769540) (lf 141297311383574) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7315742795) (lf 1125982378402168852) (lf 7315742795) (lf 7315742795)) (lf 3260771)) (node (node (lf 1433767) (lf 9150404808059149271080) (lf 1433767) (lf 1433767)) (node (lf 16174948557) (lf 1126007669787672644) (lf 16174948557) (lf 16174948557)) (node (lf 69827377979499) (lf 7305793441184017317910) (lf 69827377979499) (lf 69827377979499)) (lf 837753098071392280))) (node (node (node (lf 11745353871) (lf 1117024657037197379) (lf 11745353871) (lf 11745353871)) (node (lf 16845873339) (lf 9372063014101892137072) (lf 16845873339) (lf 16845873339)) (node (lf 67626206978075) (lf 84671522357256) (lf 67626206978075) (lf 67626206978075)) (node (lf 3408145) (lf 9224317882944665042980) (lf 3408145) (lf 3408145))) (node (node (lf 119859250954395) (lf 9371864807339775852568) (lf 119859250954395) (lf 119859250954395)) (node (lf 581699) (lf 738668406630522894) (lf 581699) (lf 581699)) (node (lf 778333) (lf 909805195020632078) (lf 778333) (lf 778333)) (node (lf 3195205) (lf 111063962566726) (lf 3195205) (lf 3195205))) (node (node (lf 100067236446375) (lf 8043555122140730982430) (lf 100067236446375) (lf 100067236446375)) (node (lf 14631420107) (lf 1157552657918656538) (lf 14631420107) (lf 14631420107)) (node (lf 17047617710) (lf 945847186716147732) (lf 17047617710) (lf 17047617710)) (lf 3277175)) (node (node (lf 16174686381) (lf 9372026947921477763116) (lf 16174686381) (lf 16174686381)) (node (lf 133055538430163) (lf 1157562556476244038) (lf 133055538430163) (lf 133055538430163)) (node (lf 140204578660539) (lf 115458787917846) (lf 140204578660539) (lf 140204578660539)) (lf 1116978477548462108)))) (node (node (node (node (lf 1630375) (lf 810742495423397932) (lf 1630375) (lf 1630375)) (node (lf 103366442524836) (lf 9371846809433940754486) (lf 103366442524836) (lf 103366442524836)) (node (lf 52232641470487) (lf 17248878696) (lf 52232641470487) (lf 52232641470487)) (node (lf 115457138711704186634616894) (lf 7748515301152875118618) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 7674638256168252850312) (lf 6715398548333900709904) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 12684992669) (lf 1157532865501102088) (lf 12684992669) (lf 12684992669)) (node (lf 138003407855771) (lf 9076680864566774104072) (lf 138003407855771) (lf 138003407855771)) (node (lf 3293467) (lf 9076689888258703278118) (lf 3293467) (lf 3293467))) (node (node (lf 52231030431771) (lf 9150296715071022415900) (lf 52231030431771) (lf 52231030431771)) (node (lf 1468216364308684866) (lf 141297579147284) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 876611) (lf 91268994875406) (lf 876611) (lf 876611)) (node (lf 3359055) (lf 1107996566927278154) (lf 3359055) (lf 3359055))) (node (node (lf 8560081976655523119240) (lf 8043618172535514284062) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 12322848423588720623686) (lf 891803996489564198) (lf 12322848423588720623686) (lf 12322848423588720623686)) (node (lf 69827109511255) (lf 1126010965704917012) (lf 69827109511255) (lf 69827109511255)) (lf 3539325))) (node (node (node (lf 900812294652559497) (lf 1116988373153112110) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 1107989974220062870) (lf 8043744288718243676218) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 135804653068487) (lf 7305550239107557474312) (lf 135804653068487) (lf 135804653068487)) (node (lf 3162371) (lf 7453232293481722200100) (lf 3162371) (lf 3162371))) (node (node (lf 1252047979033116695) (lf 6420178589958019465240) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 17114325179) (lf 725157614727577612) (lf 17114325179) (lf 17114325179)) (node (lf 14832853197) (lf 137448081276936) (lf 14832853197) (lf 14832853197)) (node (lf 3309863) (lf 7748524331441874059332) (lf 3309863) (lf 3309863))) (node (node (lf 270365) (lf 7600896313666168111132) (lf 270365) (lf 270365)) (node (lf 99135754527527676485861384) (lf 738678859641421846) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 136904835899593) (lf 1044913186124136462) (lf 136904835899593) (lf 136904835899593)) (lf 3391835)) (node (node (lf 11879686285) (lf 8855419026968287068190) (lf 11879686285) (lf 11879686285)) (node (lf 7583965263) (lf 891820487016497220) (lf 7583965263) (lf 7583965263)) (node (lf 1144050111280234678) (lf 7748371183765775745046) (lf 1144050111280234678) (lf 1144050111280234678)) (lf 927820693310562320))) (node (node (node (lf 918828892453732493) (lf 1080973869248479299) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 12416524441) (lf 9372081008709192351820) (lf 12416524441) (lf 12416524441)) (node (lf 8120901657) (lf 6124994647185017716744) (lf 8120901657) (lf 8120901657)) (node (lf 3547567) (lf 108862657576996) (lf 3547567) (lf 3547567))) (node (node (lf 50031738724379) (lf 7527055291976643887128) (lf 50031738724379) (lf 50031738724379)) (node (lf 1548473) (lf 88520082161676) (lf 1548473) (lf 1548473)) (node (lf 8523604047) (lf 7748542315054057996300) (lf 8523604047) (lf 8523604047)) (node (lf 3424565) (lf 9224317900536851087428) (lf 3424565) (lf 3424565))) (node (node (lf 125355869667493) (lf 9150566931048665137180) (lf 125355869667493) (lf 125355869667493)) (node (lf 1663051) (lf 1157560354231730198) (lf 1663051) (lf 1663051)) (node (lf 68727060930637) (lf 1044919782924828692) (lf 68727060930637) (lf 68727060930637)) (lf 3244397)) (node (node (lf 3288719377) (lf 7896107275837910876200) (lf 3288719377) (lf 3288719377)) (node (lf 16174948497) (lf 1044943976006484038) (lf 16174948497) (lf 16174948497)) (node (lf 68727732002875) (lf 882787997585014806) (lf 68727732002875) (lf 68727732002875)) (lf 1143997876692082712))) (node (node (node (lf 927837191354318991) (lf 7526956208386795044880) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 1126004373065261210) (lf 17247862817) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 50033349713947) (lf 7453223270889304653832) (lf 50033349713947) (lf 50033349713947)) (node (lf 3522833) (lf 11006738468) (lf 3522833) (lf 3522833))) (node (node (lf 51129237069837) (lf 8043744270026546003992) (lf 51129237069837) (lf 51129237069837)) (node (lf 46734412161093) (lf 1157516373229092878) (lf 46734412161093) (lf 46734412161093)) (node (lf 106390194915959185433296928) (lf 9529622542) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3342661) (lf 945864780647383110) (lf 3342661) (lf 3342661))) (node (node (lf 22542605918217) (lf 8043564129339985739806) (lf 22542605918217) (lf 22542605918217)) (node (lf 59928551710733) (lf 1157560354500165658) (lf 59928551710733) (lf 59928551710733)) (node (lf 1974385) (lf 1107976775717404692) (lf 1974385) (lf 1974385)) (lf 3408249)) (node (node (lf 3959873589) (lf 9297996778346138517550) (lf 3959873589) (lf 3959873589)) (node (lf 51132995625029) (lf 13556596769) (lf 51132995625029) (lf 51132995625029)) (node (lf 1144052860663316666) (lf 10067214358) (lf 1144052860663316666) (lf 1144052860663316666)) (lf 783713201077731358)))) (node (node (node (node (lf 40133852274697) (lf 927836086473351212) (lf 40133852274697) (lf 40133852274697)) (node (lf 3691307031) (lf 8043744286519220420662) (lf 3691307031) (lf 3691307031)) (node (lf 65426780905495) (lf 1319020) (lf 65426780905495) (lf 65426780905495)) (node (lf 17114816703) (lf 8560181047596826542106) (lf 17114816703) (lf 17114816703))) (node (node (lf 46732801155093) (lf 7527172381168909221904) (lf 46732801155093) (lf 46732801155093)) (node (lf 4228341807) (lf 945844441561317384) (lf 4228341807) (lf 4228341807)) (node (lf 9224371956933029675162) (lf 8560181037701221892104) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3359007) (lf 909818391442309158) (lf 3359007) (lf 3359007))) (node (node (lf 86441664234464075638292494) (lf 6862945485923151052828) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 13893181639) (lf 108860308766740) (lf 13893181639) (lf 13893181639)) (node (lf 15638241477) (lf 7748515294555805351950) (lf 15638241477) (lf 15638241477)) (node (lf 3162451) (lf 127557442535506) (lf 3162451) (lf 3162451))) (node (node (lf 12550791341) (lf 9371783745845017919518) (lf 12550791341) (lf 12550791341)) (node (lf 14027448523) (lf 1044926383820439590) (lf 14027448523) (lf 14027448523)) (node (lf 1684412239320891446) (lf 127550597431316) (lf 1684412239320891446) (lf 1684412239320891446)) (lf 3473791))) (node (node (node (lf 42334217707533) (lf 1135006070465912884) (lf 42334217707533) (lf 42334217707533)) (node (lf 3825639465) (lf 9371927876426256826426) (lf 3825639465) (lf 3825639465)) (node (lf 9076798002144061571222) (lf 639585921125171208) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3227907) (lf 7305793448880598712356) (lf 3227907) (lf 3227907))) (node (node (lf 13745439023113) (lf 7526983234382605828120) (lf 13745439023113) (lf 13745439023113)) (node (lf 17114325167) (lf 1157507577001721868) (lf 17114325167) (lf 17114325167)) (node (lf 16980353237) (lf 84671790792716) (lf 16980353237) (lf 16980353237)) (node (lf 3375405) (lf 9076689904751377694788) (lf 3375405) (lf 3375405))) (node (node (lf 1319069) (lf 9150422815860589019164) (lf 1319069) (lf 1319069)) (node (lf 110514274869385) (lf 882794047717539862) (lf 110514274869385) (lf 110514274869385)) (node (lf 136904835670185) (lf 137448483930126) (lf 136904835670185) (lf 136904835670185)) (lf 3440993)) (node (node (lf 846773498580074636) (lf 9372026940224896368670) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 7583965257) (lf 1157540566109143108) (lf 7583965257) (lf 7583965257)) (node (lf 13872528070709319761976) (lf 7231871356900223533078) (lf 13872528070709319761976) (lf 13872528070709319761976)) (lf 1116971880478695440))) (node (node (node (lf 43433863553039) (lf 1144026463994478659) (lf 43433863553039) (lf 43433863553039)) (node (lf 1531963) (lf 9150548947436481200212) (lf 1531963) (lf 1531963)) (node (lf 14564384921) (lf 675614718144200712) (lf 14564384921) (lf 14564384921)) (node (lf 3293449) (lf 909817291930681380) (lf 3293449) (lf 3293449))) (node (node (lf 1270064576834273307) (lf 7896017195049270280216) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 1515697) (lf 9396297740) (lf 1515697) (lf 1515697)) (node (lf 14967070927) (lf 127552744914956) (lf 14967070927) (lf 14967070927)) (node (lf 3375425) (lf 9224416979728653418564) (lf 3375425) (lf 3375425))) (node (node (lf 30239724216359) (lf 6715371534432717832222) (lf 30239724216359) (lf 30239724216359)) (node (lf 12175256455500821782594) (lf 747686059164614682) (lf 12175256455500821782594) (lf 12175256455500821782594)) (node (lf 13429788193594314408012) (lf 909817289648668692) (lf 13429788193594314408012) (lf 13429788193594314408012)) (lf 3441009)) (node (node (lf 7583703081) (lf 9150548923247225389096) (lf 7583703081) (lf 7583703081)) (node (lf 1522266157712302146) (lf 13288128545) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 69827243499579) (lf 7453376400973216923670) (lf 69827243499579) (lf 69827243499579)) (lf 810733699330375708))) (node (node (node (lf 26939175854089) (lf 5829873768000938803216) (lf 26939175854089) (lf 26939175854089)) (node (lf 4094124061) (lf 725157614459142152) (lf 4094124061) (lf 4094124061)) (node (lf 121510733439179) (lf 90169080578056) (lf 121510733439179) (lf 121510733439179)) (node (lf 3211543) (lf 137449960325156) (lf 3211543) (lf 3211543))) (node (node (lf 121506572230797) (lf 9372026936926361485336) (lf 121506572230797) (lf 121506572230797)) (node (lf 117111747322053) (lf 909805195020738574) (lf 117111747322053) (lf 117111747322053)) (node (lf 2105567) (lf 7453160223793056235534) (lf 2105567) (lf 2105567)) (node (lf 3260743) (lf 13288439878) (lf 3260743) (lf 3260743))) (node (node (lf 89464347826477860678582280) (lf 6863008537417445982238) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 121509793849541) (lf 891802890870751265) (lf 121509793849541) (lf 121509793849541)) (node (lf 13577380161132188794928) (lf 107759387836436) (lf 13577380161132188794928) (lf 13577380161132188794928)) (lf 3506553)) (node (node (lf 20535787574) (lf 9371765743541136310324) (lf 20535787574) (lf 20535787574)) (node (lf 12544200349672429617172) (lf 1107996567665557578) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 68727732019293) (lf 7305649328194964455450) (lf 68727732019293) (lf 68727732019293)) (lf 927828389891956766))))) (node (node (node (node (node (lf 1368201) (lf 819747495654899752) (lf 1368201) (lf 1368201)) (node (lf 3557072917) (lf 7896044233139708969014) (lf 3557072917) (lf 3557072917)) (node (lf 118761551708356) (lf 14094180434) (lf 118761551708356) (lf 118761551708356)) (node (lf 14020102025498287898684) (lf 7231871359099246788634) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 82209907356971112272592904) (lf 6862900443329807499280) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 8389107741) (lf 725164211529007112) (lf 8389107741) (lf 8389107741)) (node (lf 122610245066955) (lf 747672312182259720) (lf 122610245066955) (lf 122610245066955)) (node (lf 3424537) (lf 882796793678037030) (lf 3424537) (lf 3424537))) (node (node (lf 990895282853224588) (lf 6862900449926877265948) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 116561924391109) (lf 1157552657113350158) (lf 116561924391109) (lf 116561924391109)) (node (lf 1810593) (lf 7231862345302922264590) (lf 1810593) (lf 1810593)) (node (lf 3457353) (lf 945866979670638666) (lf 3457353) (lf 3457353))) (node (node (lf 128105521160359) (lf 8855256897381701435422) (lf 128105521160359) (lf 128105521160359)) (node (lf 990906280989769924) (lf 141298250907684) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 16174948529) (lf 108858899480596) (lf 16174948529) (lf 16174948529)) (lf 3309947))) (node (node (node (lf 11342585993) (lf 819750794189783086) (lf 11342585993) (lf 11342585993)) (node (lf 135802102669463) (lf 9298276005921082507318) (lf 135802102669463) (lf 135802102669463)) (node (lf 119311441748119) (lf 17248993398) (lf 119311441748119) (lf 119311441748119)) (node (lf 1056893) (lf 8560235090792355086362) (lf 1056893) (lf 1056893))) (node (node (lf 30238650343447) (lf 6346382606463792283672) (lf 30238650343447) (lf 30238650343447)) (node (lf 8523341879) (lf 141296371859464) (lf 8523341879) (lf 8523341879)) (node (lf 8389369947) (lf 9076707886164538376200) (lf 8389369947) (lf 8389369947)) (node (lf 3260709) (lf 9076743931454231822374) (lf 3260709) (lf 3260709))) (node (node (lf 7010483411371519295630) (lf 6862972507520915324956) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 57729259987013) (lf 10805411860) (lf 57729259987013) (lf 57729259987013)) (node (lf 66528037642313) (lf 108861181181966) (lf 66528037642313) (lf 66528037642313)) (node (lf 3342675) (lf 1108013059601694824) (lf 3342675) (lf 3342675))) (node (node (lf 1417261) (lf 9371864810638310735902) (lf 1417261) (lf 1417261)) (node (lf 14966972619) (lf 17248337958) (lf 14966972619) (lf 14966972619)) (node (lf 140204444672183) (lf 16778215444) (lf 140204444672183) (lf 140204444672183)) (lf 711647910458277904))) (node (node (node (lf 112710479126669) (lf 1080963973643788342) (lf 112710479126669) (lf 112710479126669)) (node (lf 8120639513) (lf 8855401035659521736776) (lf 8120639513) (lf 8120639513)) (node (lf 5973401673) (lf 891787497707831304) (lf 5973401673) (lf 5973401673)) (node (lf 3318163) (lf 107763145932836) (lf 3318163) (lf 3318163))) (node (node (lf 972865490711134344) (lf 7379454317788934766616) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 466993) (lf 891801246301208588) (lf 466993) (lf 466993)) (node (lf 1826911) (lf 91268860657676) (lf 1826911) (lf 1826911)) (node (lf 3162419) (lf 111063828348996) (lf 3162419) (lf 3162419))) (node (node (lf 160532187643941) (lf 9371864809538799108124) (lf 160532187643941) (lf 160532187643941)) (node (lf 119310502109321) (lf 1044923634303172630) (lf 119310502109321) (lf 119310502109321)) (node (lf 1117024664621220008) (lf 82470620020756) (lf 1117024664621220008) (lf 1117024664621220008)) (lf 3162467)) (node (node (lf 1450159) (lf 7600878305864728363048) (lf 1450159) (lf 1450159)) (node (lf 16174948559) (lf 17248583748) (lf 16174948559) (lf 16174948559)) (node (lf 9445854497302006923448) (lf 91269531746326) (lf 9445854497302006923448) (lf 9445854497302006923448)) (lf 774702703288090648))) (node (node (node (lf 11745239183) (lf 1144030862041055299) (lf 11745239183) (lf 11745239183)) (node (lf 8254873627) (lf 9372081014206750490710) (lf 8254873627) (lf 8254873627)) (node (lf 14564270233) (lf 7453178234893030866952) (lf 14564270233) (lf 14564270233)) (node (lf 3211535) (lf 945846088949710884) (lf 3211535) (lf 3211535))) (node (node (lf 102265185861787) (lf 7896107267041817853976) (lf 102265185861787) (lf 102265185861787)) (node (lf 2105505) (lf 725162012908371982) (lf 2105505) (lf 2105505)) (node (lf 14967038111) (lf 738668406630416398) (lf 14967038111) (lf 14967038111)) (node (lf 3522881) (lf 137452107808836) (lf 3522881) (lf 3522881))) (node (node (lf 100617059377319) (lf 9371702681051725103134) (lf 100617059377319) (lf 100617059377319)) (node (lf 119860593524939) (lf 909815645750247450) (lf 119860593524939) (lf 119860593524939)) (node (lf 16174932143) (lf 1107975676205760532) (lf 16174932143) (lf 16174932143)) (lf 3211639)) (node (node (lf 16174686383) (lf 9371765739143089799212) (lf 16174686383) (lf 16174686383)) (node (lf 1089990970954121427) (lf 1157560357452955718) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 139105067032763) (lf 111060741341206) (lf 139105067032763) (lf 139105067032763)) (lf 927827290380328988)))) (node (node (node (node (lf 1630351) (lf 1116985074618228776) (lf 1630351) (lf 1630351)) (node (lf 12617973941) (lf 7896107283534492270646) (lf 12617973941) (lf 12617973941)) (node (lf 48934106587207) (lf 127554154233960) (lf 48934106587207) (lf 48934106587207)) (node (lf 140754468700348) (lf 9224119719063502241818) (lf 140754468700348) (lf 140754468700348))) (node (node (lf 6493974569610265067656) (lf 6715371526736136437776) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 16980091067) (lf 747686057956655112) (lf 16980091067) (lf 16980091067)) (node (lf 122610245001371) (lf 7453367386077380771848) (lf 122610245001371) (lf 122610245001371)) (node (lf 3195163) (lf 7748524314949199642662) (lf 3195163) (lf 3195163))) (node (node (lf 52228882915351) (lf 7895918118056491204636) (lf 52228882915351) (lf 52228882915351)) (node (lf 1630279) (lf 1125988427059118094) (lf 1630279) (lf 1630279)) (node (lf 2105553) (lf 7231871352502177021966) (lf 2105553) (lf 2105553)) (node (lf 3244363) (lf 127556905664586) (lf 3244363) (lf 3244363))) (node (node (lf 128104447385737) (lf 7600896314765679738910) (lf 128104447385737) (lf 128104447385737)) (node (lf 990906280989720716) (lf 1125990077601628196) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 16846315731) (lf 1044946171204288532) (lf 16846315731) (lf 16846315731)) (lf 3441021))) (node (node (node (lf 13490266249) (lf 963865983540813870) (lf 13490266249) (lf 13490266249)) (node (lf 1107989974287310998) (lf 8043699252721969889338) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 135804116164807) (lf 5534662808028219293704) (lf 135804116164807) (lf 135804116164807)) (node (lf 2105597) (lf 10335649818) (lf 2105597) (lf 2105597))) (node (node (lf 1252030385236410391) (lf 7895909108658213191704) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 12819325111) (lf 1157560353292206088) (lf 12819325111) (lf 12819325111)) (node (lf 6241820701) (lf 9224416946743304585224) (lf 6241820701) (lf 6241820701)) (node (lf 3211559) (lf 11140956198) (lf 3211559) (lf 3211559))) (node (node (lf 8191210140627843072142) (lf 8043600157037493141532) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 99135754527527676485877828) (lf 135250735710228) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 136905372803301) (lf 8560235084195285319694) (lf 136905372803301) (lf 136905372803301)) (node (lf 3424599) (lf 16778215532) (lf 3424599) (lf 3424599))) (node (node (lf 11068532865974057410572) (lf 8043744273325080887326) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 8191291231262545068174) (lf 1157562554328760358) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1144050661371822262) (lf 9076491721079005593622) (lf 1144050661371822262) (lf 1144050661371822262)) (lf 819734301515366416))) (node (node (node (lf 112160656195725) (lf 927851479636181059) (lf 112160656195725) (lf 112160656195725)) (node (lf 12416622761) (lf 9372081006510169096264) (lf 12416622761) (lf 12416622761)) (node (lf 5973385241) (lf 9126969352) (lf 5973385241) (lf 5973385241)) (node (lf 3449251) (lf 7748524313849688014884) (lf 3449251) (lf 3449251))) (node (node (lf 1269787) (lf 6641602569237720039448) (lf 1269787) (lf 1269787)) (node (lf 1564849) (lf 1157540562351046668) (lf 1564849) (lf 1564849)) (node (lf 6376087583) (lf 8560181039900245147660) (lf 6376087583) (lf 6376087583)) (node (lf 3309875) (lf 945863681135755332) (lf 3309875) (lf 3309875))) (node (node (lf 125906229502117) (lf 9298122869240100470812) (lf 125906229502117) (lf 125906229502117)) (node (lf 7969930299079227113608) (lf 10805755926) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 8255266891) (lf 738675003700232212) (lf 8255266891) (lf 8255266891)) (lf 3309923)) (node (node (lf 1564847) (lf 9371765736944066543656) (lf 1564847) (lf 1564847)) (node (lf 14027432081) (lf 909835987185123398) (lf 14027432081) (lf 14027432081)) (node (lf 69827377979483) (lf 7453367393773962166294) (lf 69827377979483) (lf 69827377979483)) (lf 927825091357073432))) (node (node (node (lf 13892837519) (lf 5829855753602429288464) (lf 13892837519) (lf 13892837519)) (node (lf 12819325083) (lf 9372081028500401651824) (lf 12819325083) (lf 12819325083)) (node (lf 52232909905947) (lf 9076491713382424199176) (lf 52232909905947) (lf 52232909905947)) (node (lf 3440913) (lf 1044925280752042020) (lf 3440913) (lf 3440913))) (node (node (lf 119859250970779) (lf 7896134288639582126104) (lf 119859250970779) (lf 119859250970779)) (node (lf 614467) (lf 738678859104550926) (lf 614467) (lf 614467)) (node (lf 778329) (lf 945833992576466958) (lf 778329) (lf 778329)) (node (lf 3227973) (lf 9076707920249398837318) (lf 3227973) (lf 3227973))) (node (node (lf 1384489) (lf 6715398556030482104350) (lf 1384489) (lf 1384489)) (node (lf 1679437) (lf 88521021685786) (lf 1679437) (lf 1679437)) (node (lf 16107815086) (lf 1044926379994693652) (lf 16107815086) (lf 16107815086)) (lf 3309943)) (node (node (lf 11879653521) (lf 9372080991117006307372) (lf 11879653521) (lf 11879653521)) (node (lf 133055538446547) (lf 945866983227408458) (lf 133055538446547) (lf 133055538446547)) (node (lf 138005018534075) (lf 9076743922658138800150) (lf 138005018534075) (lf 138005018534075)) (lf 1134992876326379548)))) (node (node (node (node (lf 891803995751956616) (lf 837764093187670060) (lf 891803995751956616) (lf 891803995751956616)) (node (lf 1499191) (lf 9371864823832450269238) (lf 1499191) (lf 1499191)) (node (lf 65426781003847) (lf 1157560359734657128) (lf 65426781003847) (lf 65426781003847)) (node (lf 14093889002893577273406) (lf 882790196608270362) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 7674638256168252833928) (lf 7379517363785671557136) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 16980091053) (lf 891801246032773128) (lf 16980091053) (lf 16980091053)) (node (lf 138003407790235) (lf 9224254817156718952456) (lf 138003407790235) (lf 138003407790235)) (node (lf 3391773) (lf 9224263840848648126502) (lf 3391773) (lf 3391773))) (node (node (lf 34636696838159) (lf 9297870667660967264284) (lf 34636696838159) (lf 34636696838159)) (node (lf 1468220762355195970) (lf 91270269943828) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 23757406274) (lf 9224119712466432475150) (lf 23757406274) (lf 23757406274)) (node (lf 3440975) (lf 135253487173706) (lf 3440975) (lf 3440975))) (node (node (lf 8560118005452542083208) (lf 8855274911780210950174) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 12322785372643846045710) (lf 1157533967026012198) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 69827109511223) (lf 115455969345556) (lf 69827109511223) (lf 69827109511223)) (lf 3359103))) (node (node (node (lf 1155085) (lf 837768491234181172) (lf 1155085) (lf 1155085)) (node (lf 1515577) (lf 8855419042361449857082) (lf 1515577) (lf 1515577)) (node (lf 122609976533143) (lf 7453124191697502322696) (lf 122609976533143) (lf 122609976533143)) (node (lf 3187075) (lf 747687705345048612) (lf 3187075) (lf 3187075))) (node (node (lf 14429708439) (lf 6641539518842936737816) (lf 14429708439) (lf 14429708439)) (node (lf 12819292335) (lf 88520081440780) (lf 12819292335) (lf 12819292335)) (node (lf 16980353243) (lf 78074720927756) (lf 16980353243) (lf 16980353243)) (node (lf 3326247) (lf 8560181070686570725444) (lf 3326247) (lf 3326247))) (node (node (lf 270361) (lf 7896044218846057807900) (lf 270361) (lf 270361)) (node (lf 114912455614661) (lf 1157515274254319638) (lf 114912455614661) (lf 114912455614661)) (node (lf 136905372803273) (lf 127552879132686) (lf 136905372803273) (lf 136905372803273)) (lf 3318163)) (node (node (lf 12684992677) (lf 9150566932148176764958) (lf 12684992677) (lf 12684992677)) (node (lf 5436465169) (lf 1157533969039278148) (lf 5436465169) (lf 5436465169)) (node (lf 2039929) (lf 738672809508896790) (lf 2039929) (lf 2039929)) (lf 963849490866397200))) (node (node (node (lf 1171471) (lf 1117002666804314179) (lf 1171471) (lf 1171471)) (node (lf 16711622825) (lf 9372026966613175435342) (lf 16711622825) (lf 16711622825)) (node (lf 14564384981) (lf 7231799291609604079624) (lf 14564384981) (lf 14564384981)) (node (lf 3383707) (lf 9224263839749136498724) (lf 3383707) (lf 3383707))) (node (node (lf 50031738740763) (lf 7600842268271616311320) (lf 50031738740763) (lf 50031738740763)) (node (lf 1548465) (lf 141296640294924) (lf 1548465) (lf 1548465)) (node (lf 6375989279) (lf 111060070252556) (lf 6375989279) (lf 6375989279)) (node (lf 3359035) (lf 1044942872938086468) (lf 3359035) (lf 3359035))) (node (node (lf 125356406538405) (lf 9298140883638609985564) (lf 125356406538405) (lf 125356406538405)) (node (lf 58829174317131) (lf 1125988427595989014) (lf 58829174317131) (lf 58829174317131)) (node (lf 68727060930605) (lf 10334978068) (lf 68727060930605) (lf 68727060930605)) (lf 3342701)) (node (node (lf 3288702993) (lf 9371846801737359360040) (lf 3288702993) (lf 3288702993)) (node (lf 1728595) (lf 1157552660871446598) (lf 1728595) (lf 1728595)) (node (lf 68727731871803) (lf 107762206408726) (lf 68727731871803) (lf 68727731871803)) (lf 711654507528044572))) (node (node (node (lf 1187857) (lf 7600743184681767469072) (lf 1187857) (lf 1187857)) (node (lf 1548349) (lf 2105377) (lf 1548349) (lf 1548349)) (node (lf 67626072694811) (lf 7748371176069194350600) (lf 67626072694811) (lf 67626072694811)) (node (lf 3277077) (lf 1107975676206350372) (lf 3277077) (lf 3277077))) (node (node (lf 85837127663781805736280084) (lf 8855419023669752184856) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1459208065542299714) (lf 882794047180668942) (lf 1459208065542299714) (lf 1459208065542299714)) (node (lf 1827037) (lf 6051207674188580175886) (lf 1827037) (lf 1827037)) (node (lf 3162439) (lf 115462009143366) (lf 3162439) (lf 3162439))) (node (node (lf 57727112241189) (lf 6715425577628246376478) (lf 57727112241189) (lf 57727112241189)) (node (lf 59928551661581) (lf 1125988427864424474) (lf 59928551661581) (lf 59928551661581)) (node (lf 62129722695761) (lf 1125991174495322132) (lf 62129722695761) (lf 62129722695761)) (lf 3424633)) (node (node (lf 168229171806260) (lf 9371783754641110941742) (lf 168229171806260) (lf 168229171806260)) (node (lf 46734814781461) (lf 13557309514) (lf 46734814781461) (lf 46734814781461)) (node (lf 1135045111048782010) (lf 1125982378402873366) (lf 1135045111048782010) (lf 1135045111048782010)) (lf 819741998096760862)))) (node (node (node (node (lf 40134926016521) (lf 954857684640227372) (lf 40134926016521) (lf 40134926016521)) (node (lf 7986405415) (lf 9150566945342316298294) (lf 7986405415) (lf 7986405415)) (node (lf 103366625961301253300994070) (lf 2105452) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 17114783967) (lf 891797395863027738) (lf 17114783967) (lf 17114783967))) (node (node (lf 46732801187861) (lf 9371864802941729341456) (lf 46732801187861) (lf 46732801187861)) (node (lf 4228341791) (lf 1157540562082611208) (lf 4228341791) (lf 4228341791)) (node (lf 9224371956933029609626) (lf 108860778528776) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3440927) (lf 111061815083046) (lf 3440927) (lf 3440927))) (node (node (lf 86441664369572614550798358) (lf 8043537106642709839900) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 14430052551) (lf 111055640731668) (lf 14430052551) (lf 14430052551)) (node (lf 15638241445) (lf 882783599538503694) (lf 15638241445) (lf 15638241445)) (node (lf 3195219) (lf 14093746258) (lf 3195219) (lf 3195219))) (node (node (lf 12483674284) (lf 7896107270340352737310) (lf 12483674284) (lf 12483674284)) (node (lf 14027448519) (lf 1157552658723962918) (lf 14027448519) (lf 14027448519)) (node (lf 1684415537855774774) (lf 15570108436) (lf 1684415537855774774) (lf 1684415537855774774)) (lf 3506559))) (node (node (node (lf 42334217805837) (lf 1144013269854871604) (lf 42334217805837) (lf 42334217805837)) (node (lf 3825639449) (lf 9372026955618059157562) (lf 3825639449) (lf 3825639449)) (node (lf 9076770979996205891734) (lf 675614712372822024) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3252619) (lf 7453367401470543560740) (lf 3252619) (lf 3252619))) (node (node (lf 84628054252200188107210772) (lf 7600770210677578252312) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 17114325151) (lf 725164211797442572) (lf 17114325151) (lf 17114325151)) (node (lf 14832803997) (lf 7748371178268217606156) (lf 14832803997) (lf 14832803997)) (node (lf 3391789) (lf 9224263857341322543172) (lf 3391789) (lf 3391789))) (node (node (lf 1319065) (lf 9297996768450533867548) (lf 1319065) (lf 1319065)) (node (lf 128107132035271) (lf 1157533965952270358) (lf 128107132035271) (lf 128107132035271)) (node (lf 1117024664621449416) (lf 738672804676943892) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3473761)) (node (node (lf 1433647) (lf 9372062969021915398174) (lf 1433647) (lf 1433647)) (node (lf 5436416017) (lf 1044942876494856260) (lf 5436416017) (lf 5436416017)) (node (lf 136905775456473) (lf 7305658333195195957270) (lf 136905775456473) (lf 136905775456473)) (lf 1134986279256612880))) (node (node (node (lf 43433863667727) (lf 963883575726948419) (lf 43433863667727) (lf 43433863667727)) (node (lf 4094124059) (lf 9371909876321398472788) (lf 4094124059) (lf 4094124059)) (node (lf 14564368585) (lf 9076473698983914684424) (lf 14564368585) (lf 14564368585)) (node (lf 3178765) (lf 111061680865316) (lf 3178765) (lf 3178765))) (node (node (lf 1270064576834289691) (lf 7379517368183718068248) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 1515681) (lf 1107974028415385612) (lf 1515681) (lf 1515681)) (node (lf 17114587355) (lf 9396125708) (lf 17114587355) (lf 17114587355)) (node (lf 3408193) (lf 13154222148) (lf 3408193) (lf 3408193))) (node (node (lf 1324087980348211239) (lf 6862945487022662680606) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 12175328513094859710530) (lf 1157516374034399258) (lf 12175328513094859710530) (lf 12175328513094859710530)) (node (lf 13429734148749316948012) (lf 945846087204503572) (lf 13429734148749316948012) (lf 13429734148749316948012)) (lf 3457393)) (node (node (lf 7583703057) (lf 9372026945722454507560) (lf 7583703057) (lf 7583703057)) (node (lf 1522266157846519874) (lf 13288874054) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 67627146502203) (lf 108861718052886) (lf 67627146502203) (lf 67627146502203)) (lf 819740898585133084))) (node (node (node (lf 44531361898505) (lf 6862891436130552741904) (lf 44531361898505) (lf 44531361898505)) (node (lf 8389107771) (lf 1157503178686709768) (lf 8389107771) (lf 8389107771)) (node (lf 138003542139091) (lf 9076536749378697986056) (lf 138003542139091) (lf 138003542139091)) (node (lf 3277079) (lf 9224480012531250675748) (lf 3277079) (lf 3277079))) (node (node (lf 846764701413228684) (lf 9372080980121890029592) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 125907840344261) (lf 909815644944941070) (lf 125907840344261) (lf 125907840344261)) (node (lf 1826977) (lf 82472901722126) (lf 1826977) (lf 1826977)) (node (lf 3293511) (lf 1126008766681940038) (lf 3293511) (lf 3293511))) (node (node (lf 89464347826477860678565896) (lf 7379517371482252951582) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 112713566560397) (lf 891802896977936420) (lf 112713566560397) (lf 112713566560397)) (node (lf 13577380161131920359472) (lf 13153894420) (lf 13577380161131920359472) (lf 13577380161131920359472)) (lf 3539321)) (node (node (lf 1482805) (lf 8043618184630142189620) (lf 1482805) (lf 1482805)) (node (lf 119311307530437) (lf 1157560357721391178) (lf 119311307530437) (lf 119311307530437)) (node (lf 68727732019261) (lf 7748371185964799000602) (lf 68727732019261) (lf 68727732019261)) (lf 963857187447791646))))))
set_option maxRecDepth 524288 in
private def p24969 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x6be3168633144a18bc515855515ae00ec0d7411b8c5a18cc5128631145215ec29489cf0062226401988e12002077408d89fc835f3f84498411b8c5a18cc51283c10c6228a422a81370c5e28ac01b808d0cda19bc338864d0c9e194434b86bf0d0e1b8c39f80c1023624c402589e70aae0a140d7411b814a18bc3168a2b0c4613f417382d309620a1c27a80f90592046c067812b131115ee3ae857b1ffa3fea3aec62d0c6228a428582e705c2091c8008fe88af72aac31686311452286c226862f1456188c2de87770c9e19bc3198a250af6155450b855713ce143c28281dd0eba0e3c1a48c148ebb00dc024889902723fe22bdc62d0c6228a43198a250c462a9c0ee857b0eba193c3bb90011ffe286c22685bca0073d3c37b5001848a091c4e7803311c13ffe5538c1106923fea2bdc62d0c662894311857a83bb07740ef89cf006222627fec62d0c6628943178a2b05fa285c2aa8aa7069230427fdc50b0a0a102a7fcc3c101193fde2058a1a9feb0a0c3034ff39262012c0834ff1850e12c42de86071fdf1dd47f6c78d0f153fae7ee889900363fa606688e09fbb143c17382e50092025a379c7370de52e2e7ee8b8a9fcf19543464fe585ee1e0628b86eb0f021d1a4fec62d05b61414173810712622cb41708fe311c2026410789fc9fc7142c17382e1019200140664fe18a0a0b9c16d81069fbf0b6c169854904e93f761038b2c86bf0bbc1af472387be190600087230eb219027edc6ad0cb31e0432c4fd9843a191a224c1e902960642151c4490c5208ec1518599059216ec7de86e09faf18b42b64fd585a613f40964fd3827a040a7e7c4f51f9e18527e8c4f50c323f3e3cb87389f7f04f425c8fbe9f8f3f0424d48b580ba016c45a4fbf89ba144a2c4c3c509ba3f1c7df851306ca117c18643d18c660f442c44fcd82d206427e5c58b045d3f2631985889f8f12cc25a830c9f8b0d941d748d7917e016446b4fc38dbe0b227dfc3c51f7e144a7e0c3e907d6163c24f4fb59f6a0b227dfc339075d3dbe32a87448cfb3dbc33e4fbd8c9e1dda7ddc13d0986012c08247418ca61d0427a4fb989f20eba7dbc31d002d3ed636e87978f321e5a7d9c7830cf93ec63c686d29f5f066400a83508e43037c39086918ed61a427d6c51d06152e4629e85c8971f2e3c5c882e88dab04fc7d1850b05d11a6607d82090d321de436a4fab8b16146a7d4c14b1f4f0a4410641278276049a7d2c4c10c1d22ce09d813f11653e2e7c5867c9f4704fc0654fa182760acc0934f9f8e1e1c8237dc0651f3a1bea358c0650d623e763b586689f37186c2da46d78f321b5a30cc6250c313e66315857f05921d7c3b086e28eb71e343ad4f6b86760c8a535c1b900991cb63cc872c8e2b1e6438a47538f021d4a520cf7502c119fe3a485168bbf1acc2ecc7590cfd1736317862d0b9a17542ed85df14d5174e2c68f6a8b9b18bc31685cd147a174c52045cd8bb2173451d4f958d9a0c527c7c7370dfd3e2635086ac94c718cc3188a628c97192c35b4f698d6e0c6432587008a93056c31986310c5e18b428284fd0a92162c2f885f31ed615ac2d685af08d6097424d8391081a085c1d281fd1ee61b245e98f658c760bb437c8318984f0bc47c745498c6618bc31685490a3215b42f981bf04ba3d94613468f8216037c032868f0ccf1e0c33345498c6618b42a4856a971b05bc0bb815517192ffe17683931f11191e7b481648a93056c16982e1045a18cc317862d0722191c2fa85f104ba163c2b681bf0a923d946058b7517ce308c17883a517fe11d47c44f65843e3d947b0454998123e5410f8f611ede15227cac2ed0a16141460b8f95062a0c941938f7717953e561768f4098130bb431986310a7e1504192816f062a0584366c6ff0e6e1ad2323c3910c6618c47ca8491074a0d945f182ed0c8e18e431d86f9062a0c94366853f182d1b36192832706122f2a323c2ed0c6618b410f856d037e059435a86470dfe0c6420b8c088a930bb431986310d5e1be40b18319062a05bc20b83251446152460146438d9a190c7cbc64100013e5628284fd09363e4e2c7851a944718cc318852b0a5a288a7c8c2f11f21298e295852d14c53e4620b8f8f86320f7c7c6c6f91f171e0c38f4f898a9a1d2a387c76b0e1d3e1e17d8f858dd618dc31ac63500011aae32586aa87bb0bc41ee4f839e9e1c727c0c2e105b6083a7a3c0011e8e05227bfc0f301b93df610f84171ee51c9639b87248e9b1d3428b4f7b8a2e0f743a6c74d1ef31d643914f77880a0c2a7bac5170d5e1e0c3a44f7385e20f7c0fe8f718e4a1cdc3674f6f8f061b227b6c21f1eb3145c7ac81fc9ed718c431682e105a616b42d7843304553da6357863b0d9207f27b3c09d165907de0fb8f6582ca3ce43644f63843a2d527b0c21f03f93d7e3a685169ebb1b1c350c7810d41197e3c0865e9eb70bbc2a6863e9eb31d347abc7590d9918f63b5863c9eab00a404a474b8e960d8a388c7370e213d4e177837106c118fe1b0870f0c7e3d4631e80008e971d2c387470d9e761c327a7c7810dd53d360b28f3f9e7e1aba7a5c5170e9e1916323864500013d260008f478d421e0431a4f4581e6010a7a1c3191e831be479fc63b0c7318e40004f3d8e923cee3c186f88e9718fc3a585169e731e0c3574f378c6618b40e6856c9e6b0ef40ee852b0afd) (q (ReplayFast.packedGroup 6 0xa0c1dd83b7077e011452b8a4b063a21744ef801b01862a0c3458003000a001c32983af16221df41bf82330f320d3242ec6330c5a0c74017875b00e215b20ecc62d0c6218cc5368fe311fa091c22a81370c460b9417081d503b6075c4fc89df13da05a40ec80c315061a2c00280090ca62c443be81b90466064c3ccc5930a4a16ea141c62d0c6622843188a6d1fc623f41238455006e0b9417087910032007400d8a4b13be1bac2928799032207644f6862f0c5a18cc5378285028618c45368fe311fa091c22a80370c4616f43ba864d0d7e06b20ecc01905c20b9431686330036277c3cc81910286007452586eb0a4a18c4536824708aa188c1418449140a076410447998c6618b427e82e705a60034008816915ca04bc4fc805913790a0e317862d0c6629bc28282e705c20b6c143828304fe256c5028a3f02061124070800d02d226f4572805913f11e4609b80c3011a1d9e34387790cdd08ce319862d0a1613f417082d3088208cc53280ab01f10c86319862d0a1e0b9c172832100120c7c52b80951496228400e805b14fd1d6e31686330a1e0b9417380951142142c27e83b7077e0eec52b8a4b008a0ebc1bf834e8e8f0b9c170850b01911c1e12385b901861df4360c7430d1518de1938bcb082e2ef22c0c52b0b0103ee14380fa8ab7156c3838bb706562f020a5cba705c20b4c5a8822b0295181e319862d0c0e149c31b46078c6618b43038a4a8d7b1a6439c46718d0e1de439e46518ca219c2090c69d02411a663cc869c8ceb167c36486558f061d9a31dc2671eb1156e383832d0ab515665ed8c05082e308a105c6330c5e18b4105855914dd18de29689de8c0f14a44eb4581803e2a8a2acc55913dd15c603380690ae1082e319862d0415156e1948bd689db18cc31885470c5a29b447e89df149614b40108aa2841b3d8c5d5420b8aaa156c4f641d98b7a1b4c3c68774808b18b402282e105b608345c58a0283630d24184414b843a03e202ac62d0c6629443178a5505b60b9402281bd13d6155c5c382e100aa2ca2092c6550ce90156105820714050116316863114a618bc52a863314a201144ec852900aa27ac0aa85570a3e304202ac1b900a9047679e8516808b015401b81430c5a18c4529862f14aa18cc5288623008a290c1de8527023a27ac0a6853f182904760ec8557050a06c42c0875b0d7d01163168045006218dc44f404580aa00dc0a186310c5a294c3178a550a160b9c1708637113e01144a3805309620a1c0a58a030482047404c8898823b04d434c40458a1e0b94173809500ae015401b81430c5a18bc52a863314a2188c285850505c20b6c02289eb03b2155c1428a75154e06c435e86c10cae194434e8791019a2ca4081860711da02f406784ed169a047409289a68c6f01dc0d78055828618c43168a530c5e29543198a510a0a0b9c17282e105b6015429285270a52290c4ec863b113e04e431b814b14060a0c08389470e8e3cdc0cc47478482006401988ed08aa026406182091f621a12375c50f0a160b94170802f1f5d18de316863114a618cc52880550a4e290c29489d90c76227c3178a550a0a0b9c16d89eb0aae2b5c01c86368c77143c17382e50062025a31bc107128d0a8e317862d043e30ac2f982730a91015660a862d0a3e18c4319850505ce0b6c08389470a8218b41518a03182a18bc52a863314a2143c17382e50296063c4f5809700aa227a151cc1f0c5a18bc52a863314a2154442e85170e9218ec37c86af0e8e18dc37586310c5a294c3178a5514ee0a0c60a851f10ba18cc528850f05ce0b942a0853f02de063c0c18325012e2e9c44f816102c6077c17b82a3178e0c5c19d8be2939f1e0417d49898e8e145a498c6970f1a1a12470c6510ebd226606688ec8ebb0b8416d821480ab03c40d385570072015456b470795322a541938aa28af71d8438340f98c5a18cc512862f145603e42bd411b8286085207cc62d0c6228a47f188e1048e18cc512811b142a149c22883bd0c5e28ac311850f0a0a307c2de85550ef6285c32887070eba0cd407c82f3071d1d763168fe311c2046c50a8019003a3f7444c457b93ce155c60f41dd831e055207cc0370c5a18cc51286311452046c50a852708a20ef431182470b7a1ddc32780f9026e19bc49880451132077c04640f9806e18b43198a250c6228a408d8a150a4e11443178a2b0c463fc407c85551132012450b411b8c5a18cc512862f1456046c50b8555183d06be0dc8050823718b43198a25035e273c08d80190c5e28ac28582e705c2307c2ab8feb13cd06be60f811b003218b43198a250c5e28ac287850b0a0a155c3ae89e71fba22640d7838f06a600dc0258525126207747fb40f98c5e18b45158287096218cc51283c103be04e43188a290c460b9c07c41dd8c5e18b45158287096218cc51283c103be04e43188a290c460b9c22680f98b7a1dd43bb864d0c9e1a5c337873d01f2022427a80cf0226015c7ea8988835f18b43198a250c5e28ac2ab89e70eba046c00c86311452188c285850505ce0b8416d82f305fa286c22684ad035e14942de87750c9a1ca41fe80cd11c2026c7f941af82360064287850b05ca0b847d7411b955618b43198a250c6228a42bd8529139e18bc515862303ba00cc01888e1113204dc1e0811b142e15540d78037011a19cc32987630af9) (ReplayFast.packedGroup 6 0x6e41bf8050850b2bec6048af485071d0c339420b85ce143c1728f54805318cc31882e70a1e0b9404a8029004e151a044c1df078202220d6c0a902fb11045334121808a18bc316850f0a160b94170819b06a2278c2c08a4e81f71d0c34d405580aa25644a080d7123103c61d2836c80ab01544ce80d3147901c61d2836880df0bf41c7405581aa03444dd40458c6618b428282e705b601c4022810712b50116316863305ca0b4c16d82e1008a029402a86d5035a23f202ac62f0c5a18cc53784b1050e006402a8a6100de0a1447e863114da115412380f101320eea078c13501f501be02280a50c6618b428584fd05ce0b8416980cf025626f4069828314d1015602a8045014a18bc316863314de0a1c258863114da188c285850509fa0b9c17082d3089a01bc067812b137a034c534849f0936172c1eb86030f1e193c39583fb0136082a037c62d0c6218cc536862f14de011405282870962142c17382e10241015602280a50c5e18b43198a6f050e12c43188a6d0a160b9c1708055019e03c400c806f14c20486105844d026a091c04d80fb818624c407b406f80aa18cc316806f14d2124c2858505080903c602a86330c5a01bc5348493008a029417282e105b60b4c36a812111f901be23584fd008a029416982e700aa03c4074812f00de0db202ac045014a18cc317862d09fa0b9c17082d3025626f402a8a6901a60a1447e80a701f203ec5bc8fcb0be103ee317862d0c6629bc16d82d30b96175c0be4055808a029431686330a160b9c170820b0c5a18cc02a80fb14c2026c58a4285808a02943a3428381f6082e06488fc81f718b431982d309fa011405282e7025626f43178a6f0c6229b4311850b0a0a115412380a914ca0f8421e849d0b26172c14384b10c063fbc2dc40558c5a18cc16984fd008a0294173812b137a043409a863114da188c28582e101f6298422680c900aa23f400c80a701361c1c07c8593045d03ee316863305a613f405282e7025626f4285850505c2032447e80a914ca02061f0840480ab18b4318863314da0b9c1708045014a142c06488fd048e143c1728071012e22843178a6f050e04d431180550892193455c8a830dbe02041644045808a0a0c32680710c6618b42878505071e03ec55e800500aa13b453082fd149503ee105862d0c6601c416d82e501f606f44f6850f05ce00e40d588a1166e001404b420b8c5a18cc07d82830c9a1e2c3178a6f0962188c7fa875d1409011607d80710c6618b417282db008a06f44f6820b007e2b5a104c521061503ee316863301f63e045028099050903ee0a182830c9a1b4c317862d0c6629bc143863114da0eec120820880ab18b4319850f05ca0b9c038809711421ca434b862f14de12c409a863114da1414226844901f60ff401d82f3071e0152224c6330c5a142c17382e101361122276c62d0c66143c17282e700e2025c450850b05c229ec00e8449819a23f2141c62d0c660a0c1ddcf8114090a0e31686310c6629b43428283050b3f8c47e4283848204d422a8099017d08ce3b086ba83b31de434341218c5a18cc285850505c20b6c10784050241075e37082c8835b2aac05e8b2c82fb09d451f412194c23d9c50241038a3a14fa038c62d0c663f8c47e80710ae218b4318863314da143c27e82e705ca0b841698095000a001c0148027025e181c2a389bd0ca62d22038c62d0c663f8c47e86310a16141417082db03b205f4038802f0206063c29f851d0505040e3168633114205f4038802f14960efc003801905ca0b840c981430c5a18cc7f188fd026e00dc3178a6f037227b414281d7035a023435f878d0cd901c60be863305ca0b840388085033205a47eb40858c6618c431682e505c214fc28f8fcd0ad901c60be81d90c5a18cc450863114da3f8c47e824708aa04dc311850505ce0b8416d86eb0a4a08cc02b800d00e2295c1db83bb13f201b44de84d7010a0b140eb89ed0892281404c85bd12b61dcc0818657019e0482042c62d0c663f8c47e8137006e02121ddc62d0c663f8c47e8137006e0754042c3bb011101c6119805702fa1bac292862d0c663f8c47e88a103b218c4536824708aa04dc01b862300de01c44de89f9055207541dd8089010a13c405e81230d3a195c3b985bc877718b4318863314da091c22a86230cde193c3bb85bc846718b43198fe311fa22840be82330a16143c1a784fd05ca0b8419083af1fae0dfc0b4805103720642190c6330c5a15aa119c6330c5a18c427e82e705ca0b841698013001e00540978199032226f428f83210a7e299418e80a914ae016c574417d8c5a18cc4508fe311fa04dc01b89df0036076c1dd84ed02fa193c337808d010a0edc02b8a57063a1d6a0bec1db003618b4318863314da091c22a81370c46143c28586870d721ddc06080a50d160d44292817d0b76056c2c982328d1718cc31684fd05ce0b4c18e800f14ae29fc097805b13790eee31686331142277c0ed8fe311fa006c0ec863114da091c22a8137006e13f417382e105a6000c0028009000e00d409789bd07760234337864f0d0e0304329c0a7045603e21ddc62d0c663f8c47e86310a1e142c28284fd05c20b6c1dd83b7008a295c1d7837f069a150428f8283842a102c502809d14c107663168633114218c45368fe311fa091c22a81370c46143c28584fd03b2))) (q (ReplayFast.packedGroup 6 0xbb4287862d0c6615ac27e856d03a20ebc1738559037e0e4479b820d01f2305c16d8c2b0ab6191a16dc2ed0cd103e6022862d0c6615ac2b68f3705a60b8411681bf07220b943758581043e19cc19286370c7a14840c9404585b6141407c850f0c5a18cc2b584fd0ada07441d782e70ab20114249836b033a1afc07640f98a1e18b4319856b09fa15b40e883af05ce15640228493185218cc176862d0ada06fc79b854901f21b8460b40f985a60b8411686310c5e087c07c8595143e173c51345598c5e18b4139869d0be9011679b862d0c6615ac1c8856d037e08341768559008a15242c0860d043e1a5a306c62d0c6615b40ce8f3705a60b84116856b09fa07440df839108a219cc1dd8325061218da2accc2b0c0e1baa022c6330a1613f421c862d0ad615b41768f3705a60b8411681bf072215242c085590a96145c3a487830df21abc18a8161064a05bc0228b8c8a930bb431686330ada06fc2b583910d0a156c18c420d841a183434242e78c5a18cc2b5856d037e0e4479b854905ce2e9c338cbe318121464329463b9e820c522a4cf37174e3cdc17385d30c6218b428284fd0a923f7c24e86b117da173433886df0c751ac62a4862d0c6615b479b82e70ba615ac0df83910c62194c28c86b1081a16cc10b86730df6306c3268b6c8df70c941938bc70a0a142c7bb46b18c5a18cc2b583910ada06fc17384fd1e6e174c2a487090c62142c3428319042e1be437f85b30f061cdc21d871f0d6a05843588c0318361c1c5b646b18a9205e40028a9f15121c1c55946538c6218b42d785ad042e103434242e79e6e2e9c31686330ada06fc2a482e717ce2fb43298b648d2f156c334c3150656001455742e79e6e18b4319856d037e1524176856b0722074435882d305c208b41738fd50df630ac334855b0d2e0c622adcf370df21e0c3a485170a96156a37dc62d0c6615ac2b681d11e6e06fc1c886b105a60b8411682e71faa1bac34bc40d0d2d1bae31686330ada06fc2b58391043e1a12358cfdf0a92083435886fb17ce2fb45b282670dd51bee16982e1045a083407c8fdf0a9218c431786690dd6165420e8a270ba22d62358c6b115ea2e5c59d8b5f05da0c6408586fa8d631a1457d8b65167e042c35881648e8718cc318850f0a160b941708191069e151a276c2e505c213b400281908e53107418c44ed8c6618c4287850b0a8e150428e8005069d011627680448e130bb41788bd28e0f11dc1ef46eb85a60b8411686310a1613f4106844101f2281c2ca8a0a8dc32e342268c228b37107c38c87610e6113b62cd84ec8dbf103410b85b28dab124c1b646d383720e3a35fc04b020d1af63648f608d771d643b645e18bc21d643c246878d0e30422cdc59b0c791a7624b85488d3716cc10b86468c0f2fb43038c2a8b032f5c60b8417180513b6318858109d91a5e7f180ba8c0f105c60645818c62181c53185808d1b0bb418a44ed8c0e292429489d488a313b4228862f01f213b42e88a208d1700a428b46878a96145a342c2ed1ed20592339c2ed1f2a059231dcbd305e22fb431d8b648ce32f4c1788bed16ca11dc327466d87220db2334cc2b175619345ba4653843e193613386468c1b18343298be68c1b19343064657837e191a329cbd308362cfa326c417083a2d12303c6330c0d08363268b3b04420832306cc0b08322d52303c9db14c6291a022c6310c5a0114303860d0a5629322edc49307dd15c637c85708bab0bb47a140298baa176c014464f8e9a0f7a31ec6330c6218f45118a110a52284a326c21f041918f631986311396273429389c48c473dd40b1460d8c6218b430389e08b03149c4ee457f8ea2145a2b8c40d0631156e5d1821f184513b631780f91412173c50644518bba175c014444d8a962902224c05b00ba25d2199c10b00ca000431e86688057030c199802b0d190ff60f5809287f70f540f98094877b0a6430643bb87863f12190c3cb096a144a142c62b0afd041e09e810684170a1c30241b18a3a06c20d6c4f709f60e2a0bec45909c60f14289414b89ea1af40914121848e115427a8671017d040e22e80c8805300a4006800b0295032e19d8102810b09140bf402d86fe013a015c6e90e1500a6317862d0c6229c4022802d149e149c60a862f0c5a13f416982e7010a001409789c10266002400c80450c6229c40168a4f0a4e0ef431986230052151c451802b03be23fc2bf862f0c5a18c4538824708a2011429383bd0c46142c27e875f0ec61d843a1877b0d121c242dd80c10666164c20e817c810b0114317862d0c6229c40168a4f0a4e0b9c287850b05ca0b8404a88a30242004c06588ff003a02145514121808a18bc316863114e200b452785270a1e13f40d68b0717ae04845f983af072629620d6c02d01090486316862f0a1e0b941738095114601143188a71005a293c2938b07154604842ad80790a420c241bf8ad2810b18cc31880850a8d00b6319862f0c5a143c27e820b11460c841c8831d075e00b41428fd6805b0c8418e80450c5a18bc10588a30782077c09c863114e2188c173850b09fa0b4c00c8005005e00b409789e311fe2704294824508aa15fc3af87610ef61a242dd80c10b2606b2142c1bf041618cc318850f0a160b941708351069e14742a0816903220a141dd83fb18122a4403c8ac287f72a6403c8ac88777) (q (ReplayFast.packedGroup 6 0x275e7c481608f1f0bbc31f470782de1e3a319c70706d918b6319862d074a15aa3c0c78105f127567f685c4939b3dc41ee49cb9e7e058a4e0c68d0e8e1bda4dec3271fc90b1e126850a827304e42e485c70ca2076404582c7018526ee259849e934f0aec096403380660954066499d8b1e12541f6495b8b6e16724accb49168e0ba23aec3710eb9251e10f81629283088c0b14931881a24661f883ea91ff147c28d48fd892a1d22476c3910ae5235e11081fc916b3e5c30480da91470a440f082e891432b3c56682e8913f2dac5b482e89133087c0fc485d879a3f223ccc46301911e3e0ff81568e87087c0b1816f0e851aee35d86b28e871d0c0ab478d865231aa39ec41b0e791e2e20b83168f0b3ed430b47838e1e0d823bcc52107a207c40f681548eef11ac1ee43fd879e0ff23bac40d06311db62c783ed07d6108c244476b8bf217c414785488d0b0934282423587261a12118c235059a08c2342c6850d191d8619382f68ebf06fc0b2475d86c211ac1f683f105f51d6e0bc81628eb3147419d83088eab11ac20687488ea3095c282448988fe1224289474f8ea626223a6c6a10e751d262c783ee8e8f3d3c17b47459f0a0bda3a1c1ff03f103f6074813d01fa144a39fc3491f591cf611180b4867b0cf4185473b82ea051239cc3c306111cde17786448e6b003c397c01319f11cae11181648e333ef43cd470d843e059231bc6370b911c2628e8fad0612115c25d85128e0f11ac1ef47058a3a146a37fc59d0a5a058a37dc327062d1be61968c648dd70e4c1af870d06311ba605e86e7816617647cb46e58c8a1b3c0fc46e38a420562370c3cf01291b7e3ba8fed0c051b760ff81508db70e4c2ea45798af20b82368c329062d1b0e72383f71ac91afe0bd81448d7305bc0a246b7852e1522358c2070d3919e61fb86788d5f01e47a885d300811a760fc869b9eba052234bc2071e8d1a563a0879e8d2718bc2c0468b8a420c32343c2f100011a161af832506de0c22341c6390d033cec18b467987b63e0c17d467786ea0d7a339c47507bd19c61c983188057114c0154121826e0482334c8b511ad082e313820a8c6318c45c842fb85d60bea2dec6290b7916ee31485ba81ef04d407b46158c4a185230bc6250c2d184e3128612810f04e404342f985d60be217bc2eb05ed16e631485b88c03189c300431385da0c4a18bc2ed062d023609c808c818704dc06140bf826e02fa060c1370181180e31386028c0b189c302436185de0d821aec2ef06b90d8e17783628afb18ac2be40018db60002332c6db0da1198e36d86828cbb1b6c332465b8e6e1a52329c7370d01192639b86788c7b1cdc32e46378ec21c62317c7610d8518863bc872e8c1f1de4395460d8ef21c12305c78d0e6918263ac86928c0f1d6433b45db8ed61d522e9c76b0cc517363c1865a8a2f1d3c28b44f58e8a13d22e4c73f09e9171e39e84f48b8b1cec27a45c38e7213d2164c6e50591160637182c88003192400043db85e20f6a1efc2f107bd047e099811e811704e4045431985da0c62091c13302450eee26e83ba877b18bc1de43fd82820ff2081c13f0205022609c80888ae318bc7d2455b849e3ea204bc141012d02460a08090811f0504047409582820252049c1410125040609e810081ff04f407f4105827a0412097c13b025d04ae09d812a8ab318ac79a40cd827e0332063c13f018d032609f80c88a9318bc307450f8c621722285c6310b8d141631885c489fb18c42e14129827604a2096c13b025913b6316862088a318bc30543fb8c5e182218ac14107f50b9e14a8fba85cb1de435c42e1859213d47b786e685b71b7416442d385921ba437342a386e23d6a0a9c21703f9047612e80f9834e068a022c273034900a679b8ba71e6e18b4319856d0ad601142e98391037e19c4287862d0c6615ac27e856d03a20ebc1738045023a3cdc07c8b9f00522eba08ec62f0c5a125c2c585f0805318b4319856b1e6e0e440228709172e054c08e80290f061be418a832b000a2a420a9c25d02a5083679d86c882a718c43168ba30a963d6428b82170e9216cc3c1857081f303e45f140298e121b2438f8749005103e6287862d0c6615ac27e856d03a20ebc1738559185218b4319856b072215b40df80450e1203e43c187490e3e1b240a980298a2e1c24022862d0c62152c01485cd08d630140fe86df07bd054e79b80450c5a18cc2b583910ada06fc329811d0e1203e43c187490d921464318825d033a1a1c0a981610d6a1cdc37f8319081a1a6a0a9c16f000a05dc0bc8a8d02a607fc0fd411d8c6218b428584fd05c20b4c115843b0b6503e6318862d0df21abc18c86df02c9011679b8ba705ce143c31686330ad613f42b681d1075e06fc1c88f3705c20b4c1168559008a03e428584fd1812146428f811d09260fbc2768440823b302428f851d0e86001410640458a1e18b4319856b09fa15b40e883af05ce156479b82d305c208b40df804501f32f9c5f6821f02ca1adc35786db0f061d4436480f90926114412e864681f31c243458f60808b143c31686330ad613f42b681d1075e0b9c0228519054610342ed862d0c6615b40e8850f0ad613f41d782e70ab2011428c82a305da06fc1c88f37041a03e417285810c0e00a408e82da85470bb431686330ada06fc2b583910d0a0c642ad82a285cb) (ReplayFast.packedGroup 6 0x34425889b8847f04ec09e813f118603444584139828204ec098813d027e265444d8a3b1272238c51c86270962091c22a85bb0ef61df44708767146e158c51884d7076e1d02043c50705b2172c2288141027604c409e851105c604fc02a86250bba27dc4ca889b147624e447184d9096208fc0ef81db03aa28dc4e889f51f9214e429d8567147228b45188455003a0efc02d85c9027219440798086847f04f449c850705b2172c2288a3b09620a1c09d899509b20ab409f88e30282226c31281310a220b8c11f82d30f421dfc30c85930a1628dc7e4852513fe28e429b8a2d077e114c17049ff827e238c3b2c4550b79142e09882d30eca04fc47181411136143416f83c10ece0b8429284550a1628e211fc13b132a136409f88e30282226c312850d0262090c123823f13a228e44ff8a11146e0f0461585250a7a0a14516876308a61d02508c51105c614e47e44581811619442c045dd827604f42ee85d1142127de09d813d0b9e1bc64fb899a8ddb050409e82d905c6013c0de466d8dda1bc479d8f790d1a19b41ee41e183c206f2445c88b1a7d353e25c8a3e99f319041ee4ce789b610ea082c4b9020931ae0258ad29857094c28741eb83d6025a5c8c58b0bf11c865c884770e4130a61b58c2387860db260fc4b50715306e06a81fa982f1c4c1b144eb89d613b260ac2070292047608e81fa957b0d9455e4c1186720c2a526c3c30b1e288c2c78749149a0fb21abc2f706ae1a32606c3f707b9302e17589ce98130bc47bd4c0583a20112601c33b0a3a150a5fcc25d178d2fce30d856a97db05940fe8be7837e287a5f1c1cd0add2f6e2a5851693530b7c168822c917f04ec09f88bf015626a25ebc32502de15125e9c5110a0e1c141c746cd8d9a1a325e5c141027607441d4807491430b7c16c82e305a222842498abe978f081c34dc69b03f52f0610381fa977b2a140ba8b34976f07440d24baf9ec22d4a5d5c58d0a352e9e2c685b483b307640eb4ba3850e180a4e2c64303f9225e0a0813f138a237c00d8896804b00942e68638973f0cb41938a96972f0bac3224b9188ee0f7a5c6c0e70972041a445cce70216353a43cc88b014e21e23b3c1df07820a12221c24708aa03043b3808a887f110c27c843e824701641548122971713ac0974b8788ee0f725bcc4b909392dd67c182f896db0ea41b44b6b88b613f232cc65900452d9620c83da96bf0f4c04a4b598a42055a5aac1b903452d4625b845093830ca44e041838366060a0e5c1a3034a06dc0d981cb0425060e0db81830a3e06740b682af02ae09241094ad783722b5a5a6c3c70ace06840d98fc8969309341094b478a3e3eaa56bcad703410fee26083fa968b137c2f684ec967f0af415a81a496771194230820894b30adc52c4b378ad22cb62a485f4959f14845674b29856a13b258acabd06d12c462b58b078ae6079e0f38fc895f7136c174845908ae082257ac17d09c6082422b82e8957b148455e4a7789b629da56bc1cf034606e43a78ac315ae0562574c27315cb15a42fa49d593aa180a567c1a3034205540ac8acf05122b9256bc28915ad2b961588ad783c6084a569c4c3020d2b3e0ac824f02a91d5e0c581548cbb157c32e87569593062c0ab4ac383721d3c1278158957b0c241d4858906d52ae625d82e895670a3c0d14aaf839a2a521c6c28903450e261c6850307112aae14681a2954f0ca417b4aa3817a009253ac47314e900ce2338032953f137427183ee953312443a44a95834a0a2c0d04a91838a07b40d04a8d839a0682544c26b1507039c53fc295034529ee2f68a2a94ef11641904a7586c63e7c1ef4a71839a0112537c24d0a1d29b613681a294d30a340718fd294cf0df419c82e894c329840d244e789ce04ba532c1cd14ca29441598011025d299627484eb0ae5298e0dd81a294c306840f4828b0425296615781a494af06cc0d04a5596ba03cc58b4a5385f63e0c1ee48ef8832309a3a6c17502c21d3435648c1828204ec09f88ef10f2016c4604a51839a0692527c0b50632198c3804a4d88ae292e27182e89493186c2d646618082008c2e6866082570acc27080e50255291e2a7847906c5290e10e89ca947f0a547e94a3d88ae0f8421e4a2f886616341f5463184ae18c2120c2410b7128ae27282b90b5613b2514c46904b20332513c3450a892896248836a944712d425d83ec9147014c02781eb012900a601488a28e1300a438440fd805203f23b6c0290ed912260148488864300a4190417d805205f22c4c0290b11144e0148fbe85d300a4289421380520ba2108c21305aa0842336c46b0cd928861b7862d87220da2014c62d0051287e12e81a4942327e44dc49f781a624fa4fac9f513ee173c4f9462d8c5a284250dc3910d19285e0b78156934b0bac7a5490589b20ab47e748af921e029c45748a9920a02a4454496d8f2e185a4a2c945134a03445174969892a03a2480c90112da03544b44a1584e6068a509c25d03f528465fc8c1f141b1534505c2ef1e95281e0bc8160940b0bbc3a54a0392ba272405488c493fb3d2439d49f9947603444ab49ef8a9e11e43c749ed8d42051a4f5cf5f1eae07e24f3c1bf0341278e1768f4a93c3124c1b5497d932625f405588b893bf0dfc1b449dd9e760c4a3a7c1b902a915863a7856093b705dc0b049cd939a07ea4ecc177028a)))) (q (q (ReplayFast.packedGroup 6 0x2eb430d89a8810b04ec09e8085132a022451b8087055a0aa402a856513e5021e09e8085127204ec4ca8089146e13544fc8287096204fc47180871472115412380c30282226c0418131021e015426c86170f3e1e843a082d3076e0754518856713e5043e0a0889b0276265409885650ac627cc51881d509ae0edc17040bf8dbe16f2044c13f010a238c0438a39018604f449c8141113604ec4ca813105b2141c0ec81df08aa091c1438089022a044c08782c905061b0405f4089850e12c41e081df08aa091c17084f502220434092808901e60482043c0c3010a04fc471813d1272050444d813b132a020c28682df02620b642838087048608e44e88a09142214e451b805507821524282863113f2164c51684b108a62412061c0850276265409e82d90a0e189c0ec4087810a08fc1198087027e238c09e89390282226c09d89950106143416f813105b2141c17182c91f86075c14180c31fda0b94516813913a2006c2a4850f13f2149429b84b1041605fc51b81430782155c04689e9006e06f209cc085047e08cc0438138847f04ec4ca813d055a0a9402a8539141108ce09e8085127204ec4ca82d90a0e0a1c0ecc54913f104e609f88e3027a24e40a0889b0a1a04c416480c30c6228b2061c6c10506114c1a640878282226c0ed81df13a2284451b40858106050409d8131027a08fc04380d104fa223404284ef09e6112c2298455135e26844db80c30236015409c81d905a6076c0ef8963084226d20ecc50d0276090c31889628273143416f87a10c2a164c282411b8a1a0b7c2d28504818704ec09e829b0542261429c8054810b04ec04380d10282223413e823f01060b7c098813d05b207644b1801b03b6090c1618055089226d431583c102720a6c4c28539136e14a40618791011a0264337897b05ca046c04240c38486076c00d813b027a0b641718037007203cc48080c3037a1a240a18233010904e612181db00360b2409c8283048111260a0813b111a04c42b18565135601d44ba83b708920a745398580858708fc12181410276034444681db003609f40988625054204e416982c901e61e84141808d09e2185a0ecc13b010e03440a0888d047e020c098813d05b2141c0ec8471058608e41238985136e28444da83c10a7201542ad85930b5226bc26986150f3e1d042a4850a8ab7143434245398a1a169c3424471810e034409d8083027a11c414e829b054225d44c2805502ce15944da84d5137215a44d4861b184a15442aa836d0f1e300226ac2d90a0e1522238c08701a207640a0813b111a020c098813d05b2141c23881d503be25d44da84210ace15944d089ab00aa2cb41df84d508a2185c285869488e3021c068813103b209f4169879505b2141c2a4808704fa0344041813b0a16180c4dc44218a220b8c29d8fc8869b00741df829f81860906079808c83b304ec3158629136a28444db4087827a0b6428380870a92255a09cc01b03b607640614087827604f4488829f0282220411f85fb04fe021c4aa824708aa04e42fa82410a4a0d340ea81df125215944a9434d88aa091c3138131084109061238627027a050444081310a220b8c7e4895303be0f041698f990f2a020c300813d05c614447e489530a4e250c3ca813b010615544a286030a1a04f42888507095a252c17e838701e20d3209cc627027a0504440813b1222020c27f81310a220b8c168813909da015426c82410a4a3f244a981df0f091086169877f0b79090609d813d1222136430b879b1f7a16f209cc627027a05044408083027604c42c981390a4a16ec3b9877f0f2e0b4c0ea81df1252254c2b2861300a904e62c98083184a189c09e8141110204c428882e31f9230644a981df0a52155c169891f124a1dfc120855b1255021e2fd823f0a1a0b7c04385f50a1e020c09e8141110204ec48881391562007400d89430a7a247a09cc003000a2c3c0858b56818300d400d8ab0810f143416f85050bf604ec09e8911047e020c09f85a10b4e169449780bb014e17dc5ab408389fe0b442e5808709da04e42d385a50106099c09d813f0176265451a8a09015a2d3a041c5cb09fe0b4427685930a0e0b64228813b026204fc236847708e214e42dc86510c4e020c06985dd12fa264c22585c70c421082041c627027604fc05d8141026204f4483887f125a24dc0538239054a112c2108b4b0e661cb42ff8fe705b6170c04180c08a7304ec09e85d68273021c28382d90b96114409d813d027214e42ebc0d701aa175c48b45398b9613fc16884ed0b26050409e86f10a721774069887f07820edc49d8563126914e62dc8455048e141c16c85cb08a21944313847108da04c429c477b828204ec44381df132d1bc609d813d1332034c49e4651827604f437845dd828204ec44383c1076e265c2b1898e8b7304ec09e813f1156034c45c45398e821df42dc41398b9613fc168808709da164c28382d908a2050409d81310a220b8c09f81391f9219442ee8995113628ec4718a39146e189c143824708aa077c29c81251fce0b4c088810d017f022407980be8bbb050409d813104c2099411f80d1136e26e444685dd136919460a08131027a04fc49c895712aa2204458895304c209942eec627048e11540ef82d30a731dfc2dc41398b9613fc168808709da164c28382d908a2149413381388a17) (q (ReplayFast.packedGroup 6 0xf72285c61b0b5d13d638e87270d4213ce3328c1489e3186c14144eb86520be226cc48306d5134e3548146899f12cc25d836a896300043938672894f097432b4239847234c2251c3410a620ba426f856a894311ac1b544718a9a34e2229c39d06f60da2227cf8f0e4a112e18c8449872218ca221c32705f2400c3c54421834206fc0b0440982ea1cec0b08407834e279a1dec491144a29341b6439982be0a7c5a4814a86b307e40ba89ed0d8d0d362048501080d0b9630885e2858734e411c82c285a70d6467c42c5842e10340af42c385d615341b889ce858315fc10e82bf8c963d64156cbe702c90aae50981a2855317042d742838a320a0c1b542a58cda0be214fc1bb14d90a6e0df8572850f0e041744285893a006a141c3810ed509fe22e832284fb0da41b6836f08d6294a123cc091816090e235824186de0daa11fc325046508e61fb8cf4836b06d40e381a084670bac3a2402b826e00aa105c33714cd07661758f5083ab0bb400041c38a3a289a0cbc1c514ad0656176872882ff065c16e819482cf136c51e415f8b163e6a0a5c58b149104e60e6857282630a54635412388c230aa090c2bf09d5046e15f8b8a822b11943184111856a2d12075c5210611034e26283bc818711ac20683ee81830cb417c40bf840e33d2046c4a309ee1282044c41d062d021e36781fa810b074403a40838c362e4202ac58d085e0fba01bc3a906d9006e09d813d01d62dc428682df028204ec098813d05b2141c09f8083010a006c06b80d5114a21f401b89130c56077c1e080870112015406182a108a2185c48b879d0f2e129c47085c3050a1154292850f12290226042801b01ae0354043813d027600dc4898083011204f40a0813b10fa0f0431587d702620b6428386450a92245c253827f0a2e17142a88fed0c09022609e813b027e22942258455121e046c48a4087827a021400d80d501ae04ec16c8507010e09fc2a48916810f006c04280d701aa04ec09e84cd00aa132c486856912060a7409f88a50992243c08d8915048e050443e803712260f040ef87d7010604c47cc852712120c6c0448beb00df3d041894037810a006c06a80d7027604f401b84cd099601542b1890c806f021400d80d701aa01bc01b813b027a135448b827f094e189c041813113a901be09d813f027a229422984551212034c48a4037803604ec04280d701aa04f426a891704fe189c0a0887d027e2294041813109e20edc1df890d1212158c2b380d300aa240c48a82a103aa091c3c2401b810a020c0a0813b026204f416c85070b72021c4838887006e006c378824700de13c41e083b7132e263c2b185670a9201544b8865105560754143878480df02142dc801b0de21154098813b027a021c48384a9006e01bc02a84cd0e821e4c3cf808305b2141c061861708a20b04301865080df00dc04285b900361bc422a813b027a021c48384a9026202343a0877d048e1444171806f1f9214942de406f8276021c060898f006e02142dc801b0de2115409e8907095204c404684f51fce04942e187150e821d8c1238141110e1fe42868511132e1dec037857d069a02fc4c5801906a20c3c1ca810f8a9a3d2a060c037010a16e400d86f108aa04ec09e8087120e12a4098808d09ea3f9c09287410ec6091c0a088870a1a0b7c28882e30ac6265c3bd806f050a0d34294898b12be02fc00c8fae817f3f9c092829e811b021409d80870996263c2b481a48113186c28684ff05b2141c21c858f0a9217da037c525010e04ec04285b900361bc422a8247027a241c254808309aa194414380be803700dc09d8087010a04f4087801b0182132426689930236015201bc13b010e0b6428386270111006e09d8087010a16e428682df089e114c4c8898b006e143c069877b0276265c0878141110e149429e895f003602341418763050900de09d8141110e04f448385110a0e00dc01d806f1319034e28882e301a5043e09d8141110e144417183c1077e265c4c580d38a6e3f22060c085027604f40438907095204c43a08793010a04ec09e8087120e12a4041813b027a241c16c8507174602262a4899a810f050409e808501a621fc060893b0782077c09d808900aa189404384cf0b72020c28682df02620b6428386170f3a1e7c47082850a4a030c2288651094e1d0422a850f0de1030e16c85071659030609d813d011201540438141010a034c43f84cf0b72020c28882e3027e3f2429284d50c2e17d43cd8fbd01861bc4508853701822472061c2470ec902260a0813d010a034c43f813b011224ec2b28563124e01d402c8b0a8113021c09e808501a616e4041850d05be04ec09f808901861bc429c811b125a02ec0538b570c361412061c141027a034c43f892700b20f040ef862b0fc2133c2dc813108aa030c3a085c30d8a1d8c34c81c3050a048c294810d814e272a044c087010a050409e80d310fe0f0431584cf0b7204c42b4893500b6030c04486f10a72046c4968937014e112c0a5408988aa0222061c13d05b2141c2538549127d02260a0813d10fe0f040ef862b0a1a04c428887410b8613d43b18715024a0a141cc808b0a4a149c187801906a224ca043c141027a0214069887f0fc216e4041813b058a0ab4088810d05520a9402a8927125a159429c893b0de20f04221801b0c8a247435a816702be) (ReplayFast.packedGroup 6 0x364a100ca091dda076e10081da8497092c11542018402097e21485bf0295092e125854684030bcc3bb83f71656252c1d28bf306da0da42c18483071d076e1008fab0c3614944c8851f001a07343bb8aaf034215b40ed858508d60a0c0de4201814a0bac749821d0f26349c4de840d02961d940af41db85d6349c7a88f9d0c8a1aa4000872702162f845ee83df1292105412e826304be06940d181bf034e01841998f47028a0edc0ed820107e528265048f191e060e941eb80cf06d219b41b78a11847e0c8a504c26708ee07624ffc2eb12f127ee085821d1161252617583f51a4d18b67c7862c8a631c9c37a85308e8728cc4a480d113591bf637e87011eae192c3a14617882e185a4d0c36d0bd215aa48ac417043e245422540d781ae02d230bc61707b61c7c3938f390cca268444c46d78dae09a24d0c1ff03ea268230bc4170c2e3d824fcc4570b6127de1fb8da693eb0bd4188835c93e7152c6d149ed8442106c4de426b84d6068a4f5c47506c527a67c583da8c43087c31044a7894e068a156c2ad1ec1279e20d82211f2e1c8c2ec8f57016a035c46b49db85d60b4c7c349d5817a02ca4e8ce590a9e39b20ecc2eb03b23e5c39180df8d223d5c06f49cf9b4e153c6c9468787ba1a1c393428585a2141c16c82750509272e6bb854f1ad5030637980c089eb13d40a2453187ee14c24cbc221132d26f608589b993723e5a0a9c40d02a524fe23b826707eb042c49f8f9687e70fd41f982e09373176405a49b78a0613ec1e5849d06cd26d613a801a935706fc52049a9837205624d0ca1702c51c1e7ba870693372b5c0dc86508e0f08744f5870702c5266610f8902932f36bc10e8e0c932b08747a649919caa147c77d498f87ee030434386f4931b0bac000498b84ba07f24c2c2eb126925f610e86e492f706e42538b5492f308744e24977865a2a8a4bac2071b110eb6217815e87430eb41d082e892e3005475248b1916207f2363c6c705f5258e24b836a92bf069c0df89d8920b0bac482495797ce0cca4aac2970be5254e1fb877785d61dda4a5c657091a120c342494585d63e1a151c4750545037e06f8943815a07f249fc60901bd129e25381a08caf0db432b836a8583152c16046378c6e0e5249ec4750a9a3d4a339c6410ce524ee1c981d5182d24e628c811a926f0fdc6c94935843a1914481493384e2069246dc5190ed518ae315851f11b524be28e8e3e925b35f428e8d9c92573b7c28e8f248ce71064339411b8b723e8408d85f892533c3c28e8ec6924f380c28f8e2c826f397c28f8f0e814304d409b80a08d830c9c36049259cea147c7924613864e184a48fc2ed137924765098b54922f152c6ca49158c9619945f6491384ba2eda446c10b1119243e19389008f3f1e7c203477587221dd2356c71d02ee1ab4350887c921b124471949099bae14846dc49079ac614846be490586ee3e1a36fc2ed0dbd03fe07f828d14fd1126224821d12071ad43678bec92030ddc11948e387ee368a46ec1ed1f91236e31585211dad1dde7c3800106de1c9c3bb836a9173081c65c476186ee1d823b1c4190ec522de0f481bc9163037c32d86ce915712441b6479f864e3e3c379879e914b10741108a4e82a7054c05d41f7843a07da44dc19902a1223620e80b4910f1e5436748818cce018215fc2bf0afd10ae2df842a90ff125c1b6487d840e051a1acc207043a0d623fcc32704651e860ea82330e0218b61b7862d0d191e7e3468a210ec11e6e10e8621840e18823cbc1110c3609d23cac2ed0c891e4e1d48bb703a20db42f685728f23152c7a5440782ee1aa435a8145080e276a3c2c1650f0706fc02247738d9e1aa460a46dd8cca05bc36e81fa8e3b05dc3b9444988323e3c39284490e391e066bf851d1b3d1dfe1fb82ed00023e1c393836f094230323bec61b0ad91dee000872718191dce10e81628ecb170452c822a854b0c9c1fb82a48ec70bb434ec00108971c04393844a885710ac0a54675864e31e2315ce450a3a39ba27ac62b0abd13ce1fb84f5181a11ac1b5836f05f61bd435584f28bb7088433a429580a2013c14a869c8abb176c2ae44d38c8a134a3a3c54d0afd1bde1b786f68d8b0ca41fb86c48e8b1174063474186521a32399c47519f11ca630d8b0717e51c7620c83188def0c9418346f187ee3622377c1a70dc307440d0460388320c9c36086030dee0dbc3a3427d87ee09f236fc64116c91b1e3c186ee8d8b0be480186c188320c5a352cd130a96345a34ecfd3009612e41b5469989ee140421d4695809a01442618fd28d1313744dd4685850e0ba41cd83688cdf07b40f980508cdb0db41b484db096a127232bc3a3050d014e02686e100a5194609e8141009918ce15a816d0a6615b21c6c18702d90a46148838c8c632d941948b748c57176c352462785d61e02310c1f90d3a1b240d38f390ebe0682285c5190a15185e7b883da8c270bac00087010dea0d5c2bf4605865208ca301c36b06d211ac1c883df1f1a0c4a300c3c50a8d0a1e1bd82868bf728fc02845dd86da30a452545d78c3617c22e3c12f02360aec2b945bd93f625dc05488da8b73138409445a98b6a29bc2d645a58b4225e405388dc8b4302b405588b68b03013c14a80508ab70fac2ad83ee8afb079404a455b8966102a2a8c16f0a7b085c0b64539865229f2298c2fb0486))) (q (ReplayFast.packedGroup 6 0x1410b86430a42221a321c2d905be083c10b858d05da0b8c382819902ae190c51d4a4991be004421c82df02760b64168813f045a02ec525801b149209d4526c5211f25292e27f851105a20f842488fad060e13b41b28b10949304f40a0802d05b2141c17182d1003609d40de836d0b1e06842b4876a910f221c51dc1f903fa097400d84911476081c5988267162528ee16f82d905c60b445c7826716b502fe05f8a3b040e19c45c04a3b8ce22c8246fc439027604f4074849308d6039c4b4801309fe050428882e305a204fc00583af002228ec28e8fc90ade2c440ce84ed009a10cc05d8217149228fc46f8ab4947f0e4c51f4a49894e2e6251fcbff140a28f62a78c24947710e409d813d01d20c2c1f1851a94670cac5ce499f828204f4288850701d629ac1c544398872301a269c17509a5262e391864508d61b3c4c5801a887304ec09e843901d211ac4cf8011174a0bb409f86451206085c51d80ba887310e44cf828516e228cc51f8bf71492292c2068a3c949314745e282a3183928fe519899f1492103451f8a4b800a304c1768aa906561a0a524ca3308720a1451e8a3f8a3a2f144a98b2a947b143416f850f029528ee2068722946728d421cc99f061e143427f813b027e10e451980ba947311ac00d4a359f560a12519c2df05a200441164a0f86763eb2500c25d003627c62358722933f004c5ef428589fe0a12473c2eb05de2ee2017c50d0a2200bc1a748df95fe2c241ba8f5a917704ec09f899f11be22ec05688e6933f267c50780a912fd267e05580a7133d270654d80bd164122fe45f8a011765260e20e85d492df0e4c57948bf94022efc1958a92912b27c444a805b12dd1cee085813b117e260a369c3930d191ae627f813b027a141c07480e704e61262350c2f105de2fba342c2ed05de2f3a0a2c145034e0dbc34282eb028204fc1198635064a1a8435c80348d0b0bcc28885070da62e220a2ca3313820d9417985110a0e1b4c0d3836f0f2e00540078013028a1a14547898515091a16009801505d628d47a4873b16ba1b543428b9a946b2dec4c28b34828b0b8c16f819108d60bac554814515de2cd41fa810b04ba08cc7a881a51f3a06fc030801d003e22ca0a2c2eb028204ec09f82330c6a1a8439d814515e62ce400f8021021621ba3cbc797034e2aa451a82eb13f928d63028b7e8f2f11ac51a8a97151e004454287970daa2a7451bc4190e4528d651a849704660bac1948bd90f222faa51aca350f2f07343cb4a358c0a2e523cbc2d905a206943cb857294670bcc2888507070d2706554836f06da0e944e040bf817e2bba4f6caf316722d745cd89ed175127061c889c117bd175e2c585d6946305ec0bc8b7a94032e7c550832917a90a0e235825d0035095628f8282822b2cec08a833b18562d62081c255020523ae28e85448c1705b4003819a8b8b116c615409783de025a0eec51f03b9032604d809f11d6280412880c888f71714305847a898b13142a443d588ea036a0f9c3d503e5041e0808107051a2a0a0c4c1b303120552149c293020d25de17886449287250c39146ff8caa3ce479d8417043e1bfc3c545bd8eb605e47ed89768b4b16942de49d78966137c17441c982ea275c0a34185839206140b64a2d98360f7207cc1cf01f1284e548856c929306e43698c230711133e2678948811b284c0464a279d12285e6b983f71d49284e24e84b506d127fe13c89fe941312fc7e949ff847a0b6a4fbc2d71fa507ce0f9809293cf119427e49b7809e0f2403488a29323052c7d5815f049a1474287494988ae177231dc32b0c7524fe259845709b60ba23c9c30b0612115c55c41318262039a1e9c3d303d51dde1e289b68e470bc4391475d85da18ea360c54d0eb91a161b6836908d60dbc34246578a9638120edc1db091e195a13fc46704fd1a1617587230466103419283228ce70c8c206872286830d0419041db8cae121434240d781be0bac06b8f410d81035e2fc80df01ae0bac33981db0dbd17e63b180de8aa30e9c1b643f38ae608065a6856c81f3071c10940df81f2080400a80de83b70fdc6c740df85d617e406f81db13ce3ac20edc2eb03b60fca06fc2eb0bf2037c133825d01ae1ddc2a88eb28eef0bac06f825d034a1d960df89948bf3261474f45518b16033c1eb861b0bf217cc25b849b09f60eac39440df88ea12c47a880df1f2d080607c82011dd903e607c80150aa11cce0dc8a8c8aa31bc43bb41d9839a06940d0825d034e07f42a8814481f303e44c282eb13ce254c6ba40f983b2035c39980f903b11cce1d286c58c360da420acbf30ae60f340f341d9930a254c6b440f985d6003c49a8eb3127e345206bc0d703b20bac20a80f881af001c06b44158ce632943628d9285ef288417b40d781f20764175867308323e5c39185d91d3e087406b89fe83b31d8c07cc0f905d607644f382eb1e2e0fce39983f71b49076617589e703b1076e32286b50d9e1cac5f388d683b3254c6d240f981f200541f940f983b203e41f981db0a4a0bac0008713127a24947d541db85d600043898009127a32c475782eb03b50fce07c820185d61bc439941d981f20bac39981d913ed076e0ba8a4283b311d413381d881f328240ed820101f2149409b8faa8507063c0ab40f9802a0bac74f8009194a2e5c4bc86a904ba03e439d4263840e) (q (ReplayFast.packedGroup 6 0xb7c171819301720b44115821d01be06fc0b286b5065a23f448986a10c890cb610e813b18262e245b881770216257206fc2df01720b441158045065a037c5b8432d834a09740d080a9074a0cb428d83ad11ce25e21d6c2ff0dd90cb61d2825d0b1e1a844bc40f1828204f416c82e3005a06f206fc1410276087439d810b0f2e017444240a981be0c8c27f813b027a141c05480f1003606940738569074a13547e3849b07c617ca054c0a903231434283851d141e3e4c20240f181be03c42c7840b07d503c6139825d05be143405480f10a0a037c004801506a202e416c850705c6100c107832d0a3217bc2a28191124625241b586a113da191436780b912f22eba196c2df0a1a14141918009002a13fc28382e30a3623fc0c883a50a8e3f1c2b188da81e302e416f80df002a0b44115815e81bf02e416f82d90a0e0b44206810d0a32152406f8217045e10bc2d585f311b60974235832c81bf02a428382d9021a14642a480f1075a21c4139830f01bd21c630d85f281bf147406f438781722d3a078c3510152005408685190a3e147405c850d09fe10f407885110a0e0e1c473813d05b20b8c0048bf70002228c38986f5037a2e9460e81a30a9a1b0412e8f6d179103c624880f081530054054432d9ee6301a086c0b90a1a13fc45d40c98f961b9a054c0b9028204fc4e48035019202a45428a8f15422a2c3568a80815302e416f82d1045603244e482d905c6225419680a9021a2ce44ac8b3514de101c1d68977168502a64e480b905be0b44115889501522e92086c141027e0432054c14102760874054895d111e016c4e3432d912a0d4405c82df02820b4409f8af315ce08ac10e810d912e223c00e88c4819327241a880b905be050409e85110a0e0b4453580c9021a0dbc1c7838b0a42244c0aa81a704560cb44388ae7160a05e410e8807148521c605c813b10e22aec5688abf02f2042c10e895c865b2b044388af2821b03ac441810d17262b045d0832d1201220e0a0813f15a22efc5828c0f00f20ddc44e8887112504364e98141027e05e4086832d1122231c05e8a3a821b05e457b810d1589032617185111f92050409f80351542220c06480eb152503260a0813d14d629e416f82d9154a03240d3820f02a103261bb82eb0172143409f89051ea208cc2e980431502026c064852b1191220e1a88141027e00d453e8a8f01722a1409e8a6b05be04ec288850705a20e2c4898a870456042c10e898712ba14ac4bf4871828204fc35780790f621ea401087a2821b050409d813f00f21ea4441810d10e1274e0a0813f006a02e416f82d905c60b445428b3912b22aec57389d302f201e444849d381720b7c16c82e305a22a144ac832d1679272616f82e300120662489c273092e006a1a8c00306a1037e05c8b71169e2f1406f8c0686a3003c1a848bb9f563e4c21e40a981720b7c0a0813b05a204fc10e822b118a257444780a9003a272418d8896894f08742534887804221d233bc54d0ced0d464898a730172003445d8b391226162c1a88bdf110e0b7c1718705168e2cf45de819106522f2c05c8b4b167a14442838b41070e0dc44e948bb92262f7c44388bb149e162c38283291789293e4438bdf11760cac60948bb9226162c1a88bdf001a02e416f82d1149e08ac45d4a738a220b8c0e8861b1f9215b21a8c50d0a220d44382834e92272f7c00687950d6a1b3c5398913150708741108ba894ff0e442ea4913922607f2539c00d01722d4c59c82ad001a29be05c8b53043e2ce2525c0b9166610745b9488781722a1409d8141001a2a3c16f82d1045608740078a9703a2069403a825d0722221c05c8a85081a10740af8aac949310642254a3b956e01e45714a33828204f417682eb0d0a00b45d94a3182ea051a4d1c2ed1e7e05824b7c141027a013a491c2df05c605640a8851f033124865b188bf963603cc5634895912a28c45ce48a7972a28cc547489582ea05e45c24797828204ec44a470d8e462c0a321c05900ba268a21cc921114e027449143e59efe1a447a840b9802602e45ef422d92de2e6205cc2df0c8610e400980b9000a004445f82ed02760b4409f83e5081a02ec10b822d145e0fc432280010d6a1bd417c8b93177e1d6c54943e58c86004c05c8005117e1a0a05cca3b000a292c3218439002604ec09f8011001602e405d840d08660f9409e84ff05a213b417682e30a36147c52486390baa3ce41c883690ae60dbc5e981bf00a61e5c3864a4988d62fdc51f8b0a8173004421c86430a1a0b7c16880b9045a16342ad4a3b8872141c525849509fe124451d8a491f81292e21c82d105b2006c53382750b1e0fb451dc64308171434283840a8e1b2f243868b928c87001432146818d021b22037c2ed072601ba321c4390c86004c286851106a2292c51d8a6d87c61c1251dc01b05b210e4525864305fa002c58582d106d6299c13a8a3b0e91299e09d813d01d1292e21c813b027a0b641688a4b087228bc28680130a22190c1a8851d002210e416f813b05a204fc11680bb14af0f9428d4a4f881a1a0e17686829497006c07483ed0b1e09d2443c1fd1eca1b22321c13b027e190c44380bb1493002c5858a3b97ee237e20686da910f190c46f80110872143427f82df0a0e0b4411684330b1a0fbc4c8849e8c87237c0088439027604fc52484330176) (ReplayFast.packedGroup 6 0x2e427f850d017e10ec00485070932006c12e8387027604f406d80bd01b22a74141891081b71c8c59240d9870e02f404c809b0b5502fe27f85070932006c12e838701720b7c09d813d05a204fc47a89af129a029c50e822b017e02f404c809b000e16aa05fcf73164902a61c380b90a1a13fc16f813b05a204fc21e88f5135e029c1178a1c811313fc16c850705a20224054849f136902a6078802f027a050401680bf16e602a45f282ed042a003406d40bf81522f7c1c380bf083a17541c882ed0c8a00bc09e8141005a02241b6836908d60dbc06c80890a0e0b642288f510ba61914078850d017213fc0548441027a043c5988c2501e6010c4a785530a2d043e044850705b21144322810f17b62c9a087c4ff05a203c404484ed0a1a02e40548441027a03cc1f289510ba2253a06ccae117b62b5205fc0a916c60bb40448b770c8a2f6c5b7408981e202a404480bf16c6292c06c8a7f1155036604480f1017e02a45b18a4b05da1a745b440bf86a200bc09e8141011200b40548387027602fc08580d9021e064445f87d683230224017813d028200b405f80d90322043e1c382ed083a08844de40d9805e04f40a08089005a03c40548be505da085205fc387011203c40548af9161a0bb420e80010baa0e44455844b160502260548685017e25bc1b7835101122bfc0878b08811302a434280f100021c4c0448bfb17ca30841c9854d06bd02261c380a90d0a0f9c31c8fb30c8a1b3c06c80010e261c0427f8511075e03c428680b9088202245e78bd90a9a0d8406a88d681130e1c0a0813b027e223420e8089032a088c43c86db118208b400e800715350f9e05480f1070e2dcc5b18b6716de2bac20e854d0dd502fe05480f1070e02fc5b98b6316ce10742ea83930bf102fe01780a90d0a03c41c383e70c723cec1a880bf042b2b7c5868b2f01e6036205fc089064a267c1f38387083a0d440548685017218e479d80f10a1a13fc22082df02760b64168813f042a08bc05f85a487cf02a4342835103210a162c783e6832302a45b1892101b22be2054c02f05b20b44142801b04ea064414282d905a2006c13a8351002a02a4585428585a202e407882df045e04fc017800909fe04f416c850705c60a1424f849b0b1e1b1c28d820f0a42066c00a86510c86246c46289c301322caa321ca83070d18fe31f86428d8f1c140174285850a13fc05c850d01e2124421e802f0a220b8c1d2832306760da47e482ff1342146a142c2d101e213fc14284ed074a15ac017851105c63f24347ca6d141d18fe31f83868ca322545508a8b02ee2a3a321c387027604fc501463f8c7e02b405588b28c7f0e1c09d813f1196029c4b045f986a22baa078c5f90c7e001c07845f985b2141c2a482d10036175c13a40f1805e17e429082d90a1a13fc28382d10c86264413a849f01e2068a321c63f005e17e428e82df0a420b8c0cd85111f9207342b6816d14f6069231fc0b905be0b44115802f0bf21474286850f05b2142c4da85f9005e147428682df0a1e146405c82d1045616c4206852105c6064c2888fc909fe141c285849d085e2f7c1c38141027e0bb434185d5064a0e4401a856f0eca229a06dc2ed005e04f40a0802d070e0b64168835104ea006c0d181a508d6069c0df863f01b626545ae463f870e265456040db85da02e416f82d104560e1c06d899514a9036e1768f510d22174c1c3813b027a04fc06d804306de0da41c885d5015a22a22fccbab146916ae4e68a9c828b00bc290851a805f00bc5e281450a22141c328838e8507029c7b9402f805e2f1206cc3871f2e182406c402f805e0a0c4b1838706d60da41a8846b09220e442d58b030bf22baa2d5c38705d616ac000872705a20b6416f82e3113e303458945ab92ae0fd229cc13b027a25a435c4283805e0a0c5b8813b027a09cc073428385d600bc29c8f510d220d441418b0b06e60e1c4c686f50e2604ec09e810b121603cc593893d164a163c3604283870e2c8457f80f301b3042c06c8283065902161c880848667106c391432d821622d2017c13b027a0ccc017825d01cd00be199802f065a04345fb432d86660cb4533846b180e1ae41b485ab070e1c8c20c83a5163516ae175877a805f00bc29cc96f15b500be196802f042e0bac4e2402f828204ec199832d05d60dcc26a800d06aa102c1c384ff027a14444e286450d9e07ec01780a71112242c01c809912d6067400a8973075e190c571402f828204ec006813d027e22b445e8875007223440ce801511aa05b402c802f000e2be429c88e489ab0e1c4bc8bad0a9e18fc09d813d080711ac074432d86660e1c19688e708062e4c205825d12f1102e09d813d01cd10162a78a74880700540068af7065a2ee45e6854f0666239c5d9839314ce11ac3a5432d86d611ac1b4833309260e941c38bbb07220cb2199c38709fe0b6428382d104ea006c235849f06d206941c881bf06662d845e682670d1e2bdc0068fd917250cce16882d904ea13fc283801b093e06940e682eb037e0da41c88bcb08060e1c579833316b9100e3b28386875b0fc4363432d91de2eca086c49314cd037e19282088153037c054850d05be0b6428882e3001206641a9820f16b1037e5d280b9169e0b7c171819301720b44115850d0a1e037c086832d0172143427f813b027a25a4285843c81bf))))) (q (q (q (ReplayFast.packedGroup 6 0x186c20a4559803601122a9ca1512be011229cc539064e1e3229cc6f91c3914d62a6854b121a3892288c0e9091203b2286c0c1080d141e2b782bd0ad51416206891905f10eb61f5846b075902de05b80ee85ef3e3c37982f70d19135628c849309aa0fba27fc4ff1bd210c477744ff885e10cc6ee44d58a32124c14183ec899f017401143bb89220fb21d7c4dd07760c1c18683c50a320ebc1f5847d01cd13360f28b5e854f133415385970c2a1c642dd409383ca024a158c2750562068215ec2bd09d9128e200830d080214641f6449f84e202e224dc2971565026604c88cf0136279204cc09f0132234a12cc25908d23e8a244c2b3025d114625d83cb017d11061e7802c881711a412c850481170f04045428985120ac405c440587fe02fa201c87f008a125c57443e78bb6235a1dec3c5017d0e866ac81791ac10e66103821f18a10e1e0bb8c4286a331cc33a8c708683087410f8d4a864336fc6e484171b850c761cf80be85d305d44d142c98d8639a215bcedf11c63c7a0efc2071b3d03ee1038da281ef0b2407d80f68117077c0454029856e00a2105c4dd09660ffc10580bf01b61ce205ac1650bbe02d2171cc7d040e313a16fc3eb0d120fba087c51d06120e0c08742d988e62812168c393080903e62298483017d006e00d80f8850f006c3c942838036133a116c01b0bb908ae00d89d6842b006c49f421380360d020edc01b03b5082e00d83a083eb006c4a541eb80360ef20ebc01b050d072e00d84a28337006c1cc41918036072a0c1c01b157905f600d8a76828b006c0c141418036298209fc01b15f504f600d8af48277006c56741198036082a08bc01b162900a600d8028821f006c384410d80361db207ec01b091103c600d832081cf006c0be40db8036162205fc01b05d102e600d82128153006c25982e913ae13742da85ad0646093429a850e810b006c04480851ed502261bc8368810b24fc1b6402f8c4a0a9c0eb402d809207aa00dc511027a04ec0a084ff0a1a0224042804f06de006c4b480fd08d602fc17680010e2600b41b080a9147900b60428089028204f4017802d009a04ec28884ff0a1a03f423580bf05da191436780e704ba06e45908bc1170102a6044813d0282021428884ff0a1a04ec07e846b017e0bb40008713009e0dbc2a68360803702a409e8141010a01340dc83870172036c10e801b162e081c5bd40db805e04f40a08085005a1a8432286cf01520e1c4c581fd0832097451c80be803700bc09e8141010a00b40fa801b002a03c205cc02f027a0504042802d009a1a8432286cf01520b7c0dc8fa7070e04ec09f86e503f6168450040a9805e04f40a08085005a1a8402681b9034e2c9434b8b8280370c3c27f808907ae02e4286843b070e106417686450d9e04ec09e813f003609cc05486df131607ec457809f164211cc598401b870e04ec00d899308d6250a042c507010a14441c581450112043409d813d180e100c06d40cf87260d7a042c089019e021408c80bf022e043c06d88a0821f046405f82ed011202141c3813b027a2b2c35c80e7021e097455a800d12f22b020a2c0bf023311ac08bca670111036e51b8386810b021406d808906aa1ae206dc089070e036c139896300362fbc2358723083202fa06dc0db017e11ac1b58bf681b7022409d813d0806036c1b483910baa0e1c20c8c0681b70e1c5f7841901510216044810d010a036c5fb810f8112299c23580bf027604f44b48a3e810b04ec00683870112299c23580bf05da04f4073825d021a02144bc8b98810b0224533846b017e0bb47a8870f027604f44b4800d01ce097426a8375010a28f41b140858276050404240db8112299c23580bf05da04ec09e8969021a2bfc587854f00021c4c1b08375161102fe05f80db17bd03c60a0813d146629ac0268b7f1636069c34b40db81b60224017813d0012103405c82df0276144417182d1002a03a4073822b021e066431f86510a4205547e4819d01720b7c1688015045600bc00482e3021e066431f86510a4203c418e856e821f147419d80f186460d9418440db811200bc004840d01720b7c09d813d05b20b4400a86b901d208ac107868f005e0b7c17181990c7e2d6432840c98a42055205fc089017e0434017813d028200b41c380f10012003c064870d0e46043c5668079022e02f406d4117870e050409f87a30dcd043e04480bf021a03c41c38723043a00545cd40f1817e022408680f0817f022429c80be81e31c8c5e840d98c8a1b3c46b40c98e462a7205fc4ff0a2202fc0648685075e00043c48bcf17d6153c3428089070e102c12e85e312f2184409c8b94819302a41c380b905be0b4409f800901b20bbc4e087d1085e2fec117822101910366054808901b2102c12e8bf700123d44387838701e22ac4374821d002a2eb2078c009070e153c1b1839101e225e400a8a8e81e30e1c05e86e9002a0e1c10e864315e610bc46040d98112102c12e838716420bbc4bc8015162d02fe05f800f070e2c6c05e8003152d02fe1c3800f0d0a00345ca821d0dcd02a605c850d09fe02fc21d800f01b202e427f850d017e10ec283849901521c340a0813f10f604ec46180090b260e1c16f82e30232045c02d805911e2236418d88e90ace15a447b88fb0c321e7447087670ab2149429388cd11f2066c2d1814481b3) (q (ReplayFast.packedGroup 6 0x3c33685b9093a0c8c27d84df0ad617d404281cb0a76385468e838f1daa3a14648810b07f61d3c72081750fe625944b385d107e900961d2836d0906123400981eb06d210f405f827f06de21fc00785b90012005419982390162103419183250426046458885e90a360444012841b04fa374c6de8977080e2422012c02504663742012c415004a34746888c3907be34ba20ace0918d2389c70a83df844616f2012c10b046632447428ecd017a05e43e18024822304441198ed2822304441ef823319290f7e17880bd04663b6c745825f82f20092088cc5f1be6263c6ec40b1874a0da41b68483091a004c0f5843d017e08e4199827f08d621fc00785b9001204443918cab1c5634cc0588dee8473097c20a41118222004c0f58ded074a27c41b640b182161aec058411186660e941b68483091a004c0f58369087a02fc13f836f10fe003c2dc811104fa00241758971044608e461c89bd18d108e605e822313aa177c33d81bf1e9e15bc17d873b0cd208e2088c333074a0db4241848d002607ac1b4843d017e09fc235887f001e16e4004801502220214744822307be385468e8c91021626f435dc0bd0f850f7e11183df0e3e3ecc4ea8c9282230e9400981eb06d20db4246843d08d62c44308811107be1c7c32a82210b3d044600a83a506da004c0f58369091a10f458886110b2604440d281bf1d4a119611186bb0e550cce1d2836d091a0da41998465064604646bf4465874a0db40f5840d08d6119235dc6bb0b3d11963918d9886670e941b68483091a004c0f58369087a02fc235801510fe003c2328873064610342148da51aae352417583331ada33bc11189bc90e7050c1798213162217a4342c5230a35119617983a506da120c1b4801303d6123421e838f017e002400a887f001e21cc18f846502960bcc3424873874a21fc1b4801303d60db4246843d05e6120c1c78323001202fc2148015001e1a160f28d3f1116359c6af8d5905921a1221ec509079a0f2c5f9843d064521c662a8c8501ae3182437c3a509be0db2042c33b0a3a0c2c1d2808489af135c1ca4831882e19c23ebc519153d1f4628c89bd01860fd2127c5191f1e1bcc2828316838f071c127479d87261d722e1c41708950f661ec835c8883146436d893112891026492892b05d610243678da3023b081c08e8f4688132e5c49543fd8d521ad420443d38dea1b021d4c45d0e1900c601883d2849f093c144404980920ff214bc29703c1033612880cc8623134418884470b8502461e78090806f00dc5b683a9176e074409581a1088201d23ccca911f911e5e17689b905da0754380831900be3d323c9cdb51bfe0fd4684478d8a3a1ca428489908b8b186c0af85c50b5d0ab610f82ac8163042c05e80b08f130e9c05f477b8a9e3d2a262c385060d0a6614c84c48edb05dc3b6467d8cfa235a3b8c54d13d51db67a4887c8e8f0bbc3a34767945a028a39cc21d0e711d9616e82d5037a1d2e15881a28e7b11f405f473b801e0c5222fc45f045517e61888447066112e625c8a688bbf02cc2ef816481531464054406d892a01b2165c249059510e60db85f88133026421c44b185de12c2375c0a5132d066e0da819a8bcf134437540f9891a03e21ddc58f077507160e28a12851f0a3c2f3445188be114219fc00d14c90b4e17782d283970cfc0e5473984423a2a38cc43b04291c3e00a817e89c3084427046f9878e15ca36bc429017d13860bf825a86430c842708e9508323a9a270c41b083a3a3a16dc6d705b50f064ba8e54876f0bc44bb8516874303f43a4412d877e0f041db8a4481cb138415980e502590e1e1c386f907411c3625a84db017d19a6334887710de017c4394709885e0c8a114c68f027f122c05f413d822e0de41be813f027a0db2112c229044a02e237dc49106cd13a641887b9079e024a1f7c58d07dd01ce274807309111b9e01a82510f3118ee0d381dc8c5b0bac193891f0c5a145a2fac4fb0dcd14fe10e85bc89cf0cec28e853f08c2283a260c2ed0c750aee0d185f509821ada036c273008a03bc03682bb09cd1be60ba817b1add1bb66a48dd707ee37b2375c31107660e52374c6251fa11b9e1d38b10870f312c1c38c408dbf341c0ba8c328d8f22e466142a18c4a0a844b689fe8bcf179c5a846c381e212340d6443b89f6142421d46b98a3e3e4a350c379017d1a7617889888d2f0bb428b408987360222347c3ef07da1a362168689880202fa1eac04f1a9e01421b1c3270a0a1bea189c32906ae0c4c1b1840d08d60be41f883e8826704d409983d48d0f05bc5ac431d87560c72342c41b13d21cf216cc54f07260b62058c6391f6602c2331c6630ee119d606b8c648ca30604112816c83cb06e40d08a15053e1a5403381e500a602542818fd2859708bc165820e8c8714247dc463f89c2269a30cc2ed07c9156e2c6842f0ab5170e2e186158e5a107a2fcc1b3167e02e22eec1e305ba0b3c0a045db85e218e22e9c4e3050d082e19d851d085e16341918a0f04160fba2ddc46113f116ae230814a8b4b11d4343420d86d20db442e84b50ad6044430f85ed0939037e1f880de832b065410688d68b4716341f683eb08fa109405f45a189260dfc1bc837d07fe02fc2cb84e90da9165e07780e9051a2b4a2c4c377154d00a612481a50052068a267c4cf02c1023e0f7808e882b) (ReplayFast.packedGroup 6 0x40a0b4c14102060f141e1830702820f0c047831f07c20daa0a0c0b3011e040c18f842908b2115c1b6848313be147424982090eca05040f18169032505060a081a1152a0b3c0de4483863e023c52b836c8853040c047842906f202c223fc7b9003a214a086c10d10b510a61b4808e8737108c21682c1082210b421182c107360c6c3468306882302241998366863f023c14dc2f101e21052149c69906fe277c1b580e70e320c1a081c08d075a023e047800f0231035617782ed0c6d023e08c800902320984218810301aa023c09ac2ef1a5a329466b810f00f21e8a087cde7194a02f46c940d584c20bbc17680d5085e3bb206ac10f01aa002408c40d584c20bbc17582ed1932323c211842d063e0a4c06a80bf070603aa06ac42d01aa1c3a087c2610032043c08c8423085a04d413e8293017e0e0c075870e852710042624135863e0462087c2ef05da3bb417582ef04c210b406a84311b9e3b240b7840d002a3a0c11189410d6a194c149410d803a1f0206ac33b021d02ce21482610852104417782eb0b1e108c218842d085e043405f839f016626741f68015026a373c741873901aa09742f6829b0c8d04d62068411085210c42178423085a043405f801501660e7c2c7851b05de0cdc00487050a422dac0bf8307079a15ac2b78611037e119409a8de288cb119443688570a56203a232c4651012149c40644658a5a14a442a413585de3c442328e9a81ab08c417782eb1b9e1ce47098bb70b8e346c08587f68167104421784310166005411840b388fe163c208851b021a0f8446d8611084610b405f839f085e10a417782eb081a02cc5b5852f0e0a00542b78ec91d0606fc23240b388fe0f842088423085a043405f842f0b1e10a420680d50bee0a6405940d588fe163c208851b021a0f8446d861d0c22108c21680bf073e10bc2188429081a097413680d5026a1c1429080090e8a0054270413585de0bac1f38ec881ab02e400d85870add02ce28d88db0c22172c1778f17073e0ec411083e705de167c422884910861f7c3b784cb0c5204d425480d50ca611ec22a80b288ff1044218842905de379a086c58f082210bc218842308520bbc175840d0a0611fc086868f097a3b246e785f10bee184412e83e6865b0bbc1968d2d08a3042c3fe87a700ba1fd2196cd531a060cb4633444d866e0c2a04cc1ab013110a61d68410883710d436b441585e20bb477b441185e20bb477b82ef05da07ac77643bd8582100437d83bd06110f4e24d8548875b0bc407843a585d60bc417680f11d690d4e1c78368865b02f433442e18a2a06ac0bb84f485830df4350429393aa35ea13ec2eb05de3b1a132c2ef194900f601e8cd684c30bbc01dc2f11e1100e613080390076206a130c7e5007a1f6212fc2ef05e2335465080791a5108e626d84e306cd08de25180be8427219c04e809b107e0a4c3f841db8166198c2ce411985de0bb477641118cca235a046c2ed05d63aea042c71307a501f621783ad00a90186242836c804b004c0788025074a0db41b483d708d60dbc00a8061142e294a030c061130a0092030c025074a03c413e8d48804b044407883d705e200941d2800f002a0da41b6808d0cda00241b7846b0b7213ec26384df064602142b9856b13be06fc2ba81e707f614dc13f807d00c2376c3c88dd480fb348c6878d1f0dbe1132030c1190e4609fc0df82f10822106c0ed825d0346298c0d3801b046e018474689fd1c95018603e810b00c101f67038e171bf605d42a584f480c30bc413082650002176c19687270cce04d45c38061095e01f403f86e905c218a44df41db87ea25e4703411998c6325c0858119083632542d9821704ce22c208cc721136217444d9411181e20bc41d2836d06d211ac2478485023204441c783cb0ce5044601280f1074a0db4247848506d204642358009002a0bc40ed8ddb1baa152c0da811104260c8c206864e822336f420a885d0221076e1d281db004a03c41b6848f090a0da408c8009002a0d4c11c842906460c941b6846b07ae0bc432083dd144e0bc4160825f19250b066c082c11af9097e17880bd04be3b6221ec6b5140d0d4e07883a506da0da4247846b05e2084c3394111935615ba042c3a5022202141b4835306fa046220acdbd18ae05e46e94119874a02240428119017e0c8c2148238822303c41eb8025074a0c8c3bb836d06d212d41c740f1874a0db41d2836906de01c407884db142103c600a807101e20444752427f8a3e266a088c01300e203c46f683a506d2009425a807101e2127413f83a506d2004c00786cf043a07f412e811086a7137c2fa427f972e01c211cc025074a08e41e6812e847f13e426d8353064508e601283a50ade15ac43782bc81e30e941b4836f01e2142411f827e8263263437a40f1874a0db42438369004a0ccc07883cd0e12141a038c3a500e204c411c808904fe0ce41efc36d0667121c39e427f874a0c8c211836d0e1a0da211cc0131bad04c603880131bd902c6386836c80e301c41d28369004a0e94058832307960db4243821308a2168c097c12f162102c601283a5085e10b4211836d0e1a0f342834071874a0db40388025074a12d4058848f1da202240428119017e2c441918429025f0af4276856f059e2172088c1a3034a073c097813081630e940388009096a005423580a5004a))) (q (ReplayFast.packedGroup 6 0x1e9408282e71555015e023802f05da0bac1d68c8d01ce064c08086d51c220bc41d883cd079e0dec0188cc900f21ec43da87a7035a111c19784d10216185438140478202064c02383cb0206011c1e58193020222ac36a802f05d60bb47088ebf00ae06a427c846704ce022c0018d19134e00146e6810b01561f0a02bc0470796064c08083df05d60bb4017819301ce04044558ebf0daa384402383cb06960db4133884d1d72079c147886910d606742ab8820808f0064073819302021b5417782eb05da034c03583df088a011c42f885107660cc43818715072e135c02b89a70ffd011e07381930202002417582ed005e22ac75f86d51c22011c2b282670116085c0028dcd04422e9c75e408b837e0bac1768647025d011e069806b03a2011a035c4f90351011e073819302021b5400c802f05d60bb40048e11011601ac03b80d311563afc0df85151a32024c02481d7008e3ae41b6844508d6035443087fd00c620743f3866b0aae03442f040d585de0bac06a84d105de0bc417688550ff60ed426b810b0b3501ae03589a681170bbc17582ed042604b410184d1072a1c5c38d860d024a076c42a808b00ae269c107421385de0bac3d887b501ab0ecc06a85e6841f0bbc17582ed025a080c268805b072a1fec06ac7170c1a17e2069c2eb05da00bc0738193001204044558ebf0daa38445da8bb100320bbc1d884fb079a0f3c2298cc91d72080c06984ef072a1c6c09280d5088e21543d8808b00ae016c4d387fa81ab21a43db80d50115034e17782eb05da034c42883310e061c541cb80d580ae269c01840d385de0bac17684d101aa0e542fe80f50e2e18340ed885901a61f8a101c2eb05e20bb442f884f10c21ed422383310e061c2c39681250116015c4d387fd0226042c20f41db876617e20d4c19307be0402081c34307bd04061d2802f85d60bc4038802e81e70ffc19940318f6e217c02d87fe805f0df41bc837f0326039c1b782ed082a1b54455802f02020db41fd8487066611141ff803104ba068c0d281a90206078c3f881db10ce119c0798209040620fa0f1c5a30579040e17681a90a2a189408187ef0fd217442568be91dfe388c66982130cba3d12081c2ed0352078c08185d10522083c432825101361f4a0d4cd8b04ce3542081c2ed03c61744432809f107900c61ff88ab0daa0bb4018881f0fb2205c158829101e62052018c3ff11561b540d4819d051609d416682cf05660abc10781bd04122d642338031017601d408141a983521f82101c7651f4d06a642582ed01e620dc148820f04a21f3404d8d8881e7027c6c4402f834e064c20a88ab0daa0de41bf82ed06da04ec0d183fb08d60ccc12e844507fe0ac413b828d05223344176802f1b0e387c72980f3040e1f72017c2eb05e20bb428a81a90356395c6fe8b7d1ab603cc7bf87ef0fd21f74348865b0bfa0fe410186cb0f0e183c0fe802f0bc5084e3f387eb076a134406a4193874e064a0bec2eb05da35e475e8ebf1992384408080f304ce05f459487e083270eb404683ad05da0bc407383650582064c77b41e399a603cc71141db84261f520d6c7bb0f62149c3de419387fe0fa20bec7eb0fe216543f6416980261444094414188ca151c75b40e785d60bc403880e7011904be0e68e8081cf0de41be802101ce05f41b6410d86fe165a015c02102fa00ac1be80e706d9040e1768ddf1c421144693402b8232008417e82ff011e0bbc19e802b073610c43a280b11e1e0bbc652817901e3005474f40b185de043c3e2402b8042116417782f1005610d41608f0880e705e401dc0151d3100ae010831b02fa0db40158021063602cc0d6812e8057008418d8459070a02fc2728b108043023c17782f10042115c25d80bf007600ac1bf81190d1a005420d84371e0a3a647858de1044601cc23282c7108e2104295880680e706d442e403b804212ec22b80bf09ca0c0c2e9821506de023c059840d00761a3400a80091806106c21b88eb0aea1cec2db836d05de0bc428a8f0d1e0e3a646508f0b1bc2088c0ed859d08fe04343b485cf0ab900ee015837f023100ae01084bb0606174c10a836d071500867d68021007608241b7802b002a01cc60f81ad078a0bbc1788e591e0e3c1474c8cd505c206ac2ba89d9037e15ba039c02b004202cc17782f1070a0c2c28c807307da3c22039c4db0932108c386402b82320086039803b06da0ccc22d83a909260dfc1be80b107360824047810102060bb401081a103ce11947288ccf03563be2010c2ed103a200c40f881910461f1c3ec83b3048a14b4010809b005502c60b48333045901ce7d6837f007608241b780b1011e0bc4176845b075a3bd40c98e4e8077082417882ed00e600ec0a080f11c9d050627182c108b605041bf836f011e0bc40b480f103270bc41768515199a3bcc0d584650aea237427a88190a5a208a0b4c45b011e070a0a0c2f105da03c477a403b85de00ec039c4e300e60a1c511409985de397a039c4e3017e108c08c84e3017e108c213845d08b60824047837f03860844081836505da068c0d0807303ce165c23281011df2333c6c280991ca1040e17688dd08ca3bea047c08f02060c7c0a084e302d2078c0c9837d06ca039c1e2c3ed050f1464143419382060c7c0a084e302d2078c047819308b2039c19984a283c7115c3444193860e) (q (ReplayFast.packedGroup 6 0xbc4175807105da007475a89e11c222db468c80110b4637340568ebc803f007417582ed05e201c475a89e116da08e4039808f05da0bac6468e111a320bc475a845908b6109c01681291b9a0c5408587fb0f4e007c3f94023804600bc0498415003a2db41b483af06d5026616782748127007417882ed1dee0ffc039408b803a2892039c36906d60e74199402f8232008e01183ad04c1008e01181bf005e01cc28c830107d60c6c2b74073837e00bc011804680bf0cdc01889e70a1e1634126830d0b6a08ac1f74047803a0cdc0188047080202fc1d5856e808f0074186403b818e0264058817b04c900be00e8309003a00c40178023037e1464183803b073e15ba01dc4010d1a0e8411482df064500c61ff8339060d00be044841106660e8c11b4023804600840df81a1034a07b446e83d109f60f1c2b983230e120ad405984ec8057002418a8013003a0bbc1e88fc9060e13ec28483c70b8e031c2b983230e1202cc0b384ed056a03bc1968de6804706fc010801d05de0bc41d68f05001e34a40098009002a0c546508e9902f206840d281ed11ba0f4427d83c701d612240bf8047101500863ac801d85de0bc4176851506de0074017802b1dd2008402f802306763dac50784bb006206fc0d083ab034e02fc23084e711d615d40b78f07071613d413f8e588063007417782f105da00ac7748023005e008450784bb002637840048ca11ed6017c1d580bf08c6139c6c68567017a1f22011c2ef003a0bc401582ed1dd20024015801d05de0bc4782802f0046022c018803b02fe0176290899a80b32b0c0cc403b85de0074178802b05da005477440318056007417782f105da3ba401d801d05de0bc4176802b1dd200bc6508073101a017c02e8d29036a025401880911cb2024c40189d9009606fc02c856f034a1fcc1d580e502d1024e0da802b003a0bbc1788f0700ba069c2ab805305322042048c5210e9d022e011805f036a3f22011c2ef003a0bc40158ca11e0a0174048825f0062008c0f8885c8063007417782f105da00ac0188ee8804700ac00e808b05de0bc41768ee9002a05bc015801d05de0bc41928ca100ba097c011863d0d6a0dbc66a8661034e108474c408b80ba0244015801d04be1eec17782f11e0a0bb4774802f002a1ec40d6852b0f5205fc12b85210412066409181e902b1017e010801d05de0bc4176802b1dd20f0c0454021803a0bbc17882ed00563ba4017805d011e00841c183cd079e300c0048f051942097c018c0730f5100ae01780930062017c1e5833b0056035202fc031005e017400e82ef00be023c217802107060f341e78c03001234b466b8b6b0201017e0188093005e007402f80d3002a0ffc07a80e682033c3c65280790359039e0098009018e039a07ac58d0e120f0c11440e785de3a7c78b821f002608c408787ca81ab017c1e582fd067204fc1f440d380be0fa41f5848b0a32113460880be804300bc015833b004102b608582211161024e00e82ef05da3bb40178093015a0f2c19d802a815b00740178093085e023c1778021079a300c5b584651e1d024e049801d005e0f0c1d5807f00be3f02049c323005e005400983cb05fa0ce403a801d05de017c1f583e91f82163426f8573037e3c5c00e82ef1bce3c6474f8e2504421932045c3cb064501fe25d840480eb03f4142406b801e3bb202fc4b509760fa202ec00f0061016e05e87c48063007408c402f803a09f2016c2eb05da050200ec01d0326039c08088ab0daa00bc17582ed005a00c40d28a95034209d402482af00ba20ac41787f5104e1eb4056805b00bd01760738193005e0074016803105d6040436a88ab034a2a5413a82af03420124176805d10be1ed43fe884300b202b402fc7351a310176017801d005a00c417581a100920bc4176804700e23462023c05f00ba1e9a018c02d003a064c0d280e506d900b600e8193005a01d40058030805b064c08088ab0daa00bc17582ed079e002c0078003001a384475f8c8d1b9a00b47408267043a07f43648f3902c61d6c0b781751d6e38f428f8154806300c40d2401d83a20072018c12b06d90076017819301ce040445582eb05da0eb475f86d51c22011c0df8d1900fe00741e5834f06da119c31f82670062022c3d1806b0c8e1ebc0b58e808117039c0c9804700fe00bc17583ad05da346408086d5003a0db431f80311c2222ac75f826707960d3c23380d3011601ae17582ed042e02ac02bc0bb1b9900760c98101003a121c1b6401d808e01fc0c981010daa269c00e81d700d5007602b819302021b544d3804700fe00bc17583ad05da346464684690126034c00e884f00b61fea069c7c300b61f3a03fc3cf0af9015e0c981010daa269c01782eb075a0bb468c804700ae15f40738193020200bc17583ad05da346436a89a700ae0f7c2228047191a22ac75f8e110062024c03f80d30ff6200400e87c308c60db423582671162085c2cc81e30b663af2069c2eb05e20bb4089805b0216107c42788630e6215ec19785250a4e079c4304093875a0bac01782ed03263ae40738d19006204044558ebf0daa38445da8bb105e21ec43da87a70766042c18885fd07f61efa035c0e7032600bc17583ad05da34640188047191a04044558ebf0daa38445da8bb1037e0bc466480790f621ed43d383b302160c4423680f509d2) (ReplayFast.packedGroup 6 0x93e2798d50849b011450a8297080508b611f8c5281f33eac0af850b08b603e41b58381045908a61148faa83eb085c48141f3823a09340ea897703da240c2258217081a057c73d408986fe02240f9800905ae02542c041f383ea00240f9424d823a009472a424586520bda11fc3290c0a28843ae4239881a066a11bcfab1e4108d67c783fc80d30dfc4ef806906d508ae45189f7012908a6278842b01f1088e10f812a842b056c1c3817b1b41084e0ea85c2842313943b5420f86520bdc1fe420982ea1d0419484ce83cf30546d041e3883a078a08ec1eb03ce0824107808f0d9e04746cc420f83aa023c22582c51205082610481ed1e4108260ea85c31b4a080e047877283cf00940f341f38a1214041bf8fd3114507c60cd8a5902bd079e0f381e11df501a603483d483cf079c0f981f10b163eac3828ebb09e2035c07c842b1bbd036e1bf89df06d6147406d830883e7079c0f8858b0e0a334477e8ebb0de224120f8c1ed1e0107be10e810683db023c4cc41e783d6009477b41e384460402038c303080201c20f0c08f080d076e60a8d5483af09ec16d40c7818e1d020d7c08f025106b630d81cd02721df41e3879883530cac3ce41999f1e1c4411a40bb844202ea0c9c41905a105fe2ea8755140905f604786ce82f73ce479d861b02c6058410b81bf02be1dd42b9416b84ba0b92063cf3b018d059e217858d00aa0fac1ff8167137505a6217803b80760faa0b3c4df0b5105560d380f4810f023c043414180020212016c42f0b1a015416f83eb13760024016401d803a27f209fc01d0fa1047600e811c826b00743b6412f803a1e4a096c01d07c9036600e80d8825700743724129803a2f6a092c01d07e9048e00e8934823300744ca4113803a25f2083c01d057d041600e8978820700743834101803a26f207ac01d1e8d03ae00e856081cf007452140e5803a18e206fc01d0c69035600e8f5081a700747cb40cf803a15fa066c01d1ebd032e00e8516818f007433f4001803a000205ec01d0d5d02ee00e8f58816700747b640b1837e1df2056c217015710cc0af407d865201f4518404f82f2013a054cc030196139c3a8409d882e1c8a04dc01d09a500fe32a803e81270dc4067409182ea251a01ac1f30069023e00e8644811b069c79c875f033d00fe4ad803e8103276c4d2407d849e1aa203ace25141a38ba02fc4170da1016629086fd0a42185c06f878a809f007431140478b1a23fa01fcf3b1e720c5c5eb8162807b00743bd403b8c36052c23085a880730c9c3ce4033843e08746f44031803a2902017cb8d01dd00ae2c683ed05060fba011c32b0d9a281a010c58d00f9007e7a5801d85d60bbc01f8ec7003a00fc08c401d811e007c00e8337073e1c2200ec08f003e1634217801d0062008402a80a907d50086047801f085e082c00e830d0612017c04b401f80260074047803100420c740118015005e007404780310eb213f4019803f003e0bbc015808d0072201441a88330a523c3a01cc02300660c8c015801d011e00c40078009018e0244266803f026900ae00e80230eb2023c0188323066e0c04007803f0012031c0158047099a00ec011800f064600740478033001200c43ac84fd018e0c0419b802b008e0844118825b003500ae01f801f003a0bbc18a83d103ce237433788290f5a00f44094023803a023c018803f006600240638021085a02fc19b839f01d6003c00a8759060e020427e80390b8e119418a85870056007402c8023020e2824028819d01dd008e01f801d05de013c0f0802319ad016601f801d0077160409a4021802a007404784010d16140c01f8033001200c402c84a30a2600842b38c0300ea004c01d803880eb004c0634021803a1a2c0478033001200c400f8021100a20b43ed8387013e026c41280cd0f91016600a801d011e10043458033001200c400f8013018e016401088050f9220b41c3809d0422209202cc08f0802140c27b801d006201643ac8075057a2c4202cc50309ee007405982bd0eb22c42019c01d00121d64387801d0eb203ac19b80930012148402c8013006600fc0078134812f16342d6845f07dd024e00e80090eb203ac2908337035e01660f78097002a0162047c03f04c1008e00e8022811b1de4075403f85360eb401f408b8b1a168c24383ec80e30d9c02dc39d0f1100fe00e836b06d200fc1e383330ace068446e808d0a3a0d140798304807f0074176808d022e00fc77e405784ce07ea01fc01d06d611f417682110782007441c883b0aaa0f4c41e403985de3a6c6c78e5b1946378c0ba805a805f0c3428c83ea804700e43d987a5007e1eaa00fc023003e09f2016c4fb047d007e011801d09420bac178807105da3ad400e89e1037e287c00f8e1116da34640038e8113f600146e6401f805a007c17882eb00e20bb40df8a1f005e3a0400882eb05da0bc4038801d1d6a27845b6836b05d60bb468c8e111b9a042c1788eb508d60f8c2dc80ad11621ffc75e8217015616c412c87c2805f0bac178807105da3ad4045801d13c206fc50f802d003e38445b68d1906d6069454a807308d6039413a846313f60abc02b402d803e0bc4175807105da007475a89e11c22022c5b68d19037e287c1b4836b09ba0e74235847d034a2a540728275059e0abc04a802d1d0227ec6e68a2f017628a41ea817c805b)))) (q (q (ReplayFast.packedGroup 6 0x2bf45808d1b00da34a40878cec805f01a401c8075005e020c08e873700821dcc6be8c450a9a278c046411d942a154c14f81a71d8635ec3588217043e3b242c585590c360aa2050c55300da3c12041c08300d200e403a8a15034e01b407a82071b3203d400e80a100f60f02050c00905c5020e034803900ea04d41038a1500da069c0a486a30d521a9c79c86491eae02841568f09040e28540d381490d521c9413985cb021e30345fe846b0105043e10383f7021e1aa4367887d029205cc0b8811c826b01a401c8075026a01b46c6413580d200e403a8a1504c6069c034803902921aa42e58b23163e24dc087c6f30e4a0bec17c83db021e0f7208ec1f903f6086c0eb402f805e01a401c8075040e03da087c4c9094a111c1dc847a81ef055450a407b87260204000879d0db61c4c17a83d8805f00bc034803900ea28540d386c701e900be034803900ea010401740439f263632020ca15034e0072017c0691b26313c034803900ea0394333800900820e4c1398045037e01940848a89005d010606f865f011e1ad400086f51af22c6458e8045142a0dcc0df81a70086010417d816102ca03d414084af00f605cc10d80f6816f162c30d8955033101b624a88fd04e602dc03640fb9f5634ea057c40d123213aa01cc0af0072097a057c10f00720474057858f011e03ec3828d1f0a9a1a5a087c039023a01a40878d2702ea04d4009808f0d521ad443e8ce50e3a33c209acd2702ea163c13b8013026a023c354887d19d20504679413599da0d6467e410f80720474034810f186a30b409a8c3b0d5a004c6174135986e163c13b8c33028230f2087c039023a043c13b800919d63494356800519f5043e01c810f1a3233a410381130e5d043e0578039023a03ee2c781411a7102be01c80691a59028e0e5870880fb0c743844039815e01f401c811d0b1e056c00080e5011e1c0479c86a901f60e4c0f686710da610341f583f101460e1c10a8163028e0cac10b815f073103ee0728f3901f605d4087871d026a36240098d48821f023c354858f0a3621f43c081411b4503ee0bb80e51e7203ec38e8135188e004c61f40fb8b1e32740b48cac815f01f401c806901f603940f980af02ea05ea07dc0e5011e3ce435480af02ea21f46c18d8f00261c746a240af994604d4624407d807204742c780690a4a02bc08783930db605fc206854d07d60fc40518f9301f6313403e892c821f039479c85cd00021c042928f931252082465240af80720474034800103c6034c2ec8eed002609dc0ae827d0216087408780ae82bb163c217855b0b560faa095c61b0df21df2068c64b0cca0ab2046c0091af100e6046811d0b1e01a40728f3904fe0a1418783930db605fc206854d07d60fc40f68283000a028c6ce80390e3a09646a040a3811e1aa4072866701a63d5c303820710fa028c09581fb01a20574032428381ca3ce400282831b421e6c6f9428581ca3ce400280091df61c7409a8d4285071c7409a8d4a82ef039479c821f128e04ac0bb81de84ff00040f1c5250e8e04fe2048f92811b0474034827f000a078c7d58de7043a04fc131825d0119078e13e81e31e2d09fe0048eec84fb35143108de8811b039404680f484f711ac09242778a3a3e4a132c10b114909667d589910c861e32113c01b126602e20ccc61b0b16020c2f984b70a9104ce0cc80ca823b096408e80691e1207543a38f1e81271534049411d84b201a408e8d2d08e2278a08ec2590f2a075407287010e2604cc08e839310621e7423a82650ee20c941ae836f05a60fc417a822702f605dc1838ed6844f101c793411d81ca01a408e822702f504763ca85cb023a101c788411d81ca1bfc5f8811c826701a412c80d30c120754389870101ca149413b86db072620c43ce847502660994209840f0ee20c941ae836f05a60ee41f882f5095609ec13e8bc30b9205ec2bd8175066909f6770827b8a3a0c1213bc0d30c0e075439387950d9e172c13b858b0e0a3b1c49b8d9304c61d9a13bcf1717ea04763ca876f0d9e1ad420b809d08de0472132c4751275096603482591e123bdc130c0090e6e0ff4654425f83c234da12cc06912ee09640f0826104be3c92130c9770ee6363a12cc9770a4a093c12c825f8a9a032a12cc9770d9e1ad420482ad04af3eac796424f92ee01a4114c7731b25089e0bb8f0e83e7023c35a8f0f1e2e05dc4a340919e02024464f411d843e251c7b088990b3e05c41504101843a0402034c1eb00d20474734407980f20cac0bc865901bd04760f58069023a07cc0448e2883e7093408e806903d638a2034c257011201a20edc419043a1e5a044c9630702125c43f829f04e62cdc022406980d207cc701406984ae076c03481f304ae076c044822713be0dfc1b5846b07223e441eb830f05260dfc1b5846b13be0e440f888ef1b5d089e12b81db06fe1364002845311460a7c7e9408980d2022471041db83b6083e001803683b707cc12b824f04be076c14f81b5122a386c07c821714b2066c05c840d044e1e5c6d541db930a36b41878005041e14e417b86a90d9e1e7c0ed420f800a083c114825884bf34041078c31130a001467f424f804a093a12dc3350c1a1a7a01bc00b006d096648a8c6e849f093c7084257849a095c0f989150002023c2258903081a085c0af8e3084af07cc12680251c41) (q (ReplayFast.packedGroup 6 0x37404f8056809f013c72440d986520d42061c6db01862812060c493005502be2b482ba814b08844464099837a02640d240a386d20db424782c081371c0438986f50625025e13384770259010602080211cd10106020802104c101f612e80a2809f0fdc6b34041804225c201dc3f71ab900ce04786a90d7d00860078020805b0dcc4f74021804a0084696804100fa00cc2908013004200ec6f48fab005900ee0208033002600842c9809b1bc600ec00a8dc1043e0024078804f18b10106019803b00fa008400a80411d4206bc74e403b80fa2934019c0210066004c6f34033814a00cc010803b012e3c5a01dc015015d00ce010830f012e00cc01d84ff01b2163400980f11b9e378c1f5800907e2030462c40d9812e039a01dc12301b100ce04b807d00420414010806d1c4a025c06c815b00fa0294085803b1f2608c476489391e2a00cc4bd8cd907120ddc4c041058076004c6f440f19bd6152c6f2409783da0362046c54b1d8901f6012807d0042397a03ec02500fa025c046801d005a039e0108f16811b01f400e8097005a026c03e80210119036601080f0812f009401080971cbd02a610b80a382fa07f204bc0130042025c00a80251b9e00840128dc1061e02a427f8de90b1a146c1f5800901460fc462c850d1bc502a601286211a89025e0108015004a048c74f407d80420094078405584ce0362021cdb3003a3702016c20b005a10bc2c6801300aa0fac240848b07fe024419b807c8077163c47f803a8083039c08c811280430104010810f003e15340098df50a9a00247c985210a3e368c7928edf0a7e32c2010c041008602a400981470042025c39b8104804316340098147085e00841f5815d00120dc41f880c118b90576009810f02b6008405783711be104d62a6854f1dc5010e021810e8253088c4a3811983fe1a1a082cddb02523752021c7370d9e1ad400f82ad027d010609a8013021e00740208cf71f26056c0218d0d014600ea021c01d15e22bb408c822301ce04140e9829d04f208f40214041821e04d400e8013008228346db404186aa01b403a815d0e9211ac092825d008206920aec40d020105561b889ee829315342a78e788183030406541478a9a153c6fb413f8a9a153c7984135803e047e2a6854f1e5d02be2c6851b014710bc004858d00aa0fac25980a31f6e0c742df85bb0b5a0ae42b1824a814701542c6842f07d612cc05140a98246043a04dc0a9141e026c2c180ae813702a42c1809a805b059c016411583fa1cdc367410f802a043a01dc42f0b1a00ea04bc42f012e11ac1f7409780021c4c2178a0506c20e441b787090d16045419b8096823b153c759410f941a3aba086c65f01bd03ee2a68eae81ef0ffc1de407187fe01c207ac58b0b8902fe11d82a6815f0ffc34640a18926043200ec1430039026e7b58759075601fc5074091817e12041f484bf0a21021e0348e5e805f05e4073401d83c2007401781df014101ae103808680871a4c0e0401d803a3014017401d808609dc01780430006007428e8fab011e1b3c35a806b055a081c04d8caa80d70ab46cd4043805e0244021806b040e028637780f480d714943c08f92808702440358069005e010c2c781410a4a04fa021c58f0086000c652404387fa010c37980ae8123007403480911d822834767409180d20074784802f003a023c00086b50d9e1c4c1568f1f1e4215341b8861b03a223b41af406b80d60244050858f1f2603dc04e8c9281ef14940a084088143024400e8ca9013b023c1fe409180123aec004802f00d6007477b858f03a206841e081a702923bf4355808480d701a4035802e803b01a403a801d049e11d428e809103aa02743a38256812300bc28e85a512ee0fc435a873f001e3eac048401d80d201d4050801d03aa169425887471dbe075437a87130e0211d44f189f506ad0076050806900ea00bc00e800f1d7500760e881a1034e0a8c00e8cb100123bf2050c069005e07445db81a104ba069c041c2630d35010e11a86d0808306fc08c4039811e1ad436782ad1dc900be034803900ea010407b802f13c6020c2a685531a6900be020802f0072010c28e80fa8087172c02140838aa634aa021c21f011e088c35a86cf040a251c0b28f6102e20a7413481c10c5e1b62020c0f7005e01a401c80750086020c050830f021e1b6c20688fd04b20102041c0f7005e0bcc034803900ea076c04183930f3a1cdc36d84470d6a104c0728667008a154c0df811e810701a401c807501ee010c0ed8045142a154c0df81a71bc61d340028ca2808701a401c8075005e03dc041851d0086047436d840d11fa3eac020c045008206fc6558119000a37ba08ec51d00d23eac7c98f0a8087087c02187370239010e10f851d0f0a087c3598f5703f2081c02140838a4a0bcc04181db026a0e4c3ce87370db6039435a840f0826199c3c1811f85d2059403280630436047c1df825a826b14747d58de9008200146534083811e020a08ec6b50f09043e39b80838d6a020a07bc10f01ee01a401c80750e6e1aa435a86cf010609cc50a8553016e079a087c02f01ee1474034803900ea1cdc35a8083021e00240208fab1965043e28e8fab1e0103de034803900ea098c07b408d8b2607ca041c21f0f0900be041802f1a4201a401c8075058601b46984083805e01a401c80750b96) (ReplayFast.packedGroup 6 0x1c603881eb00e202ec03880a51f5600ec0638e3501a6148c7d580e51e7202c420684330202010a063c071014a3eac36d8441081a07c408240b182be052c10b852f01620592052c01f00760294061ce6103da38d2052c54d013738dc048c1ed1ced01c601d801f014202440388e3b024608fc6dd8005190101c6037801f014200ac2358091018201c401d854b04ce38dc4fd8db7047e001463d40919c96152c72240718cae3802037ce7b03da013a02ac64b01b9013e01d8e388097051c078403b807603a4685403b8096039c07481cd067e013c01d8071061e01bc2c680110a36015403a8a89000e2a340d2826f013605ac0b98a91038a07a40c286430fae169c51586010121026e07980a50f3a396c049c00101b9015602780e701d201bc2c6851b0096073401d807100021c4c02a80dd0126038c0da8aaf034a05ac11286328127396c0ae8e7280df012c07481cd067e01bc0498a890022069412e826f023202e40c3816d042e045472f40938096039c07481cd007601d40008713034a097400880db07260574049406f81d2012c07381cd00e2004400381a504ba01bc04d879d014b0c3c06c409b813e035a037ce491c86026c638832b01110156725815d1c7d012e07380e9039a013c01d8071034a00440038aaf04ba012c13a8b3f14b2030c09c856d02da0e442998bab012601bc02a854b014a031c62940a5832a39ea02ace011cee01546db40939b7638141328e7e8097012c089406f9c9636c40378e49018200ac13d8dfa80df065402a83910daa37ea027c0e701d2013c052806f01263962037c0e701d2013c052803b0022001c087806f022236ca037c329083201bc72f411185b236ea06bce61011236ca027c11101ce03a40528071039a004400381a504ba013c6da8c770652022473580d702e232fc4808e6681af04bc23582410465022620e868111ad013e0088db9039a069412e8007151a2abc06b84190112013c701826f02d62a440e281e9030a05cc2d382170722151c0fe832513ba1b22027cc7f009e18c2088c0e701d202940088007024a04441164125800e08fc63b41118c0639c2061c2cd059e296430540a581d201c4723409b802236c2044c1110b8500ee07380e90076022406180d31f26163c00080a5002204b4235809b1b66049412e80b7039a067a052c001014a026e1c981410136001c63d40a581ca3ecc73080a5002236ca061c08901ce03a401d80c30a4a3e4c2c780711c7e05e4315412d8c36163c0b483ec818701c401d80e701d20224061858f00021c4c37a80dd1cb61b0473740dd8dea1c041b140c381ce03a405dc58f1c7e030c2a68e44811307ac01dc0bb01ce03a4038803b01123964720809380021c4c0498e668177039c07480710076022406e80bb01ae039c074807100760224008807b1b6502ee07380e900e200ec0448e3f00021c4c06e83930ee23912044c0bb025a05240448dfe8293001c0e6801118ee06946da860504ba090c092412d8112004470180d71b7102ee72081cd04262abc0d28e4904e2186c0e2816a807702ec03880e701d2000437a81490076396c03d8e64807700ec09641499c7e2834722412d8c26396201dc32700f600ec17c40f39c8631c40d48e3e817701c434281cd034a17ac2f7856d18521e6204ccfc917c501c600380e701d202ec0388099014204cc72f40e381ce03a40e6879503aa1b3c38980e304ce07f410b8aaf151a22dc0b640e3998a398c0ba8e7881430524731854b1cb9026605d80e7061e02641bf845313be0dac07983ae813302ec03880a1013101c605d80e701d2163c03887050b1e034c0e681ad0022069412e80db0186153473a40db9cc236cc33e80a4817705f406d80bb01c6039c07489d113c502ee0be80db01c6039c07481cd0022069412e80bb021e397c1c98163025a130403a8e7f02e239ca087cc8118ea064c62940bb882e1b6c7318e5d1b66152c05d40e381ce0c3c07140db82fa03a4073810f18ee036c72c87370d2e153473340db81ce03a44ef80db07221304732410f82fa059c07380e9061e29c40e6810f002201d40d2879502c609743678e6111ae36ca0b3c37f08a6258c26c816682fb039c3ca86cf039a2abc54681a5037a09742ee853d03f904ce0998519018505e62a680c2806b1514205803482ef000437a8409064e14143414175872619da07bc40109222a6410880f682e72abc0b88a8d17c62a440de4171839a2abc0da81a504de05ae112838d0171030e1c980c282d3175c25e88da811302241264099839a2a34557809882cf08ac2fd88a281d3039c3ca80e882c70e4c0ea87130b4a11d41f8835d0dee1e720b0ccaf06523b720aec393148d04b6239854f0e6e28143c38391039a04e40b581a481d31aa436781d881c70dfc4ef80e306d627841d780f307920f52071c37f13be001c074836b136e038c52840e986fe277c003836b136e13745bc404b93c2124c19f8a8d009603a208cc2dd045e0612089c493185227841c7833f098603a2050c9e1067e0282087c61b0b161c1400882590a361a6421d88db0e52190c67340719f26124403883ba820b0dcc1b88cc081cf039c00a8e5481cf00541018d8881bb29c403a40d380da07ac03a406180c20d4a04fc3270652328a02bc26708ee00044bb80d30e4e1b3c3048057170d01060208e5880af))) (q (q (ReplayFast.packedGroup 6 0x56c28f803b007206840df813b005500ee16a8291014500e626a81eb0561009e5aa81b905220a340a8802714d5004e0048025002600ec01c8cd100ea3bf201cc03b0012045c09d837d06de069c35b8cd10072100c0394039807633440098f030072025c7104039801200e400983d700cd00ee00480130072147c01e8059122a00ec7d58f2d010a3b9201dc009002600e401e805900761dfc03c403b802600e401e80090a3e0f5c28d80910b2200ec0c685c10a8215140ea8583064a1c0450d806080b3002466f8ccb122a0fdc1238ce10a962d1c67140579f1e07d201ec009002600e408b813b06de069c02b805d089200f46d6800518da02f401b8d0480af002400983d700b22d1c671806700ae32f201ec00907ae04ec08b837d0d6e01b201cc03d002601c477e803900eb021475d40398012045c09d837d06de069c35b803900e7017471040399dfa100c01c4071807a004c004807100e63c941528ede80e7004c01e807100e6022c0428009122a3b9403d86c5011e2d3407286cf0efa05ec04f807502de0542045c079010b0fdc48240799dce025c70c4073802600f4038800900c60edc0ea854b0dea3b9c3b08f2a80e3002408b836f0276069c02e8521122a01c40588e2f035e38ca038c0090276045c1be86b70892100c10780711e4a37d469c800500f232c2038c0711e56152c1db4071801211240d780a51bf201e40028cb4807b004c0048cd119ba00f41528cca807b337c48a8ce115b22b7466e8521022e04ec1b781a701163eac1608ce3088a152c34e80cb020e03ac3a9844f043608642fe85ff0abe104c2bb85788027004c01e8f1f0a3e007c2a58f2303da08da036c40300cd00f602386b903da3cb40d78f3280573bdc78e8ed11952091421e40138026336c77b8f1d1e3e00ac4878ed080573c7c004811702760df41b781a70d6e01747148403035e3c8a009c00903d6004c0158efd007306bc781402b8012050c01c802b007a07b4796403d86ee1fe40f68f28805703042c68bab005611ac036803d1c5d01b6049861904ce3caa01ec9270a6a18b201cccdd19be01c46714013801207ac004801300da01cc01c80090a42045c09d836f034e01740f6803c80e7124c4f086d50122165c5a68ad3024203b42b6825d037e0674323813b043e3b92036cbab0a423b7c0d78ee68027332c66f8521027a045c05c801319c632f42a5826701662eac670406780e604ec0db81170076026c0c685c103860b02032c0b70345018e4b1887f092e09cc057804480bb04347a2402d890e1542009c4930b420fa2004c02d00c601947848f1300ba3b1c1fb80671dda002478c854b002607bc6f340679e2625ec10e8de700da152c0338f1880db050c066862703fe0c9c09b89a8801306e40f284a7001200146ee4067800a079202ec05d00c700b403180651e12335c76383f7120a3c4a032c063005a007c2a68f1f056e020476f406380ce3c4c031852100c9019e2908a0b0a9a037408f402d80ce034c016802102863bb402e8ec71336024c09b4067805a3c4c01680671d8e335c0108eed06ee018c0368e2501be18143fc865f194a3c3c31d8f4480cf14840168f1300c6019603280b480c706bc78c402d805a034c0dc80d90042017406b829f03421a5403381bf00ee03540638f9d00c600041c98ebb010a3bf206bc05d0042035c75d8f031c42055477e403d975638c2016c0d9004200b45068efc805b036c016858f141a3e4c0bb8ede805b008401e80d71d763c0c0168e20807b00f467140db8a42036c50680dd80ca095a06dc02101b6037477e852113c601942a78bab1e6503762a6837513c61e3c78184791c41036e671802119a214842a78103026632ec0058cb6819b03347ab891c81b301b401080d9007a3c0a06cc06d01af047c4f140d38a32266a05cc5210171033e62b86ed05f5031e69c81411a41030e0028003009102ee186830b068e0b02024c18f03ba09541a481b10e7e012437340b98b1e03dc1dd405999a2336c02c8ce0816b3eac78b40b19f5638c2052cdf9001634f2051c2d70516226a04fc1ff029e0aaa046c135011a3b2a01dc01b0075013e09f804e812306dc135403b80760682043c09f064e153c0b0405580aa281a03dcfab1dc900c606786dd006101d60ce80b680df1df409588dc80cb039479c8128808301042a6854f1dfd013e78d854b1e290106775854b1de100ee0d281b304de02e2006c00d007500be685806f009e00bc7278025008100be01d8e39009e395403d80691cbe00bc03d806f0592000439383dd08d601a42d28075008a06fc13980e50cce03bc084806506b6007a017c07b00d2397c00f854d00f600bc28e8fab012100be00480131cde31ec0178db680f739f401e8e5f004a013c72a40718a9618b2027c06f1cd2013c038808700f6391a043c06f1cd200ec0518e3880e3021c03840a380021c040388069061e021c36d8831081a096473d409b89f20e9c051408b8c3e17d2038c071003d01ce2c8870480e339f42a58e7480df029404d807100de163428d80b1011614241bc807281630ffc1818072813701c4010803b013638d4061858d0a36007c050825901a604b42068433084a36cc07e821d021604ac0df80b4813701c4010803b013602c446f8258813702c42c78179013502c6050801e80e301c4052c0211ca9) (ReplayFast.packedGroup 6 0x3e4a003c00500120074022802f001e39345db825d0006396402a8e61043e105c06880531ec21c0472d86c900be24bc01f4005800e001400180090142273c00581bf040e0722005c007000a002405089cf034206940d38bf8800f00340e6801500822a3400d81a5002210e4308825d00960604328800707ce013a002c11d0009001e0e6800d032e05b40088a95044a012c20e804e800b3a842a58e9c800700140228003000e0474002c007000a3a7c004800b005e00140478228800f07340068a8d0022001c00d80130871006e0068a8d039a06940a282010271004e0c0865102da0b2c0ab400780060014008804b001a2a340e681a5028a097400a8041155e001c0cb8521029a02340b68087044a0224027400580260014399800c800b00c4001803b0036001401c401b800600c4009820f0036266c011401b800600c4009820f0d4a006c01e84d50042042c01381bb14c62a5414681bf009a039403b8880804f000c0188013041e006c01e84d50e9606e4011c02f040600b200dc003006200940118013007600a40dc899b004e0684002801b1b8e062c52481510cca027a01ccdcb0a963712014c039041e00a201cc003006200b66b8854b1aed0086707854b1c15004e01880210076000c0128023002600b42a58ea90ec600146e5402d9d461d8c0028dc480473a5c2a58e908043000c00bc00d032e2a340e68039034a13ec1d381450131004e0168031000600e40248013001600bc0188003005a00e400b40138062000c016803900760084107802300ba3a4474387a1064a0c9c755851f008e063c009405d800600b401c80310093152c75940238a42008c08b403b8006321c2a58c8a8073003454681cd034a05141f98b3f0872194427640318012002c017820313e600e400480308073000c6d34031801600a6101802e8017083c014800b006200e40918db28073083c5db86e1034e00a412e8082806300a437081a7176e0974107800d000638d45e389ca80532edc12e820f001a000c2a780451c7601ac4e54003805200340148003032e00c40c08025000e2a340e68a71002207ac0d2865102da09740a2821704920fcc5ac85ed041a0dac1c8836f007232ac64d898318b500e60fe86cf0cca1bcc0678c93149219d2018c19700cd00a6034800300722d540f58065176e018403181a3036e069400d81cf004a03fc644803b1592146c0148251006a00140938321087e017408b8379006201240c18b1080bb0d3451388f3143226b43a180a71b5100ee5aa80ff00c21464290806f02360d345138231064210fc3a18a190dd636a201cc00300c2018c03480710072148428f81eb007621c4641403b804a00ec136861b07e6067400d818b02a2092407a403980e2009403085cb1f5607ac1188321087e146c64485eb0bde00e40c4819d00ba0fcc56485250186094c128834d144e29744798a5f1432296c22a80be80e30184037c005191100d62f585e90bca00d2036ceaf0356331a015c02b1d4901a6001820f00060184012802f1ae61dcc3ca8e9280c30024034400380c2000c0048e9f001203ea030c003032e0184033c05d032101860018181039a05b40d2821700f90176136849e80b3016400b854d040635aa001c00d00063224001801d008a31d2001c00700ae0074001802e80b338dc2a68e3480af03ec74f4055803a00240178bb704e2074454a86e10b16186c3be806f0ae616141c881bd044e066c2e0840d0b5e015c18c404580aa0114004801d005e003c72a40458012015400e854d008a399c0f68123011e39dc6db80ad1205011602a801d001200bc2a686e103a22edc54a804504ba09c470184751efa39dc30d877d00de15cc2c28391037a08e4613405580aa153c00482031cf901562a78da680a71bfc35e4051833a03240e386e2807b3a8c2a58ea8807700247498009144e3a240048ead1d62110c7524035834a2b941b64031834a02bc1b6402b9d62084c7494017840635c2009c0350a8500260048025002d0026004802b1b1200246d181b9002606840df81a304ba002432382170062129c2a5803b000a353407c8340807700240dc81a1037e068c12e80310a9607946d340279336147c0dc81a3004e00ea009c009028600f41eb899b0a42004c6c882b70102241a01ec0d3037200240a180131b2e266c28f89070342129c6ce81bf1a8e01540028c4c802706e45aa81a104ba06fc0098005037206840df8b5504ba002401884a70a9a3512009c1b9001200c40f28012805700246c48017001200ac65c8d7f00a236642248d49000a368c01e8c4e80a300246bf8cb9002e368c01e8c4f03d6369c2a581ef000a352201ec1310b1100e60c481a103461d5c1448158805700240158d99089235240028cb90276069c08b836f189e02f401b8cf48057368c05c81af1b4d008e1bc807f0175005e0048d93141a368a009c54d122d002600480250012004c4cd81b90342050c00b8005004e006c0c581510046027c3328531094e2422011c0130372005c00480270342266c00d818b02a207fc5aa8039000a06fc12e81f71bd9005e0098009133606e45aa851f0276056c01d802b034206fc12e815b08a606d40e8801b012a014c00b80510d2a12e41b7838101c20db402d8391018a008c29886790cca054a011cebb1db2008c649402b8012004c0dc899b16aa)) (q (ReplayFast.packedGroup 3 0x23ac0e186c300b60db200bc13b036e148428d8035022e15c41bc8b1107e6060c0288ae4802b001c002800b00060c3c015806d0b161c140198eac80130014001801900110046002800700060094008823f1ad1004600980050022000c0128007047e3a3a009c00503d6002a008c9530009002e0028017000e3acc2a58eae801300dc22981b506fe025414a40078006027400480050006006401b802e800b0014005800f000e015a007c197039a2abc0d2822704ba0604054816c8017003402c8007800a056c004801d008a001c0058217043a087c02180ab1cc1002e00e8009005e2edc12e800303fa1b2479c875b026e) (ReplayFast.packedGroup 2 0x7c000800d001e002a000c003000a006401b800b000e00140318001004a3a4a000c013000e00440048e850022002c00380050002023c109844b0d9e3a2c206815f042e07f412e80648013002c0028009002a00bc09d8521022e06cc0db837d044e005c0c6815704a6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24969 : (runProg 6 (evenMask 217) (s24969,get4 s24969 0) p24969).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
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
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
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
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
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
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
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
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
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
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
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
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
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
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 44] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4267 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4283 := (m.poolC true [19, 38] [32] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 44] [32] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 44] [32] 0 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [28, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [28, 42] [32] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 44] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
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
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 12] [63] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 57] [15] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 57] [63] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 36] [63] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6197 := (m.poolC false [9, 34] [15] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6199 := (m.poolC false [9, 34] [63] 0 0 (by decide))
  have Z6201 := (m.poolC false [9, 36] [15] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 36] [63] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 53] [63] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 57] [15] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 57] [63] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 60] [15] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6605 := (m.poolC false [36, 51] [15] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6617 := (m.poolC false [36, 57] [15] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 58] [63] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [15] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h5 h9 h25 h50 h51 h57 h58 h67 h69 h74 h85 h89 h115 h117 h118 h119 h122
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u25 := posOk (f:=f) (i:=25) ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mpr h25)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u67 (R u65 Z19 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u55 := (R u119 Z2787 119)
  have u17 := (R u49 (R u25 (R u1 Z850 1) 25) 49)
  have good : Claims4 f s24969 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9) u17 17),Z4243,(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9) u17 17),(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9) u17 17)⟩,⟨(R u25 Z1309 25),Z5621,(R u25 Z1309 25),(R u25 Z1309 25)⟩,⟨Z2167,Z6626,Z2167,Z2167⟩,⟨(R Z3180 u58 58),(R Z7406 u118 118),(R Z3180 u58 58),(R Z3180 u58 58)⟩⟩,⟨⟨Z365,Z4763,Z365,Z365⟩,⟨(R u32 Z1531 32),(R Z5962 u74 74),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2328,Z6805,Z2328,Z2328⟩,⟨Z3428,Z7588,Z3428,Z3428⟩⟩,⟨⟨(R Z719 u74 74),Z5058,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨Z1752,Z6139,Z1752,Z1752⟩,⟨(R u112 Z2477 112),Z7072,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3651,(R (R Z7794 u58 58) u122 122),Z3651,Z3651⟩⟩,⟨⟨Z1017,Z5249,Z1017,Z1017⟩,⟨Z1959,Z6370,Z1959,Z1959⟩,⟨Z2866,(R Z7256 u74 74),Z2866,Z2866⟩,Z3866⟩⟩,⟨⟨⟨Z161,Z4347,Z161,Z161⟩,⟨(R u25 Z1376 25),Z5700,(R u25 Z1376 25),(R u25 Z1376 25)⟩,⟨Z2212,(R Z6682 u118 118),Z2212,Z2212⟩,⟨Z3260,(R (R Z7458 u58 58) u122 122),Z3260,Z3260⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z4900,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨(R u32 Z1576 32),Z6006,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2346,Z6856,Z2346,Z2346⟩,⟨Z3488,Z7611,Z3488,Z3488⟩⟩,⟨⟨Z748,Z5089,Z748,Z748⟩,⟨(R u67 Z1809 67),(R Z6202 u74 74),(R u67 Z1809 67),(R u67 Z1809 67)⟩,⟨(R u113 Z2558 113),(R (R Z7134 u58 58) u122 122),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3701,(R (R Z7830 u58 58) u122 122),Z3701,Z3701⟩⟩,⟨⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z5272,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨Z2010,(R Z6430 u118 118),Z2010,Z2010⟩,⟨Z3026,(R Z7281 u74 74),Z3026,Z3026⟩,Z3886⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z4475,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨(R u32 Z1426 32),Z5752,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2240,(R Z6750 u74 74),Z2240,Z2240⟩,⟨Z3323,Z7524,Z3323,Z3323⟩⟩,⟨⟨Z590,Z4931,Z590,Z590⟩,⟨(R u32 Z1627 32),Z6050,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2388 112),(R Z6954 u118 118),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3531,Z7741,Z3531,Z3531⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5147,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1852,Z6262,Z1852,Z1852⟩,⟨(R Z2676 u115 115),(R Z7178 u74 74),(R Z2676 u115 115),(R Z2676 u115 115)⟩,Z3762⟩,⟨⟨(R (R Z1172 u21 21) u55 55),Z5312,(R (R Z1172 u21 21) u55 55),(R (R Z1172 u21 21) u55 55)⟩,⟨(R u48 Z2050 48),Z6548,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3087,Z7324,Z3087,Z3087⟩,Z4047⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u5 5),Z4635,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨Z1476,Z5849,Z1476,Z1476⟩,⟨(R u112 Z2280 112),Z6780,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3373,Z7544,Z3373,Z3373⟩⟩,⟨⟨Z647,Z5001,Z647,Z647⟩,⟨(R u96 Z1654 96),Z6098,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2431 112),(R (R Z7034 u58 58) u122 122),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3616,(R Z7761 u118 118),Z3616,Z3616⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5202,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R Z1896 u5 5),Z6310,(R Z1896 u5 5),(R Z1896 u5 5)⟩,⟨(R Z2759 u50 50),(R Z7209 u74 74),(R Z2759 u50 50),(R Z2759 u50 50)⟩,Z3830⟩,⟨⟨(R u96 Z1229 96),Z5416,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2110,(R (R Z6591 u58 58) u122 122),Z2110,Z2110⟩,⟨(R Z3130 u57 57),Z7370,(R Z3130 u57 57),(R Z3130 u57 57)⟩,Z4147⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z118 65) 67),Z4275,(R u67 (R u65 Z118 65) 67),(R u67 (R u65 Z118 65) 67)⟩,⟨(R Z1333 u58 58),Z5658,(R Z1333 u58 58),(R Z1333 u58 58)⟩,⟨(R (R Z2187 u74 74) u122 122),(R (R Z6644 u58 58) u122 122),(R (R Z2187 u74 74) u122 122),(R (R Z2187 u74 74) u122 122)⟩,⟨(R (R Z3205 u118 118) u122 122),Z7416,(R (R Z3205 u118 118) u122 122),(R (R Z3205 u118 118) u122 122)⟩⟩,⟨⟨Z377,Z4775,Z377,Z377⟩,⟨(R u96 Z1546 96),Z5972,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2333,(R (R Z6815 u58 58) u122 122),Z2333,Z2333⟩,⟨Z3436,(R (R Z7594 u58 58) u122 122),Z3436,Z3436⟩⟩,⟨⟨Z724,Z5063,Z724,Z724⟩,⟨(R (R Z1761 u66 66) u97 97),(R Z6150 u118 118),(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,⟨(R u112 Z2481 112),Z7088,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3658,(R (R Z7800 u58 58) u122 122),Z3658,Z3658⟩⟩,⟨⟨Z1027,Z5257,Z1027,Z1027⟩,⟨(R Z1973 u118 118),(R (R Z6390 u58 58) u122 122),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R Z2892 u118 118),(R (R (R Z7262 u58 58) u74 74) u122 122),(R Z2892 u118 118),(R Z2892 u118 118)⟩,Z3872⟩⟩,⟨⟨⟨(R u67 Z174 67),Z4387,(R u67 Z174 67),(R u67 Z174 67)⟩,⟨Z1404,Z5706,Z1404,Z1404⟩,⟨Z2223,(R (R Z6708 u58 58) u122 122),Z2223,Z2223⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7471 u58 58) u122 122),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z519,Z4909,Z519,Z519⟩,⟨(R u32 Z1580 32),(R (R Z6018 u58 58) u122 122),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2352 48),(R (R Z6866 u58 58) u122 122),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3495,Z7617,Z3495,Z3495⟩⟩,⟨⟨Z772,Z5110,Z772,Z772⟩,⟨Z1822,(R (R Z6216 u74 74) u118 118),Z1822,Z1822⟩,⟨Z2646,Z7145,Z2646,Z2646⟩,⟨Z3708,(R (R Z7840 u58 58) u122 122),Z3708,Z3708⟩⟩,⟨⟨Z1111,Z5286,Z1111,Z1111⟩,⟨(R u119 Z2019 119),Z6442,(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨Z3035,Z7294,Z3035,Z3035⟩,Z3987⟩⟩,⟨⟨⟨Z289,Z4503,Z289,Z289⟩,⟨(R u96 Z1440 96),Z5776,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2248 48),(R Z6756 u74 74),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3327,Z7529,Z3327,Z3327⟩⟩,⟨⟨(R Z614 u74 74),Z4943,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u32 Z1642 32),Z6068,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2402 48),Z6992,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3555,Z7746,Z3555,Z3555⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5172,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1860,Z6272,Z1860,Z1860⟩,⟨Z2680,(R (R (R Z7185 u58 58) u74 74) u122 122),Z2680,Z2680⟩,Z3767⟩,⟨⟨(R u119 Z1181 119),Z5357,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨(R u112 Z2065 112),Z6562,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R Z3104 u122 122),Z7330,(R Z3104 u122 122),(R Z3104 u122 122)⟩,Z4067⟩⟩,⟨⟨⟨(R u67 Z333 67),Z4679,(R u67 Z333 67),(R u67 Z333 67)⟩,⟨(R Z1490 u21 21),Z5865,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨(R u112 Z2287 112),Z6786,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3385,(R (R Z7549 u58 58) u122 122),Z3385,Z3385⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z5016,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R u96 Z1658 96),Z6108,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2436 112),(R Z7043 u74 74),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3620,Z7769,Z3620,Z3620⟩⟩,⟨⟨(R u67 Z968 67),Z5211,(R u67 Z968 67),(R u67 Z968 67)⟩,⟨(R (R (R Z1920 u69 69) u97 97) u117 117),Z6322,(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R (R Z1920 u69 69) u97 97) u117 117)⟩,⟨(R u119 Z2833 119),(R Z7218 u74 74),(R u119 Z2833 119),(R u119 Z2833 119)⟩,Z3853⟩,⟨⟨(R u96 Z1238 96),Z5459,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R (R Z2131 u73 73) u97 97),Z6597,(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨Z3143,Z7375,Z3143,Z3143⟩,Z4163⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z4307,(R u67 (R u65 Z128 65) 67),(R u67 (R u65 Z128 65) 67)⟩,⟨(R (R (R Z1357 u74 74) u89 89) u122 122),Z5668,(R (R (R Z1357 u74 74) u89 89) u122 122),(R (R (R Z1357 u74 74) u89 89) u122 122)⟩,⟨Z2193,(R Z6656 u118 118),Z2193,Z2193⟩,⟨Z3211,Z7444,Z3211,Z3211⟩⟩,⟨⟨Z401,Z4789,Z401,Z401⟩,⟨(R u96 Z1556 96),Z5980,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2338,Z6841,Z2338,Z2338⟩,⟨Z3445,(R Z7600 u118 118),Z3445,Z3445⟩⟩,⟨⟨Z738,Z5068,Z738,Z738⟩,⟨Z1770,(R Z6172 u74 74),Z1770,Z1770⟩,⟨(R u112 Z2485 112),Z7100,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3668,Z7806,Z3668,Z3668⟩⟩,⟨⟨Z1036,Z5261,Z1036,Z1036⟩,⟨Z1977,Z6400,Z1977,Z1977⟩,⟨(R (R Z2942 u89 89) u122 122),(R (R Z7267 u74 74) u118 118),(R (R Z2942 u89 89) u122 122),(R (R Z2942 u89 89) u122 122)⟩,Z3877⟩⟩,⟨⟨⟨Z186,Z4403,Z186,Z186⟩,⟨(R Z1410 u89 89),Z5727,(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨Z2230,Z6733,Z2230,Z2230⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z7486 u58 58) u122 122),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4916,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u96 Z1600 96),Z6026,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2364 48),(R (R (R Z6875 u58 58) u118 118) u122 122),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3501,(R (R Z7630 u58 58) u122 122),Z3501,Z3501⟩⟩,⟨⟨Z777,Z5137,Z777,Z777⟩,⟨Z1840,(R Z6230 u74 74),Z1840,Z1840⟩,⟨Z2666,(R (R Z7155 u58 58) u122 122),Z2666,Z2666⟩,⟨Z3721,(R Z7848 u118 118),Z3721,Z3721⟩⟩,⟨⟨Z1121,Z5301,Z1121,Z1121⟩,⟨Z2030,Z6533,Z2030,Z2030⟩,⟨(R Z3049 u115 115),Z7310,(R Z3049 u115 115),(R Z3049 u115 115)⟩,Z4011⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4567,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R u96 Z1451 96),Z5813,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2259 48),(R Z6762 u74 74),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3335,Z7533,Z3335,Z3335⟩⟩,⟨⟨Z621,Z4957,Z621,Z621⟩,⟨(R u96 Z1646 96),Z6078,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2406 48),(R (R Z7006 u58 58) u122 122),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3561,(R (R Z7751 u58 58) u122 122),Z3561,Z3561⟩⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z5182,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨Z1869,(R (R Z6284 u58 58) u122 122),Z1869,Z1869⟩,⟨Z2736,(R Z7193 u74 74),Z2736,Z2736⟩,Z3774⟩,⟨⟨(R u119 (R u85 Z1190 85) 119),Z5368,(R u119 (R u85 Z1190 85) 119),(R u119 (R u85 Z1190 85) 119)⟩,⟨(R u112 Z2073 112),Z6574,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3109,Z7355,Z3109,Z3109⟩,Z4099⟩⟩,⟨⟨⟨(R u67 Z345 67),Z4735,(R u67 Z345 67),(R u67 Z345 67)⟩,⟨(R u85 Z1507 85),Z5872,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨Z2311,Z6796,Z2311,Z2311⟩,⟨Z3395,(R (R Z7554 u58 58) u122 122),Z3395,Z3395⟩⟩,⟨⟨Z671,Z5031,Z671,Z671⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6115,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u48 Z2458 48),(R Z7047 u74 74),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3637,Z7775,Z3637,Z3637⟩⟩,⟨⟨Z990,Z5224,Z990,Z990⟩,⟨Z1930,(R (R Z6338 u58 58) u122 122),Z1930,Z1930⟩,⟨(R u119 (R Z2837 u117 117) 119),(R (R Z7222 u74 74) u118 118),(R u119 (R Z2837 u117 117) 119),(R u119 (R Z2837 u117 117) 119)⟩,Z3857⟩,⟨⟨(R u96 Z1245 96),Z5524,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2136,Z6605,Z2136,Z2136⟩,⟨(R Z3152 u117 117),(R Z7383 u118 118),(R Z3152 u117 117),(R Z3152 u117 117)⟩,Z4187⟩⟩⟩,⟨⟨⟨⟨Z141,Z4331,Z141,Z141⟩,⟨(R u25 Z1362 25),Z5687,(R u25 Z1362 25),(R u25 Z1362 25)⟩,⟨Z2204,Z6670,Z2204,Z2204⟩,⟨(R Z3236 u55 55),(R (R Z7450 u58 58) u122 122),(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨Z471,Z4848,Z471,Z471⟩,⟨(R u96 Z1561 96),Z5996,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2342,Z6848,Z2342,Z2342⟩,⟨Z3454,Z7605,Z3454,Z3454⟩⟩,⟨⟨Z742,Z5072,Z742,Z742⟩,⟨(R (R Z1791 u3 3) u51 51),(R Z6197 u74 74),(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨(R u113 Z2508 113),Z7128,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3684,(R (R Z7816 u58 58) u122 122),Z3684,Z3684⟩⟩,⟨⟨Z1040,Z5265,Z1040,Z1040⟩,⟨(R Z2002 u55 55),Z6418,(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨Z3009,(R (R (R Z7275 u58 58) u74 74) u122 122),Z3009,Z3009⟩,Z3881⟩⟩,⟨⟨⟨Z261,Z4435,Z261,Z261⟩,⟨(R u32 Z1419 32),Z5744,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2236,Z6741,Z2236,Z2236⟩,⟨Z3319,(R (R Z7498 u58 58) u122 122),Z3319,Z3319⟩⟩,⟨⟨(R u67 Z558 67),Z4926,(R u67 Z558 67),(R u67 Z558 67)⟩,⟨(R u96 Z1605 96),(R Z6036 u74 74),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2378 112),(R (R (R Z6914 u58 58) u74 74) u122 122),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3510,(R Z7736 u118 118),Z3510,Z3510⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5143,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1846,Z6242,Z1846,Z1846⟩,⟨Z2672,(R (R (R Z7164 u58 58) u118 118) u122 122),Z2672,Z2672⟩,Z3758⟩,⟨⟨(R u85 Z1127 85),Z5305,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u48 Z2041 48),Z6538,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R Z3075 u58 58),(R (R Z7317 u58 58) u122 122),(R Z3075 u58 58),(R Z3075 u58 58)⟩,Z4031⟩⟩,⟨⟨⟨Z308,Z4583,Z308,Z308⟩,⟨(R u96 Z1458 96),Z5837,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2273 112),Z6771,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3351,Z7539,Z3351,Z3351⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z4974,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u96 Z1650 96),(R (R Z6089 u58 58) u122 122),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2411 48),Z7014,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3594,(R (R Z7756 u58 58) u122 122),Z3594,Z3594⟩⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z5186,(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨Z1879,Z6292,Z1879,Z1879⟩,⟨Z2750,(R Z7202 u74 74),Z2750,Z2750⟩,Z3823⟩,⟨⟨(R u32 Z1216 32),Z5389,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2084,(R Z6582 u118 118),Z2084,Z2084⟩,⟨Z3119,Z7360,Z3119,Z3119⟩,Z4131⟩⟩,⟨⟨⟨Z354,Z4745,Z354,Z354⟩,⟨(R u32 Z1520 32),Z5954,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2315,Z6800,Z2315,Z2315⟩,⟨Z3418,(R Z7560 u118 118),Z3418,Z3418⟩⟩,⟨⟨Z695,Z5048,Z695,Z695⟩,⟨(R (R Z1736 u2 2) u50 50),Z6134,(R (R Z1736 u2 2) u50 50),(R (R Z1736 u2 2) u50 50)⟩,⟨(R u112 Z2473 112),Z7058,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3644,(R Z7782 u118 118),Z3644,Z3644⟩⟩,⟨⟨Z999,Z5241,Z999,Z999⟩,⟨Z1951,Z6348,Z1951,Z1951⟩,⟨Z2853,(R Z7248 u74 74),Z2853,Z2853⟩,Z3861⟩,⟨⟨(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57),Z5583,(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57)⟩,⟨(R Z2157 u58 58),(R (R Z6620 u58 58) u122 122),(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨(R Z3157 u117 117),(R (R Z7396 u58 58) u122 122),(R Z3157 u117 117),(R Z3157 u117 117)⟩,Z4211⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),Z4255,(R u67 (R u65 Z115 65) 67),(R u67 (R u65 Z115 65) 67)⟩,⟨(R u25 Z1310 25),Z5624,(R u25 Z1310 25),(R u25 Z1310 25)⟩,⟨(R Z2183 u122 122),Z6632,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R Z3181 u58 58),(R (R Z7408 u58 58) u122 122),(R Z3181 u58 58),(R Z3181 u58 58)⟩⟩,⟨⟨Z372,Z4768,Z372,Z372⟩,⟨(R u32 Z1532 32),(R Z5964 u74 74),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2329,Z6808,Z2329,Z2329⟩,⟨Z3430,Z7589,Z3430,Z3430⟩⟩,⟨⟨(R Z720 u74 74),Z5059,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1755,Z6142,Z1755,Z1755⟩,⟨(R u112 Z2478 112),Z7074,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3652,(R (R Z7795 u58 58) u122 122),Z3652,Z3652⟩⟩,⟨⟨Z1019,Z5250,Z1019,Z1019⟩,⟨Z1963,Z6374,Z1963,Z1963⟩,⟨(R u119 Z2872 119),(R Z7257 u74 74),(R u119 Z2872 119),(R u119 Z2872 119)⟩,Z3868⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z4359,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨Z1380,Z5702,Z1380,Z1380⟩,⟨Z2217,(R Z6684 u118 118),Z2217,Z2217⟩,⟨Z3264,Z7460,Z3264,Z3264⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4903,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u32 Z1577 32),Z6008,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2347,Z6857,Z2347,Z2347⟩,⟨Z3489,(R Z7613 u118 118),Z3489,Z3489⟩⟩,⟨⟨Z749,Z5095,Z749,Z749⟩,⟨(R (R Z1812 u97 97) u115 115),(R Z6203 u74 74),(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨(R (R Z2574 u118 118) u122 122),Z7136,(R (R Z2574 u118 118) u122 122),(R (R Z2574 u118 118) u122 122)⟩,⟨Z3703,(R (R Z7831 u58 58) u122 122),Z3703,Z3703⟩⟩,⟨⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z5277,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨Z2014,(R Z6432 u118 118),Z2014,Z2014⟩,⟨Z3028,(R (R (R (R Z7284 u58 58) u74 74) u118 118) u122 122),Z3028,Z3028⟩,Z3975⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z4483,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨(R u32 Z1430 32),Z5760,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2241,(R Z6751 u74 74),Z2241,Z2241⟩,⟨Z3324,Z7525,Z3324,Z3324⟩⟩,⟨⟨Z591,Z4932,Z591,Z591⟩,⟨(R u32 Z1628 32),Z6052,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2389 112),(R (R Z6956 u58 58) u122 122),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3540,Z7742,Z3540,Z3540⟩⟩,⟨⟨Z883,Z5152,Z883,Z883⟩,⟨Z1853,Z6266,Z1853,Z1853⟩,⟨(R Z2677 u115 115),(R Z7179 u74 74),(R Z2677 u115 115),(R Z2677 u115 115)⟩,Z3763⟩,⟨⟨(R Z1173 u55 55),Z5340,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨(R u112 Z2058 112),(R Z6551 u118 118),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R Z3099 u122 122),Z7325,(R Z3099 u122 122),(R Z3099 u122 122)⟩,Z4055⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z4639,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R u25 Z1478 25),Z5857,(R u25 Z1478 25),(R u25 Z1478 25)⟩,⟨(R u112 Z2281 112),Z6783,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3375,Z7545,Z3375,Z3375⟩⟩,⟨⟨Z654,Z5007,Z654,Z654⟩,⟨(R u96 Z1655 96),(R Z6102 u74 74),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2432 112),(R (R Z7035 u58 58) u122 122),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3617,(R Z7762 u118 118),Z3617,Z3617⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5203,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R Z1897 u5 5),Z6314,(R Z1897 u5 5),(R Z1897 u5 5)⟩,⟨(R u119 Z2821 119),(R (R Z7210 u74 74) u118 118),(R u119 Z2821 119),(R u119 Z2821 119)⟩,Z3831⟩,⟨⟨(R u96 Z1232 96),Z5417,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2115,(R (R Z6592 u58 58) u122 122),Z2115,Z2115⟩,⟨(R Z3131 u57 57),Z7371,(R Z3131 u57 57),(R Z3131 u57 57)⟩,Z4151⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z4283,(R u67 (R u65 Z125 65) 67),(R u67 (R u65 Z125 65) 67)⟩,⟨(R (R Z1354 u74 74) u89 89),Z5660,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨(R (R Z2188 u74 74) u122 122),Z6648,(R (R Z2188 u74 74) u122 122),(R (R Z2188 u74 74) u122 122)⟩,⟨(R Z3207 u122 122),(R Z7418 u118 118),(R Z3207 u122 122),(R Z3207 u122 122)⟩⟩,⟨⟨Z378,Z4778,Z378,Z378⟩,⟨(R u96 Z1547 96),Z5974,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2334,Z6817,Z2334,Z2334⟩,⟨Z3437,Z7595,Z3437,Z3437⟩⟩,⟨⟨Z735,Z5064,Z735,Z735⟩,⟨(R (R Z1762 u66 66) u97 97),(R (R Z6158 u58 58) u122 122),(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,⟨(R u112 Z2482 112),(R (R Z7092 u58 58) u122 122),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3660,Z7801,Z3660,Z3660⟩⟩,⟨⟨Z1029,Z5258,Z1029,Z1029⟩,⟨(R Z1974 u118 118),(R (R Z6392 u58 58) u122 122),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u113 Z2930 113),(R Z7264 u74 74),(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z3874⟩⟩,⟨⟨⟨(R u67 Z175 67),Z4391,(R u67 Z175 67),(R u67 Z175 67)⟩,⟨(R Z1407 u89 89),Z5707,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨Z2225,Z6712,Z2225,Z2225⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7472,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z522,Z4910,Z522,Z522⟩,⟨(R u32 Z1581 32),(R (R Z6020 u58 58) u122 122),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2359 48),Z6867,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3496,(R Z7618 u118 118),Z3496,Z3496⟩⟩,⟨⟨Z773,Z5122,Z773,Z773⟩,⟨Z1828,(R (R (R Z6222 u58 58) u74 74) u122 122),Z1828,Z1828⟩,⟨Z2647,Z7146,Z2647,Z2647⟩,⟨Z3710,(R (R Z7841 u58 58) u122 122),Z3710,Z3710⟩⟩,⟨⟨Z1114,Z5287,Z1114,Z1114⟩,⟨(R u119 Z2020 119),Z6444,(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨Z3044,Z7297,Z3044,Z3044⟩,Z3991⟩⟩,⟨⟨⟨Z293,Z4527,Z293,Z293⟩,⟨(R u96 Z1444 96),Z5785,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2249 48),(R Z6758 u74 74),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3328,Z7530,Z3328,Z3328⟩⟩,⟨⟨Z616,Z4946,Z616,Z616⟩,⟨(R u96 Z1643 96),Z6070,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2403 48),(R (R Z6998 u58 58) u122 122),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3557,Z7747,Z3557,Z3557⟩⟩,⟨⟨Z920,Z5173,Z920,Z920⟩,⟨Z1864,(R Z6274 u118 118),Z1864,Z1864⟩,⟨(R u49 Z2686 49),(R Z7186 u74 74),(R u49 Z2686 49),(R u49 Z2686 49)⟩,Z3769⟩,⟨⟨(R u85 Z1185 85),Z5359,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨(R u112 Z2067 112),Z6564,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3105,Z7331,Z3105,Z3105⟩,Z4075⟩⟩,⟨⟨⟨Z334,Z4687,Z334,Z334⟩,⟨(R u85 Z1500 85),Z5868,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨Z2295,Z6787,Z2295,Z2295⟩,⟨Z3386,Z7550,Z3386,Z3386⟩⟩,⟨⟨(R Z668 u69 69),Z5025,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6110,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u112 Z2437 112),(R Z7044 u74 74),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3632,(R Z7771 u118 118),Z3632,Z3632⟩⟩,⟨⟨(R u67 Z979 67),Z5213,(R u67 Z979 67),(R u67 Z979 67)⟩,⟨(R (R (R Z1922 u69 69) u97 97) u117 117),Z6324,(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R (R Z1922 u69 69) u97 97) u117 117)⟩,⟨(R u119 (R (R Z2834 u115 115) u117 117) 119),(R Z7219 u74 74),(R u119 (R (R Z2834 u115 115) u117 117) 119),(R u119 (R (R Z2834 u115 115) u117 117) 119)⟩,Z3854⟩,⟨⟨(R u96 Z1241 96),Z5480,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R (R Z2133 u73 73) u97 97),Z6598,(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,⟨Z3144,Z7376,Z3144,Z3144⟩,Z4167⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z129 65) 67),Z4315,(R u67 (R u65 Z129 65) 67),(R u67 (R u65 Z129 65) 67)⟩,⟨(R (R (R Z1358 u74 74) u89 89) u122 122),Z5669,(R (R (R Z1358 u74 74) u89 89) u122 122),(R (R (R Z1358 u74 74) u89 89) u122 122)⟩,⟨Z2200,(R (R Z6662 u58 58) u122 122),Z2200,Z2200⟩,⟨(R Z3233 u55 55),Z7445,(R Z3233 u55 55),(R Z3233 u55 55)⟩⟩,⟨⟨Z403,Z4790,Z403,Z403⟩,⟨(R u96 Z1557 96),Z5990,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2339,(R (R Z6845 u58 58) u122 122),Z2339,Z2339⟩,⟨Z3446,(R (R Z7602 u58 58) u122 122),Z3446,Z3446⟩⟩,⟨⟨Z739,Z5069,Z739,Z739⟩,⟨(R Z1787 u3 3),(R Z6174 u74 74),(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨(R u112 Z2487 112),(R Z7102 u118 118),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3670,(R (R (R Z7809 u58 58) u118 118) u122 122),Z3670,Z3670⟩⟩,⟨⟨Z1037,Z5262,Z1037,Z1037⟩,⟨Z1990,Z6410,Z1990,Z1990⟩,⟨Z2999,(R (R (R Z7269 u58 58) u74 74) u122 122),Z2999,Z2999⟩,Z3878⟩⟩,⟨⟨⟨Z187,Z4407,Z187,Z187⟩,⟨Z1411,Z5732,Z1411,Z1411⟩,⟨Z2231,Z6738,Z2231,Z2231⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z7487 u58 58) u122 122),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4921,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u96 Z1601 96),Z6028,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2375 112),(R (R Z6881 u58 58) u122 122),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3503,(R (R Z7631 u58 58) u122 122),Z3503,Z3503⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5138,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1843,Z6234,Z1843,Z1843⟩,⟨Z2667,Z7156,Z2667,Z2667⟩,⟨Z3724,(R (R Z7852 u58 58) u122 122),Z3724,Z3724⟩⟩,⟨⟨(R u85 Z1122 85),Z5302,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u48 Z2035 48),Z6534,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R Z3050 u115 115),Z7312,(R Z3050 u115 115),(R Z3050 u115 115)⟩,Z4015⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4571,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R u96 Z1452 96),Z5815,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2260 48),Z6765,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3337,(R Z7534 u118 118),Z3337,Z3337⟩⟩,⟨⟨Z622,Z4959,Z622,Z622⟩,⟨(R u96 Z1647 96),Z6080,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2407 48),Z7008,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3564,Z7752,Z3564,Z3564⟩⟩,⟨⟨(R Z931 u81 81),Z5183,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1870,Z6286,Z1870,Z1870⟩,⟨Z2743,(R Z7194 u74 74),Z2743,Z2743⟩,Z3810⟩,⟨⟨(R u32 Z1206 32),Z5373,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u112 Z2074 112),Z6576,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3113,Z7356,Z3113,Z3113⟩,Z4115⟩⟩,⟨⟨⟨Z346,Z4737,Z346,Z346⟩,⟨(R u85 Z1512 85),Z5883,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨Z2312,Z6797,Z2312,Z2312⟩,⟨Z3397,Z7556,Z3397,Z3397⟩⟩,⟨⟨Z676,Z5036,Z676,Z676⟩,⟨Z1712,Z6118,Z1712,Z1712⟩,⟨(R u48 Z2466 48),(R (R Z7048 u74 74) u118 118),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3639,Z7776,Z3639,Z3639⟩⟩,⟨⟨Z991,Z5226,Z991,Z991⟩,⟨Z1931,Z6342,Z1931,Z1931⟩,⟨(R u119 (R (R Z2839 u115 115) u117 117) 119),(R (R (R Z7224 u58 58) u74 74) u122 122),(R u119 (R (R Z2839 u115 115) u117 117) 119),(R u119 (R (R Z2839 u115 115) u117 117) 119)⟩,Z3858⟩,⟨⟨(R u96 Z1247 96),Z5537,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2138,Z6608,Z2138,Z2138⟩,⟨(R Z3153 u117 117),Z7386,(R Z3153 u117 117),(R Z3153 u117 117)⟩,Z4191⟩⟩⟩,⟨⟨⟨⟨Z158,Z4335,Z158,Z158⟩,⟨(R u25 Z1371 25),Z5692,(R u25 Z1371 25),(R u25 Z1371 25)⟩,⟨Z2205,Z6672,Z2205,Z2205⟩,⟨(R u119 Z3248 119),Z7451,(R u119 Z3248 119),(R u119 Z3248 119)⟩⟩,⟨⟨Z472,Z4854,Z472,Z472⟩,⟨(R u32 Z1573 32),Z5998,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2343,Z6849,Z2343,Z2343⟩,⟨Z3456,Z7606,Z3456,Z3456⟩⟩,⟨⟨Z743,Z5076,Z743,Z743⟩,⟨Z1796,(R Z6198 u74 74),Z1796,Z1796⟩,⟨(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115) u117 117),Z7129,(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115) u117 117),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115) u117 117)⟩,⟨Z3688,Z7817,Z3688,Z3688⟩⟩,⟨⟨Z1041,Z5266,Z1041,Z1041⟩,⟨Z2004,Z6422,Z2004,Z2004⟩,⟨Z3018,(R Z7276 u74 74),Z3018,Z3018⟩,Z3883⟩⟩,⟨⟨⟨Z262,Z4455,Z262,Z262⟩,⟨(R u32 Z1420 32),Z5745,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2237,Z6742,Z2237,Z2237⟩,⟨Z3320,Z7500,Z3320,Z3320⟩⟩,⟨⟨(R Z561 u73 73),Z4927,(R Z561 u73 73),(R Z561 u73 73)⟩,⟨(R u96 Z1606 96),Z6038,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2385 112),(R (R Z6929 u58 58) u122 122),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3512,(R (R Z7738 u58 58) u122 122),Z3512,Z3512⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5144,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1847,Z6244,Z1847,Z1847⟩,⟨Z2673,(R (R Z7170 u58 58) u122 122),Z2673,Z2673⟩,Z3759⟩,⟨⟨(R u85 Z1129 85),Z5306,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u48 Z2045 48),Z6542,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3077,Z7319,Z3077,Z3077⟩,Z4035⟩⟩,⟨⟨⟨Z309,Z4587,Z309,Z309⟩,⟨Z1463,Z5838,Z1463,Z1463⟩,⟨(R u112 Z2274 112),Z6772,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3352,Z7540,Z3352,Z3352⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z4979,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R u96 Z1651 96),(R (R Z6090 u58 58) u122 122),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2428 112),(R (R Z7019 u58 58) u122 122),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3613,Z7757,Z3613,Z3613⟩⟩,⟨⟨Z936,Z5189,Z936,Z936⟩,⟨Z1885,Z6294,Z1885,Z1885⟩,⟨Z2754,(R Z7206 u74 74),Z2754,Z2754⟩,Z3827⟩,⟨⟨(R u32 Z1218 32),Z5404,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R (R Z2107 u9 9) u57 57),(R Z6584 u118 118),(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨Z3120,Z7361,Z3120,Z3120⟩,Z4135⟩⟩,⟨⟨⟨Z356,Z4746,Z356,Z356⟩,⟨(R u32 Z1521 32),Z5956,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2319,(R Z6801 u118 118),Z2319,Z2319⟩,⟨Z3422,(R (R Z7564 u58 58) u122 122),Z3422,Z3422⟩⟩,⟨⟨Z697,Z5050,Z697,Z697⟩,⟨(R (R Z1737 u2 2) u50 50),Z6136,(R (R Z1737 u2 2) u50 50),(R (R Z1737 u2 2) u50 50)⟩,⟨(R u112 Z2474 112),Z7059,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3645,(R (R Z7784 u58 58) u122 122),Z3645,Z3645⟩⟩,⟨⟨Z1005,Z5242,Z1005,Z1005⟩,⟨Z1954,Z6350,Z1954,Z1954⟩,⟨(R Z2862 u55 55),(R Z7249 u74 74),(R Z2862 u55 55),(R Z2862 u55 55)⟩,Z3862⟩,⟨⟨(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57),Z5592,(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57)⟩,⟨(R Z2159 u58 58),Z6622,(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨Z3158,Z7401,Z3158,Z3158⟩,Z4215⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),Z4259,(R u67 (R u65 Z116 65) 67),(R u67 (R u65 Z116 65) 67)⟩,⟨(R u25 Z1312 25),Z5649,(R u25 Z1312 25),(R u25 Z1312 25)⟩,⟨(R (R Z2185 u74 74) u122 122),(R Z6636 u118 118),(R (R Z2185 u74 74) u122 122),(R (R Z2185 u74 74) u122 122)⟩,⟨Z3182,Z7410,Z3182,Z3182⟩⟩,⟨⟨Z374,Z4772,Z374,Z374⟩,⟨(R u32 Z1534 32),Z5966,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2330,Z6811,Z2330,Z2330⟩,⟨Z3433,Z7590,Z3433,Z3433⟩⟩,⟨⟨Z721,Z5061,Z721,Z721⟩,⟨(R Z1759 u97 97),Z6146,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u112 Z2479 112),(R (R Z7079 u58 58) u122 122),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3654,Z7797,Z3654,Z3654⟩⟩,⟨⟨Z1022,Z5253,Z1022,Z1022⟩,⟨Z1968,Z6378,Z1968,Z1968⟩,⟨(R u119 Z2873 119),(R Z7259 u74 74),(R u119 Z2873 119),(R u119 Z2873 119)⟩,Z3870⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z4371,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨Z1395,Z5704,Z1395,Z1395⟩,⟨Z2218,(R Z6686 u118 118),Z2218,Z2218⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z7465 u58 58) u122 122),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z512,Z4904,Z512,Z512⟩,⟨(R u32 Z1578 32),(R Z6010 u118 118),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2350 48),(R (R Z6860 u58 58) u122 122),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3491,(R (R Z7615 u58 58) u122 122),Z3491,Z3491⟩⟩,⟨⟨Z761,Z5097,Z761,Z761⟩,⟨Z1818,(R Z6206 u74 74),Z1818,Z1818⟩,⟨Z2628,Z7139,Z2628,Z2628⟩,⟨Z3704,(R (R (R Z7834 u58 58) u118 118) u122 122),Z3704,Z3704⟩⟩,⟨⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z5280,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨(R u119 Z2015 119),(R (R Z6438 u58 58) u122 122),(R u119 Z2015 119),(R u119 Z2015 119)⟩,⟨Z3031,(R (R (R Z7290 u58 58) u74 74) u122 122),Z3031,Z3031⟩,Z3979⟩⟩,⟨⟨⟨Z287,Z4495,Z287,Z287⟩,⟨(R u32 Z1431 32),Z5764,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2242,(R Z6754 u74 74),Z2242,Z2242⟩,⟨Z3325,(R Z7526 u118 118),Z3325,Z3325⟩⟩,⟨⟨Z601,Z4940,Z601,Z601⟩,⟨(R u32 Z1629 32),Z6062,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2390 112),Z6958,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3542,(R Z7743 u118 118),Z3542,Z3542⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5160,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1858,Z6268,Z1858,Z1858⟩,⟨(R Z2678 u115 115),(R Z7180 u74 74),(R Z2678 u115 115),(R Z2678 u115 115)⟩,Z3764⟩,⟨⟨(R u85 Z1175 85),Z5353,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u112 Z2061 112),(R (R Z6558 u58 58) u122 122),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R Z3101 u122 122),(R Z7327 u118 118),(R Z3101 u122 122),(R Z3101 u122 122)⟩,Z4059⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z4667,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨Z1482,Z5859,Z1482,Z1482⟩,⟨(R u112 Z2285 112),Z6784,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3380,Z7546,Z3380,Z3380⟩⟩,⟨⟨Z660,Z5012,Z660,Z660⟩,⟨(R u96 Z1656 96),(R Z6104 u74 74),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2433 112),(R Z7037 u74 74),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3618,(R (R Z7766 u58 58) u122 122),Z3618,Z3618⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5206,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1899,Z6316,Z1899,Z1899⟩,⟨(R u119 Z2822 119),(R (R (R Z7212 u58 58) u74 74) u122 122),(R u119 Z2822 119),(R u119 Z2822 119)⟩,Z3832⟩,⟨⟨(R u96 Z1235 96),Z5436,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2121,Z6594,Z2121,Z2121⟩,⟨Z3132,(R Z7372 u118 118),Z3132,Z3132⟩,Z4155⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z4299,(R u67 (R u65 Z126 65) 67),(R u67 (R u65 Z126 65) 67)⟩,⟨(R (R Z1355 u89 89) u122 122),Z5661,(R (R Z1355 u89 89) u122 122),(R (R Z1355 u89 89) u122 122)⟩,⟨Z2189,Z6652,Z2189,Z2189⟩,⟨(R Z3208 u118 118),Z7421,(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨Z379,Z4779,Z379,Z379⟩,⟨(R u96 Z1548 96),Z5976,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2335,Z6839,Z2335,Z2335⟩,⟨Z3439,Z7596,Z3439,Z3439⟩⟩,⟨⟨Z736,Z5065,Z736,Z736⟩,⟨(R (R Z1763 u66 66) u97 97),Z6162,(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,⟨(R u112 Z2483 112),Z7093,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3663,Z7802,Z3663,Z3663⟩⟩,⟨⟨Z1030,Z5259,Z1030,Z1030⟩,⟨(R Z1975 u118 118),Z6396,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u113 Z2933 113),(R Z7265 u74 74),(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z3875⟩⟩,⟨⟨⟨(R u67 Z176 67),Z4395,(R u67 Z176 67),(R u67 Z176 67)⟩,⟨(R Z1408 u89 89),Z5712,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨Z2226,(R Z6731 u74 74),Z2226,Z2226⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R Z7476 u58 58) u122 122),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z531,Z4912,Z531,Z531⟩,⟨(R u32 Z1582 32),Z6022,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2360 48),Z6872,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3498,(R (R Z7620 u58 58) u122 122),Z3498,Z3498⟩⟩,⟨⟨Z774,Z5127,Z774,Z774⟩,⟨Z1834,(R (R (R Z6224 u58 58) u74 74) u122 122),Z1834,Z1834⟩,⟨Z2648,(R (R Z7149 u58 58) u122 122),Z2648,Z2648⟩,⟨Z3716,(R (R (R Z7846 u58 58) u118 118) u122 122),Z3716,Z3716⟩⟩,⟨⟨(R Z1116 u21 21),Z5292,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨Z2021,Z6446,Z2021,Z2021⟩,⟨(R Z3046 u115 115),(R (R Z7304 u58 58) u122 122),(R Z3046 u115 115),(R Z3046 u115 115)⟩,Z3995⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z4531,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R u96 Z1446 96),Z5787,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2254 48),(R (R Z6759 u74 74) u118 118),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3331,Z7531,Z3331,Z3331⟩⟩,⟨⟨(R Z617 u74 74),Z4947,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u96 Z1644 96),Z6074,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2404 48),Z7002,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3559,Z7748,Z3559,Z3559⟩⟩,⟨⟨Z922,Z5178,Z922,Z922⟩,⟨Z1865,(R Z6276 u118 118),Z1865,Z1865⟩,⟨(R u49 Z2687 49),(R Z7187 u74 74),(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3771⟩,⟨⟨(R u119 (R u85 Z1187 85) 119),Z5360,(R u119 (R u85 Z1187 85) 119),(R u119 (R u85 Z1187 85) 119)⟩,⟨(R u112 Z2070 112),Z6566,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3107,Z7353,Z3107,Z3107⟩,Z4079⟩⟩,⟨⟨⟨(R u67 Z343 67),Z4711,(R u67 Z343 67),(R u67 Z343 67)⟩,⟨(R u85 Z1501 85),Z5870,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨Z2305,(R (R Z6790 u58 58) u122 122),Z2305,Z2305⟩,⟨Z3393,Z7551,Z3393,Z3393⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z5028,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6113,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u48 Z2456 48),(R Z7045 u74 74),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3633,(R (R Z7773 u58 58) u122 122),Z3633,Z3633⟩⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z5217,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨(R (R (R Z1923 u69 69) u97 97) u117 117),Z6328,(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R (R Z1923 u69 69) u97 97) u117 117)⟩,⟨(R u119 (R (R Z2835 u115 115) u117 117) 119),(R Z7220 u74 74),(R u119 (R (R Z2835 u115 115) u117 117) 119),(R u119 (R (R Z2835 u115 115) u117 117) 119)⟩,Z3855⟩,⟨⟨(R u96 Z1242 96),Z5505,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R (R Z2134 u73 73) u97 97),Z6600,(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,⟨Z3147,(R (R Z7380 u58 58) u122 122),Z3147,Z3147⟩,Z4179⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z130 65) 67),Z4319,(R u67 (R u65 Z130 65) 67),(R u67 (R u65 Z130 65) 67)⟩,⟨(R (R Z1359 u74 74) u122 122),Z5671,(R (R Z1359 u74 74) u122 122),(R (R Z1359 u74 74) u122 122)⟩,⟨Z2202,(R (R Z6664 u58 58) u122 122),Z2202,Z2202⟩,⟨Z3234,Z7446,Z3234,Z3234⟩⟩,⟨⟨Z404,Z4814,Z404,Z404⟩,⟨(R u96 Z1559 96),Z5992,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2340,Z6846,Z2340,Z2340⟩,⟨Z3447,Z7603,Z3447,Z3447⟩⟩,⟨⟨Z740,Z5070,Z740,Z740⟩,⟨(R (R Z1788 u3 3) u51 51),(R Z6176 u74 74),(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨(R u49 Z2500 49),(R (R Z7104 u58 58) u122 122),(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3680,(R Z7810 u118 118),Z3680,Z3680⟩⟩,⟨⟨Z1038,Z5263,Z1038,Z1038⟩,⟨(R Z1998 u55 55),Z6414,(R Z1998 u55 55),(R Z1998 u55 55)⟩,⟨Z3005,(R Z7271 u74 74),Z3005,Z3005⟩,Z3879⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4411,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R Z1412 u89 89),Z5738,(R Z1412 u89 89),(R Z1412 u89 89)⟩,⟨Z2232,Z6739,Z2232,Z2232⟩,⟨Z3317,Z7493,Z3317,Z3317⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4923,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1602 96),Z6030,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2376 112),(R (R Z6882 u58 58) u122 122),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3505,Z7734,Z3505,Z3505⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5140,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1844,Z6238,Z1844,Z1844⟩,⟨Z2668,(R Z7158 u118 118),Z2668,Z2668⟩,Z3735⟩,⟨⟨(R u85 Z1124 85),Z5303,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u48 Z2038 48),Z6535,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R Z3051 u115 115),Z7313,(R Z3051 u115 115),(R Z3051 u115 115)⟩,Z4019⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4575,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u96 Z1456 96),Z5816,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2261 48),Z6766,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3339,(R (R Z7536 u58 58) u122 122),Z3339,Z3339⟩⟩,⟨⟨Z628,Z4970,Z628,Z628⟩,⟨(R u96 Z1648 96),(R Z6082 u118 118),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2409 48),Z7009,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3566,Z7753,Z3566,Z3566⟩⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z5184,(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨Z1871,Z6288,Z1871,Z1871⟩,⟨Z2748,(R Z7196 u74 74),Z2748,Z2748⟩,Z3813⟩,⟨⟨(R u32 Z1209 32),Z5376,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u112 Z2076 112),Z6578,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3114,(R Z7357 u118 118),Z3114,Z3114⟩,Z4119⟩⟩,⟨⟨⟨(R Z350 u69 69),Z4742,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R Z1515 u89 89),(R Z5934 u118 118),(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨Z2313,Z6798,Z2313,Z2313⟩,⟨Z3399,(R (R (R Z7558 u58 58) u118 118) u122 122),Z3399,Z3399⟩⟩,⟨⟨Z680,Z5042,Z680,Z680⟩,⟨Z1723,Z6120,Z1723,Z1723⟩,⟨(R u48 Z2471 48),(R (R (R Z7050 u58 58) u74 74) u122 122),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3641,(R Z7777 u118 118),Z3641,Z3641⟩⟩,⟨⟨Z992,Z5230,Z992,Z992⟩,⟨Z1934,Z6344,Z1934,Z1934⟩,⟨Z2840,(R Z7225 u74 74),Z2840,Z2840⟩,Z3859⟩,⟨⟨(R u25 Z1255 25),Z5540,(R u25 Z1255 25),(R u25 Z1255 25)⟩,⟨Z2141,(R (R Z6617 u58 58) u122 122),Z2141,Z2141⟩,⟨(R Z3155 u117 117),(R (R (R Z7389 u58 58) u118 118) u122 122),(R Z3155 u117 117),(R Z3155 u117 117)⟩,Z4199⟩⟩⟩,⟨⟨⟨⟨Z159,Z4339,Z159,Z159⟩,⟨(R u25 Z1374 25),Z5693,(R u25 Z1374 25),(R u25 Z1374 25)⟩,⟨Z2209,(R (R (R Z6678 u58 58) u118 118) u122 122),Z2209,Z2209⟩,⟨(R u119 Z3252 119),Z7455,(R u119 Z3252 119),(R u119 Z3252 119)⟩⟩,⟨⟨Z475,Z4859,Z475,Z475⟩,⟨(R u32 Z1574 32),Z6002,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2344,Z6850,Z2344,Z2344⟩,⟨Z3460,(R Z7607 u118 118),Z3460,Z3460⟩⟩,⟨⟨Z746,Z5077,Z746,Z746⟩,⟨(R u67 Z1798 67),(R Z6199 u74 74),(R u67 Z1798 67),(R u67 Z1798 67)⟩,⟨(R u113 Z2551 113),Z7130,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3697,(R (R Z7820 u58 58) u122 122),Z3697,Z3697⟩⟩,⟨⟨(R u85 Z1070 85),Z5267,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u119 Z2006 119),Z6426,(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨(R (R Z3023 u51 51) u57 57),(R (R Z7278 u74 74) u118 118),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩,Z3884⟩⟩,⟨⟨⟨Z263,Z4463,Z263,Z263⟩,⟨(R u32 Z1424 32),Z5746,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2238,(R Z6743 u118 118),Z2238,Z2238⟩,⟨Z3321,Z7522,Z3321,Z3321⟩⟩,⟨⟨Z567,Z4928,Z567,Z567⟩,⟨(R u96 Z1607 96),Z6040,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2386 112),(R (R Z6943 u58 58) u122 122),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3527,Z7739,Z3527,Z3527⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5145,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1848,Z6254,Z1848,Z1848⟩,⟨Z2674,(R (R Z7171 u58 58) u122 122),Z2674,Z2674⟩,Z3760⟩,⟨⟨(R Z1147 u118 118),Z5309,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R u48 Z2047 48),Z6544,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R Z3078 u58 58),Z7322,(R Z3078 u58 58),(R Z3078 u58 58)⟩,Z4039⟩⟩,⟨⟨⟨Z310,Z4619,Z310,Z310⟩,⟨Z1466,Z5840,Z1466,Z1466⟩,⟨(R u112 Z2275 112),(R Z6774 u118 118),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3357,(R Z7541 u118 118),Z3357,Z3357⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4985,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u96 Z1652 96),(R (R Z6091 u58 58) u122 122),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2429 112),(R (R Z7024 u58 58) u122 122),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3614,Z7758,Z3614,Z3614⟩⟩,⟨⟨Z941,Z5196,Z941,Z941⟩,⟨(R Z1893 u5 5),Z6298,(R Z1893 u5 5),(R Z1893 u5 5)⟩,⟨(R Z2755 u50 50),(R Z7207 u74 74),(R Z2755 u50 50),(R Z2755 u50 50)⟩,Z3828⟩,⟨⟨(R u32 Z1219 32),Z5405,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R (R Z2108 u9 9) u57 57),(R (R Z6589 u58 58) u122 122),(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨Z3121,Z7362,Z3121,Z3121⟩,Z4139⟩⟩,⟨⟨⟨Z359,Z4751,Z359,Z359⟩,⟨(R u32 Z1522 32),Z5958,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2326,(R (R Z6803 u58 58) u122 122),Z2326,Z2326⟩,⟨Z3424,(R (R Z7565 u58 58) u122 122),Z3424,Z3424⟩⟩,⟨⟨Z706,Z5053,Z706,Z706⟩,⟨Z1749,Z6137,Z1749,Z1749⟩,⟨(R u112 Z2475 112),Z7060,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3647,(R (R (R Z7788 u58 58) u118 118) u122 122),Z3647,Z3647⟩⟩,⟨⟨Z1014,Z5247,Z1014,Z1014⟩,⟨Z1955,Z6365,Z1955,Z1955⟩,⟨(R Z2864 u55 55),(R (R Z7252 u74 74) u118 118),(R Z2864 u55 55),(R Z2864 u55 55)⟩,Z3863⟩,⟨⟨(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57),Z5597,(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57)⟩,⟨(R Z2162 u58 58),Z6623,(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨Z3166,Z7402,Z3166,Z3166⟩,Z4223⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),Z4267,(R u67 (R u65 Z117 65) 67),(R u67 (R u65 Z117 65) 67)⟩,⟨(R u25 Z1315 25),Z5657,(R u25 Z1315 25),(R u25 Z1315 25)⟩,⟨(R (R Z2186 u74 74) u122 122),(R (R Z6642 u58 58) u122 122),(R (R Z2186 u74 74) u122 122),(R (R Z2186 u74 74) u122 122)⟩,⟨(R Z3184 u58 58),Z7413,(R Z3184 u58 58),(R Z3184 u58 58)⟩⟩,⟨⟨Z375,Z4773,Z375,Z375⟩,⟨(R u32 Z1535 32),Z5970,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2332,(R Z6813 u118 118),Z2332,Z2332⟩,⟨Z3434,(R Z7592 u118 118),Z3434,Z3434⟩⟩,⟨⟨(R Z723 u74 74),Z5062,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R (R Z1760 u66 66) u97 97),Z6148,(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R u112 Z2480 112),Z7085,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3656,(R Z7798 u118 118),Z3656,Z3656⟩⟩,⟨⟨Z1024,Z5254,Z1024,Z1024⟩,⟨(R Z1971 u118 118),(R Z6384 u118 118),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u119 Z2876 119),(R (R Z7260 u74 74) u118 118),(R u119 Z2876 119),(R u119 Z2876 119)⟩,Z3871⟩⟩,⟨⟨⟨(R u67 Z173 67),Z4375,(R u67 Z173 67),(R u67 Z173 67)⟩,⟨Z1396,Z5705,Z1396,Z1396⟩,⟨Z2219,(R (R Z6704 u58 58) u122 122),Z2219,Z2219⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7468,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z518,Z4906,Z518,Z518⟩,⟨(R u32 Z1579 32),(R Z6012 u118 118),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2351 48),Z6861,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3493,Z7616,Z3493,Z3493⟩⟩,⟨⟨Z771,Z5104,Z771,Z771⟩,⟨Z1821,(R (R Z6214 u74 74) u118 118),Z1821,Z1821⟩,⟨Z2645,(R (R Z7142 u58 58) u122 122),Z2645,Z2645⟩,⟨Z3706,(R Z7835 u118 118),Z3706,Z3706⟩⟩,⟨⟨Z1095,Z5284,Z1095,Z1095⟩,⟨(R u119 Z2017 119),(R (R Z6440 u58 58) u122 122),(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨Z3032,(R (R (R Z7291 u58 58) u74 74) u122 122),Z3032,Z3032⟩,Z3983⟩⟩,⟨⟨⟨Z288,Z4499,Z288,Z288⟩,⟨(R u32 Z1432 32),Z5775,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2247 48),(R Z6755 u74 74),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3326,(R (R Z7528 u58 58) u122 122),Z3326,Z3326⟩⟩,⟨⟨(R Z613 u74 74),Z4942,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨(R u32 Z1636 32),Z6066,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2401,(R (R Z6968 u58 58) u122 122),Z2401,Z2401⟩,⟨Z3553,(R (R Z7745 u58 58) u122 122),Z3553,Z3553⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5164,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1859,Z6270,Z1859,Z1859⟩,⟨(R Z2679 u115 115),(R (R Z7183 u74 74) u118 118),(R Z2679 u115 115),(R Z2679 u115 115)⟩,Z3765⟩,⟨⟨(R u119 (R u85 Z1178 85) 119),Z5355,(R u119 (R u85 Z1178 85) 119),(R u119 (R u85 Z1178 85) 119)⟩,⟨(R u112 Z2064 112),(R (R Z6560 u58 58) u122 122),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3103,(R (R Z7329 u58 58) u122 122),Z3103,Z3103⟩,Z4063⟩⟩,⟨⟨⟨(R u67 Z332 67),Z4671,(R u67 Z332 67),(R u67 Z332 67)⟩,⟨(R u25 Z1485 25),Z5862,(R u25 Z1485 25),(R u25 Z1485 25)⟩,⟨(R u112 Z2286 112),Z6785,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3384,(R Z7547 u118 118),Z3384,Z3384⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z5015,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R u96 Z1657 96),Z6106,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2434 112),(R Z7039 u74 74),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3619,(R (R Z7767 u58 58) u122 122),Z3619,Z3619⟩⟩,⟨⟨Z967,Z5207,Z967,Z967⟩,⟨(R (R Z1919 u69 69) u97 97),Z6318,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨(R u119 Z2823 119),(R Z7213 u74 74),(R u119 Z2823 119),(R u119 Z2823 119)⟩,Z3852⟩,⟨⟨(R u96 Z1236 96),Z5453,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R Z2130 u97 97),Z6596,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨Z3141,(R (R Z7374 u58 58) u122 122),Z3141,Z3141⟩,Z4159⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z127 65) 67),Z4303,(R u67 (R u65 Z127 65) 67),(R u67 (R u65 Z127 65) 67)⟩,⟨(R (R (R Z1356 u74 74) u89 89) u122 122),Z5666,(R (R (R Z1356 u74 74) u89 89) u122 122),(R (R (R Z1356 u74 74) u89 89) u122 122)⟩,⟨Z2191,(R Z6654 u118 118),Z2191,Z2191⟩,⟨(R (R Z3210 u118 118) u122 122),Z7422,(R (R Z3210 u118 118) u122 122),(R (R Z3210 u118 118) u122 122)⟩⟩,⟨⟨Z400,Z4787,Z400,Z400⟩,⟨(R u96 Z1549 96),Z5978,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2336,Z6840,Z2336,Z2336⟩,⟨Z3443,Z7598,Z3443,Z3443⟩⟩,⟨⟨Z737,Z5067,Z737,Z737⟩,⟨Z1765,Z6166,Z1765,Z1765⟩,⟨(R u112 Z2484 112),Z7097,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3665,(R (R Z7805 u58 58) u122 122),Z3665,Z3665⟩⟩,⟨⟨Z1031,Z5260,Z1031,Z1031⟩,⟨(R Z1976 u118 118),Z6398,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u113 Z2936 113),(R Z7266 u74 74),(R u113 Z2936 113),(R u113 Z2936 113)⟩,Z3876⟩⟩,⟨⟨⟨(R u67 Z177 67),Z4399,(R u67 Z177 67),(R u67 Z177 67)⟩,⟨(R Z1409 u89 89),Z5720,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨Z2229,Z6732,Z2229,Z2229⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R (R Z7480 u58 58) u118 118) u122 122),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4915,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u96 Z1599 96),Z6024,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2361 48),Z6873,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3500,(R (R (R Z7624 u58 58) u118 118) u122 122),Z3500,Z3500⟩⟩,⟨⟨Z775,Z5133,Z775,Z775⟩,⟨Z1839,(R Z6226 u74 74),Z1839,Z1839⟩,⟨Z2665,Z7152,Z2665,Z2665⟩,⟨Z3719,(R (R (R Z7847 u58 58) u118 118) u122 122),Z3719,Z3719⟩⟩,⟨⟨(R Z1119 u21 21),Z5298,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨Z2025,Z6448,Z2025,Z2025⟩,⟨(R Z3047 u115 115),Z7305,(R Z3047 u115 115),(R Z3047 u115 115)⟩,Z4003⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z4559,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R u96 Z1450 96),Z5788,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2255 48),(R (R (R Z6761 u58 58) u74 74) u122 122),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3333,Z7532,Z3333,Z3333⟩⟩,⟨⟨Z618,Z4953,Z618,Z618⟩,⟨(R u96 Z1645 96),Z6076,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2405 48),Z7003,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3560,(R Z7749 u118 118),Z3560,Z3560⟩⟩,⟨⟨Z927,Z5181,Z927,Z927⟩,⟨Z1866,(R (R Z6282 u58 58) u122 122),Z1866,Z1866⟩,⟨(R u49 Z2698 49),(R Z7188 u74 74),(R u49 Z2698 49),(R u49 Z2698 49)⟩,Z3773⟩,⟨⟨(R u119 (R u85 Z1189 85) 119),Z5362,(R u119 (R u85 Z1189 85) 119),(R u119 (R u85 Z1189 85) 119)⟩,⟨(R u112 Z2071 112),Z6570,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3108,Z7354,Z3108,Z3108⟩,Z4091⟩⟩,⟨⟨⟨(R u67 Z344 67),Z4734,(R u67 Z344 67),(R u67 Z344 67)⟩,⟨(R u85 Z1506 85),Z5871,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨Z2308,Z6791,Z2308,Z2308⟩,⟨Z3394,(R Z7552 u118 118),Z3394,Z3394⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z5030,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6114,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u48 Z2457 48),(R Z7046 u74 74),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3635,Z7774,Z3635,Z3635⟩⟩,⟨⟨Z989,Z5223,Z989,Z989⟩,⟨Z1924,(R Z6330 u118 118),Z1924,Z1924⟩,⟨(R u119 (R (R Z2836 u115 115) u117 117) 119),(R Z7221 u74 74),(R u119 (R (R Z2836 u115 115) u117 117) 119),(R u119 (R (R Z2836 u115 115) u117 117) 119)⟩,Z3856⟩,⟨⟨(R u96 Z1244 96),Z5508,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R (R Z2135 u73 73) u97 97),Z6602,(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,⟨Z3150,Z7381,Z3150,Z3150⟩,Z4183⟩⟩⟩,⟨⟨⟨⟨(R u67 Z139 67),Z4327,(R u67 Z139 67),(R u67 Z139 67)⟩,⟨Z1360,Z5679,Z1360,Z1360⟩,⟨Z2203,Z6668,Z2203,Z2203⟩,⟨(R Z3235 u55 55),(R Z7448 u118 118),(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩,⟨⟨Z405,Z4839,Z405,Z405⟩,⟨(R u96 Z1560 96),Z5994,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2341,Z6847,Z2341,Z2341⟩,⟨Z3452,Z7604,Z3452,Z3452⟩⟩,⟨⟨Z741,Z5071,Z741,Z741⟩,⟨(R (R Z1789 u3 3) u51 51),(R Z6182 u74 74),(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57),Z7106,(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57)⟩,⟨Z3683,(R (R Z7815 u58 58) u122 122),Z3683,Z3683⟩⟩,⟨⟨Z1039,Z5264,Z1039,Z1039⟩,⟨(R Z2000 u55 55),Z6416,(R Z2000 u55 55),(R Z2000 u55 55)⟩,⟨Z3006,(R (R Z7273 u74 74) u118 118),Z3006,Z3006⟩,Z3880⟩⟩,⟨⟨⟨Z247,Z4427,Z247,Z247⟩,⟨Z1413,Z5743,Z1413,Z1413⟩,⟨Z2233,Z6740,Z2233,Z2233⟩,⟨Z3318,(R Z7496 u118 118),Z3318,Z3318⟩⟩,⟨⟨(R u67 Z556 67),Z4924,(R u67 Z556 67),(R u67 Z556 67)⟩,⟨(R u96 Z1603 96),(R Z6034 u74 74),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2377 112),(R (R Z6898 u58 58) u122 122),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3506,Z7735,Z3506,Z3506⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5142,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1845,Z6240,Z1845,Z1845⟩,⟨Z2671,(R (R Z7160 u58 58) u122 122),Z2671,Z2671⟩,Z3756⟩,⟨⟨(R u85 Z1126 85),Z5304,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u48 Z2039 48),Z6536,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3052,(R Z7315 u118 118),Z3052,Z3052⟩,Z4027⟩⟩,⟨⟨⟨Z300,Z4579,Z300,Z300⟩,⟨(R u96 Z1457 96),Z5834,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2269 112),Z6769,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3341,Z7538,Z3341,Z3341⟩⟩,⟨⟨Z634,Z4971,Z634,Z634⟩,⟨(R u96 Z1649 96),(R Z6084 u118 118),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2410 48),(R (R Z7013 u58 58) u122 122),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3589,(R Z7754 u118 118),Z3589,Z3589⟩⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z5185,(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨Z1874,Z6290,Z1874,Z1874⟩,⟨Z2749,(R (R (R Z7199 u58 58) u74 74) u122 122),Z2749,Z2749⟩,Z3817⟩,⟨⟨(R u32 Z1215 32),Z5381,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2083,Z6580,Z2083,Z2083⟩,⟨Z3115,(R (R Z7359 u58 58) u122 122),Z3115,Z3115⟩,Z4123⟩⟩,⟨⟨⟨Z353,Z4743,Z353,Z353⟩,⟨Z1519,(R (R Z5942 u58 58) u122 122),Z1519,Z1519⟩,⟨Z2314,Z6799,Z2314,Z2314⟩,⟨Z3417,(R Z7559 u118 118),Z3417,Z3417⟩⟩,⟨⟨Z694,Z5047,Z694,Z694⟩,⟨(R (R Z1735 u2 2) u50 50),Z6130,(R (R Z1735 u2 2) u50 50),(R (R Z1735 u2 2) u50 50)⟩,⟨(R u112 Z2472 112),Z7054,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3642,(R (R Z7779 u58 58) u122 122),Z3642,Z3642⟩⟩,⟨⟨Z993,Z5235,Z993,Z993⟩,⟨Z1943,Z6346,Z1943,Z1943⟩,⟨Z2852,(R Z7226 u74 74),Z2852,Z2852⟩,Z3860⟩,⟨⟨(R u25 (R (R Z1275 u9 9) u17 17) 25),Z5541,(R u25 (R (R Z1275 u9 9) u17 17) 25),(R u25 (R (R Z1275 u9 9) u17 17) 25)⟩,⟨Z2145,(R (R Z6618 u58 58) u122 122),Z2145,Z2145⟩,⟨(R Z3156 u117 117),(R Z7391 u118 118),(R Z3156 u117 117),(R Z3156 u117 117)⟩,Z4207⟩⟩⟩,⟨⟨⟨⟨Z160,Z4343,Z160,Z160⟩,⟨(R u25 Z1375 25),Z5699,(R u25 Z1375 25),(R u25 Z1375 25)⟩,⟨Z2211,(R (R (R Z6680 u58 58) u118 118) u122 122),Z2211,Z2211⟩,⟨(R u119 Z3254 119),(R Z7456 u118 118),(R u119 Z3254 119),(R u119 Z3254 119)⟩⟩,⟨⟨Z478,Z4875,Z478,Z478⟩,⟨(R u32 Z1575 32),Z6004,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2345,(R (R Z6853 u58 58) u122 122),Z2345,Z2345⟩,⟨Z3463,(R (R Z7609 u58 58) u122 122),Z3463,Z3463⟩⟩,⟨⟨Z747,Z5083,Z747,Z747⟩,⟨(R u67 Z1800 67),(R Z6201 u74 74),(R u67 Z1800 67),(R u67 Z1800 67)⟩,⟨(R u113 Z2552 113),(R Z7132 u118 118),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3699,(R (R (R Z7824 u58 58) u118 118) u122 122),Z3699,Z3699⟩⟩,⟨⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),Z5271,(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,⟨(R u119 Z2009 119),Z6428,(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨(R (R Z3025 u51 51) u57 57),(R (R (R Z7280 u58 58) u74 74) u122 122),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩,Z3885⟩⟩,⟨⟨⟨Z267,Z4467,Z267,Z267⟩,⟨(R u32 Z1425 32),Z5749,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2239,(R Z6748 u74 74),Z2239,Z2239⟩,⟨Z3322,Z7523,Z3322,Z3322⟩⟩,⟨⟨Z588,Z4929,Z588,Z588⟩,⟨(R u96 Z1608 96),Z6042,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2387 112),Z6952,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3528,Z7740,Z3528,Z3528⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5146,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1850,Z6260,Z1850,Z1850⟩,⟨(R Z2675 u115 115),(R Z7174 u74 74),(R Z2675 u115 115),(R Z2675 u115 115)⟩,Z3761⟩,⟨⟨Z1148,Z5311,Z1148,Z1148⟩,⟨(R u48 Z2048 48),Z6546,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3086,Z7323,Z3086,Z3086⟩,Z4043⟩⟩,⟨⟨⟨Z320,Z4627,Z320,Z320⟩,⟨(R u25 Z1472 25),Z5842,(R u25 Z1472 25),(R u25 Z1472 25)⟩,⟨(R u112 Z2279 112),Z6777,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3372,(R (R Z7543 u58 58) u122 122),Z3372,Z3372⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4992,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u96 Z1653 96),Z6094,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2430 112),(R (R (R Z7028 u58 58) u118 118) u122 122),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3615,(R (R (R Z7760 u58 58) u118 118) u122 122),Z3615,Z3615⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z5197,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R Z1894 u5 5),Z6300,(R Z1894 u5 5),(R Z1894 u5 5)⟩,⟨(R Z2757 u50 50),(R Z7208 u74 74),(R Z2757 u50 50),(R Z2757 u50 50)⟩,Z3829⟩,⟨⟨(R u32 Z1221 32),Z5414,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R (R Z2109 u9 9) u57 57),(R (R Z6590 u58 58) u122 122),(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨Z3125,(R (R Z7367 u58 58) u122 122),Z3125,Z3125⟩,Z4143⟩⟩,⟨⟨⟨Z360,Z4757,Z360,Z360⟩,⟨(R u32 Z1523 32),Z5960,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2327,Z6804,Z2327,Z2327⟩,⟨Z3427,Z7566,Z3427,Z3427⟩⟩,⟨⟨(R Z718 u74 74),Z5056,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨Z1750,Z6138,Z1750,Z1750⟩,⟨(R u112 Z2476 112),(R (R Z7065 u58 58) u122 122),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3649,(R Z7790 u118 118),Z3649,Z3649⟩⟩,⟨⟨Z1015,Z5248,Z1015,Z1015⟩,⟨Z1957,Z6366,Z1957,Z1957⟩,⟨(R Z2865 u55 55),(R (R (R Z7254 u58 58) u74 74) u122 122),(R Z2865 u55 55),(R Z2865 u55 55)⟩,Z3864⟩,⟨⟨Z1307,Z5603,Z1307,Z1307⟩,⟨Z2164,Z6624,Z2164,Z2164⟩,⟨Z3167,Z7404,Z3167,Z3167⟩,Z4231⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24969 ok24969)
