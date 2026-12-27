import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1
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
private def s29663 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 918841538581725238) (lf 90117) (lf 90117)) (node (lf 97318121824421) (lf 13154656324) (lf 97318121824421) (lf 97318121824421)) (node (lf 990906280989720716) (lf 7748380198661611896868) (lf 990906280989720716) (lf 990906280989720716)) (lf 1684415537855774774)) (node (node (lf 15944059559947) (lf 7896107267041817853976) (lf 15944059559947) (lf 15944059559947)) (node (lf 20535787572) (lf 9224065665972369047560) (lf 20535787572) (lf 20535787572)) (node (lf 729175) (lf 9224317900536851087428) (lf 729175) (lf 729175)) (lf 9445881521099733975230)) (node (node (lf 7674638256168252833928) (lf 9297996769550045495326) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 8389107765) (lf 7748371178268217606156) (lf 8389107765) (lf 8389107765)) (lf 6241869909) (lf 3211559)) (node (node (lf 10478164998020239958028) (lf 738678858970333196) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 1459212463588810756) (lf 9224254820455253835790) (lf 1459212463588810756) (lf 1459212463588810756)) (lf 16443547813) (lf 3391835))) (node (node (node (lf 1122437) (lf 8043483056850111528976) (lf 1122437) (lf 1122437)) (node (lf 1425580) (lf 1108000967859552338) (lf 1425580) (lf 1425580)) (node (lf 7583965257) (lf 9224281854147646013476) (lf 7583965257) (lf 7583965257)) (lf 136905775554745)) (node (node (lf 774704907479523460) (lf 9371657643955939688476) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 516151) (lf 9224119709167897591816) (lf 516151) (lf 516151)) (node (lf 5973385289) (lf 134153975529546) (lf 5973385289) (lf 5973385289)) (lf 3260675)) (node (node (lf 954862087519273106) (lf 8043618178033072422952) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 8523341883) (lf 882782500026875916) (lf 8523341883) (lf 8523341883)) (lf 14832738461) (lf 3277107)) (node (node (lf 105014032031887) (lf 882794047180668942) (lf 105014032031887) (lf 105014032031887)) (node (lf 1646665) (lf 1098956382189486094) (lf 1646665) (lf 1646665)) (lf 17114734767) (lf 3178861))) (node (node (node (lf 40133315338245) (lf 7896026197850478526480) (lf 40133315338245) (lf 40133315338245)) (node (lf 1360121175547961382) (lf 1157560360539963508) (lf 1360121175547961382) (lf 1360121175547961382)) (node (lf 185823237144659) (lf 882796793678037030) (lf 185823237144659) (lf 185823237144659)) (lf 140204578857147)) (node (node (lf 9961448981879765196810) (lf 8043699236229295472668) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 8120639541) (lf 9076743914961557405704) (lf 8120639541) (lf 8120639541)) (node (lf 1794139) (lf 16509747308) (lf 1794139) (lf 1794139)) (lf 3244303)) (node (node (lf 14564139161) (lf 9371900852629469298742) (lf 14564139161) (lf 14564139161)) (node (lf 17114325151) (lf 137448349712396) (lf 17114325151) (lf 17114325151)) (lf 17114587343) (lf 3178821)) (node (node (lf 1351717) (lf 10335035418) (lf 1351717) (lf 1351717)) (node (lf 58829040082955) (lf 7748380193164053757978) (lf 58829040082955) (lf 58829040082955)) (lf 140753663295664) (lf 3408249))) (node (node (node (lf 110511187435657) (lf 7379409281792660979736) (lf 110511187435657) (lf 110511187435657)) (node (lf 3288670225) (lf 6051171642093026263048) (lf 3288670225) (lf 3288670225)) (node (lf 12544308438262711230532) (lf 135251071254566) (lf 12544308438262711230532) (lf 12544308438262711230532)) (lf 1153060609606975676)) (node (node (lf 1187857) (lf 6862999530218191224862) (lf 1187857) (lf 1187857)) (node (lf 4094124059) (lf 78074720927756) (lf 4094124059) (lf 4094124059)) (lf 122610245066955) (lf 3490073)) (node (node (lf 10404369013426366930954) (lf 88520216551438) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 1515681) (lf 90169483231246) (lf 1515681) (lf 1515681)) (lf 1810593) (lf 3260747)) (node (node (lf 161631296618535) (lf 1125990077601628196) (lf 161631296618535) (lf 161631296618535)) (node (lf 59928820162635) (lf 945840591391571994) (lf 59928820162635) (lf 59928820162635)) (lf 139104933028069) (lf 3383707)))) (node (node (node (node (lf 1204359) (lf 981894683016511560) (lf 1204359) (lf 1204359)) (node (lf 101716168335497) (lf 945866983227408458) (lf 101716168335497) (lf 101716168335497)) (node (lf 5302214671) (lf 9076545771971115532324) (lf 5302214671) (lf 5302214671)) (lf 140204310323415)) (node (node (lf 42333143965709) (lf 6420178592157042720796) (lf 42333143965709) (lf 42333143965709)) (node (lf 4094074917) (lf 7748371176069194350600) (lf 4094074917) (lf 4094074917)) (node (lf 778327) (lf 137452107808836) (lf 778327) (lf 778327)) (lf 1056889)) (node (node (lf 10537345171) (lf 7600977379558972555294) (lf 10537345171) (lf 10537345171)) (node (lf 12685107373) (lf 9224110704167666089996) (lf 12685107373) (lf 12685107373)) (lf 8389369941) (lf 3326247)) (node (node (lf 103914386186381) (lf 909815644810723340) (lf 103914386186381) (lf 103914386186381)) (node (lf 125908377247941) (lf 9002920913168100835342) (lf 125908377247941) (lf 125908377247941)) (lf 1892519) (lf 3408225))) (node (node (node (lf 11074117765) (lf 6862900443329807499280) (lf 11074117765) (lf 11074117765)) (node (lf 59927477723173) (lf 2105452) (lf 59927477723173) (lf 59927477723173)) (node (lf 14027448521) (lf 9224317882944665042980) (lf 14027448521) (lf 14027448521)) (lf 1153058410180837560)) (node (node (lf 918828892453707908) (lf 6863008536317934354460) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 7986405415) (lf 882780301003620360) (lf 7986405415) (lf 7986405415)) (node (lf 5973286937) (lf 1107996566927278154) (lf 5973286937) (lf 5973286937)) (lf 3326211)) (node (node (lf 3691241497) (lf 7896026214343152943150) (lf 3691241497) (lf 3691241497)) (node (lf 4228243487) (lf 111060070252556) (lf 4228243487) (lf 4228243487)) (lf 8523604059) (lf 3424565)) (node (node (lf 999903581619609754) (lf 17248141326) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 12101460473106039078920) (lf 9224470993237368012814) (lf 12101460473106039078920) (lf 12101460473106039078920)) (lf 15503843503) (lf 3408241))) (node (node (node (lf 40133852274697) (lf 8043708236831480463376) (lf 40133852274697) (lf 40133852274697)) (node (lf 1450159) (lf 5682227753418909384712) (lf 1450159) (lf 1450159)) (node (lf 120410819158163) (lf 111061815083046) (lf 120410819158163) (lf 120410819158163)) (lf 1144052860663513274)) (node (node (lf 96216999387271) (lf 9150566931048665137180) (lf 96216999387271) (lf 96216999387271)) (node (lf 12416639157) (lf 135249057988616) (lf 12416639157) (lf 12416639157)) (node (lf 67626341195803) (lf 137455463252086) (lf 67626341195803) (lf 67626341195803)) (lf 3440913)) (node (node (lf 17044376608779) (lf 9372026953419035902006) (lf 17044376608779) (lf 17044376608779)) (node (lf 1056831) (lf 6051225688587089690638) (lf 1056831) (lf 1056831)) (lf 778329) (lf 3342661)) (node (node (lf 1315075283132653572) (lf 88521021685786) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 58829979607051) (lf 9076545766473557393434) (lf 58829979607051) (lf 58829979607051)) (lf 16846348531) (lf 3506553))) (node (node (node (lf 7379382255801213173892) (lf 6715371531134182948888) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11879702701) (lf 7748272096877392019464) (lf 11879702701) (lf 11879702701)) (node (lf 134705007206611) (lf 1125991174495895590) (lf 134705007206611) (lf 134705007206611)) (lf 69827243728959)) (node (node (lf 82209907429036952849072136) (lf 7527091324072197799966) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 8254873627) (lf 6051225687487578062860) (lf 8254873627) (lf 8254873627)) (lf 122610245001371) (lf 3277083)) (node (node (lf 120409073885339) (lf 738678858701897736) (lf 120409073885339) (lf 120409073885339)) (node (lf 2105505) (lf 7748380186566983991310) (lf 2105505) (lf 2105505)) (lf 2105553) (lf 3490125)) (node (node (lf 96218610196615) (lf 945847192018108454) (lf 96218610196615) (lf 96218610196615)) (node (lf 59928551661581) (lf 10335649818) (lf 59928551661581) (lf 59928551661581)) (lf 139104664461525) (lf 963877532842246168)))) (node (node (node (node (lf 1089541) (lf 6715299469142098378768) (lf 1089541) (lf 1089541)) (node (lf 828759099802173604) (lf 1107996569813041226) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 14027448463) (lf 107763145932836) (lf 14027448463) (lf 14027448463)) (lf 9372063017957968232630)) (node (node (lf 81000834017446539126980612) (lf 7526983236581629083676) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 134702591025317) (lf 9224110701968642834440) (lf 134702591025317) (lf 134702591025317)) (node (lf 1108007568621101266) (lf 9076897070334237114436) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 2105593)) (node (node (lf 14295474323) (lf 8043735266125826129950) (lf 14295474323) (lf 14295474323)) (node (lf 12685058205) (lf 91268860657676) (lf 12685058205) (lf 12685058205)) (lf 14832853205) (lf 3522857)) (node (node (lf 8117414157133615939724) (lf 88520082161676) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 8412634141899923931268) (lf 945833994321805326) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 8255266891) (lf 3514795))) (node (node (node (lf 13221798021) (lf 8043492064049366286352) (lf 13221798021) (lf 13221798021)) (node (lf 11879686285) (lf 16778215457) (lf 11879686285) (lf 11879686285)) (node (lf 16174948557) (lf 137449960325156) (lf 16174948557) (lf 16174948557)) (lf 68727731871803)) (node (node (lf 43431850270731) (lf 9371765730346996776988) (lf 43431850270731) (lf 43431850270731)) (node (lf 1107989974287311014) (lf 111059801817096) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 16711885015) (lf 9224480033421971603530) (lf 16711885015) (lf 16711885015)) (lf 3482023)) (node (node (lf 152835740385304) (lf 7896044233139708969014) (lf 152835740385304) (lf 152835740385304)) (node (lf 12819325103) (lf 9224281840953506480140) (lf 12819325103) (lf 12819325103)) (lf 8523603999) (lf 3350935)) (node (node (lf 270367) (lf 1125988427059118094) (lf 270367) (lf 270367)) (node (lf 972891882211803272) (lf 7453223280784909303834) (lf 972891882211803272) (lf 972891882211803272)) (lf 131956832059566) (lf 3506545))) (node (node (node (lf 9740205152083657170948) (lf 6715317487938654404632) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 12819226767) (lf 7453115184498247565320) (lf 12819226767) (lf 12819226767)) (node (lf 8929206032956583854226) (lf 9224281855247157641254) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 2072701)) (node (node (lf 113811198713999) (lf 8043537107742221467678) (lf 113811198713999) (lf 113811198713999)) (node (lf 12416622761) (lf 9076897037348888281096) (lf 12416622761) (lf 12416622761)) (lf 67626072629275) (lf 3211543)) (node (node (lf 50029725442059) (lf 8043699252721969889338) (lf 50029725442059) (lf 50029725442059)) (node (lf 1564849) (lf 84671925010446) (lf 1564849) (lf 1564849)) (lf 1827037) (lf 3260743)) (node (node (lf 125905692598437) (lf 909817289648668705) (lf 125905692598437) (lf 125905692598437)) (node (lf 12175328519691929477130) (lf 107762474844186) (lf 12175328519691929477130) (lf 12175328519691929477130)) (lf 2007157) (lf 3244411))) (node (node (node (lf 7379454317793767399556) (lf 7527046284777389129752) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 11879686313) (lf 9224011622776840503304) (lf 11879686313) (lf 11879686313)) (node (lf 16443416787) (lf 111063828348996) (lf 16443416787) (lf 16443416787)) (lf 14093889002893308837950)) (node (node (lf 114908697059469) (lf 7379535385880762466334) (lf 114908697059469) (lf 114908697059469)) (node (lf 12819325083) (lf 7748326142271943819276) (lf 12819325083) (lf 12819325083)) (lf 138003407855771) (lf 3490077)) (node (node (lf 981871590655615122) (lf 945844441561317384) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1728707) (lf 9076545759876487626766) (lf 1728707) (lf 1728707)) (lf 1892581) (lf 3227987)) (node (node (lf 1035927981128999046) (lf 91270270517286) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 121509793849541) (lf 1098962979259252762) (lf 121509793849541) (lf 121509793849541)) (lf 9298276040563618513076) (lf 981891931620196380)))) (node (node (node (node (lf 2483134469) (lf 6198808649475800924176) (lf 2483134469) (lf 2483134469)) (node (lf 828759099802157192) (lf 14093918290) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 14966972559) (lf 7748542328248197529636) (lf 14966972559) (lf 14966972559)) (lf 66528440393817)) (node (node (lf 112710479126669) (lf 8043492070646436053020) (lf 112710479126669) (lf 112710479126669)) (node (lf 16443154597) (lf 91268592222216) (lf 16443154597) (lf 16443154597)) (node (lf 135254830153943) (lf 9002956974950468698186) (lf 135254830153943) (lf 135254830153943)) (lf 3195139)) (node (node (lf 14295474309) (lf 9298140884738121613342) (lf 14295474309) (lf 14295474309)) (node (lf 16980091037) (lf 9224119711366920847372) (lf 16980091037) (lf 16980091037)) (lf 14832804045) (lf 3326257)) (node (node (lf 6375596059) (lf 725164211931660302) (lf 6375596059) (lf 6375596059)) (node (lf 179226167328840) (lf 9530343438) (lf 179226167328840) (lf 179226167328840)) (lf 68726792233005) (lf 3228003))) (node (node (node (lf 91268995678343) (lf 7527055287578597376016) (lf 91268995678343) (lf 91268995678343)) (node (lf 103915460010125) (lf 135250735710316) (lf 103915460010125) (lf 103915460010125)) (node (lf 16174948497) (lf 9224480012531250675748) (lf 16174948497) (lf 16174948497)) (lf 13946297033705294348346)) (node (node (lf 25840603750411) (lf 8855274910680699322396) (lf 25840603750411) (lf 25840603750411)) (node (lf 135252682399910) (lf 9224281838754483224584) (lf 135252682399910) (lf 135252682399910)) (node (lf 14564368537) (lf 137453047332946) (lf 14564368537) (lf 14564368537)) (lf 3293449)) (node (node (lf 1253401) (lf 7896125297933001785398) (lf 1253401) (lf 1253401)) (node (lf 12819292319) (lf 9224317869750525509644) (lf 12819292319) (lf 12819292319)) (lf 14967070879) (lf 3473729)) (node (node (lf 1319071) (lf 882794047985975322) (lf 1319071) (lf 1319071)) (node (lf 1663051) (lf 9076536759274302636058) (lf 1663051) (lf 1663051)) (lf 1657395039200706640) (lf 3211639))) (node (node (node (lf 110511187370119) (lf 8043483061248158040088) (lf 110511187370119) (lf 110511187370119)) (node (lf 11745419407) (lf 9002641686692668473352) (lf 11745419407) (lf 11745419407)) (node (lf 51132995625029) (lf 9076743931454231822374) (lf 51132995625029) (lf 51132995625029)) (lf 114852675792889672658288700)) (node (node (lf 927828394321764486) (lf 8043555122140730982430) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 16711622825) (lf 6124958620587021942796) (lf 16711622825) (lf 16711622825)) (lf 121510733439131) (lf 3326231)) (node (node (lf 50031738740763) (lf 9150566947541339553850) (lf 50031738740763) (lf 50031738740763)) (node (lf 1548465) (lf 9224065669270903930894) (lf 1548465) (lf 1548465)) (lf 1826977) (lf 3539273)) (node (node (lf 1026919682362613892) (lf 11007172644) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 113263389532354) (lf 111061009776666) (lf 113263389532354) (lf 113263389532354)) (lf 68727329169461) (lf 3416479))) (node (node (node (lf 1812062219) (lf 7896026202248525037592) (lf 1812062219) (lf 1812062219)) (node (lf 16174686377) (lf 7748326140072920563720) (lf 16174686377) (lf 16174686377)) (node (lf 16443416773) (lf 115461874925636) (lf 16443416773) (lf 16443416773)) (lf 17114816703)) (node (node (lf 114908697043081) (lf 7896044219945569435678) (lf 114908697043081) (lf 114908697043081)) (node (lf 4094124085) (lf 9224065668171392303116) (lf 4094124085) (lf 4094124085)) (lf 9224371956933029675162) (lf 3227941)) (node (node (lf 1286173) (lf 1107974028146950152) (lf 1286173) (lf 1286173)) (node (lf 46734143692805) (lf 107761669537806) (lf 46734143692805) (lf 46734143692805)) (lf 1892547) (lf 3391829)) (node (node (lf 31338833174565) (lf 1157560355305472038) (lf 31338833174565) (lf 31338833174565)) (node (lf 990906280989769924) (lf 9224470999834437779482) (lf 990906280989769924) (lf 990906280989769924)) (lf 9298276040562678857908) (lf 981891931754414110))))) (node (node (node (node (node (lf 17314168836) (lf 963877534855512118) (lf 17314168836) (lf 17314168836)) (node (lf 101716168335525) (lf 107762944933956) (lf 101716168335525) (lf 101716168335525)) (node (lf 1695823) (lf 91270471270436) (lf 1695823) (lf 1695823)) (lf 140204444672215)) (node (node (lf 15944059559941) (lf 7896125281440327368728) (lf 15944059559941) (lf 15944059559941)) (node (lf 20535787574) (lf 6125057697579801018376) (lf 20535787574) (lf 20535787574)) (node (lf 7986667603) (lf 13154222148) (lf 7986667603) (lf 7986667603)) (lf 2105473)) (node (node (lf 1269907) (lf 9371783745845017919518) (lf 1269907) (lf 1269907)) (node (lf 4094009373) (lf 90169349013516) (lf 4094009373) (lf 4094009373)) (lf 6241869901) (lf 3227943)) (node (node (lf 10537361549) (lf 1157515273583230988) (lf 10537361549) (lf 10537361549)) (node (lf 1459212463857246212) (lf 7748542316153569624078) (lf 1459212463857246212) (lf 1459212463857246212)) (lf 15369543845) (lf 3539291))) (node (node (node (lf 11074084997) (lf 6346391609265000529936) (lf 11074084997) (lf 11074084997)) (node (lf 1523884) (lf 1157560358258262098) (lf 1523884) (lf 1523884)) (node (lf 5436416017) (lf 115459727441956) (lf 5436416017) (lf 5436416017)) (lf 136905775325369)) (node (node (lf 918820095555379332) (lf 6862972507520915324956) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 450599) (lf 7453367386077380771848) (lf 450599) (lf 450599)) (node (lf 8120901717) (lf 135253487173706) (lf 8120901717) (lf 8120901717)) (lf 3285391)) (node (node (lf 954862087250788484) (lf 7896026213243641315372) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 4228309039) (lf 9002893890470824935436) (lf 4228309039) (lf 4228309039)) (lf 16980353181) (lf 3309875)) (node (node (lf 122606218076303) (lf 909815644944941070) (lf 122606218076303) (lf 122606218076303)) (node (lf 5436416069) (lf 1107963581578444814) (lf 5436416069) (lf 5436416069)) (lf 16174932143) (lf 3244397))) (node (node (node (lf 22541666164741) (lf 9371765723749927010320) (lf 22541666164741) (lf 22541666164741)) (node (lf 1360121175480778766) (lf 1126035157578367094) (lf 1360121175480778766) (lf 1360121175480778766)) (node (lf 185823505580115) (lf 9076680881059448520742) (lf 185823505580115) (lf 185823505580115)) (lf 140204578660539)) (node (node (lf 9961593097067841052682) (lf 8043735265026314502172) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 3825541145) (lf 9224317867551502254088) (lf 3825541145) (lf 3825541145)) (node (lf 51133398278219) (lf 16778215532) (lf 51133398278219) (lf 51133398278219)) (lf 3293455)) (node (node (lf 119309428007049) (lf 8855401025763917086774) (lf 119309428007049) (lf 119309428007049)) (node (lf 9371806279240076607646) (lf 1098955282677858316) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 14966972575) (lf 3195205)) (node (node (lf 29140078370853) (lf 10805788698) (lf 29140078370853) (lf 29140078370853)) (node (lf 58829979639883) (lf 91269800181786) (lf 58829979639883) (lf 58829979639883)) (lf 16577896691) (lf 3424633))) (node (node (node (lf 110512261177481) (lf 7526983234382605828120) (lf 110512261177481) (lf 110512261177481)) (node (lf 7583703081) (lf 6124958618387998687240) (lf 7583703081) (lf 7583703081)) (node (lf 119311307530437) (lf 137450094542886) (lf 119311307530437) (lf 119311307530437)) (lf 1153060609606779068)) (node (node (lf 9346855575561) (lf 8043591150937750011934) (lf 9346855575561) (lf 9346855575561)) (node (lf 67624059232283) (lf 639588120148426764) (lf 67624059232283) (lf 67624059232283)) (lf 138003676356819) (lf 3522841)) (node (node (lf 10404369013426501148682) (lf 725156514947497992) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 2105529) (lf 738668411462385678) (lf 2105529) (lf 2105529)) (lf 1777873) (lf 3293515)) (node (node (lf 161631833489447) (lf 882796797234806822) (lf 161631833489447) (lf 161631833489447)) (node (lf 59928551710789) (lf 9002956948562189631514) (lf 59928551710789) (lf 59928551710789)) (lf 139104933028053) (lf 3408255)))) (node (node (node (node (lf 1597575) (lf 981896882039767116) (lf 1597575) (lf 1597575)) (node (lf 97318121808009) (lf 13557309514) (lf 97318121808009) (lf 97318121808009)) (node (lf 6375989263) (lf 9224119724561060380708) (lf 6375989263) (lf 6375989263)) (lf 140204310192311)) (node (node (lf 42334217707533) (lf 6641539521041959993372) (lf 42334217707533) (lf 42334217707533)) (node (lf 7852171301) (lf 90169080578056) (lf 7852171301) (lf 7852171301)) (node (lf 974935) (lf 1098986069003436100) (lf 974935) (lf 974935)) (lf 1056881)) (node (node (lf 12147957907) (lf 7896125284738862252062) (lf 12147957907) (lf 12147957907)) (node (lf 12685107357) (lf 7231871351402665394188) (lf 12685107357) (lf 12685107357)) (lf 6241820701) (lf 3408169)) (node (node (lf 121506572230797) (lf 945844441829752844) (lf 121506572230797) (lf 121506572230797)) (node (lf 117111747289221) (lf 9076707889463073259534) (lf 117111747289221) (lf 117111747289221)) (lf 16577781927) (lf 3440993))) (node (node (node (lf 13221601413) (lf 7379409277394614468624) (lf 13221601413) (lf 13221601413)) (node (lf 59926403915789) (lf 17248977012) (lf 59926403915789) (lf 59926403915789)) (node (lf 16174948559) (lf 11006738468) (lf 16174948559) (lf 16174948559)) (lf 2056315)) (node (node (lf 1171471) (lf 7527091322972686172188) (lf 1171471) (lf 1171471)) (node (lf 135802102669479) (lf 9002893888271801679880) (lf 135802102669479) (lf 135802102669479)) (node (lf 8120901657) (lf 1126010965705195594) (lf 8120901657) (lf 8120901657)) (lf 3350935)) (node (node (lf 5838725145) (lf 8043708253324154880046) (lf 5838725145) (lf 5838725145)) (node (lf 8523341871) (lf 909804097791148044) (lf 8523341871) (lf 8523341871)) (lf 6376087583) (lf 3359035)) (node (node (lf 8191210140627843104910) (lf 88520216379406) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 114912455598217) (lf 9224480000436622770190) (lf 114912455598217) (lf 114912455598217)) (lf 17114456239) (lf 3441009))) (node (node (node (lf 40134926016521) (lf 8043744265628499492880) (lf 40134926016521) (lf 40134926016521)) (node (lf 12819226791) (lf 6051162634893771505672) (lf 12819226791) (lf 12819226791)) (node (lf 8929206034056162730178) (lf 909818391442309158) (lf 8929206034056162730178) (lf 8929206034056162730178)) (lf 1144052860663316666)) (node (node (lf 113809185431687) (lf 9298140883638609985564) (lf 113809185431687) (lf 113809185431687)) (node (lf 12416639145) (lf 137448081276936) (lf 12416639145) (lf 12416639145)) (node (lf 67626072694859) (lf 1126035154961088620) (lf 67626072694859) (lf 67626072694859)) (lf 3457297)) (node (node (lf 32437673631771) (lf 9298276005921082507318) (lf 32437673631771) (lf 32437673631771)) (node (lf 96718788214909369626001440) (lf 6125012664882062114830) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 761945) (lf 3162439)) (node (node (lf 1315079681179164676) (lf 1107974029354909722) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 12175328519692063703115) (lf 9224119719063502241818) (lf 12175328519692063703115) (lf 12175328519692063703115)) (lf 16577880275) (lf 3539321))) (node (node (node (lf 7379454313395251101828) (lf 7379454317788934766616) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 11879702697) (lf 78074452492296) (lf 11879702697) (lf 11879702697)) (node (lf 14832804051) (lf 9076897053841562697766) (lf 14832804051) (lf 14832804051)) (lf 14093889002893577470014)) (node (node (lf 82209907429036952849055752) (lf 7896026205547059920926) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 11585104751533025091610) (lf 6125012663782550487052) (lf 11585104751533025091610) (lf 11585104751533025091610)) (lf 138003676356763) (lf 3293467)) (node (node (lf 120407194820755) (lf 747686057956655112) (lf 120407194820755) (lf 120407194820755)) (node (lf 9445588753034933305504) (lf 91268994875406) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 1712289) (lf 3539277)) (node (node (lf 819750800968704134) (lf 945847189870624806) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 100344827939109294114947084) (lf 134150754304026) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 139104664461493) (lf 981891931351760920)))) (node (node (node (node (lf 872488965) (lf 7526956208386795044880) (lf 872488965) (lf 872488965)) (node (lf 792726454291169416) (lf 1126010968322555978) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 14966972619) (lf 882795694166409252) (lf 14966972619) (lf 14966972619)) (lf 9150697582724241866934)) (node (node (lf 81000834017453136196747268) (lf 7600770212876601507868) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 16443187381) (lf 7231871349203642138632) (lf 16443187381) (lf 16443187381)) (node (lf 122060287959250) (lf 9224480030123436720196) (lf 122060287959250) (lf 122060287959250)) (lf 2105585)) (node (node (lf 14295670931) (lf 8043744273325080887326) (lf 14295670931) (lf 14295670931)) (node (lf 16980091061) (lf 747674511205515276) (lf 16980091061) (lf 16980091061)) (lf 14832853197) (lf 3522861)) (node (node (lf 1302559) (lf 1098966829160628236) (lf 1302559) (lf 1302559)) (node (lf 8412670170696942895236) (lf 9002956941965119864846) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 68727060930667) (lf 3539297))) (node (node (node (lf 9597689991) (lf 6715371526736136437776) (lf 9597689991) (lf 9597689991)) (node (lf 12684992677) (lf 16778535034) (lf 12684992677) (lf 12684992677)) (node (lf 14027432081) (lf 1107975676206350372) (lf 14027432081) (lf 14027432081)) (lf 69827243630683)) (node (node (lf 25840603766799) (lf 7600896313666168111132) (lf 25840603766799) (lf 25840603766799)) (node (lf 135252682408119) (lf 909801898767892488) (lf 135252682408119) (lf 135252682408119)) (node (lf 14564384921) (lf 14093746258) (lf 14564384921) (lf 14564384921)) (lf 3514795)) (node (node (lf 152837887868952) (lf 8043618185729653817398) (lf 152837887868952) (lf 152837887868952)) (node (lf 12819325087) (lf 115458116829196) (lf 12819325087) (lf 12819325087)) (lf 14967070935) (lf 3375425)) (node (node (lf 270365) (lf 738678859909857306) (lf 270365) (lf 270365)) (node (lf 114362699776136) (lf 7748371185964799000602) (lf 114362699776136) (lf 114362699776136)) (lf 139654084542638) (lf 3539313))) (node (node (node (lf 84122371432583) (lf 6862891440528599253016) (lf 84122371432583) (lf 84122371432583)) (node (lf 1564847) (lf 7748263089678137262088) (lf 1564847) (lf 1564847)) (node (lf 8929206034056095482002) (lf 115459861659686) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 68727732084845)) (node (node (lf 96217938911367) (lf 6862963501421172195358) (lf 96217938911367) (lf 96217938911367)) (node (lf 12416622745) (lf 9224470989938833129480) (lf 12416622745) (lf 12416622745)) (lf 104576584825608357357895706) (lf 3227927)) (node (node (lf 50031738724379) (lf 8043735281518988918842) (lf 50031738724379) (lf 50031738724379)) (node (lf 1564833) (lf 693632415188598798) (lf 1564833) (lf 1564833)) (lf 1827033) (lf 3293511)) (node (node (lf 125906229502117) (lf 909817295487451172) (lf 125906229502117) (lf 125906229502117)) (node (lf 12175328519692063694858) (lf 882790196608270362) (lf 12175328519692063694858) (lf 12175328519692063694858)) (lf 68727597867093) (lf 3277179))) (node (node (node (lf 1006739467) (lf 7527055291976643887128) (lf 1006739467) (lf 1006739467)) (node (lf 11879686289) (lf 6051225685288554807304) (lf 11879686289) (lf 11879686289)) (node (lf 14564368581) (lf 909834884116725828) (lf 14564368581) (lf 14564368581)) (lf 17114816759)) (node (node (lf 97316511015049) (lf 7527109338470707314718) (lf 97316511015049) (lf 97316511015049)) (node (lf 16845889723) (lf 84671790792716) (lf 16845889723) (lf 16845889723)) (lf 138003407790235) (lf 3522847)) (node (node (lf 981886983952629915) (lf 10805641224) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1613893) (lf 9224119712466432475150) (lf 1613893) (lf 1613893)) (lf 1990885) (lf 3277139)) (node (node (lf 1035927981531652230) (lf 141298385125414) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 112713566560397) (lf 1107970178648211482) (lf 112713566560397) (lf 112713566560397)) (lf 9298276040563618382004) (lf 878294296917508126)))) (node (node (node (node (lf 4630618117) (lf 6715317483540607893520) (lf 4630618117) (lf 4630618117)) (node (lf 12550791341) (lf 17248698450) (lf 12550791341) (lf 12550791341)) (node (lf 999913480378728590) (lf 111061680865316) (lf 999913480378728590) (lf 999913480378728590)) (lf 113643749955258445950812216)) (node (node (lf 112711552868493) (lf 8855148809891132719132) (lf 112711552868493) (lf 112711552868493)) (node (lf 1098981675520925860) (lf 747672312182259720) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 135254830145746) (lf 9076743951245441122378) (lf 135254830145746) (lf 135254830145746)) (lf 3219847)) (node (node (lf 14295670941) (lf 9371927861033094037534) (lf 14295670941) (lf 14295670941)) (node (lf 4228341815) (lf 7453367388276404027404) (lf 4228341815) (lf 4228341815)) (lf 16980353237) (lf 3162419)) (node (node (lf 52228882915343) (lf 738678859104550926) (lf 52228882915343) (lf 52228882915343)) (node (lf 21878128712) (lf 134149948997646) (lf 21878128712) (lf 21878128712)) (lf 13429734148749316948012) (lf 3260771))) (node (node (node (lf 1122313) (lf 8043564121643404345360) (lf 1122313) (lf 1122313)) (node (lf 846773498580074636) (lf 141303753916524) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1728595) (lf 7453367402570055188518) (lf 1728595) (lf 1728595)) (lf 13946306040904549089338)) (node (node (lf 43432789794827) (lf 9150422815860589019164) (lf 43432789794827) (lf 43432789794827)) (node (lf 3825655833) (lf 115457848393736) (lf 3825655833) (lf 3825655833)) (node (lf 16711885001) (lf 1098993765584830546) (lf 16711885001) (lf 16711885001)) (lf 3178765)) (node (node (lf 10330573028833030774792) (lf 9371864823832450269238) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 17114325175) (lf 9396125708) (lf 17114325175) (lf 17114325175)) (lf 14967038159) (lf 3506497)) (node (node (lf 1319069) (lf 909815645750247450) (lf 1319069) (lf 1319069)) (node (lf 50033081294923) (lf 9224110711864247484442) (lf 50033081294923) (lf 50033081294923)) (lf 13577380161132188794928) (lf 3252619))) (node (node (node (lf 110512261111943) (lf 6198817661073102192664) (lf 110512261111943) (lf 110512261111943)) (node (lf 3288719401) (lf 9076428662987640897544) (lf 3288719401) (lf 3288719401)) (node (lf 64327135158341) (lf 9224317884044176670758) (lf 64327135158341) (lf 64327135158341)) (lf 114852675792889672121417788)) (node (node (lf 927837190414786694) (lf 7527055295275178770462) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 16711622809) (lf 7231763265011608305676) (lf 16711622809) (lf 16711622809)) (lf 138003542139083) (lf 3408153)) (node (node (lf 50031738707979) (lf 9298140900131284402234) (lf 50031738707979) (lf 50031738707979)) (node (lf 1548449) (lf 6125057700878335901710) (lf 1548449) (lf 1548449)) (lf 1810649) (lf 3162443)) (node (node (lf 1026919682631049348) (lf 90170758889508) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 119860459299010) (lf 9002920919765170602010) (lf 119860459299010) (lf 119860459299010)) (lf 1675407238955171892) (lf 3506557))) (node (node (node (lf 5033287691) (lf 9371765728147973521432) (lf 5033287691) (lf 5033287691)) (node (lf 16174686353) (lf 84671522357256) (lf 16174686353) (lf 16174686353)) (node (lf 9003002018649834406084) (lf 945863681135755332) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 17114783967)) (node (node (lf 6493974569610265067656) (lf 8043618172535514284062) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 4094124061) (lf 6125057699778824273932) (lf 4094124061) (lf 4094124061)) (lf 9224371956933029609626) (lf 3260709)) (node (node (lf 33537051025421) (lf 1125988426656464904) (lf 33537051025421) (lf 33537051025421)) (node (lf 46734412128261) (lf 882783599538503694) (lf 46734412128261) (lf 46734412128261)) (lf 1990851) (lf 3473749)) (node (node (lf 22542605918217) (lf 1125991177113255974) (lf 22542605918217) (lf 22542605918217)) (node (lf 936861435992506508) (lf 9224480007033692536858) (lf 936861435992506508) (lf 936861435992506508)) (lf 2023543) (lf 981891932425502760))))) (node (node (node (node (node (lf 1106053) (lf 981891933365026870) (lf 1106053) (lf 1106053)) (node (lf 92919941079177) (lf 141300398391364) (lf 92919941079177) (lf 92919941079177)) (node (lf 5436465227) (lf 747687705345048612) (lf 5436465227) (lf 5436465227)) (lf 140204444672183)) (node (node (lf 42332338626565) (lf 7896134288639582126104) (lf 42332338626565) (lf 42332338626565)) (node (lf 1482805) (lf 7231862342004387381256) (lf 1482805) (lf 1482805)) (node (lf 712787) (lf 134153572876356) (lf 712787) (lf 712787)) (lf 1056895)) (node (node (lf 1728659) (lf 7896107270340352737310) (lf 1728659) (lf 1728659)) (node (lf 8389107741) (lf 738667311950757900) (lf 8389107741) (lf 8389107741)) (lf 8389369947) (lf 3260711)) (node (node (lf 12684861595) (lf 747686058225090572) (lf 12684861595) (lf 12684861595)) (node (lf 117111747322053) (lf 111060204470286) (lf 117111747322053) (lf 117111747322053)) (lf 134155788124324) (lf 3318163))) (node (node (node (lf 13221568645) (lf 6420178585559972954128) (lf 13221568645) (lf 13221568645)) (node (lf 1523886) (lf 1126015366369067090) (lf 1523886) (lf 1523886)) (node (lf 7583965201) (lf 945846088949710884) (lf 7583965201) (lf 7583965201)) (lf 9445854497302812229816)) (node (node (lf 918828891648401540) (lf 6862999529118679597084) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 7986405415) (lf 7748515291257270468616) (lf 7986405415) (lf 7986405415)) (node (lf 5973385241) (lf 137452510462026) (lf 5973385241) (lf 5973385241)) (lf 3293443)) (node (node (lf 954862087519223940) (lf 9371765739143089799212) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 4228309023) (lf 9224254819355742208012) (lf 4228309023) (lf 4228309023)) (lf 6376087639) (lf 3326259)) (node (node (lf 855771900802187406) (lf 945844441963970574) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 5973286981) (lf 1125977980356362254) (lf 5973286981) (lf 5973286981)) (lf 17114652879) (lf 3309933))) (node (node (node (lf 40133852209157) (lf 8043618164838932889616) (lf 40133852209157) (lf 40133852209157)) (node (lf 11879702695) (lf 1157562559697469558) (lf 11879702695) (lf 11879702695)) (node (lf 185823505596499) (lf 9224254833649393369126) (lf 185823505596499) (lf 185823505596499)) (lf 138005018534075)) (node (node (lf 9961593105864873598986) (lf 8043744272225569259548) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 8120639529) (lf 9127690248) (lf 8120639529) (lf 8120639529)) (node (lf 67626206978075) (lf 135256305746036) (lf 67626206978075) (lf 67626206978075)) (lf 3326223)) (node (node (lf 972878685320454280) (lf 9298122883533751631926) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 516153) (lf 1125976880844734476) (lf 516153) (lf 516153)) (lf 17114587295) (lf 3260741)) (node (node (lf 29139809902597) (lf 10335821850) (lf 29139809902597) (lf 29139809902597)) (node (lf 50033081278475) (lf 747682207786909722) (lf 50033081278475) (lf 50033081278475)) (lf 16846332147) (lf 3449251))) (node (node (node (lf 110512261243017) (lf 7895918115857467949080) (lf 110512261243017) (lf 110512261243017)) (node (lf 7583703057) (lf 7231763262812585050120) (lf 7583703057) (lf 7583703057)) (node (lf 14564368595) (lf 1098969576329019430) (lf 14564368595) (lf 14564368595)) (lf 1153060609204125884)) (node (node (lf 82209907356971112272592904) (lf 6863008537417445982238) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 4228341787) (lf 9076437672385918910476) (lf 4228341787) (lf 4228341787)) (lf 122610245066907) (lf 3195163)) (node (node (lf 102815008792731) (lf 725157614459142152) (lf 102815008792731) (lf 102815008792731)) (node (lf 1450145) (lf 7231871352502177021966) (lf 1450145) (lf 1450145)) (lf 2105561) (lf 3342667)) (node (node (lf 161631833538599) (lf 909818394999078950) (lf 161631833538599) (lf 161631833538599)) (node (lf 42336231399437) (lf 9076743924857162055706) (lf 42336231399437) (lf 42336231399437)) (lf 139104933028021) (lf 3506559)))) (node (node (node (node (lf 1597587) (lf 1135026965952036954) (lf 1597587) (lf 1597587)) (node (lf 101716168319113) (lf 17248632906) (lf 101716168319113) (lf 101716168319113)) (node (lf 14027448523) (lf 7453367401470543560740) (lf 14027448523) (lf 14027448523)) (lf 9372063017957968363734)) (node (node (lf 42333143932933) (lf 6715326497336932417564) (lf 42333143932933) (lf 42333143932933)) (node (lf 11363716799950966136868) (lf 738665112927502344) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 135804250415315) (lf 1107993268392394820) (lf 135804250415315) (lf 135804250415315)) (lf 2105599)) (node (node (lf 14295441555) (lf 8043699237328807100446) (lf 14295441555) (lf 14295441555)) (node (lf 16980091067) (lf 7453232280287582666764) (lf 16980091067) (lf 16980091067)) (lf 6241755165) (lf 3457321)) (node (node (lf 12684861581) (lf 1157540562351046668) (lf 12684861581) (lf 12684861581)) (node (lf 8412670172896167502018) (lf 9224281842053018107918) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 8255283307) (lf 3473761))) (node (node (node (lf 1351813) (lf 7526983229984559317008) (lf 1351813) (lf 1351813)) (node (lf 11068532865973856010252) (lf 16510099574) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 14027448465) (lf 134151425392676) (lf 14027448465) (lf 14027448465)) (lf 69827377979483)) (node (node (lf 17043571204107) (lf 7896026204447548293148) (lf 17043571204107) (lf 17043571204107)) (node (lf 135802505322663) (lf 9076680864566774104072) (lf 135802505322663) (lf 135802505322663)) (node (lf 14564384981) (lf 9076897073632771997770) (lf 14564384981) (lf 14564384981)) (lf 3416479)) (node (node (lf 5838921753) (lf 9371765743541136310324) (lf 5838921753) (lf 5838921753)) (node (lf 8523341855) (lf 9002920912068589207564) (lf 8523341855) (lf 8523341855)) (lf 8523604055) (lf 3440955)) (node (node (lf 999903581619609742) (lf 1107974028549603342) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 119310502109321) (lf 6125057707475405668378) (lf 119310502109321) (lf 119310502109321)) (lf 139654084739278) (lf 3457393))) (node (node (node (lf 40134926082057) (lf 5829873772398985314328) (lf 40134926082057) (lf 40134926082057)) (node (lf 11745419407) (lf 6124949611188743929864) (lf 11745419407) (lf 11745419407)) (node (lf 8043744303020015894674) (lf 9002920926362240368678) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 1135045111048782010)) (node (node (lf 96217938927759) (lf 9371927859933582409756) (lf 96217938927759) (lf 96217938927759)) (node (lf 12416639129) (lf 1098953083654602760) (lf 12416639129) (lf 12416639129)) (node (lf 50033349713947) (lf 9224480056511715786868) (lf 50033349713947) (lf 50033349713947)) (lf 3490065)) (node (node (lf 50029859676187) (lf 9372062982216054931510) (lf 50029859676187) (lf 50029859676187)) (node (lf 1564861) (lf 7231817309306648477710) (lf 1564861) (lf 1564861)) (lf 1056857) (lf 3211591)) (node (node (lf 1315079681447600132) (lf 1157560354500165658) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 12175256455500821782538) (lf 7453367395972985421850) (lf 12175256455500821782538) (lf 12175256455500821782538)) (lf 16846315731) (lf 3187075))) (node (node (node (lf 7379454317793297612932) (lf 7527028270378879615000) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 11879702673) (lf 639585921125171208) (lf 11879702673) (lf 11879702673)) (node (lf 134704470319301) (lf 9224471006431507546150) (lf 134704470319301) (lf 134704470319301)) (lf 115457138711704186634616894)) (node (node (lf 79724190736521) (lf 8043600158137004769310) (lf 79724190736521) (lf 79724190736521)) (node (lf 12685107355) (lf 7231817308207136849932) (lf 12685107355) (lf 12685107355)) (lf 138003407855819) (lf 3375389)) (node (node (lf 120409073901723) (lf 882794046778015752) (lf 120409073901723) (lf 120409073901723)) (node (lf 1614019) (lf 747675610717143054) (lf 1614019) (lf 1614019)) (lf 9445732885817342951584) (lf 3162451)) (node (node (lf 1035927981531660455) (lf 11141390374) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 114912724082885) (lf 135250265948186) (lf 114912724082885) (lf 114912724082885)) (lf 139104664330421) (lf 878288799225069596)))) (node (node (node (node (lf 2483101701) (lf 7895891089861657165840) (lf 2483101701) (lf 2483101701)) (node (lf 828755251310133384) (lf 14093533217) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 122609439694991) (lf 9076680879959936892964) (lf 122609439694991) (lf 122609439694991)) (lf 9372063017957162926262)) (node (node (lf 95117487743109) (lf 7822131141761518780444) (lf 95117487743109) (lf 95117487743109)) (node (lf 12685058213) (lf 7453232278088559411208) (lf 12685058213) (lf 12685058213)) (node (lf 1108007568621101266) (lf 115462277578826) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 3162371)) (node (node (lf 14295474329) (lf 8855419026968287068190) (lf 14295474329) (lf 14295474329)) (node (lf 12684992669) (lf 9002758782482003574796) (lf 12684992669) (lf 12684992669)) (lf 16980353243) (lf 3359023)) (node (node (lf 2080595983) (lf 1107974028415385612) (lf 2080595983) (lf 2080595983)) (node (lf 8412670172895966150788) (lf 9076743918260092289038) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 68727060930637) (lf 3162467))) (node (node (node (lf 11208302727) (lf 7895963147455695224848) (lf 11208302727) (lf 11208302727)) (node (lf 11611185293) (lf 17249026170) (lf 11611185293) (lf 11611185293)) (node (lf 16174948553) (lf 1125990074984267812) (lf 16174948553) (lf 16174948553)) (lf 69827243499579)) (node (node (lf 43432789811215) (lf 7822257242551085383708) (lf 43432789811215) (lf 43432789811215)) (node (lf 135252279746726) (lf 9002920909869565952008) (lf 135252279746726) (lf 135252279746726)) (node (lf 14564368585) (lf 134154512400466) (lf 14564368585) (lf 14564368585)) (lf 3547567)) (node (node (lf 152837888065560) (lf 7896107283534492270646) (lf 152837888065560) (lf 152837888065560)) (node (lf 17114325179) (lf 945832894810177548) (lf 17114325179) (lf 17114325179)) (lf 14967070927) (lf 3408193)) (node (node (lf 270361) (lf 747686059164614682) (lf 270361) (lf 270361)) (node (lf 118760746287240) (lf 90170288537626) (lf 118760746287240) (lf 118760746287240)) (lf 139653413453998) (lf 3178869))) (node (node (node (lf 92918464454791) (lf 7526974227183351070744) (lf 92918464454791) (lf 92918464454791)) (node (lf 1433743) (lf 76974940848136) (lf 1433743) (lf 1433743)) (node (lf 1744981) (lf 945847188461338662) (lf 1744981) (lf 1744981)) (lf 68727732084829)) (node (node (lf 113810124955783) (lf 7527046288075924013086) (lf 113810124955783) (lf 113810124955783)) (node (lf 16711622837) (lf 5682236762817187397644) (lf 16711622837) (lf 16711622837)) (lf 121510733439179) (lf 3277079)) (node (node (lf 32437673615371) (lf 8043744288718243676218) (lf 32437673615371) (lf 32437673615371)) (node (lf 2105535) (lf 9002704740385986658318) (lf 2105535) (lf 2105535)) (lf 1827025) (lf 3342663)) (node (node (lf 810742502202318980) (lf 909817293339967524) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 120410416455883) (lf 9076680874462378754074) (lf 120410416455883) (lf 120410416455883)) (lf 68727597867061) (lf 3309947))) (node (node (node (lf 1812045835) (lf 7379517368183718068248) (lf 1812045835) (lf 1812045835)) (node (lf 16174686381) (lf 6125012661583527231496) (lf 16174686381) (lf 16174686381)) (node (lf 16443449557) (lf 9002920942854914785348) (lf 16443449557) (lf 16443449557)) (lf 140204578889919)) (node (node (lf 114908697059465) (lf 7600896314765679738910) (lf 114908697059465) (lf 114908697059465)) (node (lf 16845856923) (lf 9002704739286475030540) (lf 16845856923) (lf 16845856923)) (lf 9224371956933029675210) (lf 3178789)) (node (node (lf 981886983818403986) (lf 17248092168) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 46734412161093) (lf 7453367389375915655182) (lf 46734412161093) (lf 46734412161093)) (lf 1876163) (lf 3293523)) (node (node (lf 1384489) (lf 1098969579348983846) (lf 1384489) (lf 1384489)) (node (lf 121509793849485) (lf 1125984577426128922) (lf 121509793849485) (lf 121509793849485)) (lf 9150688575524852891828) (lf 878300893987373086)))) (node (node (node (node (lf 4630814725) (lf 6862891436130552741904) (lf 4630814725) (lf 4630814725)) (node (lf 12483674284) (lf 115459526328402) (lf 12483674284) (lf 12483674284)) (node (lf 5436465225) (lf 909817291930681380) (lf 5436465225) (lf 5436465225)) (lf 13872528070710125068344)) (node (node (lf 112711552835717) (lf 9150296715071022415900) (lf 112711552835717) (lf 112711552835717)) (node (lf 1499191) (lf 9002758780282980319240) (lf 1499191) (lf 1499191)) (node (lf 5973401685) (lf 9224317903835385970762) (lf 5973401685) (lf 5973401685)) (lf 3227907)) (node (node (lf 810733705035399300) (lf 7379517376979811090472) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 4228341807) (lf 7748515293456293724172) (lf 4228341807) (lf 4228341807)) (lf 14832803997) (lf 3195187)) (node (node (lf 6375858207) (lf 747686058359308302) (lf 6375858207) (lf 6375858207)) (node (lf 21878194248) (lf 135249460641806) (lf 21878194248) (lf 21878194248)) (lf 13429788191944845393964) (lf 3309923))) (node (node (node (lf 13745036271621) (lf 7379517363785671557136) (lf 13745036271621) (lf 13745036271621)) (node (lf 1433647) (lf 137449758998636) (lf 1433647) (lf 1433647)) (node (lf 50033618231379) (lf 7748515307749944885286) (lf 50033618231379) (lf 50033618231379)) (lf 140204713140467)) (node (node (lf 43433863536651) (lf 9297996768450533867548) (lf 43433863536651) (lf 43433863536651)) (node (lf 3825639465) (lf 945830695786921992) (lf 3825639465) (lf 3825639465)) (node (lf 14564270233) (lf 1126015363751706706) (lf 14564270233) (lf 14564270233)) (lf 3244301)) (node (node (lf 12416393353) (lf 7896134305132256542774) (lf 12416393353) (lf 12416393353)) (node (lf 12819226783) (lf 134149814779916) (lf 12819226783) (lf 12819226783)) (lf 17114587351) (lf 3522881)) (node (node (lf 1319065) (lf 945844442769276954) (lf 1319065) (lf 1319065)) (node (lf 58829174317131) (lf 7231871359099246788634) (lf 58829174317131) (lf 58829174317131)) (lf 1657395039200477232) (lf 3309943))) (node (node (node (lf 92918464454789) (lf 6715326495137909162008) (lf 92918464454789) (lf 92918464454789)) (node (lf 3288719377) (lf 9224002615577585745928) (lf 3288719377) (lf 3288719377)) (node (lf 64327403610181) (lf 11140956198) (lf 64327403610181) (lf 64327403610181)) (lf 114852675792886373586534460)) (node (node (lf 927837191354318991) (lf 7895990176750040891422) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 9150418326558640242840) (lf 7453124193896525578252) (lf 9150418326558640242840) (lf 9150418326558640242840)) (lf 121510733373595) (lf 3424537)) (node (node (lf 10404224882845128286218) (lf 9371927876426256826426) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 2105533) (lf 7231862345302922264590) (lf 2105533) (lf 2105533)) (lf 1810641) (lf 3195211)) (node (node (lf 1368103) (lf 1107975679092113444) (lf 1368103) (lf 1368103)) (node (lf 119860593516738) (lf 9076707896060143026202) (lf 119860593516738) (lf 119860593516738)) (lf 139104664576213) (lf 3539325))) (node (node (node (lf 5033385995) (lf 8043618169236979400728) (lf 5033385995) (lf 5033385995)) (node (lf 3959873589) (lf 693629116653715464) (lf 3959873589) (lf 3959873589)) (node (lf 1761367) (lf 9002956971651933814852) (lf 1761367) (lf 1761367)) (lf 17114783935)) (node (node (lf 7674638256168252850316) (lf 8855274911780210950174) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 8389107771) (lf 7231862344203410636812) (lf 8389107771) (lf 8389107771)) (lf 9224362949183415074970) (lf 3309861)) (node (node (lf 51129237069837) (lf 725157614727577612) (lf 51129237069837) (lf 51129237069837)) (node (lf 1459212463857270853) (lf 9002893891570336563214) (lf 1459212463857270853) (lf 1459212463857270853)) (lf 133056343867586) (lf 3539285)) (node (node (lf 10920724715757726105608) (lf 909834887673495620) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 990906280989769868) (lf 7231871364596804927524) (lf 990906280989769868) (lf 990906280989769868)) (lf 69827109511255) (lf 981891932693938220))))) (node (node (node (node (node (lf 1204357) (lf 1144021519950659638) (lf 1204357) (lf 1204357)) (node (lf 97318121824393) (lf 1126007669787672644) (lf 97318121824393) (lf 97318121824393)) (node (lf 5436465167) (lf 9002758795676143108132) (lf 5436465167) (lf 5436465167)) (lf 136905775308983)) (node (node (lf 24740957921293) (lf 6346391615862070296604) (lf 24740957921293) (lf 24740957921293)) (node (lf 3825639461) (lf 7453223270889304653832) (lf 3825639461) (lf 3825639461)) (node (lf 7986667603) (lf 135253084520516) (lf 7986667603) (lf 7986667603)) (lf 1056893)) (node (node (lf 14161240211) (lf 8043681222930297585694) (lf 14161240211) (lf 14161240211)) (node (lf 12685107381) (lf 9076536751577721241612) (lf 12685107381) (lf 12685107381)) (lf 6241869853) (lf 3309863)) (node (node (lf 14832345243) (lf 882794047046451212) (lf 14832345243) (lf 14832345243)) (node (lf 125907840344261) (lf 909805197302775822) (lf 125907840344261) (lf 125907840344261)) (lf 2023655) (lf 3375457))) (node (node (node (lf 1155205) (lf 6715326490739862650896) (lf 1155205) (lf 1155205)) (node (lf 1417261) (lf 1319020) (lf 1417261) (lf 1417261)) (node (lf 14027448525) (lf 9076743930354720194596) (lf 14027448525) (lf 14027448525)) (lf 1153058410315055288)) (node (node (lf 918828892453732493) (lf 8043591149838238384156) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 974903) (lf 107761266884616) (lf 974903) (lf 974903)) (node (lf 8120901705) (lf 1098989367538319434) (lf 8120901705) (lf 8120901705)) (lf 3318163)) (node (node (lf 954862087519273092) (lf 8043618180232095678508) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 8523341879) (lf 7748542315054057996300) (lf 8523341879) (lf 8523341879)) (lf 6376087631) (lf 3391797)) (node (node (lf 999887088878043278) (lf 10805690382) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 4899512329) (lf 9076897040647423164430) (lf 4899512329) (lf 4899512329)) (lf 17114652847) (lf 3285391))) (node (node (node (lf 22541666230281) (lf 7600977371862391160848) (lf 22541666230281) (lf 22541666230281)) (node (lf 11879702671) (lf 5239505895649074839560) (lf 11879702671) (lf 11879702671)) (node (lf 120410953392339) (lf 7748542329347709157414) (lf 120410953392339) (lf 120410953392339)) (lf 1144052860663513306)) (node (node (lf 87420906365063) (lf 8855419025868775440412) (lf 87420906365063) (lf 87420906365063)) (node (lf 8120639513) (lf 134149546344456) (lf 8120639513) (lf 8120639513)) (node (lf 52232909905995) (lf 137455329034356) (lf 52232909905995) (lf 52232909905995)) (lf 3408145)) (node (node (lf 1269787) (lf 9150566945342316298294) (lf 1269787) (lf 1269787)) (node (lf 516145) (lf 9224470992137856385036) (lf 516145) (lf 516145)) (lf 9371950412022486253726) (lf 3293509)) (node (node (lf 1315079681447624741) (lf 17248239642) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 58829174300683) (lf 9002758790178584969242) (lf 58829174300683) (lf 58829174300683)) (lf 16443662547) (lf 3473785))) (node (node (node (lf 6198790635083801870468) (lf 8043492068447412797464) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 91882494582086001678942224) (lf 7453124191697502322696) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 121510330785989) (lf 1107976775717978150) (lf 121510330785989) (lf 121510330785989)) (lf 2089087)) (node (node (lf 82209907429036952849072140) (lf 7379517371482252951582) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 67624193450011) (lf 9224011624975863758860) (lf 67624193450011) (lf 67624193450011)) (lf 138003676356811) (lf 3244315)) (node (node (lf 120407060603027) (lf 725164211529007112) (lf 120407060603027) (lf 120407060603027)) (node (lf 2105521) (lf 7453232281387094294542) (lf 2105521) (lf 2105521)) (lf 1777825) (lf 3375437)) (node (node (lf 100617059377319) (lf 945847186716147745) (lf 100617059377319) (lf 100617059377319)) (node (lf 59928551710733) (lf 9224317877447106904090) (lf 59928551710733) (lf 59928551710733)) (lf 136905641074869) (lf 3539327)))) (node (node (node (node (lf 106662426886276) (lf 5829855753602429288464) (lf 106662426886276) (lf 106662426886276)) (node (lf 6789194545579406164104) (lf 111061479817290) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 114912858300559) (lf 7748515306650433257508) (lf 114912858300559) (lf 114912858300559)) (lf 9372063017957968363702)) (node (node (lf 42334217805837) (lf 6862900449926877265948) (lf 42334217805837) (lf 42334217805837)) (node (lf 12416622757) (lf 9076536749378697986056) (lf 12416622757) (lf 12416622757)) (node (lf 135804653068499) (lf 1126007667170312260) (lf 135804653068499) (lf 135804653068499)) (lf 2105597)) (node (node (lf 12147990675) (lf 8043708244528061857822) (lf 12147990675) (lf 12147990675)) (node (lf 12685058221) (lf 7748380185467472363532) (lf 12685058221) (lf 12685058221)) (lf 8389369885) (lf 3506473)) (node (node (lf 14832345229) (lf 10805673996) (lf 14832345229) (lf 14832345229)) (node (lf 7822338331541218279556) (lf 115458251046926) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 7315742795) (lf 3490145))) (node (node (node (lf 1613957) (lf 7895918111459421437968) (lf 1613957) (lf 1613957)) (node (lf 11879686309) (lf 17248993398) (lf 11879686309) (lf 11879686309)) (node (lf 14027432137) (lf 135250937036836) (lf 14027432137) (lf 14027432137)) (lf 69827377979451)) (node (node (lf 25839664226315) (lf 8043600157037493141532) (lf 25839664226315) (lf 25839664226315)) (node (lf 104465954168998) (lf 9224254817156718952456) (lf 104465954168998) (lf 104465954168998)) (node (lf 14564384969) (lf 9224471026222716846154) (lf 14564384969) (lf 14564384969)) (lf 3449251)) (node (node (lf 5838921759) (lf 8043618184630142189620) (lf 5838921759) (lf 5838921759)) (node (lf 12819325111) (lf 9076707888363561631756) (lf 12819325111) (lf 12819325111)) (lf 8523604047) (lf 3506491)) (node (node (lf 1318945) (lf 1157560353694859278) (lf 1318945) (lf 1318945)) (node (lf 118761216090308) (lf 7231862351899992031258) (lf 118761216090308) (lf 118761216090308)) (lf 139654084739246) (lf 3482023))) (node (node (node (lf 9740205152083120300036) (lf 6198808653873847435288) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 1433767) (lf 7231754255613330292744) (lf 1433767) (lf 1433767)) (node (lf 8929188018558074372242) (lf 9076707902657212792870) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 1144052310303523002)) (node (node (lf 113810124972175) (lf 7379454321087469649950) (lf 113810124972175) (lf 113810124972175)) (node (lf 16711622839) (lf 1107960283043561480) (lf 16711622839) (lf 16711622839)) (lf 67626072694811) (lf 3522833)) (node (node (lf 32437539397643) (lf 9372080996614564446262) (lf 32437539397643) (lf 32437539397643)) (node (lf 1564857) (lf 7748326143371455447054) (lf 1564857) (lf 1564857)) (lf 106390194915959185433296928) (lf 3227975)) (node (node (lf 99517413531813) (lf 747687708901818404) (lf 99517413531813) (lf 99517413531813)) (node (lf 12175328513094859710474) (lf 7748515301152875118618) (lf 12175328513094859710474) (lf 12175328513094859710474)) (lf 1126035163149394130) (lf 3219847))) (node (node (node (lf 7379454317793767399558) (lf 7895963151853741735960) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 16174686383) (lf 9002650693891923230728) (lf 16174686383) (lf 16174686383)) (node (lf 14295916741) (lf 7748542345840383574084) (lf 14295916741) (lf 14295916741)) (lf 14093889002893577273406)) (node (node (lf 97316511015053) (lf 9371765731446508404766) (lf 97316511015053) (lf 97316511015053)) (node (lf 16845873339) (lf 7453178237092054122508) (lf 16845873339) (lf 16845873339)) (lf 120410684874907) (lf 3391773)) (node (node (lf 837756402579759250) (lf 909815644542287880) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1663171) (lf 9002758783581515202574) (lf 1663171) (lf 1663171)) (lf 2900074) (lf 3195219)) (node (node (lf 1035923583082487942) (lf 17248337958) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 114912724082829) (lf 137449289236506) (lf 114912724082829) (lf 114912724082829)) (lf 9298276040563618513108) (lf 878304192388087836)))) (node (node (node (node (lf 4630585349) (lf 5829873768000938803216) (lf 4630585349) (lf 4630585349)) (node (lf 828759099802173576) (lf 14094180434) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 13893197967) (lf 9224254832549881741348) (lf 13893197967) (lf 13893197967)) (lf 9372058511608756486326)) (node (node (lf 95118293082253) (lf 7895918118056491204636) (lf 95118293082253) (lf 95118293082253)) (node (lf 16443220149) (lf 7748380183268449107976) (lf 16443220149) (lf 16443220149)) (node (lf 135254427492562) (lf 945866979670638666) (lf 135254427492562) (lf 135254427492562)) (lf 3187075)) (node (node (lf 14295670937) (lf 9150566932148176764958) (lf 14295670937) (lf 14295670937)) (node (lf 16980091053) (lf 9076545758776975998988) (lf 16980091053) (lf 16980091053)) (lf 14832853149) (lf 3440943)) (node (node (lf 4228112411) (lf 1125988426924900364) (lf 4228112411) (lf 4228112411)) (node (lf 5839118409) (lf 9224317870850037137422) (lf 5839118409) (lf 5839118409)) (lf 68727060930605) (lf 3195235))) (node (node (node (lf 11208351879) (lf 7527046280379342618640) (lf 11208351879) (lf 11208351879)) (node (lf 12684992653) (lf 141303619682412) (lf 12684992653) (lf 12684992653)) (node (lf 14027399313) (lf 9076897052742051069988) (lf 14027399313) (lf 14027399313)) (lf 67627146502203)) (node (node (lf 43433863553039) (lf 8043618171436002656284) (lf 43433863553039) (lf 43433863553039)) (node (lf 1107989974287311014) (lf 9076707886164538376200) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 16711885013) (lf 135254024044626) (lf 16711885013) (lf 16711885013)) (lf 3178761)) (node (node (lf 152837888065566) (lf 9371846809433940754486) (lf 152837888065566) (lf 152837888065566)) (node (lf 12819292335) (lf 9002956940865608237068) (lf 12819292335) (lf 12819292335)) (lf 17114587355) (lf 3440961)) (node (node (lf 270353) (lf 1157516374034399258) (lf 270353) (lf 270353)) (node (lf 118761216090248) (lf 738675008532152346) (lf 118761216090248) (lf 118761216090248)) (lf 1974385) (lf 3309941))) (node (node (node (lf 92919001325703) (lf 7895909108658213191704) (lf 92919001325703) (lf 92919001325703)) (node (lf 105015105872015) (lf 630578721870413832) (lf 105015105872015) (lf 105015105872015)) (node (lf 48933972369477) (lf 9002956955159259398182) (lf 48933972369477) (lf 48933972369477)) (lf 68727732084797)) (node (node (lf 783713206245908614) (lf 7895981169550786134046) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 12416524441) (lf 6051171644292049518604) (lf 12416524441) (lf 12416524441)) (lf 138003542139091) (lf 3293463)) (node (node (lf 50029859659787) (lf 8855419042361449857082) (lf 50029859659787) (lf 50029859659787)) (node (lf 1548473) (lf 9076491716680959082510) (lf 1548473) (lf 1548473)) (lf 2105567) (lf 3457353)) (node (node (lf 1026915284316102788) (lf 945846092506480676) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 981897982156300482) (lf 9224254827052323602458) (lf 981897982156300482) (lf 981897982156300482)) (lf 66528305913909) (lf 3391869))) (node (node (node (lf 5033271307) (lf 7527091320773662916632) (lf 5033271307) (lf 5033271307)) (node (lf 11879653521) (lf 7231817306008113594376) (lf 11879653521) (lf 11879653521)) (node (lf 14832804037) (lf 9224281871739832057924) (lf 14832804037) (lf 14832804037)) (lf 17114816735)) (node (node (lf 97316510998665) (lf 7822257243650597011486) (lf 97316510998665) (lf 97316510998665)) (node (lf 1126004373065261210) (lf 9076491715581447454732) (lf 1126004373065261210) (lf 1126004373065261210)) (lf 8191345281055680184474) (lf 3195173)) (node (node (lf 981886983952621714) (lf 88519813726216) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 42336097181701) (lf 7748515294555805351950) (lf 42336097181701) (lf 42336097181701)) (lf 1990887) (lf 3342675)) (node (node (lf 26940786663461) (lf 1107976778603741222) (lf 26940786663461) (lf 26940786663461)) (node (lf 114912724033677) (lf 9076897047244492931098) (lf 114912724033677) (lf 114912724033677)) (lf 9298262528114529304756) (lf 963877533244899358)))) (node (node (node (node (lf 9463472261) (lf 7895909104260166680592) (lf 9463472261) (lf 9463472261)) (node (lf 12483674284) (lf 1098993768604794962) (lf 12483674284) (lf 12483674284)) (node (lf 5436465169) (lf 9076707901557701165092) (lf 5436465169) (lf 5436465169)) (lf 136905775554777)) (node (node (lf 112711552966797) (lf 9297870667660967264284) (lf 112711552966797) (lf 112711552966797)) (node (lf 466999) (lf 9076545756577952743432) (lf 466999) (lf 466999)) (node (lf 5973401625) (lf 13556875338) (lf 5973401625) (lf 5973401625)) (lf 3252619)) (node (node (lf 954848893111255172) (lf 9371765736944066543656) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 4228341791) (lf 107761535320076) (lf 4228341791) (lf 4228341791)) (lf 16980353229) (lf 3227955)) (node (node (lf 86441664369572614550798350) (lf 1157516373229092878) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 21878194254) (lf 137448483930126) (lf 21878194254) (lf 21878194254)) (lf 17114734799) (lf 3342691))) (node (node (node (lf 22541129293829) (lf 7527091316375616405520) (lf 22541129293829) (lf 22541129293829)) (node (lf 26941189316623) (lf 141304022384748) (lf 26941189316623) (lf 26941189316623)) (node (lf 1522266157846528083) (lf 107763280150566) (lf 1522266157846528083) (lf 1522266157846528083)) (lf 140204578857179)) (node (node (lf 43433863667727) (lf 9371783744745506291740) (lf 43433863667727) (lf 43433863667727)) (node (lf 3825639449) (lf 9002956938666584981512) (lf 3825639449) (lf 3825639449)) (node (lf 16711884953) (lf 16375513196) (lf 16711884953) (lf 16711884953)) (lf 3211535)) (node (node (lf 14563877001) (lf 9150512902146787754038) (lf 14563877001) (lf 14563877001)) (node (lf 17114325167) (lf 135249326424076) (lf 17114325167) (lf 17114325167)) (lf 14967038111) (lf 3547567)) (node (node (lf 1319057) (lf 1157540563290570778) (lf 1319057) (lf 1319057)) (node (lf 58829979623499) (lf 7453232287984164061210) (lf 58829979623499) (lf 58829979623499)) (lf 13577380161132188794928) (lf 3375481))) (node (node (node (lf 92919001391241) (lf 6862900447727854010392) (lf 92919001391241) (lf 92919001391241)) (node (lf 7583703085) (lf 5682236760618164142088) (lf 7583703085) (lf 7583703085)) (node (lf 64327672045637) (lf 134151559610406) (lf 64327672045637) (lf 64327672045637)) (lf 139105067245789)) (node (node (lf 927837191354310790) (lf 8043564129339985739806) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 1531963) (lf 7748272099076415275020) (lf 1531963) (lf 1531963)) (lf 138003542139035) (lf 3473689)) (node (node (lf 10404368998033204142090) (lf 7896134317226884448332) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 1515697) (lf 7748371179367729233934) (lf 1515697) (lf 1515697)) (lf 2105565) (lf 3244363)) (node (node (lf 30239724216359) (lf 1157560355171254308) (lf 30239724216359) (lf 30239724216359)) (node (lf 1679437) (lf 115459056353306) (lf 1679437) (lf 1679437)) (lf 139104664576181) (lf 3359103))) (node (node (node (lf 1155085) (lf 7527172385566955733016) (lf 1155085) (lf 1155085)) (node (lf 20535754804) (lf 9076491713382424199176) (lf 20535754804) (lf 20535754804)) (node (lf 7986683991) (lf 9076743947946906239044) (lf 7986683991) (lf 7986683991)) (lf 140204310257855)) (node (node (lf 7674638256168252850312) (lf 9150422816960100646942) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 4094074909) (lf 7453223273088327909388) (lf 4094074909) (lf 4094074909)) (lf 9224371956382669815962) (lf 3326245)) (node (node (lf 85837127663781805736280076) (lf 725164211797442572) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1459208065542299652) (lf 9076680867865308987406) (lf 1459208065542299652) (lf 1459208065542299652)) (lf 16443547845) (lf 3359067)) (node (node (lf 10920724719606218129416) (lf 945863684692525124) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 990904631520952460) (lf 7453232293481722200100) (lf 990904631520952460) (lf 990904631520952460)) (lf 1684412239320891446) (lf 981891933230809140))))))
set_option maxRecDepth 524288 in
private def p29663 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x249404d809d013e210c458819b058a0b1c160891f10f624b40e7821900ae042c00748ef8b2a0dd450244a38afe06ae017839482ff1a3c346894f060a143c3498949084a09940db8691129a1a0c1b4817e83371a3c346894f060a143c3498949084a09940db8691129a1a0c1b485d3094605fe30e87c10f861ab435786ef0d921e2c0bf80e70a9e051c0cd80ab035623ba4bac975007615a42b283b69bd7093c0f94d3581d61b2435786dd02750676347868d129e1a0c2ab836906aa143c182854f02fe0d2c0ce81471a6925d6346869312921a3c4a785690abe28a42cb8595124a24ec6f689751bd6100403f809b013e210c45881b704ca143c1828de70d8e1ab437781809bdb1a34348894d0aca0d8c1638def1b1621ea4bac9750d1a1a444a6894109461a3c4a785d30d0618743e386b10e1a1f0c35786c90d26252451485951276165c49285690abe0d9c1ae8ded1bce100411d8387038228ac0ff85f9039e247a6f3c07f0136210c0db8de69be3337c3a54def858a0b1c48f806510f537b61318265123e018c4214deb8d1a1a4c4a4868f129e0e146f4c93b0b2a28a26f3c42501d51976182850f0c3a19743e087d78fb21f5a6f2c56906d20d9c04d81009bc71bf43a3c7850e8d1b8e35a86e28e8315bc3a08de18f9a1e526efc35d06aa26bc17b4d538b9a354a6eec07b079d376e222877380061dcc3d386a09bb3161c2d64dd78d261a3c34685ad0aee192235bc7cd0d6d354e347868d0c8e13c44d747098e12354c1ce4dd5820e003a6e9c68d0a8215b20d5c3550aae06aa6e4c1bb1b9137461b884929b93145c6e447278e4e0a326e7c1bb06160cbc1b54dcd8b0607626e5c21b0141372629a856c9b7f0db421485351b8636fc2b683d5096a0e522e0c693086a17026e3c5570ab20daa6e2c6930b81370e288851307291cd639a834a9b8312141cc4dbf8852106a6dec3d5083536ee081816e9b730db41c947338e660d2a6dbc1030239184630885770c291bb63ef86ec9b6b1ad43c94d1983ce0aba368cd190da136ce35787c29b6306ec290809f03211de63ec87788f1f1acc3c7854e9b5f154c20d47698f221da2399c7330fbf1f843ef46e58dca36b63e786d09b5730a42668c209b531f643934da7888636960b187710dcf1eec3734da388f20a6a4c1c98313020daa6d0c32f0449367e1c2847a8e531f143944d9d8b9215f26cdc385076136662e2857c9b2f073c6cac30f053506960dc81a49b27147c3324d91851e080c0ec476186da1d826a0cd410da1363e2c4857c9b1b12e46c54145837a12f40a24d8b837a05126c4c1b906660692380cd410e01361e3af87709b0b03146bf874e9b07161c2be4d8186de35d2381c0c50e0635fe3dd86c09afb0dbc1ee4d7b87be028a6bcc6730b0e185a6bbc3711aeb00e4007472b8fc21caa338c6850ce135ce343850f0696060439a8d718fb21bba6b7c68b0b7a0d2c3d687af0e711d8623784508d4700040b186e90d461d841e94d6d8ee235ae3dd87d09ad308d405047758b0215f2353c7750bb61a9c3db47a18f9a1e826b3cd1f03c135963cb856e9ac7161c3094d618e0a1b563d386d49abf15a41b48367013603f2689c5cb1a2535763c287528d3b1a740014d5b99da1b9a6acc19302c5355e00186a58d4e1a92355c6ab0e113556384839f1aa71aac3aa49af83ba26bc2e485871a251a6e34d874d073d354603c819502c6031437286bf8f9e1afa4d7c9af0d1e1a342b9864905be1a4c2b885af1a7f08f468849af8d261a3c34689af0b5a16cc2bb823d0c920b7c688c2a313bd29062048d3e93bf34440f249af8d261a3c34684031aa2192c32382df0aee17142e685af047a086c12a89af1a0e34646aa49af944627344d78a4100f2277c697c485073d277e3a687530d361a9c34c871d0e0e000c67d81e1002234bc4ef4d51880635442768a2f0d261a3c34682a51aaa1a6c38e828305be19242bb85af047a079438386a70ea6354a6aac74d1aa70e7c2418a1a9aa3100c347868d0abe155c27b85cd0c920b7c6a64d4f804a003a6a6ca2f1a0e1c7434d874d1a97122c1cf4d498906351e1cf8d45888a350e3a68d418f9e1dba69fc58f19d11d7e3dd875e9a7b01d469dc3830d2f1d0434b86958d2a000a69cc487088134de11a81da9a6b06a447746ff8d561bfa699c36f00560fcc1ca4d3199be1db266dc00319b60732697c1f503ad34b61528d2b89063472694c2811a36110a693c7850ee91e6e3cd856e9a4b15bc221879b8f36348e3d387729a4300b40ed4d1f8ade1c043e787969a3b11141418d1b8eea1e143914d198f9e1c7268bc2a519e715bc67982829a2b00ac0074d138d221a341b18355055e183a688c7010d361c741414d0f805a0492686c02d001d342e13f871d1a131a6c38081e29a0f0a941414d058f3615ba67cc10519f1340e38d8d018f9a1bd267fccfb19fb33cc2b74cfb85160a0235dc7cd0d7533e6017846f024933de2c78ce499a7334c3af4cf58ade0a04679c79b0e431e9c3904cf187a233be001875f19db1eec34e4ceb81da00cc06d4ce999c60f4a3b1c7850ec5339e1f183d099cb0f44671c69f0ebd338666a875c99bf1f343a04cdd8006336e37a87cd0d293366019800e99af1e5c66ac7cf0e991a7e34f87998f3215ba669c7bb0f3133463e78700999f1a4c346824f0b5d) (ReplayFast.packedGroup 6 0x1b1639886c48d871e1436147538f0a1d4c6a545a991d602d4420435d8b120d721b4c0351a9d0d764f78587145e0da46a9895d06aa0d742c385a9047a15e43488363056228d448187950f5610245068923138e247a3d5c8ef0fa10d761ae87ab0b0e27e23d5c22506d2377c083895d01561a4c34685690aca155c2c385b30f56106a491c4ef07b923be2fe893e8fa708d4200435d844a0da44ae80ab0d261a342b4855706ba0d542d9840308361f4c17b8923020e23bc49d49238bf608943a687cf0e3a28aa3d5c4990f551f4e1b485770d1e1a3427686468f570da42bc857706ba0d54229893b09da0bda3acc7a70fa5124627989ae86d316243ac894d06aa0d8c15885650aae12444ae80ab06d21e540d689490216257405586930d1e24a44a1894511d616a449e80b51082248c1118dd71262357c31787ab1271248e494868f128a1a4c4a182df0436248c2cb89df13e525364ae80ab0d261a342b48557047a16cc20d894912ba02ac2ab836906aa06b43ca823d044a0b7c11083630562159424885791476357c1ed84c1129928ee42080b311d525762c4895c8deb07342b78de10de928ae16f8a2a946f041c27a4a2b8f2a0a0a514c4c10889288e01881d6812b025411d47d19aaa079234fc69f0fa125762c3895c9437133c4924a05880635f23acc6910d1a15942ab8758938f0ba44e349cd83ca1a9600186a50e0d26a62b780030d4a1e724baca4513f2273417489de92bb26a4349868d04aa16cc112840305be25724a4c48b129125766a689ee929f08f44ef47598eb2124c308494d945e1e546958a1a9293121451149418c7635b4222493b8af215dc2778452926f0e7c496c0030e9a1f3c34c49258f36111248fc9ef0f2a277a48dcd1f03c5240e1b1835505621e54085479f8f3e15ba477c47d073d23360198d4e908f15e42b8802b072120e641c8847017e20b241dc6c1106202fc41d46c1816a02dc46f4071832a03140018ced0d8101be038800500dd22fe0d982c3027517762ee85e90af922c613980fc914304f409143b5887209ec07f43b38766158c1da487b884e36f232dc42f0a2615b22dec68b0b79049e182865a8243049c0038120908715442aa83fc8a1b12bc29d84290ad906060db80890a1a0602403c0031ab605723e3c5c706e2041423884508f8b1c240f147c387fa0e3a3e0c24d04490b1616281fe8f230fcc05146cd8f221b32073c265084a039a3dfc48508811ee60818d0c8de31e4437847af8b8615f23d6c57f0af91ea63d488cd117e056445047a98f52240c0a6895c8f57165451f46f3870a100235ac6b50de51ea60a9814b12351e564f782a5145d1e36017800e8eb30d8c1aa82af0b160aca1c9c58307251d5e182850f03660602386c7af0e191cde013823503ad066e0da819a8dbb1f1436e472b804e097a393c027001d1c4639b834a8ddf08d411046e1836a34d236dc7910dc11b3e01b800e8d97041422746b38d6606d4370813a8d631ac4365419b8276066c0c046c98c021c74363c7cf0f711abe1748cf28d431a8400146ad8042003a251c36d09451a0e007810309f117e62c081d88763002400282990b02047402b81d880b7016c1d844a388f2128a2f9c24d03dd174e35a86ce8b7f1cac3df455f99ae15ba253c58105323482210c9f3054a28ea1b3c7950add098e2b78cd3079d097e081800e833b378c0e4419b8dde1f6436d417f8f5e1d5a08dc5f90ae617ca08ac02319b1042e34986910d1e1a34341894f129225344ba89370842129c08a887b036a0b1c0bf892504be165c2df87ab0d5e1b7409d810b00fe1a3408a887b12ea24dc2b4836906ce00ec02481011085042e3468693129225d449b84210d222534347894f02fe24942cb868304be16fc3d686b10f1a1ce43d486ad0dde066c51b85d5125a045443d82c7036a042c253811b033a22c20bfc68d0d262524347894f1bd21a34348894d022a21ec16381b512ea24dc2538693129210840bf826300fe027c04d88b1108609946f386c70d961ab435886ef0e721e340ce426382fe1a34348894d0d1e253c2e985d5125a045443d82c70d2625244ba8937094e10842b4855f06ce0d74200823b06e607040e783a9123e1d6413181ff0cbb1ad438845d38d1a1a444a6811510f60b1c0cd8693129225d449b84a708421a3c4a786830ad2157c51b861d0b2a1f1c49d86b10eae05fc1d4865d06e610020bfc68d022a21ec4ba8937007601246f28842822b042c3468691129a25d449b84a70d1e253c341836706ba1b242e98117022a24b44588301058218740bf87c104761ab40e087268ba7042c3468691129a1a3c2e9894e8d93066c085868d0d262524348894d0d1e253c4928597146e174e2ea85d28cbb01fc346869312921a444a68975126e129c2108683058e18743e186af02fe06d436488b1012e210c13280ea82ff01fc346869312921a444a68975126e129c347894f0d0619740bf85951086026c49d419b8ba2042c346869312921a444a68975126e129c347894f0ad2157c51485970b2a249449d819b080201fc04d809f108622c40bf82c7058221ec2e9c1171259066e23c810b8d1a1a444a689750d1e253c40389410ba6042c01783930afe28aa085c68d1282157c2b4868d0d1e253c349894912ea24dc477893b080201fc348894d100e0d9c1b18a290b2e)) (q (ReplayFast.packedGroup 6 0x740ce4e558e4a33ea356c0350d59381e0fa8e069ca700747224e5194820e7a727ca291af9378e6f181cc9c9b07d471d4e4b9aba0e6a724c1f5044e38ea723c0791aad39163a083809c871f5c39c4e418996111271fc3d509e938f61518cf29c7700740e4494580e62512684cd090ded38e635281e29c6f081471a46b38d660d2a71ac03503dd38ce6f8839a9c63064418881229c5f147418581909c5b00c41c84e2b8b9a13c40838450925b24b41cd4e2989060e7a713c13900d938961f1838307a2388e22a84c108a1388608285cd0ec1387e15481e29c3b11f470dc455089d386623e84550895385e27881071b6938562158dc49c270a9c1414dd586e23752708c30f04d20daa707c64f0c9214546f6498d931a262c1b549bf937e26f41b54e0d854a09fa705c4311b8938261f383e31615381e14281d89c0b0a946c8c1e303ea36440ec4e03874e29ea6b4c4871ad13806241839c9bff14641fe47338e6619aa13cc0310b06170413c827503ad0a4614885f89bfb13042214dfb886622c26fcc103178d37de00b8a829beb007c00741eb843207aa6f9c7210d4137be3278647061a19926f6c3130cc937a62e68451089e0e3c2718de09bcf1734365419d833a0dfa3e7c4090f9d26be1ef838e85731144225800708fa26ba15ac2b9069e0ad23e7c7cf073511fe1d2847f07393796082846b08a1370e6e184509bc312bc24c4ddf89ae138c2b64dd7820a11423d0c7a106cd370e00383949b7b04142294db58b9a114a6d8c0ef01411a5e34b837e9b2f10246c9cd5d073d3646142827e9b0b11540d54d7387a6361c221494b899a252a6b6c2a71a0535a61548136929b07ec4a64d5f802a355a6adc2a903c935566d681369aa713041e94d4f99c20f4a4bac40312e9353669384411aae0de41ce4d3587be11541ca4d2187c6098a68cc741136d344e00e80151525340e145827e99db0e8422a8db899af08140ea47e18fc215ba669c409079e333e670839e948b0e74520cd43088128fe00b8d569477355c391827e946b0b2c1594a2f8522080c2fc4a2b8b061f62506c43301fd27e625f812293e70a540ed49ef8f0e1c6a4e3c28503a926de1f1801706fd26be6dc83a10739267e1d3839c92bb10ac4ae49758cce16d24aec2791b89253600a81c892970f4c6c3879c92930c5c3324947847a07ca4a2c0e300261a7435e809092870a2c49fc27f127b340c0e6493b86da1eb62e287ac9273359436385fe92631e3c3f248bf830602a2450c58300620e523f0cd2708811e6e3cd879c8fb300c40ed47cf879e0e841ef83908f9b1a643e1ccd507391eee6c383d08f6b110469883828eeb17143ba47a782061f3a3d1c3e7079d1e7626684448f2710241cf478b8c02111433384c10c9d1a0e28986828f0b0db43e141b3836635ca39fc4a5117d1cc601088a0824f1a1c093466f8596346230ec6890c3919b6342866c8cd71a1433741b78d0a19aa072c1b701c9186e344861a81d706dc07545b98d1616e209dc1b50275196634386588b771a2c2dd47138e7e1c4a133c73104cd000e39880028e4b1cc439246d98e621b62375c7850dd51b5e3c286d68d731e1435c47818fb21e023bfc7e10efd1ba63d386e88f131eec3d146bd8f761af23c3c7cd0f6915be3ce856e8a9f1e4c2a7473b8f16153a39cc7890a9d1c663c3854e86971cec1a546a98e720d2a133c71904cd000e35480028d331a64001492986da34520cfc1b1033d03a60db80e890f714d443d48b1837e22c23c8c02b0f210e4e018839281cf06dc07341ab86da06aa365c3710d95247e1b68dc2920700a46b4468f8d1e364a348c2d11b2d1a360168d90820306fc08040fb837e03ea07fc1bf01fd0e461b6839081fb06fc07e4191837606421ecc36f07b106b60dc81ac835306e40d4438f86da0e3a1cac36d0729113e1b8844e889b0dc4226444b86e2112a1c6c36d071911461b8845088a70dc422943d786de0f5a1edc36f07b5199634786648c531a4431446278d22189a312c6910c49069e0dc81a68d031a3434046638d1e198a330c68f0cc10ed60df83b491df0c546d8473d8696153c6da873c8f9f060c0ba47ab86961cfc39e479581da02923a6c10302ed1c5607680d68aaf120c2ab407180f201c2381c07b14811a4e11e82248c2b1f8438a45fd80661ab22b4c3f30475159616f82270445155e2658d4687bb0dbc1ee816d01bd1246126803703e50d761b7857c86ab0bd4112410b86ba333c085835506ba344a1b1ccd50e390d561ae8ccf02160d74348868d0aca155c1b18355055e1852085c35d199e042c4f744218e060792085c5690d1a0d7434985ad0aae16bc12a841b0e9a12443ca84ef146a0d746678421145e0d541b182b10d221a3c152810b0bfa251c316894a89231a3c34682f50922192a3cac35d199e1a3434985ad080616bc11e879488430d7434686930b5e08f42d684030fa210841cf47958f2a25243e84797832a03123a6c35d199e27bc1ae868d199e1d34348836306aa1e5c23e82af0c21071e14581c68f2f1a341ae86930b5a100c2d7823d0e9a155c6678d130d2215943e8829d0c2b124c30a474d86ba333c4f7835d199e1a3434985ad080616bc11e82550f5510861ae8ccf0e9a1f3c3cb856f0b1a10823d5c7950f561e544d7848b12e91eae3e8899f136e0e7c03c81951b09) (ReplayFast.packedGroup 6 0x164416f8e3d133a27862c4824f13bf37142d8475d837e06e40dd84c10eba095411280d705be001401b80a313be01dc03e898512fe0d544cb85911c79277e0df81b901ae00cc01b8005044a0b7c50489e106aa284c4ef8f958b1a283a3aec1bf03721d747c9c25501ad25ee15181e48ebb0f7c2608005006e00cc4bd875d1f230954112475d86c206fc0dc81bb06ca278403b807d12fe26d44b380a11206086c10789b3139203740fd858f0806216c3ae83ca93c306fc0dc81bb137601d44c480a11206089c10d80dd08062782768c00b19c7161c2e5857c93bf0d4c1b08037055e06fc0dc89e514260a8c4ef8283047a1c7438f80dd19aa35ac201839f1a9618ec23e8a110cce161c2e5861692f725ec2b5856107f927861b08365041e27944b789d31f223e3a4bdc037001206ec0dc816f000a00cc0df80a1044e0b7c1ef84c112060bd410d80dd080625ec4f28a0f14260a8c2c68cf292f70d841b2820f12f6338c4fd497b99c62784768897a9f2307ec42d86f699c7164467147a18ca61e827c7c9e512de25344e94f8d837e06e40dd80d701ba00141ea80a29f170d841b28219006a08427c4c027131d3e1e18286589f0b159c2ac858b09313e0e6f98282919f1154090486b837206f4467812910d5247622a8285024120f60df81bd123a21d4023883c9f030b4416481f093e708cc4f94f7f899e11127bec06700da10dc4584f7b905e04a440a4f79881224da7bbc06d00ce12bc21b856c8937099421285bc892f126c2a984969eeb0db42aa8553075d35366ae8d4c9ee715140d64f719aca1b1c300484787e6211a7b7c4411a6334c41c04f6d8b1636727b5c41707b13da614a836a8d6f1adc0274f67830605ba7b2c23504453d8e346836a9ec314543314f5f80523d7614781d492bb16244ae4f5b8cc617da7acc223044a08cc117824b06d53cbe11a8f2e8b4710ac2d14f57859e0daa7aac5810f5d168e2d18edf1b893cbe79782209e2f147c78b4f5388b63b627a8c39708893d3e13785ac9e9b14dc32186809e970cfc19a82249b430cdc6d04f498b563d1e325864f0b8a1992798c0310b063cc278bceb91e2e198a7a2cf2307b13d0e2d68f418b6a09be1378dc49e7f14cc2b684af095a0e4a79ec50d0a760e4c256856c9e4700c42c18f229e0314cc7804f3b87ca0dfa797c253044600a411a87371e4a3cbc0ed4d73899635ca79cc2f51e6f16ac3254e439c86196279ac0051e63088c11081d703b63cb41838f30897f12fc6c54f2f860e3cba799c2f502e93cc61988f2f84d60daa796c1db05a2075a795c023041a075a794c28f1e4f008c10681d89e4b08d4014873705a2076a791ce2d082e36fc1ed4f21801236d422884ad09313c6e01182051e35096601b858904b207ca78fc5190ad93c7614a8eb49e37075c18781d89e3308cc1114f17861a088a1ffc23304410fee1ff855d07f5335e0118cd69e2b0c2c1114f138c1e185c25886289e230e9c1bf4f0f85b20862786c4b31b153bfe2658efe9def093401b85891dee1f02785c22506120882784c24504ea0882783c24f04413c16176818502dd3c0e2c485b49e0312bc32d4eff87a63bf66c384449df7093c1aa4ef985de088a77bc1ef1deb088419782cb1dc53b9677282249de714fc0d64ef18a8606b2777c53903593bb612785891dd23b3c775c33303593ba62a185450b693b9e11b82229dcb0884771c27106120daa770c58903dd1c5e36e87169dbf08bc1104ed7806e3b5a76ec1bf037a00d4011820500cd3b6e0df81b91dad3b6676a83829daf093406b4ed59a62110a769c4851a8d3b460fd885b0dee253242dc1b9037a3354668839f03c604b4097885a910b00bc08f40b5837e06e40de8885102a02d44324ecf849e0892766c137073e3b2e36c87549d9312b4763c53b0ad93b162c386730c1925762d785b512ba07ba761c3330a7205b40d4409584e6025271cc2a31c713b060808ebf84da088275ec4b10c4d3aee16c86288c1714f419d860b0d013ae618b86629d6f09ec0804611897e12cc3084eb5831a3ace013811c9d6312fc31445df8bbe15f2757c13f075a01a2756c4ed07b53aae2e48d829d53088419882229d4f144c28c84509d4b02a4051827301fd3a8e2ad818f08d63a86092811f05a6362a708c3f507b1042e0858e109bbf042c6ef465b8216196a286c10b0a1936fe0858dbe9b93042c6e44dcf8216373a2b6c10b0ad90dae085836a9d3f120c1cc4e9d832a0a9c4754a058982281274dc3df1d33100c1ec4e9785be089274ac4c11af93a4e73f89188deb08ac37a4e91829a22f2747c0731aad3a3639282809d17100c1cd4e8983ea07624a8c45b0f6924363a0838290af225c0948856911b2234095885091832304486814b12a1236608384f102e1234e44388d902a6234a743c0ed00d13a1617a82229d07122c3e2c2a90f893a06151827e9cff256c0a588ca8f2f01e43cb4e7d820a1d823cac01f0f2939ee266844299c7338c1e54e79803a0dfa73bc45b070139d66828e738e4209fa738c23d044139be013818302060492372c19500f2058c37281369cdb00cc6ea4e6b806a003a734c4ef07b5399e47c88e5025a217a732c3f307b1398e02486e09cc310041ed4e5f8b1e098a72ec5cd0af9396e15389389caf008c72b47a18f42167272cc01d0705395e10281d6833b))) (q (q (ReplayFast.packedGroup 6 0x246409386590baa165c2e888e30d22234a30dc049027516ee0dc868b0a131aa448a431f837206dc0a5856b06ca0c7c3458dc512290c7e0db81b9029618b40df88310092241c01d828505f6159c0d781bb0ad60d2c378818111820c7c6cd8910863f06ec0de88ce836f06ec1ad8561037a06dc4658665063e17942f181208993011c13086b2863f15841ad81bb036e232c33281b911320c7c316856b06ca23246e288c705c206ec0df882104ca12ac16386890ba206bc3d587cb0c3912761b083650b4e079c3ba821085cf171432741b7837206ec44c831f0c5a0bf40db88c9058e06ec0df8821035e15ac1b28dc5118e09942128d6e836f0bf434381b90376226418f81bf104218b4171856706c206bc2b5836505ce1ea46e286270c52231c2fd85d104ca06dc3f187e70fae1eac32c82bf0a12229c2f388c285cf19442b3855906c20d4c17386810c4a171432642e7837206ec44c862d0c0a04a445742e38ab206ec1a9862b093a1a0417186050c060b9c264862d0b76052c462812f115d16ee0dc88ed025a244a264c1b911f62554097893285cf18ac2b0835b0cc606e40de82e7068e13240a68e66899306e40dd888f098b04a445442e7837206ec26242e3893a15841ad862b0cc606e40dd82e305ce13160ac81530c62227a173c62b0ab20d4c34085fb037e06ec3d982e7098a16ec0a6881d084a107c45c859f116513161a384ab058e15841ad862b0cc61ac434384c9098a06fc0d781bb0ad60d943c787c91b8a186c32b873d0652053440e826511710ca60df81b91052099447e42e78ac20d6c31586630d620d1c2ac83530d0217ec19482e68f6706e40dd88ff029a22ea358c1b903763a42194c1bf037616ec0a68329103a228c21285a1117116ee0df81b91052109420f88fd0b3e23d21a3c1b9037606f4429814d10bd0b9e1a383450692132426281b9035e06ec2b5836509561e3c3e487b11b8a186c32985bb11fa053445c42e38c5615641a9849d0d0217ec2b0835b0cc606fc0dc81af0ad60d940de8dc510b20b8c47d884512b621f44ac89570d0e0c1416384ab04ca109435881970f550b8e0df81b9035e0b8c173862d0296245c48c88310f66245242cc1bf035e06ec0de88b7119623244108859118e0b8c17387b38d0e0b1c2558265084a1eac358c7cb0f66186c32985ba8c5f052c28789188c5b06e40dd81bd10ce052c42c449d8ac20d6c3158663037e06e40dd856b06ca1ea4317862d108a12741328930893b06ec45b856106b618ac331895b0a1e0c140dc88fb0a620cb434281af0ad60d9424e87ab0fce19c42fd86b1126337144ab46b1835e06f443e81bf108a159c1b084250e7a12ac3138958893b06e447d8531065a06f443e81bf108a1a142b38361035e0aec16382bf1266256449786a912ae10943138fdb0bf6181c4a9867112aa127449846a98ad60d946e240e981d21ac4354462f837206ec31a862f1d2518b60dc81bb0c5a3a4674889009fc706fc0dd835b06ca08ec01580a2940b16ac327474586fa1d0e3a1874519aa348c1cd8a0508853f86134823a96c72edc0ca8b629fbf14cc2494fdd836a06c4242813282bf1b9c0af4fdb85aa179c3144fd984e604027bfc0790005252e03e894a9b4b3dfc2678da49faf0f6c2138d7c9fab00941c74fd38a260ff27e8c58308de06aa788c0171e211c7e38f87710502110c1428fcf88aa04927e6c5450d013f2e2898393085e3cfa491c36f12453f26128824706d53f1e0e6856505013f1616f82229e470f547914ec9884e173475385cd1b6a3b242284fc386fe0ef41cd439386da0e4a7e0c01f19b13e5612880ed06d604f40334dbb869a0bcc7a58f468ebb001c05140ad815a15842ac875d087613dc27a81bb03720bd46dd4a278ede1ddc66880af8e4a3ef2056c0af144e0f540df81bb1f2a02b27d4c39f1a8610fa057c417144d02b63ae84c11f6e040c7db843b0ace15640df81b9037606f40b782df1f5225f424984851f5634747bd8985015a02bc12788dc9f533edc0dd81b902de0b7c21d85670ab2124c2428fa91a393ee60df81b91dad3ede7db807300f225fa7dbc97d00ea2662513cfa5144d28ce3398dd8944f0f641ef81bf037600044d3807300f2263c4e18791120613cc5008a27146616347dc8367070634047db4fbf85463ef60f282831f7708f474b4fb98e8a348c3a486ff0eba13042218fb788aa06fc0dd81bd0002009c09080a1023e0a141138103039a26ca7dac2df05013ece2c4824f0b6102b60df81b9037a02b40978f7a9f63159c2b0847b1f5f0d840dd835b037a0a6c0904f5380023d4a7d4c1bf037206ec0de8fa89f5b0b7c6dd4fab890a0a8c68e4fa990ae02047bd4f8d820626f23aecf8d0eba3ea47ce80731f4a3e8a7d4cf8d0eba01e403a8fa512f93e9e2b381bf0ad606f4033806f004a0eba7d2c1bf0372095420b80dc9f47269427789989f43159c0df856b037a0ebc7c5806e9f1b285c7c6875d1f4201e44d34fa189de270a7c6c75d04aa3e327cfc3a703f606727cec36106b60d941a9898d09de25fa7cdc0011f2d3e660df81bb1f293e5e49e82809f2b009c051475d8eba15640dc81bb0ad6106c7cb8a09134601e44dd88d9020e284c0b782df1f3227947ca8e3c9f3315ac1b289e09f2f06e40dd856b06ca01f403d8999134a236408389b102de) (ReplayFast.packedGroup 6 0x98627f855109f9079e245839c836f15c41f68391036710a41ec41af8d02065e2e18d8283030a2c353844082f70ebc03441738b1615f20a9c23d01b9053e0df81b9121e2124059892a8297105c6be41279dfa0f42074c2a51ce9039e2c687a0808f06e40dd81731386159c1b081bf037206bc0dd835b0ac206f4171804701ce05640a9884d102e1aa444d868b084a03a409387a902960c84331866b113e1f8c3ef850505fa1f5c38c865909561744314889c824f03a40dd804701ce05640df81b902a6205c354889b084a1a2c3f681af06b615840a7817b09361ec43c785050a02227c093889482f706ec0df81b9102e169c2d2888901ba224c05b89a6829f06ec0dc81bd109a127c255889703ce2272074c1bb008e039c0a981590372149c44985290f521fb41ad85610b4a03a417e82f9113e222c332814d8bd6177a074c0e7008e05640a981b9037614a43d48527112616ac444831d037a2134292889703ce227416381bf102e1aa444d842504ca06bc6b740e7837e06e42b5836501ce20a40a786a9008e0d1c07487b3095606bc0dc81bb01ce223c283814d02f61ea4294878f0f6206fc414849b11f905f62c789a882f70534023834701d21ecc25581b90376039c4478507035e05ec2a786e3058e06fc41485670ad6186c478817d00760eda0bec6e3027505ee02381b901ce149c47a85ab044903a60a681b901ce011c0dd817b02fa03a4292852911f2079c3d4414d8372039c2b583650d1605320bec1b901ce06ec4478047068e159c1b084a5093e12a447b88f911e2079c3d486a9065205f431386291fb6181c2f188e111ca1ac418082bf064e06ca0bec1b9037e20a40dd888f0ad6158403f80890de623ca0bdc1b9037e20a42b58365029f10940a640e9808e06e40dd80e7111e141c0d7878f0e72153c3ed8d710ef21b8c074414d9b8a23f2074c047037206ec073888f02a2141c1a382e30ace0d8407485d10c5103a60dc81bf105206ec447835b0ac23e1c48086650bc6179447b88e1057e0bfc30d818081cf06fc0dd8047029a207435488b9084a06e407387a90d0a065c295834705c6159c1b081af06b6158433587e50296198c35885050f1e12ac3d980e90c51052e1ad85611e8d03a62e887e30fae1f940d781bb0a0a19643c78301094a22942f388b481cf06ec023814d0ad60d940738dc51171039e0dd8047029a0d1c074814f037e06ec0a6881d114602cc21282650d1614ac1a381af0956039c0df81b90296169406e89a681d3011c0dd814d0a560d1c2d3814b01d2053e3d9814f098903a625580e8829706ec3f7835b0ac2141428088bd116a049e2ee866481d306fc0dd881d084a099434581af01cf1e3c3d885bc808f03a42b58365126206f4074887d024e256425582c7029606ec45b81bf108a06e447d8361035e0d94132842502fa039c17f830302f624bc49386e10076011c49081cf043105f60dc819711f5039e0cc842504ca1cf41a5817d0d9a06540734127829603a40de887d037606fc42281b911f60b8c2b38261024e0b0c15d82bf124224cc49786a9029e255c3d484250a623aec0de887d037622dc0dc88fb035e17442f385e512a639fc28584a51c85052e074856b06ca1a2c498412781d20ac41308127037a21f40dd88b7037e21140dc88fb05c6159c1b081af06961cd436d87d7036e2484023873f12a6052c31441b781d20ac41308127037e211417186a9036e10944ab42b1837223ec0dd832d064a1ea40a7893284c306ec07488b7037223ec1ad856105fe0c1449782b11cfd06de0de887d037622dc0dc88fb0ace06bc39a87d71d76052c4a9850b094a066439e414b8ba2178c73f850f0cb1049e0df884504ca1aa44ab40e985c606fc0dc81af037618b40db814b05f620c407485490a9a152c252849f095624444898917024e079c3d48261058a0c7c3d542c58ace06e416182bf11a2238c2f38eba84c3159c1b081b90fce1f7433685fb0c4a17442f1859683cf159c1b086030c4d049e0dc81bb06360c84476814f0f5103a60dc81b7029606fc41882fb0c5a06bc0dd812711a2011c13082c303ce1ea407489150d1610941a2831b11da053c48b86e10586098402381b903760d6c1b2807f010e234c09d823b0dbe070438682c4868b0b0c26440e9837e06e441881af0b3e168448780dd11be107c360831d12c203a20f3c62d058606fc0dc814b10620bec0d7868506421322093c1b9036e052c0df88310c5a0b8c0d781bb06b615842dd8127068a0aec16382bf11da245c47186a9122a10940a787a903ce17ec30389130a5a19b43f2878f0c5e0ac62f2866483cf159c1b08626829f159c1b086050c4d049e0db814b03721fe40a782e30376049c18e831b0642237c47687a903ce168448a849d123216ac284836106a60ac2284c673147a164c2ca8d7d19ca284a24ec35b0ac2198c24e8664824f06dc0a581bf037220c4093831f84ca1422093c1b7029616ec0dc82fb05c6159c0d787ab0fba0c7c4718127122e3aec2e885e50c5e165e32c8918824f06dc0a581b9063e238c31681bf106206bc2dd82fb0e221b741a5861b0d52245437887ab0efa1f740a7835b0ac2049c33285d10bda24442858180863f06bc0db814b0b760bec38886dd0c5a0c7c09d418182760604230803d0d2d049e0db82fb02960b8c0dc81bb0c5e)) (q (ReplayFast.packedGroup 6 0x35f420983f50ae2002400386731b7619b42d78f77063a1ea2120c1951d9a0314061813306460a7c151825d02761c5c1204a418ae60a9c709813705be05643c58bba940b0d5417a8a04942715c47a148c787be231c1bf4a0d87be231c73c49ef853a04da4b0c4851a8a1bda4adcedb0ae20934248832d1dea1f024acc6ff12af1c947e3495585be3e424a9ce331e2124ce1d38a8a80c30184498c4171afa00247c882551d86037a497cf6b00c11f2e0f781f3059608620c0c45b03011b0622d87ca833b01a403383a103ea0672030c105171e01842bf8b79001215d43958b61020a2484497801d07de00242ba872b0ae22d4424286c1080635f447c84c1173a11146ed82a7124f1dbc68e8dad02ab055409b46c1890a0024769893702ae3b3414e82a31bd62daa030c105171e1684030893112420fcc5be8a650516005424286c1039a072c11381fb124d24c64708b5c925f2e3c0048571173e2d4426782e9090a3eac68e8b6b12570a746f549278442093c5b2492187b613041ec891788063b4a20fc4db0ad90426174858d19e90186004800700c203b447a83db07b2028c2078dc9083e1612030c8f5020a00242ba872b07b60f6426085350806245c48c891500c2249c490856d169e2e4c5af84db172e178c1748cfe80c30424086879100c23f5248ac4731229249e004800701f210a4034492187b20f6c08284c10806238448bced3122d05ae00483d502d6036248cc0071fc6216248bc5a116ed24561d68fd49227163c3cf4911890a1c3247bc3df11ed23261d3845b1191243e1d3839a89ff133403e84fe920f12142668d469203121447fc58f129523f600485710a7214dc7a780de91cb002447248fb8d1e1932472c0ed11ca14e406c48e58012239247cc5710ce63d0451948f787420e3a47ac3f30b091b7e24286de91e739942c248f184aa0882476c4851ca123960768ceb01b20cf40d448e39afa0f6426083df1db123862428e6507e6100c36f83da8d4f121435348d384aa33aa3b9c7730f7d233e242879a919713343808777087d23261c088c79be21bde242839c8d831bdc37e8cd50d81230e5b6858d16e517862f08648918315442ad8492917f124c7ef853b1af922f61b58dc70ace124a452c5711146229245dcb8f08b62e6a45cc183023d22de2c78740916b157428c8ea49167028450680a8915f0a6c188811e91530b4c7864859837606fc050430f86220c3c42c835906220c3c07f80a0914f0b24183829a914b00247c0829a91470c3c1838222913f1efc00b83a71a612276169811e913710cc1fc48998ca618e237cc1cd0b3a1e2437c489584920daa3d4c5730ae21ea2449ce0d111f346c220488b9bc63962444c18f015121f6013818d046e0282433c3a70d2d217e1fc8ea490b302a421980a090a700242b887df049e14940f98225065e0daa2c9c3ef0b2521362c783a71a3121266be8fd71d8d21163398646905315c40d68305067a16d2410c539034d207619e81ac8fdf06f40dd811c8fdb09b407f47e5850607d43f1c29d03d91bee0e58e730df51f7e1278f0a8fbb0e9c53547db874e25923ebc24f044a088416f82270f9f0a2c7cb47cb9daa0e023e4c52908851ece4f785da8f5319cc30747a1899a0f423c7c2df19f516662b985710c26183c259853d09250606145801d088206043b68d0119be07342cc8e588a63130433985308efb1e7c37f81fb129a1a246b3477989061f823a1c4850fc11cfe26d83da8e6b144428c83da87970f8c1e5470d8e021ddc3ce470180fa000a379c4e109311bc601381228dc310341f783d88c0f00741f1858f0c0e15bc6ae8d57078a0e7a36fc4c11a8d1b366ae86c19a4e1ace1cf86b18806393a354ce3307011a9e1ed83d90982100c7d4468b83f625340f08689844e39c2343c4ed1d5a3b246be466f8e021102336c3270b2e3d5c1924659899a339232bcdad02691946266807d19e118c61458e808c5f0414393462d80fa1f32312c6670c75186e2c785ea87830a8c73a43bf877e0f0427f437d8b1e0f8c2b7874707060df400084c5072e3532303c56f0ec61d1c6828d2307963d4473c46058c0a16442c68b868c0b2e342c78ba48c0715bc6ae8d2e8be7132c2c88d248bdb16342f5c79f0546179e3558cf31f7607922f2c1bd037604822f1cb970b1a2e422efc79f0dfe073411382230bbb0b7c67f45d59f6a088a2dec2230b773aa417b45a186e61612298c5730a620f6a2cfc3a70e860e022cbc2371df1165617484cf1a39164e1fa856c8a9b13e40234549851615222a5c01d0a15152617484cf1a5114c61fa8dee8a5704746c681248a5313041ef83da8a13116c284452584620924110451b88b6142e242850988821dbc3b68cd519be0e0c283ce9b073d141628a894889ff1dcc22144fd80f61f3a264c07b1ef105360a68dec898b163c69044ab803a2432252c36d1f95127e1b68f3e893b0db479e449b804e3a8a212c07b19a5107e0178eae86973f647604347848a3b7a1a2c01f1d0d0cb601b85f2842b15fc01784791b71084e10a835f04250ca601388be84b33bdc12c43278b9235e2192c5c91d890c7e1278f02863b0cdc337431b86823f32182c3411ee50c0e16d8eb085fb10e475b42fb866a3d32171c51f1d710b162c18e2c8587116c700848314810ac6260847d08a5099618b851b0cc5) (ReplayFast.packedGroup 6 0x1634733801b002612142c185711d6e251c75c8a0d1c862d940ca8137053a0a9c45f8c429c8715c40048e429d732ef473f8a769d6f2abc73f8c449ccf018473348fb8b0215cc2798e8505ea0f6c11988fa9d0f3abc20f80610222300a34fc58d0d3e2262088c5710012044256dc01b1605246648c8e870b062b6c0818eaf1bc601d40398eb1977a255c5a64adb80c2040c57684851d5e231c585895715b53a1e20f81031d0e3abc6f1807500e63a4a743c06115d2121475788c71d0d0f767c88255082e0f72757c6831d470a8c74cc7070e463ef2749cbad12ae2d22719cbfd12ae2d7248cc41f1232040c7194e9187d201d434b4e339d22160428d8e3317d53a467198bb49233107c48c4e8795ae255c57d4e8184ea371248cc0611232146c59e4e7f849e38da294c5291bb539ce6158583190537f669d800307be1ddc6fe83da9ce32d842c18b789ccf15c40048b031622390e127822103a207ba48cc5811605107e20f801d0032246434180610ade390c59d4e4f84fe0b7c14e8e4e9c8716343918b3d051633ec3188d6d04fe0b7c14e8e429c9f088c0f8822703ea071a721cecf163222fc58b491980c215fc58f441f883e1a0c38387231f7e246271cc485118d246648c8e3380ea378a716c673049e25726f1c4850e8924660e080610ae200240888b1091eb01d46ab441f8206018424286830e8a15bc5798be900e616345a8894717dd090603986968223093c3ef822103de0426138823a80c3041412080610b06308c12080611cca0fcc1ed85350b06044447a8e2d1bc6246400a828b083e0424659441f9576107c65c4e2d8afe32d2713c103176538462c685e69bdb1afc06148f580c239941f983db0a6a15fc2c188f50222100c48c80071bc63dfc3aa839b07420e3c39a84730ad9378e120810317bd24be0b186eb0e4523d647a892e9b8f1c8c1404dbb89da35f26cdc48b054e3b32030c10500c1363610b81d49af3122c09b4d71827204c2060c6bf018135be003823510b21a9c0768d5590fa3f22087c235000e09b41358903021e07526a6c007046a21641a38d451166043c0c681d504060daa6a2c6a71ed2335a030c0610482001c11a88590dba3d94110823d05be34446294d3f9a222da22f3c5e70f3d34c611a8f6504420b7c69f4d2185be33ca030c0610b09347614589c69a3713cc6be4d19854628160fd8d090395254e1d3895280c31604502806099eb07d4070806a940b16041208105140a308a669c497056a284e2458e9c940b0414004800d0e560904004800718f22f7c50b801d00f21b740ca8a050d32314c1d083a71b5a0a8c71c8abb026207d47134a0580f23dfc34b875507be3a641cd49c78dfa1c8c7e346af8b1a1aba4e2c4f3140904461f980070221255e004895a928f15c420b8f9104aa35f432185b491fb1e7c6b3872503ea271c1404111885210b41c781110f21107e48a841e91cb3d2c17b48bf864e1ea425888be90a73a7462146dd8ae20024429824f0d9b07cc16581ee8d0712143664241848210ec0068009000e1b744a3858316f2121437084171afa0f6450984c111fa199c22286830ede23e447249478dba01823dcc76d0eee34044ab46dd848215c400680090dba160c3dc848517a201e40ca8a410dc232244a384031afa27145094b8d854628a25b1cd550e392706697813711e702fc0f246dd9382174447988f50db929061748da4938309044e088e1190928a609b8a0d8daa36b43a8876f0d652706004800d0e56090421d85710afe2f4403c8195090a1b844a384031afa284c70884c10cce14dc27c84450ce61dbc472cc870d8e23924a3c009073e3b343a7829d054635fc61f8947018922ee07680a08d4f08347ae43ef880634ba191c6f70ea2348c3a58cdf090a0dfc1ef8a2907b5090612084850646160421d86a7000235343de88bb1afa0f641f7800d0012001c50986670a6e1a0c33986431f222e74472c2a70c0122ee21d8403138223b2353c3230b02090421d86a70a16283422d88bb1afa13044728961074e2b1a506c43b0a16270620b88ba8d4f270419142418646160421d82410d4e23b41fa83ef080635f44e08a130a6e13e44e2c6431ec9270600680090f710906006800908b61ee41208bea9243100c1cc473b8ce616ba191c32312411b7620186df07b50c8e19188f484831214463801700f2115c1bc86f712c21d3c3a884c11afe1b546be84030481187e15581f28647187c0308323003a0e8c1d383a50742142c22a84590206121446389c1138a29ec5068d2f0806102c6be873b09821b742228ddb0ede02ec6d682bb826604dc15d813a941b270c5f483f50012001c3a5875119aa34043908d231aca11142c684c10a4a3f1c5f78dbb050a165c1b5813d00d2026409048c780f21d1600187178eaa1ddc35943238c3e30ac1d383a507de01840068009090a1cac5da8079032a353439187bd0ade14946e2871706f2000c350869d1bb61ddc36a8d7f06451c5e24287bf11da1dbc2018dad1f6604dc1518c028c3f0f7c03080ab0ae200340048a0d118e000400b874508ae121437b89611a9a1d3c3a884c10e461ef42b78d7f0daa348c6be84030e560c8c5b18ecd018a0a74151823d03e63012191c009001a13046be872b0826100c24283ef0b1a29041208bb9136629cc29285931b8a04fc30f8bbb0a4a)))) (q (q (q (ReplayFast.packedGroup 6 0x10246a78792822312144d4856f1aba349c087cd2f078a1112030c10f022201840bf8583104105fe0bf80610222234a030c10507ba160c088817f00c230642c7856f0bd61b0c3b18c0116be0f3c713495784ea38521eec3dd0222043c7218d450b1e17ac4ab46dd85e60892261c5731bdd0f76030817f021e30342c7817f021e04446078107175e018460685eb0ade2ff471986c30ec60f3a088c17f098601841ee858313b630745e6811118090f76087817f098601846398bcd07ba133476984091b9e38ca1eec17f0986043c1ee806118e612145e686dd0b22351c6e7ce431881351e5fe8efb182d130e6a388cf0986160c0bf80611835351e2618583090a05fc6a3858f0bd615bc6ae879302063a4a6a3c4c30b0605fc03081031761130e2618d45119f163c4674d45821e018463844c3890a130c2c785eb0dbb043c2b78d5d0f261b72261c10f00c2130a58ec22705be3e6a36ec1031d6105fe36e817f1a89255e0828c3c9043041463d46dd890a20840bf8009000e2c744ab8bcd1ab201f42f284cd0eda1ddc6ed8d471a021c9400c8015081233ec16f8223044a089c13481c703ea27c45898a9b0dba2db26acc10317892c76242882102fe043c4ab8bcd163a01f42f284cd0ee2351c37384030812373c12a8009044a037c16f8d589b9f2dbc2bf8b64979b121415185eb015e1d543bb8d2f0786111258ecdf90afe31024abc821179a17946938957053a2c725e7cc830afe32fa5e6c17f1cf52c763918283148b0b7c76749578ae200246f548a58aa606b2410c06102fe327a36ec2371f291796242879c88c304140818bc082ff11842c785eb0bca05fc0828c5282ff17941be817f08c2163c0e089570dba1b0c3b183cf020a2e3a1e7c07d0ae200240038409032a0f3c06180c507be038411e8221044a3c2c0f981ef04e208ec1658dcf01451e6e0818105179d1796230858f090a1e6c230858f0bd617943bdc103178517960bf81c10ba2229436e8d270f7e11542f281108dbb0a2c2b880090dfa1c8c7278cfa8d7b040c5ec44c382062f32230c17f038201840048007020a040c64a8bd9090a118400a8ab10986312431882a30e3a33546d68cd1073a04d452281e289870184505811088c3018468e841f1c8e31244ab8b84880b102403843a990423624182864e82231b74088417f821e01840828ec10d7a163c2428d051aca15bc3f08d2319aa111437b8d2f09860f1425084051abe11841d4817f0ef5252e204894a8d7b32842bf8c708c0f2c745da437d8206181a087c6bd002e006c0878e8b06fa3512469c10518490df622d837d11da100c2048ac51676234c5cc4e8b821e1af400e8d6e9cf7040c5f44d6f9856160465f46bd821e1af46a2c10519651af608786bd06f934fe22d83bf890a1efc3da8d27077e15ba35ec10312222fa232cc4851bb50df60308c9e821f04141be86bd0b1e0f8c7458e7b0cb2005c00d807d000e2aec50b8b33046a3d941108ea905be131411e810f1ade10246a28d3e8cb301f432c4e7b9d16007435e83e30b1e0df476a8ec70f7604142f58b5e8f7701f426687bb1cf53b1e03e83e30b1e041432c8ec69dab01f4764c409098939ee22d8e7a9d170df435e8d4d80fa05f235ec6bd003601846a68b288d7b0df403086bd020a3a2c20f8c949d17018462446bd9c861af26a6c6bd00c208d47b2822105be08f46a68d111891353611a8ea912ae353235ec0610d7a3a2c00e801b15fd3a2e35e837d00c2041464a841f0222312235ec6bd1d153ade0828c189d1701840828c9496ef3a2c67546bd86fa018460d8a0b003a107c36e8c48883f121415180af1d321ddc36b8d57088a055c09b437d82061af420f837d0c0d107e20f8103163b16045f549478b1e01dc45fc01b13511af60308bd8883f107c0818bb486fb116c1be441f8206107c303c10517bd107e0308bd9090a181a1eeceb7176d01860828060815f1aac05740618d7a107c03080091d922c7445f807500e63b542c183dd179d22fe030841f0d7a3b2458e8ed50b0631ec76c8013154a040c5e78e43187a0a8c3578e9919021b5c4a388bf16ee31fc6bcc1951af13b6620f85831aae390c7518c3c963b2c742c18b009d933b2476c807300ea107c76f8cb317be2e3c47d8957197217b46294edf8d7a107c7134b5f9802255c5af4ed99d92006c20f8ed51aae1c1c3918e431f7e314a76ac6bd083e308a764c41f00c22cca578c07915e132ee65d858118493b1e65a8581184529160fa813914893b162a181a89ccf355c68e46bd820a1af4145841f00c22ccc00c8d1d1aae01d44ac879f17be07046598e670b1a32e21eec3dd16ed1af620f86bd1d8332d42bf8c78948b0e8403646bd8d7a3b024e3cd57138d1af600e841f0012001c082810319662f7c1f4822b00ea1a5c6ab869d07420e9c37e86bd148a2aea760c41f00c204145994ebb8ce6193a75cc3f11bdd3ade2c18bd29d0f01cc5a44e678ae63a1417a835509e63f8418b864c883f10ec20f4d4388b61efa69ec3e91a7933d603a8002948b024467a81c8941b1bdc6a187be93df121448cc45b1489107e757841e917f00240038947117e368415782cb0d4e04f47be441f9d0e246420f8eb70206160c2b88009090a399c00d801318822f4c5548957141a08145bd81f1032a27ba75bc9191d0e040c20f86830ade) (ReplayFast.packedGroup 6 0x133460f8257189d0b961ee822d80c208b400d854905c908b6242874500ea107c11643dd92220f720acc485054e16e41bc854912c21bdc39187511c261b540ac8136878b0e9c1e24199801a018407281991eda00742dc82c708b63314150c061001a0a821e2cac9173a0f1459f4199858e0a7c00e85b9090a1c3422d80610a9616fc627874500f206622dfc01d083d16e624282a71f6a16e40ad815716c6384a2dcc485124e11122a5c41f18d50b1e2df801b001a018407285b91eda152c2e987bf0ede33540f383a5002e039431582c68b7f16e42a587bf0eda337c1c083a70f7e1ddc006806101ca3db40a38f7f0ee605842df8c2f0d1a28b459f8ac91aaa2e722e9cc2f145a3cbc59f45b98f7e1dbc3bb872519a2152c2428061000e16e4465850b1836095c62445b98a96005c3df877702c2349c072862b00c20a7c50683a5058e0b96751822c858f23b43df876f0d8e36b4242888f054e0b9430085ff026a14bc163866a8a9700743df876d19be0e041d38777000605847bf800d00c203942dc8f6d090a232c0a3854b0ba616fe3df876f1b5a12142df45d397162cbc1e28ab68b7f223c15381548b73121400e88cb0a160f7620f8c48878b09341ee42a18b12366214fc0e500c2003475541fd8b7e0baa072c1fd01ca3d1a12bc2a31b2107f607281fd00120a7c2c685491d463564391824f0b12095c6f5429f87d607f2133c28504fa3a2212bc29d1d15090e2568612836b0ab412b81f2836306c40da813083fb039412181fd0541090e133824301ca01840068007032e0a7c6fc8e151ab20f1476a83e902062baa121c0e5048616e4150c2a10b1200247f18deb049e08940f782f1146916e612180e503f90a862428f1b1ab20a9c2c6856f1aca33cc69386c70c69090e0728061001a161c2be85c3053e099c1218df883fb07f42f5429f853e17aa0fec5910546121405787550eee34bc0fe844508063a5469e429f8546121407280af0eaa1ddc6978d43088a100c74a8bda84cf040c7f141fd890e111431b86330d920a0a072c1fd01ca018414f8267003615247518c0b13f60a822a4cd5d1a4e1bdc1bc87be87d71214180c56f0fc235747ed42a19e5e2c6214fc01d04cf1214072841f04ce1c346284267890a039438b8f7f12622dca121cd4305161ee2072c0e503fb051c7f140e581ca0ba42678061001a34ac2428fab088a1ddc0b081fd032e08b679f8c0883fb018400e87011efe06660068197189e24c45b84161803633d2072c54905d2133c03084851f5627d422d80e50b2216347698403189624c46fe83d907be3d4c52081951dfa2d6a072c4cf090a11143b88d6b0dce165415082e91a56250431c80e50002006c520816103321d5c376867081cb133c24284450ee235ac17486390caa22643bb872505020c044a086850ede36b47ee859505420a7c7d586c1078a376c3808f7f11920e8c03a83eb0ece1dac3b486150cba174c38987ab0f62090c0fe80e5045a16e413349f59f5601846268c0713ea006c7978b148a930ba4267801d0a9231362428fab1bb601f403c8c4d12622dba6aac0ed1aaa0f727f2c58d11313f8e00487df049e16241128fe303e505ce2e181729a570a9c6954fe3865e0bda7edc3790ded0dee266807d1a4a0dec672492b8b1224aa7e6c4f907b537f600d80751bf93f2e17682229f8f09dc07f4d419a8211027dfc227129f253c1114d0b850a07d46854fbd802e2a3a7dac487054e1a846ed86d50e4204dc0ac8e129ec700346cc47e793e63d8a163c2c70fcd3cf6243844105463cf27d4c3e516250dee1bd89a89f2b30642c88c289f0f01f403c8b829f0301d403c8ade82c706540b14f4d825a0142577caef0b222be25edcf4d0b222f6a2a4c45b0a913de622d8d248d83133c360454d86a615841ad82f70a993dce2668c509a1334240e44ec1854e3b02758c1051d613da6082810317c93d5e03c81951e1b3c343504635888a18d430045298a521a5a7a8c10317d93d3e26782e9179b01e40ca8bcd0d413d360818bf89e8f040c5f74f41850a24fa337cd5b090e19ba77bca111ded3cfe4fb8f2f162d1f9e09d86e30fcd3cf63b7877719a21c940f18e071c1923d600d88f49e37040c5e44f0d8daa04da781c2e91aa13bf64ce8f2f15b13be64b58f2f14993bde7978b2e9deb01dc575488f890e223c70942699dba09a2763c235094d2f6e0818bda9a7b040c5ee45f1803634f2132c2650be1395e1b58fc905e20872134cf1b1c6e081472b81f103b209a419b8f8106d53a2674481e29a3f347c7634edf832a1a8a76cc51f08013b56797823510b13b1e1518e751c0e078a760c2a317913ac60818be69d270a8c4e64e8b844a0b7c1414e7b9aae3a8a727c2a31475390e11a894f1ec938ee0bc815c9c670a8c7c14e27803a26a270ac103175924be49782829b9f13cc1ed46898d1238ea68ec28502f210f4090813902651f263e48d1c95bb01d456e4d4f8e0e078a6a3c3170c91351607680a299cf01e434b4bcd8dd2058a062c4030189253e11082df129d2d7e0ca8da692a301e46fe47c98e8e349c3e48e5891a70b7c7094821845625122a7c58f0a9d1e8603e84cd0b1e339a361c07d0f41153e1f187ba859f0b3c31443dd81da002467580d7044a150c1e7c333035109762b983a881d7097407585d30a9d0f16242895082ff)) (q (ReplayFast.packedGroup 6 0x222642c856d0b262222483c11d024614740c847c589061f12471c5110a6e15b20b1c07902c5225612988949197232c26684cf18ed232e64084d118dd22de2c488b6918f231c5dd8bb309962ec2463cdab09a2133c60c48b79e1216ba44cc0311b99223e6258c3b07d22c32403c80718b62f042688c46900f201c26784cb177d201e7b98bca8e5b1cd439647c98b0e16c23cac79504c11ee610d87828f6314d429b831e8f5706542428da48f2b13e428983d88f0737142d9477f8ab612623b9c0d71d8a036a291c52303211dc611a81d48edb171c004844f000a15fc387476b8b8e11423b4c27f0e3a33540f345f78b8a17dc2f784bb05aa189a065c0a3085a032c7524767864a0b3c19347578b8e11b4227472f8aee0f6c22884530a321cb625688488e1f1c3c6dc472993f217d238ccfd71ba635f2361c79d1b0e1b0a389cf0107e214346be470f872a3c04228470d9b720e442568f1e8e1722dc4db46ed87e60e422a4c5491d311b8e4e28d1a8bf30a642fc46db9fae1b2629084008d83105c47146bd830622ca35ac02d1a3d05fe03d817e8d4f1734790463386de3672134c03504d1129625288a08937041424d41b58b1606d230fc02d13e518561b88e5c8bff16246f545b9805a1a9a1a2c033068909667dc825880d7007c076803300d5153e2c78e248a6330c42c68c2a8a5316345dd450b85a60a6a22ccd1b0b8a271222bc4c102ed0a8609a845904fd09f622a8e6e82af39243ca413b86de003a099c133002e006c008813b02ae055407282a104f90f1620489068543005c00d80350a9e295213ec00f0af215d41348ed514a907fe01b800f033315e42484133827605542dc8911194604cc1758b84826724440ab8155090a039403c81950d321dcc6d6845508b604cc6508139005a0a64091413b82aa04ec62485e50ee21d7c3d08c5c82af05540ab801d183617943b8875f0f4230aa0abc15702aa12144888c1b03322e1403c8f570ee60f1413e89c6833324442dc82eb1945055e09d81551892300c00e891082ab03940aa819900220a7c00b801b02ae0dbc242800f006a29545358f65032a3b1c16f8ac703fe350a0ccc155033200dc01a85b902ae0dbc6f18079173a29ac2c588c91eaa2e6a0ccc15706de18ca0abc15506de03940ab801b003a005c5818a8b02b700d439341578542055401b8035000a12140ab80790a5217fc4994157890a03945b08a6b074e066422b852908aa11140ab815b0982142c6be875512410a861b780e502aa003c2dc84850542231c1b780e51732187c01087dd1d210a86175871702c2009c59f425b9df2160454e41ff8ede1dc43bb8dad0dce1c9409b81ff0501055609d89ed02aa0dbc319825b0002006c00b8b1115323cbc7b28ec700660b7c62f8b6b08b6065444782a11b4e31842988c6284b704ec0aa836f0c663174242825b153200cc4638b6a84b704ec1d388c91d22317c7638b1082ab1854002836f090a039409d8c03003a1c5c36c87251efe25640018b6b02aa336413e8a99074e283412d89608bff007400280e500f225442ff89c68c2b0dbc24280e502761c5c0b086148a9f005c5628ab10a9e3b1c563468383b6342c0eb4671849e3b82248c491065a1f04175832f146919ae2098d7c8cbb168c2d746558546253a19dc24f1bd607bc16582b30676257231bc23d1d250af62c5824f057a19cc2d7842b0c6b3c246e2463381ca34322ffc0790d3236b422a8195078a0a1413e85fe8c3f1c9c5704619846a3c1a175c58b006e093476d861f05d518563938b108bff35c409143c580f21a8439086d508aa06541e2426f946616d4218826e8ba715c412a8417044216c41ec82751c15152e1b781968a4f00a476a43a580f22e82170c2a7032a28a215ec673063d0a3601b895a84b71154293413b8276107a0ffc13302720044000828504fa38ec08e413b802e007424282a30a921c1c39181e503c60a0c13f825b05c20af40ff870f0e161b6c6d4828d1a8627bc3b783a50275149e0ab850b8db21c94140813308b30a1409c812288af1dbc3b68cd519be0e6420ece9b06fd05560aa828287bb1b6409b43c5979a201c68e828086f3356c7dd8e1285cb116c17243499b16156c0c8432380460762175c32d049a06d477242e5803a1f22163c1950ff10aee03c8195054624ba150c2e9099e01e45af429f86de1b3a0fec7510eaa1c843558e04833300747b7415991de0f6a057c483054a02bc38b40e58332056400e829f0a921ef4391848501ca005c3158f51054e384c30085ff04fe0c8417c82c105d61cbc39686db0e520a346a186190ede04ee09d86568333066411681590d7a0a7c242815901ca18ac285868308b6115c39187bd1ea20a9c70986010bfe09fc19082c10c3a0be40fe422d890a08b41e383c91da508b649b83c31bb5067e0578754833312140ac80e50c5604443f08d050ade26a422c84570daa348c6ae8fdd088a34bc37b8527083a0e9c26987830efe1b8c35a871905760d2405d819e82b30664163806102b20a7c11682e50542006c1bc8961099a3bdc60f42a181ca116c48882a119590b961638199053e08b4006806101ca116c0ac8009000e0b9400b85890afa171461b826915a10b961638199053e08b40ac8485028e1d1403c8075078a0c8a116c06102b2001c11682e506f215244b087070e46) (ReplayFast.packedGroup 6 0x6e40dd80ad00ee05c43ae8986829f093c0a748d18b223bfa0a7c1bf03723b5c4d0888513fa01ec503859110de21d42ac81bb0ad6106c204814f13fe041c69e84c107a61d940018011014639ac4b68986829f15642b0843b099613d40a7488587b613041ec886f09de245c4ff486f8ab206fc0dc835b0ac20d4c17b8047098213ec1ec8225080608f443789b9140e0ba46a889a11dae34444f1486f86a60d6c17b85590ac2011c27d83d910de22147cc8996910b089411e83d90806011c2608fa51f3225fc781897c90df006c1a9835b05ee15642b0804709f60894056886f0c6e093c4da486f803608f420181bf037201c443782e913623b5c74989fa90df38cc7d2824f133921ae0138819837e06ec40c4815803e20546ad4869820a221242dceab0a9920f62608d3c8c13159c0dd8561037a182409048358806248a40cc0a3102b027442c480f820e13bc69e47a387420e4a34dc1bf0376240a304c47b020a1fba15bc5670ac2367a022c1bf037206f44158045101d05260a480331b21054e17a84f3008d054603b858f0f45052634d883d056e17240df81b91dae159c2ac836103760d9410b89ed12e6205440c860913b2005441a849311b2270c0a98699015a05240a888d082a706fc0dc8cd110b607842018152906b20d42428a1710bb11bc3654835837e06f441a460992e60db442e81bf037a0e4c2c18d9d0c1211bc50b8485106b20d4024886e8c1317242b385590ac2182240ac97306da172442e85670ab21584025804d1ab20e4c2c18d9d102a182624984470c12342a40ac1bf037206f4407836106a6205409782af102120f642e869b037e06e476b836106a620f41578868907b21742b3855906c206e40dd835308fa124c46c82af06c20d9410b81bf037620f44358d5912060a8c4da8985002601d43e6487986c20d4c157485d8ace15ac1db42b7837e06e476b85670ab2126415b872310ba0a8c15389f690bb255414142b7837e06e476b869b1aba0adc42e839f073a100c06c800906c206fc0dc81bb06ca06f47bd885700820124025886510de083c6ab8903015a02040a48d3d12fd21762458827854627da15bcd5d037e06e476b836106a60adc41381bf037a210443c80490739209e6ae81bf03723b5c1b08353056e15640dd804311b22144413839b0806036435380ad1aae122c4ee48518916272a413c1bf037206ec0de88271022214442e80410292355a413c1bf037206ec02280491aae206c0a488269a3b0dbc00683710fa6347234dc1b9037e3b5c4b5836106a60abc1518255044a037416f84030d3611f4245832712f136460df81b91f25361e24287169ac709541aa4d1d8ab215841b7837109ed213e03d8d1c903306fc0dd81bd1032012442749dd837e06ec0098015132a240c4ee47098e120792352c6a503c1356e0df81bb003e028a6acc9ed03f62762484c0b3016e24226aac4551cb1353e3f78da3023d20f62b383610ad60d941db8217107932b665689e492db004c4b647c38f861c7269ec1b9037605c2442c1bb037a11bc442469b85061a6c38e4d1d88121e4c67083cc9a1711b46f7438b8716114251ec4090e0633a42c88a3c99ef33ec00a8df299eb36742a647ad8f5a1532482c0131aad20de071835306c20d6c1b2898d13ae27fc0df856b0ac2287411d840107d208ac41b48e78ace158423d81bb037a047c0168fb08a9b15642a6405b8ace15ac02d488187ce33da43ac559037206ec2b0800d06e213d40b84869837206f4434887510c204bc440486990d224d409588e690d304b409489049067268c4b789451311010e242848b144100fe0df81bd007e20cc01e8868807f06fc0de8043007e2042656c409133925ce4b98a0098df06e40dd883b820605c23aec1bf03761d720a7c1bf037220ec0a74c3788120e6a3e9c559037206ec2b0817102de0bd427a41eb86c20d940f5456986c20d6c1b28353131a25144d2419d86b60d942b4409d87be15ac2b083730fa60274113819d18de30dc08280e512e203947cf89e898df30dc0df81b91dae03946378105134931be00e80e5020a3e344b883a719cd30de0728c36833b03940048007033a30de08289d6977f00740df81bd0d2e1a541d08d011c9a01ba04ec3730ad615843e98bbf18de0dbc1ad8365047602747d0800e977f0dcc2b585610fa60d6c1b2823b18de2efc1b9856b0ac21f4c1ef809d015a219c056822712d2007461b4867802e219a637c373189b15ac2b083f8977f06e40dd817106e615ac2b087d3044e2efc04e814b17b625a44b28967003a01e461bccdb050a1fba5edc3df1afa100c4a948458b9221125dfc3730ad615843e98bb186b60d9411d4b63828e041c7d18f9d128a25c25afc02d05321fba1d8c36f19b105ee01183730ace06fc0dd856b037a0ec40bd4b5b8e8e3c4254ec567037615840de87ef023e0a6423d4973874e25ca51ac4c105be011a0cec1bf037a0672516c47308ee15b2514c02d0282048a4fcc2d913eb09c410b49f3896e27e24f7c4c10f8d27163138ebd096e113a330c1ed03e600d410c44698cc23d8423486628f0312cc25c844e820309dc08047399ac61a02269c7390f02134a4dbc035055d2576010890682cf059c007495b862a025c4ad855d0321256e04b88b092a308bc10581d6924f0bc411249219d1e353a234c4690ed5))) (q (q (ReplayFast.packedGroup 6 0x29c4f44085837e06e40dd808d102e0214448408d837e06e404680831059072e2b481cb013915a604581550397012c1b0835b06ca0d4c43488bc82ab0d840df81b906a606f44178865007a258c76e82af130a0a8c475408b811600644c7408b8022012c2b3855906c206ec1ad836506a606f44c1801312d221a44eb8493090a022c1d086f70ea2348c04e81cb02aa002408f84550f7d0556008808b06c20d947d381551f7208420e5c1bf03760234042881e82ab012c43489d7090a159c2ac81bd092606ec2b5899b032a26cc081813b023e274c20d83850812257a04ec1bf037206ec4178083112d022e0df81bd00de3e2c034404b8116012c500809d0ace15642b5856102aa10020bdc1bf037a001c004806882ab009c444412d898220ea040c485037e06ec1ea8ddb118a020442540a785461a0a045cc4d0095016e2c6856e8097012c045805b07b20f6c756840309823b4c4ff408b80b604b4025805b011605244d08559037e06e42b589b9032a029c4168155008e086c46d841b1211055602589b900b605244d081bf032a06e4053882d1f32261c0dd889101063dfc3b289fd00ee130420483cc814f012c4fe8f99130e0f9c50140918d421ba4053408b80963e644c3808b0096016c0a48e85134206544dc404b80b60d840dc83530096004400e801b002e024405989891302258c76e8985055e0a8c0a4899112fa0f8c474819512fe04b6081812c816706fc0dd80a28123016c756804b003600747cc89810096006c008836106b60d941a98f9901662a72025c05b0096373c1ed83d90292130405684ed080602444d28155133102461b0835b06ca0d4c0488659137d057e242893681232f347dd807080970244025815f12fe3e2440c415f8096016c1b081b903760d6c1b28353025a23643ae80b2825b06e40dd812c8097016c0dc81bb0096040c096c8d90fa5012e048805b029226644dd83e5025a01fc0af8227009625144b3817b177e26ca0afc05b029226641f2808b02be04ac264412d815a01dc09689ba8117022c34d415f837606f442a81bf037a21c40438812814f06540ae8a3502bd024602d80a700ea072c2b483e5012234ec22a8fae8123029c03a805b0292072c2b483e5009623d4391802d0c120a142ea404b8d2a1aec0dd81bd044e024469d845502420a1434b8cdb07421e844a280490096266c0e7886c8f433ebc0de81bb024206fc01681cf023e01bc08280e512e115a602d80a70396052403f89a3032a022c34d886f134606fc0de883319ce00841d08609011f1a44037408b837e06e40dd808b1122021c416408b837e06e40dd808f0116205a0e5c1490396268c0ca8569094e1a6c507822b13a515a60a4807f044e2ec4437817a8397052403f835b06ca0f940e58227047605ee5af817b020a03942b4897083970f942e288f50dfa05843a4876500ea06ec0de84a71a761a5c22a8121050a072c4ed87a113ae04142a741cb874201d40df81b9037a336c0e5822b03ea26ac037819512ee218c024882c814f029c0a3805b037e06ec0a48815120626244be8fb70e022f346ab87650e921334391898b06e2173470989950b0e15f40308872902b016c0a480a7028e0d841ad836506a621ac4c4897d13063edc5e68d5709821334391898b19f61f1c4c940a780b606fc0dd82df008e02b434a8d010292291443a897d133a029c48182271ab6205243ac047015a1a5468080030e921d942ac8561028e13dc2e681bf037621fc43a875d014e089c6ad88830a9e3e3a441c97713b625344f8487f837e06ec48188759312089411e840490e7153c4c8486f87d2283a41fc4cb19e120de2ac85611f99208e01083b0902b266c4a689648fb7121c6ed469b837e06e40dd88d5110e022441141eb874e24b20afc19502be1a720a7c403126d016e0dc81bb10de3eb40a7886f00b604b405681eb0d36203c3ed89e51c66004400d881913111f6e68e80ad0d5a25bc51f872305060a0414e82850fde00142ff469b83d621bc0a7805b025a02b4260869b1f32239c5af87db003600744c047db837606f40018d570eee1c8c221891d05011a6e43781eb0fa6053c02d812d028e3e6468e80ad037e06e47ce801b1c6627a476b89a51aae1c8c14082850fde1ab4016883712e107ae081886e825b06e40dd83db02e2041c0728a0880b7053c4378361037206ec1ad836506a6016c056807702e21d7408380b381ca263202dc86f077221d40a7805b0166004400b881912c6040c69e8cd9098228f44be40b390de016c1dc814f01660f8c7c1886f12da053c14e899103d60a8c4f840b3877225b40df81b9107e3b5c7c1829d03d625f4059812d099107ae0df81bb014e1a6c40a80a3043600140f540b3837a06fc40981b910c602cc127887280b7053c02d829d00363e0a02dc1bf037221bc0a7801b07ca20fc1dc896d037606f47c18d570e460a04142805b025a04a441688911216021c7c288d5043607cc0028db680b706fc0dc8ed7037606f442a88631026021c09788711106086c7c2887303da07cc059805b006a1f6c43f483f9c6627ec2c88cf1037206ec26084cb02e2041c4f4414f90de0d840df81bb06a622144fe814f055e278c151895512da0b7c71980110146261c40d883f010622aa40dc1bf03760234042881a92db15640dc81bb0ac2011c51b816e92ab) (ReplayFast.packedGroup 6 0x2041ed459387e602b22b6c55f1c0115ae004800508c612f43c085731b71083e236820e8ad301d47434567802e006c525456187be098a2acc3531b71153618481748a1b227414d403d820a00bc237803c89ef088c19b80a6894b01842be420983ca358409b4207840e0824024449f8b923aea24ec5c708da00f224ac35705a2241a221c4cb19d110d62628c2487331024728438b80f61024468403d807a113a1b5c429086a28ca1b2c6e109b6012a01ec03d0e1d0d8601e889486b700f43864353807a28b215bc03d0e590ace01e8718850300f4424420f807a1db20e5c03d0e5d06fe01e88e2837b00f438941bb807a1f9a0dcc03d1cad067601e868682f700f42c94173807a19b20b5c03d1eb1055601e8f7682a700f47e4414f807a3c8a0a4c03d1e0104be01e84a4825b00f4772412b807a3b8a085c03d093d03f601e8f34816b00f424e40b3807a3cc2056c03d1e89029e01e810a811b00f46ef4087807a196a041c03d0a19020601e8dbe809700f42b64049807a0daa023c0171191011604d8fd88087120c212404181fa22c475f403d809606ec0df803d0f22012201ec0450106020401e8d570e461c1c02083df008a012c0df81b90376203c02182df008e05bc260800700c205ac0468223044e06745b182571dba27a2021c045101e020401e8043010e38cc4f44087890a029a021c04b008201144078081007a355c39183df010e02740218e131441010e022880f0086029e01e80810e89021e0228153101e00f40408d570f4a1c8c0dc81bb010e04b40464087809628745128a1f0b1a194c67d82810b3a275c1428227010e1f6204ec36d0afe05ca048c4091bb902362428081007a376a020c041010200f46ab872300920f64201803d010224dc0258045037606f4242808d050a00bc6db408d810200f41408e4f05be3b3c4f4408980061d541cc40878b06012a042c5831445020602280ad18dd012604180458ab21584022808109f60d4c1ad80488103012c4348085009606ec0df8791010e26544e580451486159c2ac8499007a158427c8a21106e35f42678080810f00f42458087126e100c02580450ab235f44348794810f01141ad8353015a012617b8046808b021401e804b037e06ec0228791011a01244288087029e36ea043c045010a0124428804b037606fc3c8808d007a1d144de404982920124043803d09160a9c7ab40878092065402581bb037e01143c8808d010a159c2ac8499007a06e44ca809110d2010c7ab882f0112038c043890b12f2235c0ce8edd104d012602581bb037e01143c8808d010a00f44d6848b000624dc2018dbb0e2e2692022c03d0096011401580b307be052404e8049134635344d54049813a021401e8f7f0eca01245088a390812163c6ee4049807a027403c86991b5a3dfc3aa85590ad6106c0428567093200f40df81b9037a35e424581e71a960aa47bd84c9016a0e84656804912de00d4034409d810a272c4dd89c91332122c2c78424808b012c434808d008a11540428043007a1a643508cd51a46027422087930292269204ec4411411011604285670ab21264022809d0ac215ac1fe8a0b010a010c01e80a7137a272406cc58f0221029e01e804b037e06e4046862d126e0e842018409071e001406c89a6813b17342254045808a012a046c1491f6d022e1b6878c810b012c434804b010a15fc2b385590a9a124c3b3408580960db442d804190d2012a01fc007071500f601f835306c2022c159858b0082004401e804b01660db44348085020633d43d683891f5d022e01f8085001217fa042c0410022012c1b081bb06b606f46a740458ab2158443484f6807f00f40088859008a010402581bb037e1e442ac836106b615840de8869010613dc023821b007e023404280091a9d00fe43c804106c20d9401d820f011600fa046c5590ac2012c0dd81bf007a1e4427b804705be06e44bb896f12e2259c2c78195099a237c41880b70d45022e1518041139e00544b54085808200441b081bf06ca06f41088066808b01140258869134a06fc24281bb007a1e444d18011016626ac2c783df01061b0c4cc4083809621a408187d2808b00f402581bb037e1e446c88009008a21a43e940459f2205241ad835305ed01060dd81bf120600f6045803d131e012c2b3855906c206fc0dc81bb06a606f44348041056612540414041809621a42c1836d0ace15641b081bf037206ec1a981bd008233d42c582af010901060098045008102162498083810a0234095888d01062042022c011037a06ec081811f08aa36dc142804b10d20d841a9829d055e3b744b8827f0e46349c41e8442808300440de81bb1b6e040c08f8455050a2d7c02588690026159c2ac81b91a7a05bc26082df0082124c042881b011a011409582b710ed02360df81bb115a020c4204085837e06e40dd81bd025e215c0418f7a808334a44b8403d8116021401e804b0082023443489710ace156424284930139023602588690ace1564249809d008b06f40df806f02f63b74008808d0fdd01060258869014d00f60dc81bd008a00f40208860814f0d4c1b0835b06ca26342b38559092612140aa40858116072c042804b06c20d6c1b2835310d212144c640858096159c2b58085070a0edc4348edd002206ec0de811f024200247d3808d839e012c2c18011090a)) (q (ReplayFast.packedGroup 6 0xb5c07f85631b15026e04d8dfa936b0c5c7f049b3974a102465549b18f920bea207ce65081e26724d6c4af0925265e1a889969357052c7b584171f22095476180458442011406e49a7840e38d23d0c7a10e550f3e06d80dd000a0f3c0b280a2934b088478582751d021b8411d4209844a35f416f84c102c502e605c8209026e3b3436a80bd0d4102e605c8755073e02fc05d89cc81731aac00180b903c9268e2bf88f90ac61d9a4d0c2a51d3126760308d330dda399420ac735096a1054025499b85460a9c60449998826012a4cbc2770ee526565a5807d16cd12ce25983448a0b193c28286488da31b447094993982a16046484991890e0a9c09b40c580f20654062497d854a25f24c7c00901da236c4c6c33301ad262e076887c9313132c49249878246048408188ee930b00c42c18117051e05146dc498386be0d5c11d85bc8fa71f4c092498189aa012a4bfc5750d5909061f4824092fb00545024979844a165c0a9497785261cc21ccc45b073106be1b781ae92e71454332472988ea1ca208cc4f1023109be2c3826e902301ec408497180f63b22430c01310c109ae119826a84270b6410946838b221a0a4b7c5911ae505ce29281728797163c1e5436589ce0d924b6c28f145106ee01681ba9153040c45448d191a2216a3b0c4ef0ec11aee01386ba8ebb11b43ae478d8b9a1e322b3c01d0acd129600684a492d700741c048b7848a22da376c02b0dd92546011895084d3008c13441ef8b1207ba38cc2cb0e31216e289885a8f5b041c3d6496984b23bb22e0c2750b81222e00e888a83770d1c0dd453d8c2614f43074437886e018c7e349678012259a366c2a3178514fe30b860f1182232429f84b1009507be00485ff049e3c1c0f786cd0e3208924b3c25501bd20fe2c683e700ee20fa4b2c53b0a7a16d24b1c53b0a7a16b24afc42b0b691e9625687a492ab206c295493d8916121462c435b896a048a144c08d1b690a1e143828906b524760b488ee9217144c299804a92132d2c0998b6491d70a2c1158cfb003224f2085c4e5009502d605683ed07e2042c05a8d7c91d314cc24c855b09f50ab61b0822485570ab415580488fa71f4c22748e7804239b23d9c28b0f6633ea471c5cb08a5082e10581d491bf0a6468747118aaa1c4246dc03301da1dca080c045020210dc1c848d786ae08dc40748d58062160c68f46bb8306028232fc65f07f9192e111864b0a3e252224ec37119c50cf62bf849c82330dc408c82f506aa003c0bb80d30679024e35d8cdf01260e0c0bc8fce867b0cf477948d18aa6156c71f473389d6193a388c4131e851a162af81e686571a14195871086b71a14399427b887209ec6e24149829214cc01583f706b523262aa85630925231603b8ce4917b333c1e648af87da012a3b0c107005e1d82456c46d0ed522ae14c84a7108227e42fa48a983063aca44ec4670095225e2e388958afe00f2296c5710aee17d2263c4c70a5a1112448c40f07b122362e6803c807f15fc23685c7071a00fc6dc48898a7e3baa443cdb90ae61b2a442c3ed06a5220e3d083d888871644221487f80c2003a43cc4871a8235a243bc519009510b62c884090885034621680d08a3b147423d487588b617ca439c10501ca2a5a187c30f053507a600e81e9002e2a2a0dac037036921c6181859890df14cc27d486d865e0ce40b7486b852a01223b4c2a70ed11bbe2c58203055607b20f4c01700362954377823500220d1c125824d037622cc2ba8061031a003c02481e91eb921a615482088ac3102403d8561072921962b18dae90c701ec6ae87631aae004427e486180e6038c6f6869890b714d4213804a84d708bc7a58048825b09ac1af835102590a8636a8721054104ae19781db03b20b2c0954243896e090a39dc5870e7521662b883d91afa382c28985ad05f619ec32184f890af21ec05247a388aa1e8a1b1cd4b06c6384a42ac5cb08a2113c26a848d0095212e00480050ec311bc3b0857307b6212c6dc47ab80f21eaa428c5431245212e1c281bd0899034606887ec89ef0b2427b8224909300b430f81d903b609c40244841805a17e2137c67304dd20f616b821690771a3432dc61f0cb520de796883386c20882418c1850a5520be01783911b72109c1a9482d933e37c478843af80da019c21b83ae904f22bc091481f82e23bac0ba41199c5613c417a811902e9203e111822105e20bb4407481b86b20d7c14d48199aba1d1c20ec41d0735205e2798f32902b163455e47a1800a1e823d6c57309de1eb4229481381e2028a408c4091cbd203e122804889b313646f247ef88de38aa3f3c4711c551f66718811e8fa722a408f47ad8ae613bc15b84508f4b12cc08f47a18306032a3c6c4ed08a110a629a8009000a21ec1c78395085215cc20d844f09aa020a3b6c4031cc915161f380e686830d042a2475d8afe171c6e14745867e1a02397c467035615cc6f2472d895e012a38cc32f02551c4e18680488d2f0dc41b7853709e9108e21186968e1f0c24386c2f3009118762e384710d950b06160861c8dd301ec67444bf85b612fa2a2c54503511a6e02c8144808b10cc022469789520afc73146298b96123c22942138c52084c10b8271094d1a1e183833100911a0e2658ce48cdb346c1aa84f31e71196e1a3804905e205aa316c429076d1826002808187b2) (ReplayFast.packedGroup 6 0x1e2e5db8b4907c63f047888a72884b0f944628e230955043e15a8bed17b2043c5de8bad003a10945e080d9178910965d6801d06e217345e2858f07c60d9c2b78cdf0ec63c440488a75094a2d2c2a78fc11de9043e4008bd9084a1e2c5e984830b1e0a9473a8d651a0a246c0e28cd51a46043c4d4478b803a1e2c2418893149d1e2e00e85c5045a120c6b28d050d8e348c3c5489388b60a2c449442597b22ebc0728483176e163c1f18d651a0a20b421286c71a4629cc5a4802119b215ec3c5c2a51a421e2a400cbd11002161430a8bde90032f6454e85d1100236645ef8061003a077c2c783e3135215bc20e807713b22d445798fc11c0528f61528a43147920065ec837117c2163c1f182a506ce200448d856f19be0fec0fa81fb0ec639e453c8091074201ac5a740e9851603a257ecbb715b3163c56ac2a51aca33440f2823d1d2e345a54ecbb3150b18543038584949f2fc42c7856f1a2e0b7c7c889db16a9290e3908d02930f162449d48a1914228aa3f0c483005e1f823d1c4830fc1019614c84a7042a019445041fd8062160c0fe87a2914300c423c898711411e8e01885831e7a1e8c70049198516290a3b4c48312311bee00b81fb054a3efc684465789160a9c082846f0bde0a841d0875103cd013600a828b054e122c6b687690df61c74026865692d70e9c4b54a4b8a2e13ea521c0151a3128fe1b68eaa8c0f17443034a3d8b1e3412507c3ad141d12de2c38673064a12dc1674a398742079a43bc3db1fae3b62159c5cd08020ff42368463056637ba213c42710ed1cb6299872c946f3a042d749e993d230ea51acd930add28ce5ab840917b9238e142809288a3172c22882b711c5022603d840901110b3e30682cf0c2d28b674085b08d173404291c6ab0d150c6618c852290ab172c42a84e108a10f5e1eb8999881a2662041c02f010528a601580a8810728942378083071d26764ce8928944b00bc2378105072a15cc2274391800e01841c84a2381020e42397c4d50e5d28861ec83db081a2602443c5770b6109e613c82c48e6f160c29346278b061cda2f7c02f08de221a224c4490eb914b62bb83130c4e0d5c16a8f5a862715dc29683130bdd1136289851908991fb621987ec8cc7118c4c043138626198a50fc46f143d112e23685c70895287e082844c913b093c0f641af9e9606ba256c4ad11392876015813a943700a409d41cb820e072a50bc8431bc12846013813a941f0eac025475d800e01846dc41bd9fc2089201fc75d037a00fa457c3f1115d0e362e684d71bc906ce0d9838c8a033bac11244d38a02134a505c7251c2528261ef8d848fc31f84676856c940f0c1429f4a058b9600f2501c98703b5072e27781ca853f005414f4a018036005c52349ff85a2046a4fec5370e212606270898093f714dc7a147419e861d1434085b106a2382a1bfc74106fd090600d824093f327e400c8013150927e657e8015149d27de2c3831a84030804101804893e30b4416b812093db1bdc67687be914f120c3c944f7914e13da4f4cc45099630f239ac735096a012a053c24704a2029c343822293cb01e456c49e380fa01ec56a45418ae216bc2d885410d0103ce024815301e5082e011822f041503ce01980f30ee5276603085731aba1d1c4ec839c93bb26942d749bb849226ea4edc07b1aad276623e8e1b12d50916010824493af102403d892c93a701842ba8207804639aa0f9c1e705523b2c6bc41f183e207cc1258206939711f430e4919874e24624e4c483143525fe2418716929b0654411c485026d097e13783d8848b15d4019825e83bf01842ba8d6f179e00740ef8c9f048a2e6403d882316762534562801f1cd639ec62e494d9ade2f3c00e82451732077c64f807b081207aa411c1df193e2f3c1f281df193e09145cc807b1ade2f3c00e8409099234ec001841d0eca32cc356c43d0799107603d80610ae6132470e8d3a848b01842ba82450bfa2b12122c9c9179e0e9c0ef8c9f1ade00743aa87491f861e7a0efcbcf12fe35bc00e81df048a2b143d689d2848b077c3d68cb300c215d44a641df939601844118be9139625fc12287490eaa35bc5e7801d0d5a10741d081df072e1a261518f5683bf007434a8d0103be1a2403841df8d321afc35086d503ea065403880c303be0384098813900dd1ab64e580610aea1ab462e49d39966273e43383df07b6130432c49cd8dfa1c1c345497f848a1d243aa8bcf1ade01842ba89cd17d201e403a8b9916763f044bf49cd80c215d43d68cb313962536356894c93972f3c6b782450e921d544bfcac5074e39e474d890e929b3abc62e482390462e6214fccdd129909166b786ff0d560a7c62e82450d162b12122c24517320184411429f848a2e64030829f12fe2b144e58027167525fe030897e848b091462e89cd17d21eb47578cb2939b35bc5e7801d1efd09166b78bcf003a09147bf8be8848b35bc5e7801d0dfe091411381cd050a01842ba87ad000601cc3568b3b1cde32cc22a889f158909160558d6f179e0074030857504420914001807300f22fa459d86ad0d7b009c35e49cb9ade2f3c00e89cb0005272635586ff139235ba4e5c6ab0dfe35bc0398b9913930a343458c5c938701842b9801d137f1a74001875f0e92153a389c02b07ee0e3a198c3310e2526f6219890a93770b4434349b980be))))) (q (q (q (q (ReplayFast.packedGroup 6 0x56c63c4713890a06545c646f58032378a376c4ed1c411b3659984ed1cf916fe69c8ced1c010ace1f6851909da0aca248cd3b1c3224da212c15b0849112e4718cda884b16fc7c0801d1cf510561548d7887af007400c8b1e87230fcc1ed873f09ce283c7ea86e106a5020601583f301021bb2196c3910ae2211c015832c872315c44238d331cca06dc20a438b8dc2149420b814b1f2209546e289b10b650cee03c81b4865b0fcc040424d966632dc03a81b59aae268201fc03f0895056e082819c821f0e2423383d681b3018c01b857117b22f7c2c38bed01b22f4401787130f4503665da806301b22f7a07ac5891785018e5ec80370aee15c40318bb5087615dc1be8713084a2fa2031c03d17a1017603b8aec809b157c4874043803a2a1201bc10f00860db4026833b0d9a1bd401b81ef013a0da45ec805d00f60e2c2c8849080bb2d642c8815a806f00dc0da832d049a265c3b987cb00ba018c07680f503fe0e446ff875c8deb1b34026810f17b2231c12c8b490e062eda366c33b009a010c08781ef148607bc1b6836889232a045fc8a4519ed0cee0878491006a0cea248c10f009a0bae1278f0b044a0bdc1a7835104330cbc10c81ec82b7297c4e18b4e809b043c02682eb176a2f640ad8e2d006a0e2c2c7879b045a2f821c5cbd916a210243018bde82b7010c087804d17b20bac2e4871317b22d44204807b071501365da80431276043c366804d17b21c4c5ec836d127612443e0828b0dea056c5f247c197ee2f8c5aa84830992006457a81ef0e4d1e6e00a8a7c8f17218c2b744fd9aba1d8c27e46cd97b21b34389c58f17d11b365ec810f00862ed449d86cd009b00d402646f5854e39d2026c04d17d91b3630a828d0b9a24ec366828b125639d2366c6cd1189135e2e4846f0d9639f4247848d09ae0234507871287171b3467441b19b2e15ba0adca330c05010e0878bd902b606c40218bd7090a09641c58b4c8363056c0878bd90dea00740218259036201ec5a841b18d42348c0be81b117e910ae76787df05ed0c362658a3c8087010c08785c905d619cc127831f116e1cec215841b0a7614d41938647093e0c3415546f58086043c5ec82eb14ed010e087815b00861bd45ea8bd917a6163c2b78d5d114e12445a646f5821e2f645f6801d090604442c7825909922d4a021c15b021e2f645d78bb90f16120c5db858f07c6010c4168b4914e61f0412682f305de269a195c2271289056e5ef8af7021e2f641b8832b0dea2ebc5eb85910f3615bc0ad8d5713b601dc5a68aed006e06d4126832d11b62bf253bcbb712e22d22195caf706562f420adc019002a2bb40ad8a7686572f64087832b003a172c1b88f6d051a018453f8be886570dc42e58bb70b1e0cac7b64af797be043c5ec8af717aa2fcc4b8825916ad2bde5af810f17b2200457b86f597b22d7c4008bb50ade1d8c3a3837117d20df41f184251cf202442e38e0316a22fac7e0828b0de92d8e14e8cf296bf17340878bd90c2a0a342c2860716be2f4c5a689ef0e052d7e5f4858f17d201842124a7f94fe2d4253dc07b1c4d01365f5804d14f52bf64cb87ca95ef359466a848b0f2609645a64a9d8812243a542c01514ed29fe03d89be949f276c2b747af8a4a0122366c4c11cf90e5e1b6857f032d043e0878bd9176a2fac5f4828b0b1e1b3473a410f872e0db4087857f0f5d189616f862494970414521c5cb005e11bc73e844f0fa6123c5254a3d99de0f4a4e1c015022125f66ab8dc688ff132c32c439797a211fc4be8bd9176a2fbc1cb8be8931316442b78d27036110b603d842c88ff2f445ef8bd912fa20040878bb517d204142e5842587c60dc42b784250e8e1d8c5798f11012211fc53d497d97a225f45da80d997b2007406c8be8853f38cc2b2829e908b1304422415782ae01aa4becbdf021e2f641b88a850c2a01844c4858517a6163c4be89a9003200543e3861d15da29dc260847d1f8205fc5a6497d8ce601ec03b8b4d12fa2bb24c4cbd9021e2a1430a867317d2270c03d807716a22bcc4bec2550a4a16d439d84111b890cae03083670ade337c3b1832a821f2f0c0878bec83631214720410f8362043c5ec8bb512fa26245ec8bef099608544ecc3a112c11a0e1d082148be71a0c69a85f28d171d2c34587548a471bfc291497d976a06c44be8bd913132004154879f0e4a340c5f5497d97be225c08741b197da06c40878bd9127625f45f546f597d22bcc2c780190de925f651e8be8918b2fc43818b5488c3163c3d143cb851625f20d8cbb915fa2f62087cbd1021e2f6423081b117722fec5f983978b2215bc3b18d051a460d9c66f84cb07c60f2c73c83971c8106c6087846117b206c43638bca8f172eec363c59109062622230c10f17b211845fd8bb917e60f8c5f283710b220d9c2b78cdf0ec63c440488a7f16ae3da47e086c715ee171c11580e717ed1b1e1b884251f822bda230c1b117820dc40878bcb17b216445e283e30ade1d1c3b18f11012229d45a584610bf911fe7e08b5086572edc17c878a8363043c5ec8bb5100206c217cc3e301210b0630e8bf883630aa43cf87251aca1b1c6688dad19aa11fc0f281e3091618c470981f903ee180472d81b11cea0be41958db30581224e2458792900316442c78bf48f172edc1f18f1114e62d241b8878b19b2004457480770a9d) (ReplayFast.packedGroup 6 0x3d9a13bc27713711f360308f62811b070404640938036024a3e5c58111551e4e08287d28bbf0a2c2ef478593de28f2396c2a70d5d1a0e2aa885e8c6f2a240098b0089a725c461244a1984e2b646124099832a243a046c24d011a128404c801509a6325455885a786e204142fe44d38132005400c84a1011a18dc1b8868309a6163c2d34683820a18de15189131965112e149869a813302341268637094232542e68371020a17f4558809918e222342bf82a308950466081811889a72cec7e08ac489431a0c25084d28d7f1334356cd251a6a3392341c4d301ca09341518e991aba349c37b87bf074211543ae8c7089a71a0c04684d308461ab400a82a312262b12356c22d0d0702342698423049a2ac400a89cd1aba0a8c37b86830895134e35684d3003a0a8c4898c828d5b08b4269c24d18e20234126813309a51a865948fc1156119463288d3509fd1a2e17a80d8894309347518d270bca128231bc08d049a134c03e8e7a8b4f0a8c3e544f180fa26a2269cd6301b1128608180d8845b08b4088440b8042060c6a24099939a102c3a380988897253c11389431a1207ec55a442386da2332115c22b07d2112a205c68b133d0f262cb870d12f10236126808d01b2040c126808d01b20e6420583c900322b82205c40b049a023406c83c908460e6400c87ef1665108e1e4824d011a03641cc801908462ca2205c4f107920074126808d01b2046463c4407880e102c25084d289e30f2400c801d049a023406c83991636108e1aa8409047a1f021e4c24d011a036421184f1170a04445c2858f17310f1e1e483c71a9113c608c8b8e89af060c2788e1711b222243d34423849a023406c83990845115e0c984568847093404680d908460d5411e811909ae276c383897a89d7102403d83bf0006275c264876506ea1ab226bc17f164d12de2d3864e8847093404680d900e618dc1aa417f854605fa1ccc2f506aa1e9c7b384eb10390dae2e486731a8e25ca14fc47d073109be241839883e7157c45341198232385a0bfc48501710236046810503e504c61d3801500061f343a4809988fa386c4b5408d826207cc2e6824d03ba05fc008801d053e2de42378e7d089e0264246808d06d60e3c43d826e8133173473e84e308de113c01e838d06e237a424c83870ac61e043d287850246209c04c82d1001e01bc01c429f8b9a22545bc417f826207cc2e6824d170a01f414f8b79007a15fc0bf429f8b9a097603e89bf173105fe6ab87230c622e6a098c1f30b9a0934098829f002200541c68ab104ba11bc73e844f098211f43c9817f109e1d443aa858f07be1c84355838f06f21cb41b58ace84bb07cc098829f003a0dc40ee825d13f10a7e098807903e6093414f80030eaa1a8439085cd15621e4c23e844f0c3a12dc21182a51591108e6818ac6826301e40f985cd09ae00841c68131003a10244cb842308de39f422784c109c611f445e8a0f135d108e20485cd032a0a8c766847d089e187425b8c86880b19cc2c3895f0e7508fe355872506f104c626b807903e61a8439084c913ae11f41d0861d0bde04c43188c8482631734264847d08a6130403c840912c6275c20480790d321afc35086d5032a0a8c20281311c9e030c11f842289af07cc12689a7003a00644d88c7109ae2ca24d8c195054600842e68c711652328c2378e7d007a37a424588690ae221ec1fb894f047a28b24d3c24d03e601e435087210d1218c423e861d1941268e168806e92c70f9445e83cd08fa1d6c2278cdf1aa9243e24582a91d99233e1ac881b120d07ce0f98b8f03e609345c288cf17311b3629d8dd083e707cc4878019049a1b3464a8b33132e258c65b4997881217ee0ca8d9a83e70f140f9425d80721c9a0f9c90f049a269c00c81f31652258c65141f3921e09344d38011028e07742fd8483132e110422a8497056a07cc74e83a104b91d9e1b68eab072e1d9c43289a2934f0f1400e8c7092c7161c1cb86730b2e14944b982f302e623246e28f4312c6106a36ec3610dba01224cbc7770e4a1dbc6688e1f038a38324b9c6730b92127c495c9730c91244e2c787ca89fb13f42b7490f849a107c64a8f870006244c65942f98b1e0be2471c2310091112e2258694918b01f403c8adc849b056c1268eaf18451ade35b8694916f01d4416c01b1cf509360ad8eaf049a22dc4168bde916f19b41268eaf02b62f7a423c3a7002e24b2416cdcf07ea13cc68d859705ea3d241aa48179b9e205c04f8e848fa3121415187171d321b643558d5d13811f2e73a81c512351f0615184850fa119b61aa8e85136a19b23cdc13f0fb1097612e8db885030dbc75583270f5212c41b283db07ea0a0239fcc1300362c12389cc1500362c1a37ace9b12591ace03a807915ad10862b7838b9a4e357424186b28677004c583427f874e2062126c24d0716056c13f824d171e0cec00082a3032a1b341f98e6507b6100c2608421047a089416f892e8d9b007463c433b971e01e419d8cb71d2608f437082211d021cea13fc41f0546121438b86ab0e4a078c0e2827e849b0934212c9ab06de24c42fe42b3854a28ea126c425049a0acc59985cd0d990ace3898ae0849b01d400c80030eaa1bd4159824d1cce0e5c65a42b3833a018415946f580ea1bd215ccd5d1a4e16fa159c4ed0b9a3ab415982b8884b109458f8019083e)) (q (ReplayFast.packedGroup 6 0x2a940ca84851322290455689b10b2e14941558280813b005400c8001001200140ca820908f215fc04e8d3317aa264452d420984ba06542c4824f1e0e089411382df19f61c8c38d86eb1a0208240ae81c7081a104c0bc81f506a6049427b81ec84bb2afc52c81950196264415e8ad083cf0bac5a882eb0bfe00243e785a112221f5c0f385c716f209745c249118fae225c6718b888b431f3c2ff8009033a162412787df19ba08920f3cb7d14de1bf41d38d5d03ce2e9c2d08ed08f9f0bac2ff8ce5049e3c1c3ef8225044e0b7c3e7891119ce2dd44284ce78012001410a84790afe261c0d582f711de0d3c34d811e99cb17fc17588511e0e089c127822505be002400286fd1f36349c1428159171d0bae2ff800919ca339c5f2858905d5339e6728bcd0bfe00240028851049e089416f8f07044e1bf47cd8d27050a2f7c0acc4850f7e111422a84c102b20492672ce470df9338e03e885096eb01f45ba8f86963b093c7838b1d0449337617b89a51e9616ba488cb8912222e4a528c01500322f541e28a508c5f0dc43174b7582662dd247bcab9074e31da27fc4091efe1d9427f84cd08aa0f3447b89d698eb25ac63a4ccf95960e9c6444adf969e01d456f4cad8b9a12940ce4c8f845a2e22285c0270a152556209881e8a17217c2858e6e91cb239411246258996164403d89db147a1f54201824f063e1894112452199221482225c02708f20854737844b10bd21466ab86fc8fcb171c2388792861f060c013820f061d1dae01a85fe8e33276c37ec7230dfa07262c4824f1e0e089411382df0fca072215bc5c7056e1daa25fc4bf023519c664783da8bff093c78385ff0ce21c6411247a182e2214440f436986be2552065c3f30102032c7348b4881970dbc1f98e6501020da43d0836f07e63994040836901962872648ce6909de25a47838c8f813e05c2290c4ef1fae39a4083840112d214840b84c6f8366048c25e83b691f3261c261c6730b92162c1b687670afa230446484c311f221947ef4c4d80560cf23c6c51907f1043e5f184ed021e1e325fdc51908f52b6e56d8c108db713cc6e786db02e90206030808095ff2bfc5434af180e62bc25fcc1bd04450a5e14b8eb497ef0c2c08e4bf5847a08225f9cefb01b12f9608c819d01b108ae00c822a97c7162430a4bdd803200545284bd1803a2f425eac019002a294a4bac9751da52f4600a8aa492732ac444f8c708baf120c3bc8e750bae24e25e7c00312fd1bd61d386f510cd1afe03e86be8d5b132c3564bcd8b1200da5dfc1a309e92eee28980a2977303b400f806696370e9c5584457890e3c3422b87da95d3145c27a48ad95022ff2187c46f061e33e23a9c75313411d5e2608450807f171c01f446d81921aea01fc03f0ead11260828b48807f11b42bf803f06ba1cbc0d98b1b115a112251ac5cb08de113c23e8a34948f041c27784508eaf15fc23685c7007e1d5c397875d03661294456c4e1148e012a3abc57f08da171c45687570e5e0d74270849909620c4a359cf7f12fd15a6359856915d126464bf86d91321192e6108c3502a22c22173c2e70c952ece1538d78976308ec112835105ed2bfe0098afe92df25bc22a8560920b01dc0098a3c8d3f156c2a984f48acb1a7c2b280e6831f01cc48240cb87b6032c29a818f09f12ebe1ec8d7d09d222ba0b1c2e902c5114e00b83a71aca33541ce8e1d1c890ade15b8452951f100c1ef8952929712144a5433b86762a3a5c6c6bb018e1f4a187c85f05a60c3a5afc03315c12d761b783f30f4239925aacc210b1a30725a6c58d180916fe3bb85be90330e9c00b88188d6315bc69384850d62180a5a4c46f005e29cc425872f0852138473283d90fb215ac45748559302119442a4b3180ea2c1a58dc46d0afe06cc42a4b07802626a257ec04915f708c411041cb83961eb41ae4af78eee390257ace6718ad218603b886108ae28f210ec2ed04392b86081808a95bb054c112451d8206048c28e8db6947701ec03b8ade924324847038a3a9487290c63b4ad98b1a329256bc08d18452b3e00d8f3a950b0b7c71e492f80fa0a9c4974a81803a006c57d4a7f9c123ea202ec07d00b929f62628c0482fb01dc0be4a77805234da539c105011529860828d0c948f12ec18946c98d92207a522cb310b1a2caa521c58d18e528ce00b801b14a128b60398b309407305c00d8b0893f3163462549f5853a3e0a4f7cdf31a0d278e2c68c9e938701e41748e3292b325643cf49c189de1f1a4dfcdf31c2526e62c78d1e936b2ff400c8b0a90ff21fc29349b1982e0054557497392e62a4c0098b0a92c7344c4b149af935e298400e8a64935f005400b8b5c934f269c00a8019148d269e530801315ad265e4cb8aaf003629724cbc013002e2c924cacaa100262c624bdca7500262baa4b9c01712e525e6621801b162d25ce00d81e9149925c67de8c1492c737dc5fe492f832a0ba4268892e92bf190c112491383b227d40ed490f846a241a46cc58f0b22323a466c58f0b2230d245ec58f03be15f245cc58f0b22332a231c3b908c522ae2c78c04912b163c444c59118d1118e03d89948733040c1cc410f88c6043a189c571062521ee0168a02892b0b5c24a485f820622e20d9c3ed0365032e00280ca865b00ac196406580ca2102397c3f10e5d213e03b89e28acf159c4fc47d38206) (ReplayFast.packedGroup 6 0x12fa186c40900f6010c34e875f0772192c466830c84130fbc03d80430d3a1d7c1048b01097f0b8c612420984120fba221c04311f230ca104c07b07723bec1048bcc87df0fbc021844300e6116658483b50e422c142c68d0487df0fbc0218c1a87df0fbc221cd570e460ed21f7c043056215a21dac589049e1f7c783822504760b7c09687e305050e2e2e680bc86cf13f42b9806101790d961b283db1afa104c0bd41f18b160aac01a81f0867b01e40398aec85c710240a842b188b2126a0bcc003041d02c61f3881080871dac02180b102f2269c4d7830f16ba0d9a0bcc0b1002a0074008800100860ac408381790ace135c0c189b10fca0da455586bd0516324411b8aa91546142c2c78653081211542ed87b30f6e0b7c3b18d530f4d05e602182b101620b8c1878011020e0cf400a80190fde29742c8817914b10b8e187876117b90ac615880b1003a00540218bd105c62a8c77d842d13610b8e2b381830206005400e8aa905c602ec4d842e389e6255468d42b1856202c417182b10772010c1b3c36705d7060c0f785ff12d21f7c22581710a1614443d884f485c710241dc8015003200045ea8a570b1e07cc52d88f908862972158c0b10086093c11282df0bfe3bec00a82b117ba13dc67f844b15690ac600a801901960ac452b858d14b90ac606586b117a909f62c88110841f1d542df41c98b1e07ca05dc58d0d6102c605d80431df607240588605016204c42ee81cb970216345bd413194e2163453640bb80860bac4c384a3005e11e4081824f1e0e2144112822705c60b7c7cd8285097e048a058c2eb04fa02ec05840bd881201ec0d882b119d102ee204807b0b8e0dc42e88589117a1e12058c2eb04fa010c1c5820f0b8e041c1f78403039604c405e80b1017625a41278fb3076a2092098c5c713521634559813118e50fbe37e8d5d13960e7a1c5c20f0fce171c1c583ef080602c405d81cb11ee3c1c7d98969076a170441543ef841e1f9c4e088f70736357437e438b820e072c63b8131157109f638c82eb00860d9c1c58c95049e089416f8f07044e25a47cb86fd050a35746938d5700e60fbc1cb8b2904fa24e21f7c073092e17941f78b2e8cdb32c42c68ca88bcb120c71480bd0176237227bcab90b1a2aca1c5c0430716214403986b1049e08942ff80051e0e25a40f78b330a4a1b843388e8101fe05a47d988d101450fbe13e87be87170bac428807306de1bf41f7827f09ee17941c58b33019631e227bc5d1072e065c27b8c888bcb2cfc0658c8687df0fbc40a8ac287df35741f744f78b1a077a1f7c24f134a0fbc7d943679df6010a175c66d09ee0bac02185e50fae04645d485910393341439083671a020722336c7190fae19b2187c10706e20c3c68a466d89ee0bac0218ab5049e17fc37e8f07044a1d1c6af822705be01cc7cd8b2d050a39bc187845518e913de27b82eb0fae323c5c945e58fae2e2227bc7d7008613dc175871919321bf43ef8d270f7e115428544f785d613da2efc07b081214362658591147913de27b871916590bae02182eb0a4214322d0ca8f1cd1148608385208a1b0bac021850d0fae29bc5c98b7d074e039412786fd044217fc11287471aae089c00282df12d639e47cd845507be0a14092816907b514363eb82eb008614342d085df18fa1bf44b4824f03de17922efc2eb0a1a177c02145e5844217fc29286e10e8e19c4112800501fe3c440b48d7a8bbf1bf46938485088a13044b4824f03de19c411045a186de2afc55588d70e56220c28583df08aa12143da450d8a1a13dc59b450d8a1a168464585dd84fe1bf22d0c50d0b420f7c1ec83db080613042ee83a70dfa35746e045dd964601cc32c45a190422c8c5ad86fc8a1b296427bc07310a1126e3368dcf07ea346c279859706aa0bd43328f3685d7010c3b082eb0fae2e6a175c7d700860bac24d8b5d1679126e0398d5f0df90bae175849b14de29b4538858d0bbd126e17584f7157e032c24d8a5289ef2d7427b89a900e629641458b1c89ef13dc2c68d87000601cc52b44f794ba2b4c24dc0731ccd0bae6e783f30cd90a0642a8450841f083c2ff425d849e3c1c3ef8bb0807f1bb401f415990360562104c02f09fd079e1b78d8e838f1b8442a410f8b121734252810e82bb00240ce409d81022872021c5ff0012079c00a8043134e26bc536809d14ce163c0ae8a69189a29bc0bcc24f0bba08920aeca5f0bca1ddc12781c70e4a08943c78a6e813b0fcc7328b4907b6100c36f8a688087079c00a801d0bfe010c5e6809d02ba159c55181950812366c556858b049e1f7c2928ed1044a2aa415582df0b1e07b43518f0f09a21ea44d8415d8bfe079c0218bcd013a00240028195112e11bc00a80190002082412787df044a0b7c67d87230dd605740bc850d19f108260ca889714b22ad4566849b049e3c1c204858f044a25242fd82df15a21a8c4228a4a813b010c5e681e7002a00742ff809d15460f14552409d813a071e1278f070fbe339c112409d802a027400a8a510b12093c78387df0a4a089411382df19f61c7438d8dad1a022ecc0e381f503da0a74155894d1581027655f8ab5090a102447f8acc8087079c2ff800900862d240ce85670b12093c78387df0dc2089417b8f4b146d010e0f38015003217fc04e804314f22384524409d802a0074000809d0ace))) (q (q (ReplayFast.packedGroup 6 0x14b214fc0bb16c108fe241823f15ed09be2a886828413304c00b8a8c81970f7c19540bb819600d405d826f18022b5c600829f181e0aec104433b8abe30da15dcc290ba20aec2a58c27054a384461242bb8bda32ea14fc36d0afe0a7c60c8f9510c61c1c391819706f2309a14fc57f0a96309c1528e991aba28e410a426f857600d4601425f8772130426680d905ea12dc1aa410f80f61644087415985da3b9a05dc0cb006a02ec12f826f1802093460c807b08120562137c25f017600d415d8c0706762ff413784eb053e22b2137c26f18110a7e2cb85250dba0d3c14f817286772ffc5fe849b02662eb2187c4c1099a1a2c24f425f8176032c01a825f15ae300212fc035057602ec12f803517fe0c3c60488ab03e50c3e01a8bff0ece11f4602858f0361097e24d8bad04be30244bf830d8db22eca12fc5c90ce60c34260891704bd0c3675c83da85770aec204819f8546067c69742bb817609344e889d50c560a8c74c84851aba1b5c6938d2f0dee253422084070889042600b86f481770aec0848035061a301405d8c0a861b0aec3e8810885f3154c2098bae85d7288c4428db8857b161c33d87108577032c6148035180217b46124159886a303a084c109006a05645ff825d0ade1e7c36b86ab0c060a8c479882285630a8c74c8d5d1a4e27b20acc10908120974301410f821e00442ef4109806a032c6008f950bd5032e08480890195042660d80cb06e60ac4084815911190ac612e8108838f13041e64109805e0d9a065c0cb02b6306c084858f1855042660d80cb0212161c2e684a50715042608480cb0232018c60d84090b1e17ec6194109806a032c08c80630876071c08484091d6d071e2e68d651a0a02f4668872117fe0de460f41098bf630ba065c0350196172c2c3810904ba129452382b108a201e415d8c0b1cf6071c50142bb819604242e58587094a097422884c1148e0ac401a858d05d20aec6024109806a04242f58c0a8213032c08485cb0b0e129422884c106e215f43d680350ade1bac2f58163175904260658035021217ac5ff41098b96161c084415f88ca1f62065c15f01960af461c858d18650af64d086d704ba1d4c20a840312460ac62948bb683cf0a9424580b882bf00d4065899b0bcd032e01a8c0b18122d3401a8d6501962ffc6d68cd51766352c41a8bac8197102403d80ca8223164405e4109894a02f2065ca7d17f902263b08448808f04441e387db0786057a021cd7d07b227f41f68740806b00d40218b60806b011c0658043049e02241588011057a303420485ff021200d45e682250ace0b7c1b18183182a1f942c28ed08213022402180cb057a303420481e7182e164415882e902110af615e82b18112010c02381e701960ac42e585ff006a304449989d703de2a1c12e84528563010c044824f019617fc01a822505be3044158893313ad0ac658d82ea8113093c02381e70196162411287df0a420c3c17b404785f20af4021804705f2022460c807b00060ac2044c043008e0be40f385ff006a0c341d384850112306a175cc1f04ff122c3e18e12808f010c17c81e70b1217fc12787df006a089418782f704fe308c2c4824f061e17fc01a8f070fbe25a40f782eb00e62a2c5818047113e14943388c2d08aa0aac0248f6103da18844ff42eb939e2a2a13fc22505be30bc1758e13151209fc391430f869e0d446d0866085f3010c0658c1085d7282c4bf41e78196079c17582f9057a079c08c80cb03ce010c17582f90b1217342528bcd00f23dfc3b287491836153c61542f9808616242e684a5181a02f42c78c1285d7079c2c48cac857b1dac0f442b18eca0be46124219801617fa0f3cefb03ce010c0658bcd182204cc104c4d31831079e06580431df6093c15e820903ce16144d285d10c0e3ecc20185fb184e04cc2fd89928413093c11285890c8219142d78fd70c69043e204896e81971dac065410989a23b7a065c10f0212032c12785250fbe0894187824f0b120bdc1a7821882130424021810f0412097406581070b1225a41278f051e0e089411d82df04e22d8c0f6410984122f34021810f01960974084801106ce2bfa084c043049e16247238f7f0e461d9415882e905060a743ef8f07021207b2158cb0918420b8c61a425d919a2d52104c0cb06da082401583f30dc2020473283db001e198c21442098196043c3b0825c821f032c1b98043021e2f8c2c485cd094a2f9412782bd044a0b7c1da80bd02b3163c73940cb82b20824158833b0196010c60c84091f2a093c11282eb05be2f344638ede86770ac40ac844300861164466894b06751166127822505be30843d5833a88870ac40ac83ef80560fcc3708e6507b63a94209851716ba13e2158c2b102b2238402189871df6093c2618bcd044a0b7c1da8409099a35244808442876b307c3688bb28413056410483b50196010c60c8f95149d0ed60ac82090196010c1da862518610ed66108f4f06770bac5e6430d952210b4543420984120ac60218c22841305644708043130e00ac77d824f09862f3411280791c8e13fc16f87231c26307a0acc043041218dc0ac804308b2004c0218a91151a163467e83b482b308240ac804315fe102447c833b1a9213345f941598022261c15881ef076a1f7c78387230476349c0ac420980860fbc104830d160201ec021869d0ebe) (ReplayFast.packedGroup 6 0x225c2378105005e209c2b58d8a80c700f40218167005e0f2c1b38ad5173900f61b68043020a00bc01e8cd9112e0be4143403d8086225c044816703ba0af468287210a9e00f401c818715c20a8c3578062807b010c04482bd1aca33542378105007a15cc2278e7d11d214cc57084990ac624542b5838b1fa500f62378105005e00f41ca8db90aee0e841d583ad073a0e6c23e8403089a287c4fd804a82cf010c2378105005e0db42e58e7d07820ee40b38cd90f26292c0c1818502d22fe20b3c04308de0f041e583b90b9639f4017836d03ba0edc3c9803902ce292a1e5c58f0b22330a1e0c043020a11bc2e5844f091e123473e8897005e0db41e08cd90f26145c02583cb050f0af414343cb915e22421e0c043112e022415e82870086022415e83b780860224082846f0b96113c247848d08fa39f45028571005e28d46b2840319aa20a41ce83a1071e3a9c4de890b09f610c478285b106c204f44d18730857b2b6464f42b192ca1262143cd050f3e1c842918286830f329c55983cb195104c624c844c808700bc021858303820ac4098818705f20af430f8f9107820b7c1db8c9e8783160c017861f106e149c7c88255069e0a3c17b889902060b5c080811d02460594239852901b90ede2c1849f0b060bac189c80104f313347d54187808600bc09885830c3e07041588f2905f2160c4a8804906da04547c882790666259c2018187057b325c65e85911a3d061e0c382bd09963b4a17cc36d005e13da098c04303820ac42c1802f02620be464b8cbd0ab22e4217cc131008607041588583005e149c17c8b870c0a2e942618ae285f3010c09881c1056200bc64f807b0b0617cc66142bd83fa332a0c3c1fd195104c602181c1056202b405983df07e6089c0d98187008606cc0e082b102620aee05683ed0b06187c017810305f2127c457835312d904c605683f302620f020d9c0ad07da02cc74085830c3e3ca425f826b096d061e5c88b35128a2af2098c7d114da2d4c009841e8087061c1b6802f09ee061c02183f31cca0f6c04e808108960fba021c043057a2ccc0988b3300e62e3a098c019026106be5788ade826332e44d4858d1965010e0c3813109463c5c1f882150afe11e40d98043076e154c25d81af0626046c4518293031f0d8451b82208087128c1f8821508f20eb4507857f0826152c15d804282630db4017818709ee061c098818f07e639941ed809d0102112e29a80590aba03e427c81830f21016629a8915005e0d4c6e4838f00b2047a0c7c187057a1ac40c78019089616340bf8b9e889705fc5cc418f831e0f063e88ae2831f16343e88ae68263061c1f782bd02620f042c6844b158a27340c789191741112e52b891916850f063cf85230782006452a43c18f3e148c4d48a6b00e62952098c5670782112c09889191751112e00c8e8f139a2b2a1e0ca5d12322d1a190c13b03ba00e215cc13b03ba0a864d58038814f029c11042878c622ad20cbca3b1351061e1438c9505720a1c15e857f06da065c23c802f194a328c15284870b2a2f640818ae10542112c382818703c607ec55842b985720af41438ca105160a8c4f18e7485733294143c2bd005e0f042bf8479050e32e42c88561042a0e842bf836d032e32dc5c784d11f210a1e10a83a1097a08541d0857f06da065c0178286830f0854251842f08f200bc0818ae100b2047c0c383fc850f28c466484830f8a0a9415c8e0103ee1c8c3de87511c1a341c3008d230642131c14343c1857a0f042b485910f3e1c942c245bf85e222a409e80488b0b18c465a456999720f0615e8989198e330c145858f0781159e3be8aca8abf18c456345598b2213f205fc879017e19ba2a7c631195d14b603b8d5e8a5318b420c882e898701dc356444980262482162c583005e130a15ec02f06da0a7c27b82b1057a30944c48c1c857b30d4158c02f06da0b1422482b109ee07741da82b10166089c05683df0a52039c5c981fd057a2e9a294c2b1172e02bc15e8baa8987130c44c452180ea2d621dac0650769130e24a891285630ac42618c9d0b1e2352158c583005e0ac2175cd6505d63412224c29f005e0db422484f7935624c466c44d388962b82268c2df04fd12f6265896088930a7c12e8a851f210bae6918cd513d90b16055829f0b060bac30f82c512a23ca40248449015a3d2c25f8e0b096f104c1b085b28893160c01784490b1a347a228c58309f90b160ee83b5058a02b405983df07e6089c228858d0979114625e80e709a215ba162c4490b1a160c2b784510a4e0b12224c449096d0ed62538841076a09c441e42eb81560a7c26182ea89a32cf40c78ac68987163446a42c59562063c59441ab897e0b140d58477141d12fe01783f107da283c2ac42eb88920baa25ecacb128a2d02175c0ab194a0af62c385830c3e00bc05680b3057a0fb417588af0e6a3a0425e887b051e0d8413585ae84af1c1c391825684f3160c4a880490b0e0d8433e85af1c1609e225bccb103fa3272252c073160d127e1b0883709370894117845985e20122228c5830f1511262c1802f0b1e13f2221c077110111061b98a7e87af0f5c56d443b805221fa21aca81136910a61268062881f267404e4081881e0202203c03317710f0e1b88a60876b0a64450438b804e217a1bcc32b180102ee05580ba8657096401a42bb8ae2)) (q (ReplayFast.packedGroup 6 0xa9402e802d03ba087c1a88289042e075a10fc36105ee0124117821e854b00b424f428986c2161c33e804312ae16ba133c1dd01ca09960168d80834f0a6442084a70b0200b42e181a684270a6442084a70b0200b42e187290f96084c1324239805a0d641ab8295047236320e3cac3109a32f20d3c9130f960b641324101869214aa02ec10102b601740d381c70202077411d862f0b2e08d4110836104aa0e3a11dc10506e200b41b485eb0b1e2cec00d8077083a219c5cc8cd91589071e698810102322f640d3810506e2327c594801b07d217c403a886708aa2ac46f3811508fa1a245c241a787ee01746988101023216042b8838d0b9a04141b8802d0382069c7388f9119b209541778655032208bc0e9870f0f26047423282cd06061ea41588db50512190c20885b4834f00f408085cd020a02f42c78c8280bb04041c681190a4e187c0c883770b9a077402e8267034e213c11d82a516a228040e389a9077a219c53542a5820204642e68409038e380c61b874b19be2b3c57941c7898a2cec00d83e502c212443b281c684cf0174080838d0232149c30f819106ee173401681dd17b2069c46282a5047628cc65189ef1aae0acc383826686ef041423888de854b04042c3861480bb149c08081190b9a0dc401e81dd07ee069c755837704762de401e805d020a00b405e858f054a0f0a11dc61f04750a961528b1f08922a9a1e1c03d1919069e1c681190a4e187c0c885cd020a0dc40168cd907861f9407e81a7045e04840ec43f7807a31c211dc13705e619e411d43ef8d422e121bbc10508e2187414c85f50f961cc475e433b881226a4131837706750ede5c18b27075701cc73d437d8036005c529436987c60f9459d413582662f62080cd3106d2040401e837d020204d4599437d8c3631ea1b4c3ab020200f464a82a31c863a6459988f517be0df41b443ab820200f463c41358202251c6594101820217147638841053207d409a436985ea1b6a167c70f15b9024e00d80930d29048624a8216820300f408082cf02420eaa18cc5b906c10b3e167831882030da4090810084f308d44784121854608b41f58e430036163c59d4101807a172413c82a31c8604842c7810116f504866828e750daa1c846918285024109e61dc80ab08121f0411e858704f10da61b483ab9d5e32841518a271a850ea62dc8832871f16e401c4369807a0c667578c70859f321c6428c83054a163c2eb42c399462c6c1618ca0858b100c42c41e3815e31c209bc61f12a23ca402441358546078c38387050dae349c3908121890a04dc09a87bf088a0a0c0c9813908aa130416f81210c9a1d3418c4287866e3c4a13cc6730b9210142da8865083614ec167423b9256193a0fec02d1a1e0474121847b0606230430941458d26359a031c01b124100f601e808d00c622342c1829f0b9a39f42378105005e0db466c879304aa3e440808221123a37a2032c28f10d5018e01e808d00ca09340a2806309423062031c14500c600f4032808d049a09547c8835505be2ed40fe8d2d099a306a0fec279183d051601e8063020309540b3822080cb1cdc03240f387ee204a032c03d03ba03cc2bf8479042a128c032842f049a197c1cb85f681e7018c0798d63007903ce031803d020209547c882211e160bcc11d802f06be09cc079877300120da44678e2f11de05141c741678e761014740410180c600f40ee802f0b06187c12a8f91106e0bcc11786dd1e520a3c44c82c5020200243b94063807a023414f85830a4e018a032c5c500c9018e031803d011a0a7c2c1802f147e0aec143816713722e8c0fe8b90850f00bc01e808d053e160c031861f147e0a1c17ccf29093d0a1e1d48287166602c4659428783fa330459f8ac90b1e129205ac61f093d019623c80650f95018e01e808d053e160c2938063007a023414f80b3045e02b447783ed016a160c30f86dd069e0a3c44c89f106a6069427384130cee151a0d5c5830355069e147828680c700f4046829f03ba018c17c85831e52187c4a8836100920bcc33c82b5034d0be6031803d011a0a7c2c18f2900ca00f4017861f12a20eac0244063807a023414f858306da018c7558b8f03fa2e72031c06305f2163c427803d011a0a7c659836d007a160c755802f03fa2cfc5f68ac9002613fa17cc03d011a0a7c17c83a9876e328a031c03d011a0a7c2c1802f03ba187c03180651e52254402482f307560ad41b08679034f0d0c0d383a90aee3ba21d5c2f30b06172433a864f0c92247c332406385f20eac01e808d053e00bc0318451171d018e0fe845100c62b945d183c1899a110a1d5c2f9007a023414f8bd9118a0eac1dbc1fd19290eae5978b07156d0be601e808d053e160c51f4287850e075c0968216850f08bc135870f1c1d059e5c181fd1715018e5ab81fd169d010e1b085b4807b00f439b8043007a059c23783931fa2160c502810506da04541438a1700c50a1e2378105005e1cbc3b087d9030e05120b3c043007a160c23783931fa210bc502828702ce018a143c0890085018e2f78a25085e018a0c3c3570fb20644169812482cf210c3bf83fc80c728947e98a1e807b010c1b6802f007a0a7c0828cd914e6059c1ab835f069e225c23782551f22088417b850b047500f60218897020a00bc1b6803d00c633641e58d050f3e1c84291855e82cf) (ReplayFast.packedGroup 6 0x4c2021c063016a01742f5804304760af2021c05d016a05fc082802d0f5a0a0414385bd03a604840fe84d504d615c44cc8042850f00b409d829504660754111805717ed095e2de836102ef074c0fe406382fe02d430f8f2912a204dc0828371005a336435a849f050204c40bb80b500ba00b430282a304ae127403186d701be105457741318c3e02d40828f4b093a0d841228a21082604c44cc4281827e057e082855b02bd064e3e988a9032635c2121c6e1043f0414140417f848602d4082837100ba00f40ee85eb050e26ac159821f1d4605fc6ae87471f860af2143c9ab032d099e2d08922848f145c437424587b21e0c21885b2848702d40ee802d020a35da11cc4090dd1084e1f28952816b00f402e80b5042632042f68c7a842700f402e80b51d5e084a10fc2351eca1c9c11c82210b7611b41234213832e17aa0f0c28503a617520d7c03d00ba1ad40cbc8d9148504d6592858d164102d602e802d026a02d411a81af032e15d403085bd001e076678e805310f906be05a8235026a01740ee81e0832f149c05ac135016a0174016819703b215d40308cd9035e17ac41681b883b304d405a805d0d6a059445b81b8838f01d473d41b99672163459a4197826a017401681b9032e018410982551f223c2c17b834f0201065e0dc805d016a0df435a89ab032e2cd464b80771cf506e609a80b5035e0df473d41978b1e163464e416597ce16345f0413582ca04d40c2c2450c3e087a09ac1dd034e00b40b2810300ba00f40cb8581030a0ad40cf828f041a04f409a82dc832f00b40b281a705f10596081802d007a059411a8ec7048e060c19481b90426343c08e84b917f5059605a837d00ba040c016803d038e15c42c0819703b2084c1b4834f0bd609547c882b30442059420185a30d52150422a82430245084e0e9828f014d07660e385d3032d071e30f80b506fa00b4081805d007a07741338197038e127c12a8f91106e0acc14781d903ea0b5c741812301be11542c382130d52100c0b241c7816a00b4081819704ce0df40ee856f0e8e071c0ec891305ae048c22a8383192a0f8c65941c78c3e0a3c181419784ce02d41be805d076e071c2c880b5032e0eda133c02d02060ae2123c23506521aec105c7ed044105fe5198591132d04d616d89f30a39037e45c866c816b02d402e803d02fe04d406f41e1847216f209ac0e50aea077415a8497022a0ecc12340df8a4e187c105802d02fe039402e825102a6078409b80330762089416f833301be100c09a860283c3039410582510c3e00b4080829903c10406080890683c3187c105805d02fe03941288153044a0bdc19982df03c200b405a803d04ce0d2c06e84030c060c4c16142678aba158c1524251805a0a3c24a81d8837308d401681831b62187c79281b8841705fc05a805d007a077410582450766125c15a82478ba617ac1598485054624d2105c17f0c3e082c10fcf290605082e02e80e502fe00f401681e10c3e0c0c14781d905ae048c22a8743056628320f0c9ab02ff3abc02e85eb0c0a0a8c2a4817e834f08cc7e5412187b635f44778413084e343a05ac0e5005a048405a8cd9006615e42ba857b026e3ca41288221044a09ac19783330c1e185c06f84b10d9902d609080e500ba00f405a8185830a069c0fe85810aea15cc2b8802d001e07841bb41fd805a0d5c09e890f0b71078610f820b136e01240fe82331e29069e14a81d30b7906162c08575005a003c0d3820b03c20614106813d0e6214742b184b500de22a402041858b0215cc2b88185043f0cfc14341858b0215cc2b889b7009206140fe41e1841600b42c083ff0442089413885bf03a204f4398851d0ac612d4020806e834f0a3c14a819f86c209c205ac121005a187c09b8f29016a0a240ed4177918a213c5ec40b5824204dc02e80b504a6149c142822505be0cd40bb8eaf0c0a087c189801b148905de2c383490b6902d60908f29016904ae1a1817702de19fc574412181ca0174016803d03ba04840d383210256067c1bb825104ce091c0f0815286ef00b41ff8221044a08d417b832f10e2241a0cfc12104aa0394090832103ba00f402e812b005a15c40d38221044a08d40b28403033d05962d88e8105fa15742b180dd08f605940924369805a20c4181412b805a069c0728a7703b2076c30f8369120e12540a9826b044a04ac3088d8a86d3187c01681db03b2039418182d70246147422a85631d0209542c385b1080623b2190c28f02420a540a9805d064226ac112822104d60b7c1b48135862604d21b4c58700860d26201860286430a3c14a830382a609c624d822083af249c0244121824215d407281d684cf0d5c17b8f65120e090e18182cd0b3107861198d8c83af00b40ee8d74828b090c28e412183ae039401681dd14ee07640ed8271028a04840ee805d005a076c0d381d903ea187c53b80e5007a099c24f860505ae0b2c2c381230a3a090c22a856310ca3a04443823d03c21c1c6ae8747056630dc519838085672c6c2c88cce816b00b405a414583ba00b40eb81db03b209c453b80e50242077402e802d03ae076c0d381d903ea039401e82b3028a0b5c28e8d670ac6219411e8e810f910ace0168320828b00b40ec81f510920bc40a241d7851e0a540eb81d310650a9623d81911d41087e2758bd91c8e371a0ebc295051e)))) (q (q (q (ReplayFast.packedGroup 6 0x4340be8b16821b163c2b8802b05d502d60048589015e15dc05a858f0b2231a412f8f9105be34aa05ac0af008e15c43f0406380121624601400982ae00242c4804702c202bc2c38c4f18a2312c018857101690026023803100c601a40db800906a60e4a004c589008e058405785870012164c1d0810d0982052c6be840318c23a7c5888cd51aca31742c9858d132a2dcc0398698821b276405740638012011c2c98161015e161c2c48bc318ba318c0fb858d153e2cc458b4009808e00c40578571001236e403183a1082635f4260896081cf2f1c5e280e7179501a620984e91af900262c380470ae206ac2aa8113050e28ac2c98031116206d4004810d00d202b20dac899006206d402b813a836b28ac2c98031023a0c5415d8906822715c402385550b2600c408b8113076202cc01881cf11623df403783850c1106ae0d5804682c3011c0b081b503c607e433b81aa83f315dc02381f90355021610d8085137628aa0fcc55109ce37ba0f1c589076906d62c48157189105860ab85891892011c2c48593162202bc02385870b1215dc2b880ad006205841438a6316e2004c371817900ea2d2a0b0c3df006202cc3718227128a2a7c53a830d041d055e05785890b0e011c018857118c2118462e40f584aa3e444c785fc815f1624629803d008f02bc02380430b0e31e46438c11011a322411f81e2815f011c2c380af02ae023465c8cb701ea32542c88ad481eb161c0578cb7008e03d4212827a82af02bc0238043184503d6021801d184502be02380430b0e15e407280af01ea007438989711f820a7a07ac0af008e010c2c38c2f008e0234057858701ea332413e8ca281eb3abc02340af808e010c2bb80af011a093414f80f5183502be0238157008614c40238157015e00740b085910579058605781b5078e32920abcad5008d03a607489a881eb3e4412f82df1a5903a62418300808f055c07480470b0e16242bb8c6101ea317421086e301771634631404781d207e40ab80470b0e16242bc8571084a31840a38909090603940a385d10d661c5c0b08011003a005c00780bb1d8e17e407e825b039e015c119895c83f303a40ab85870b12310c241842505c22d920fbc58d139103a62c48c4902ae161c2c481f901d2120c63040e981d2161c2c485710452149c07a81f718060bd400e82a48453161c2c48228854b3e442648b6a8453039463081f716220a9c00d807701ea0bd422b41f98b0e16240ab8133188630ec241879d0ede1ddc66a8725114e2d944698f9083ef31843638c6280b731542c68c5a808f011c02d81578b12314a02dc04700b603a62c48c3e817f1634622405b8b0e16242bc857100b602fc63084831a7e142462440bf81ca006c00e801716221c9c293829f00662a0a02dc58918bd011e02d80471909016e023804318220234644805b0b1a320a02dc0431822161c0748c86808f011c65a80470b0e016c0218c2d011a331a02dccc50d8e3284358858d197d011e02380bf08ba117c0218c23011a32e42c38cb7142a2864659858d00b6194c154848b0f321a146ae891b1ee20e7c3c48375074607e40fb86690a5e1674114873c817f011c0218c23011a32e42c38cb7003a02fc1528b3302ae3254659858d00b6122c4868d5d0a0d055e0218c23011a32e42c8856f02ae35744498b8e854b010c611808d197200741528c9507ca164448642a58042161c65b857909ee09ee0f38b8e817f32dc0218c230df62aea023c0430b0e011c1eb80bf185e023413d40bf8086161c02383d701ca1da416e808d05ce0a9455882cf00860f5c05f42e781ca010c1eb82e7017f116c24183bf1ca2142405f8b8485cf15e42fe42dd808615e414f85fd1515011e07280430af2011c14f8c2f1f821da454540478af20074046804704f7332443a851b1945011e00e807f0ed2120c07282a9008e02e428483ee848b08842d98275048908ee4d584170296095401986430b6609ec06d419d844a3cdc6be417f844a05fc6be4191833a1bb4030823a83032ef45e08181178d05f600c817c8237041423885c702361cc44e241878322085401783530eba04940c3829a85af0b5c5a5807315d50b5e03a89e482af1e7c37f84ab1ca60f7c1d08156859f116c36042c3830613bc3d042b98306009c47387e48217031c078810b02e10a9656486c715950a4646d8ceb081639bc208878c83cb0c2c45d406b9aca246c66a8cd103ea0794035823d07422dda053c581014d0a1e4d5814b082e3e4412a895105f60912053c02312a2095c05381db84660b3a053c0a703b5095e106829080bb08d4111802900aa017211dc4ed0b9a18546be88770b4a191a0ecc951004608841118f2b0d0e076a02ec3571146017202ac52700c2286c7b282350052228c18581d500aa240a0d7cdcf1a3613cc17a835502ff16ac173413189c219aa090c5730a4d01a61c28068816b16343d14063872a36e41d688ae80bb0d641848d8c8087018c021817f016a0174016803d024208d47b2822102620b7c11e819711f904860318571008605fc05a810500ba00b401e85eb032e1eb414382810262288412b822f03a604841ea8e0b0b61018e293804300c606ba021c17f016a04141b8805d008608d46fa85b9047607642de423b834e067a098c1050f5a0a1c2de4063816a187c0bf8f2912a204dc016849f0502) (ReplayFast.packedGroup 6 0x2e4758847d19720b0452384ef056e3332031c177000e02bc02c8181013a018c0108a7102fe2b0a04ec181000e3abc0dc4063830202740bb8007015e0164031829f0322040c11580731d5e178a0c8c177000e071c5f3817f16b1060604e8177000e02bc02c8063007a0a7c09880990322060400383ab14e106460038ae715f2061e03c8e7a83030084082822b00e6148204ec0af000e2d1404e8180815f163459d858d015e06060bb80591cf63abc0398b9082ff01cc6f140af8b1a02760bb803d0262026402c809d038e2d4a04ec05907550266082892309de39a420686c880c700f400381cb075604d202cc177053e0cac003801d003202642c6805900c600f45924063813216340bb829f003a001c195801900b20434031801101031b84003803d0102100c1ec8d7d09823abc0578243020a13bc4c0846519262f5c09f811f09160aa44778fc50dc9020600380811d5e02ba040c007007a090c3a98c9280b3311458c8aa107e6399404e80810dc2016204cc177053e006400e832b01322a6c5898c410dc2103c1f98e650102016602c83da813305dc14f8019003a001c04c803d026902660bb829f003a001c01e81cb01323abc63d4099807a090c0828c8d0586122c1548bd31af2065404c86d310d2100c3738bf482ef001c2128177057905f64fc8c5082ef0cac003859102bb163c07a8c68800f001c195800702af078c049414b8126080c11a8f5e81270d1c0fc407186de057421d8190800f001c049815706de06bc0388223044a3d947c8823304a60d84147814b02ee018468681fd007105de09b825110e62a4a0a5cf65032200241b78583015a05fc2be863f02f901c6049800702b6002411d82f305de06bc0ab8d8900e2052c09b863314ea298c6698a9e829700b4030813b0072031410d8318818b1974122407182b60024016823b029a190c1ae8d7d00c216ac09d8221007205dc1354007800e024c03880c507b203461ed85ab12bd03160ad81af02ae00240a6835d068219cc212893d092e034433b809b029603120a6c6410c7e18f40ce414b835e055c1f884db0a3e0fd40db819d086a0b5c5e482df137d03161a080c5098235f47eb84030b56089478582df029606dc1b18bc882970fcc1c3818681a30ad45e08b691d3a3162062c2b5018a2d2c76085a91da50316030836f018a00440078039036e01841f983890f3622ba062c4450eee376c7bf82d707e62422003c00700e323c4038829e814b00bc11083f31cca0d94052891501a101c606280710126055c0ad822305be05340a58a9718aa23ac1c88b0e829b30f40a5ce551b0d03160388093044209240ad800911e23a140ab823d044636240a58c41177a30f45b28d8703021b14062885882973a140ab8221047a24ec5e38b6f18ae01e46c38de30d8a00643cb876d162901c6049815b003a0dcc4788e8502ae01c44848e39178501c6742822311e236241108249001208f40ab8c5517822da40c082c500e1022e0ad8009084a00bc0de81aa800f024c0ab81af02b60024212800718aa2db45e281330296310415381bd0c66319a003c09302b600242128007029a00bc0458039037a288c25f817d0cd506f649d857313ba086c282414d82b600240a6821b13b905360ad8425053e06bc004836f044a094c0d281810ae619243278515062e05344a481bd06c217a41b281410de106060ab836f0c66366449e82b5092e073c0c0400782b6109414f81af0012055c1b780610f9a18cc2be893d056a125c00381810392089412981a5039f06dc5b48a1318b107260ad8009043619142d78fd71d0106de15a89090266214a003c061000e056c00484250357288c1f6817d02fe086c51b417d87da0f547a1415780860932049c1cf03ee07240db81ab04523d94049858f0411024e0218157161a01cc1078043161a05f44478023069e04dc14785b900c2089c0494229869e0bd409b828f00c207f2107c5831e5108260218c5c835707dc0db80430355073e0db81cf1e320ab20e7c1b705de073c117883283ef06dc1a381f703f3073c0b541f7836e078e1ab82030bfe16240f78f07049e3bec00281ed046a0b240edc2cd120d073e177870c839309640db804311e2095411a822f03b60d540d581c900c23ca20e4c1150aea09420dbc1b7011a03d460d41b7865606d60da858f189106d61958c5c83572a542c78a9a82fb31042c78c3a82c30dac111415796da163c5b3414b9b0e12140ca83dc81eb010c1e5808d0b1e052c6128371023210a403e803d1cf60a7c10480f50e7d052e1e5808d00860a7c2c788f104aa3e441aa82df176a133469681671865044e03d8a2c821b00f45c040af807a3202031c08d003a0054023c03d155d0026023803d001210940238009065a018c05785870b1215c40868b71162e0064039802f00061d543bb89ec821b0434023800900c602bc19685890aee15c40a58113179e004400c87a3041e163436c8b190dc62ecc575411385ae10842c68112829716245b5411380e61b8c58c410d808e002419680630b1202bc2c38c67162600645e780b580e610945b640098012162405780470b0e15dc2b880b5021a312c6338b6d090610b4204807b114e31a43a787510ebe348c12f83cd141210fa086c5890b0e02bc05a8c61189207245b540b58b1231240318589015e011c2c380b518ce)) (q (ReplayFast.packedGroup 6 0xec0138d808113010404e8059011102d602c803f008202740578103000e00ec4d582648157001c02c8041013a00fc057803b135602ac14f82bb008e005c22d859e81570164020809d000e00ec4d588c3007e02bc00a8e6705ca01cc0238b5d01132c4c2c68b188103010404e805918da1634632406384ce0224023403f828e01a401f80590082001c01d89ab118601e4084804780b202fc620403f828e01640208007007626ac03480811186163403c8047180a0054055805b007e018a055c0070082051c03480810b1a01640238c05002a00ec4d58e391185011e00380590082051c03480810b1a00ec4d588c3038202b405980cb008d020602c8041000e00ec4d5814700d22dcc03c808900b6020414f80151bc5020602c8041000e00ec4d58b730b2602b405980cb163101a612787df11ca015202cc03d00d20104003803b135601644e68819002a010c1268e47039501a60208007007626ac02c89cd10320054021824d03ba0dbc034803d03963a3c09a80390e5501a602080690b1a2fa2034c043049a2fba02cc0430082001c01d89ab053d011e602859316250106020805902ae011a028c1ed03a6076a023c051008e3122028c04100b201441a3858f000e3bec12c8589049e186442787df044a1b7416f8203167607b400989f480c7399c63240598656011c0da4051808e163c62e4047808203d40468043183501060208047112a05f2023c047032e00bc1b6800700760cac2c4824f03de18642c181bb0c3e1a3424f857d02020a644c2804f01be173c32b815f0561013e33e8054808f010400383a7008e013c12c8604809f0dcc0208007074e011c195861907f6093c4b48347007602ac07d804f0b1e29141f480e300a2100c41c404f8156010400383a7008e0cac30c804f0b22327a028c00700e6211a027c007195626cc1098b44808f001c0be870b111101060038043007a09740cb801503f60e9c0238605008203644e68d5d0d721d1c54e804f00a225ac071813908aa0e2c5224047800e0e9c021825d03f6005447889cd044e357435c8d091e9a267a020c007007a065c021825d03f6005403c83a7108e1adc05b86a4800f011c003805902ba0104023800700b23144021806901b205dc14f803d032e00743028ab9054639ec751865502261b5c11382370462018a034c047000e010402c8c51008605dc14f803d032e00740c3860480b3001c02080470b221634625804302ee0a7c3028059032e007403489c301b101a600380410b22011c2c68c4b008605dc14f8059032e0074302806907562caa034c00700821644023858d1896010c0bb829f00b2065c00e8ab30a4a05641518ea30caa1b5c11380639e8202e202cc0410b22011c2c6803d1895011e1958f07008e0154346826a80ab0cac12785890cba0c7a023c00700820cac783824f044a0b7c3ef85891c6e0d1c2c181d1032e07b415982ab04fe037a020c041008e18641954047800e011c0208063003e0dbc27b88c300d2016c02a8527093a0a7c02c80bb0182089c04080af00f21a647338cdb1b5a0a140828bb308d202d2060c0bb0082011c031801f06de001c27b806900b602042de40bb808201542938059000e011c031801f06de13dc4618159046e3b9c785830b015e08f40508079032a030202ac007008e0104031801f06de13dc461806900b61eb40578079032a02ec02a82371dce3c2c1858059047a0284060c69901c2030205dc007008e0104031801f06de13dc461806900b61eb4057807900c21b8423485bd044e08d414f805919b61a6473382851b5a087c5d980b5823631aa034c0470082018c034823500ba0ea2034c059000e011c21288c300d238e40574069808e10940208063003e1b840ac80690306040c40f84c109ba012c09f88a9023e0a1422a84751a520a6c16f834f035a1f4a057cbcb0b1a2f12020c0bb015e011c0838b1318aa02d40204107800e011c05d80af084a230c2c68b1900e6316c020c04100b2378a020c0470176018c0d980bb008e001c02081070b1a2c4c00d8c40820f2c6400d8c448083001c02380bb015e018c086840d00460024020858104ae05fc0ec4041808e02bc05d800700c604342018107084a1034020816503020a144518361033e089416b82df12f90606206840300461094004817f044207542d58361034e0b5c0ec8937127a15cc18e8f1282ff08cc135818e82cb0e84106813d00dd041e212892d020e0b5c22a81a7033e0a3c0818730821b008c00483d91afa144c2008555085e10cc21887950b6216b40d3819f0e8a083412b806f05a60b344388f26820f1aa45068c3c8177001c04ec32b068e02742aa841313c102be02380070262027462e80070262027402380ba80c7001c031409d86561624783824f018a3d2c13586ef0d01018e550858d1535011e0218177008e163402c829f1d5e0a8c73d8ea30caa1b5c1138943127e077c14280af046e018c021852502ee011c2c680070172041c082849d08d2027408d83a4820f059403c8b90817316fc0c9409d893a11a4161811b17e1020608382c280c7011c2c68ac4808f010c0bb800703ba020401c804700c618bc50880e5158502060218177000e0274086803d004202e473d807301022c9205cc04300b10276757804302ee0a7c00e80071cf60a8c4a7822712862e7c15181e700f2) (ReplayFast.packedGroup 6 0x246002809081d3001430140e5800a049a071c0050d8503860028f7881bf00143dd40d7800a1be2068c0050955032e0028cfe818b001467440c1800a098a05fc0051a0902e60028798816f00144a040b5800a166a059c00507a102b600283d28153001431c40a5800a18ea045c5730221020e00286b0809b0014026407981060f6203ac00505d501b6145800512b101ae002879e80cf001445f405f80ea001a020c00b1f81007e00f800b001d00de0ba8eef02dd003605c8c46801715d4293805f027a003401b805f0016007c020806d06e20db4454838b052612d4288847a808300dc035805e801b010401b805f06e200341b6813d11520e2c0c18293103e15442a9847a8083017c1af834f06da0dbc7c88255016a0a4201bc05f06ae0d3c033804106e202941b78579006e098440382f71f222dac0d282c680bf14941b880a5008202a4033836f100e09842bc8037003e01fc01d8079046e3c2c4c5822306620a7c1858307101a02843f887ff017e143c21b805f10121fac25482bf011501e6005836100f21fe438a80a5032a2daa054c1590a4a0d840eb408d809203dc11886ba80cf165c0338525027a1b72033c597011a1b74005801f01ee04b4033408d80820dc4052808d16d60a7c2bd836f0af2007c1a780a9016600dc0ca80b708fa125c05686730c1e0a7416582c91eae1fcc0e287f4816f0dc40b9893d0fed02ce0468398815315ec0d28305035a0bd4399408d80820dc4052808d069e02cc05b80a9092e24f4401813d068a1fa40948f750fee22a40d4408d81c22bec1e440799e160894199804880d70b444544041800a007c046806b015a02a41af8371001615ec1b785790082184c29e88c91182106c6e8814302aa07d46b3823d13bd010600f808d0016003416482cd059601b41ad808d003e002c16682cb00da0e8414e83710af2010423e84930e1208f44b2404180160234166801f0596019c07c806b015202b41648041053e00342bd836f0af2183439888a9023a06fc01b895b00f202fa056c00b06da0b6416d8623075d02a61b8857b0af202a405b86130a7a124c4d684b281530b6416d840680d70dc40528497056a02a41b880a5056a125c056800506e20db41b78c9b18fe309c1518e2700d601ec5ca408d800a0234151806a815b1214151880281530aa42458802811b0dc404680a5056a125c14f82a31006122c002837106da0dbc2428b95193629ec63f408d8016032c056808d053e03b406b81a106aa029415780ed001a007c060408d815a032c052800b001a007c04680a901da035c0d082af0183034406287ae815302b4052800d01520abc0c1886c8153023405680cb06e215ec2bc801f140e03040548afc81a303440c58bba81a30dc42bd836f0af20342054c371001a15ec1b78579031205bc0b883090152144c068c4f50d2e14cc30b40c186e215ec2bc8a07011a02b4065800d06de0bc409540ad819602b414f8041018102b61b8800b0af615e407688db01ae02b41a0853e8183032c1b78579018200da03cc07901bd0306002807906de0dc4130836d0182034415188048197007c0708041019605641b040e1803e054c11b81e50445032e065823706c1032e1b78579006e01e411185bd06160c1c05480a107be032a03cc37106da0dbc03c8b7481970a7c1b7837104c215e4065803681bf00141b8836d06de034671388ca81970dc4006836d06de0474092827708aa02fc465801d1a7503160c4854d117503061128f0b04420cbc47140bf8ffe1fec0e187fc8177001407440b987c6315205bc2cd0596101a05ac0ed00160c1c0598687131a0122059c2d305a2101a056c00b015902be002837a815b0cdc19c80d68157001403d833a814b15d42bc82690655022e17f819a80b7016c01a85811736160c0528b8f01162de2052c34703e208cc66b408b800a15bc3a3808a80b700d44e98b8f000a00d42c08b9b0b0615bc3a3808b16fe016c532408b83d21f7473b405b800a160c02d4089800a0dfa02dc05b0ad9021600287788103002449d4073800a15ba031c2070069016e1d38b7880b300142f540418086023414f403f840a0c8a003c9a9000b010401f81af000a001c195814b007d0016003832b00820dbc02c80611a1a001c195805900c215c401f809304060d5c002824f00a23c1a02cc007065600fc023c68d0125001e0038041007626ac01f8041035e011c01f815b0081011e0208059007e011c1b780070076002402d8b65177a30f4031801112c625cc3ba8f65024208d429383650dc2149442c82210ab603fc2d588571bdd018e03c8047007e016402080031aae1acc38b8723188611f42e486330ce60c94193829d05060b7c2f0816080b7002401f80411276016c031829f016608cc2c1835d029a24ec056868f07da3d0c062814f010a3cda031c05905ae001c00a8e6718bd016e01f80410b2602941f98e6501a2022a023c041007e011c02c81af000e00ec4d580e5002e016c50882d70de9016e020800700760a82023c03f00b20104003803b135606bc0238b69178201e40844047808200fc00384ed17b63ab201fc0590082027401f80af000e00ec4d5804700c6016a023c059007e010404e80af0206001c01d89ab118602ac04080b5053e005405b808900e61bd44e38047050a00bc2bf847918de085205bc103000e))) (q (q (ReplayFast.packedGroup 6 0x102402d807b07721434076830f1889016e00f843480a3120c0718527008f3824620404380d2011c014c04300e2010c0348043011e01cc035809304060144392828d0052078402d40298e4a160c6ab833d03c200a43b840518086024c008820306ae01842b88f070c32093c028408f8086023c038c07100d1023e02189d30b02026c047813317d5023e02189d3011e026e1468cb3171e2aec1d382410c322cca047c04313a607a428d40438142026c021858118be314c5e180a3011e318a051c4cf01c1028604d804300c215cc0508c5d178602e408486e71532008c1d88b6b0e5a058c3ab8c60814301c40218c628137160c0218c41177a160462f8573017e1d6404d8071188a0ba47f284c100ba0f6c7eb8de50801026e2c180430135023e021815b0b06023c04dc0831879023e021858118be056c04780010a36314a047c04302b6314c086800680af088c01683571146187c18581d500c2085c09d80570239017602e82350b79023600382d7026a0b3c624407587ca33bc0484063825a2daa02fc043006201d454b405382362daa022cb6b008a018409640458b9a02f45b5403d90222daa01bc73700be2c3a01ac0090b61002e0058e6a803f00dc0c18103006a0114031801f08ee014c3e9817105ea0bc427a8555011e011400f8479006e014c3e982f50306040c0b884c105be11540138063007a00d4195829f18922dac62f807b011a0f7c059875b0ebe1e1c145871f0bb631543298c5a811b060c081805302e200d4022801f08ee00dc3e982f509ea14dc29a8555011a28a2047c9030b06189c09b8fc680a7018c01a803702060114494839900a63bac2a18555060a00dc0048f42811b018c0228037006a040c494839900a608c43dc401f82060114494838b1cde0b4c00f869b02aa134c1c982370a15007e1c58e6f05a6018c3e982ed05e201240a582310d76007c1054063808a00d401b8183004e040c0208063011e05c4046869f08ee3a82047c035006e040c022892900c6014c17684d3004e060c07981a3018e0d4c481850a811b0234022803700c600d40818027030603cc0b884f50a6a14dc06e80ef0f05023601a803702060114494806300a6086c236406382060114494835505ea034c3e94045806a00dc0c18027008a0e2c454806307320d542cb82f502a61e9c3e9829309be033423d80a30ac60fe2031c045071600d40c1802702060234031808f0a3214440518329029605c410d80cf010e026a047c03502ae00d4022838b011a018c17882ed004e040c0ff8139115200dc0c182310436012416a829308f6158c2a987a50d3e0fe40b880a3018e033c39385790af61ce42da408d811a01141c58035006e060c0138103116a09bc0a6408d808a22a41c58035006e060c081800b008237d40ac805305e2023c0a7847b05260232047c5510a22207a022c035006e040c022800b008237d400f813d073205640a18052808b00d401b8183004e040c022839904de207c27a869f116a3a82043ce811c16204a031c0370f4e1f4c2888bbe808b358c0818045046200d401b8183004e021c34f80631d41021e0818045046208dc0c180270f4e05c4178821b0346012416981411cde021c05180f1019e3a0404d4087884e382c04d40638a2213d42aa85390a6a14dc3dc87d2808b00d40c1802702060ca409083f90ab6146475040358306040c02280350f4e05c46be83331de100d602284e9006a05b440e8224806b040c0228a11010e088411a803500721f4c0818f05010e088411882df00c5021e3e982df02063c14022821b0d760ca413687ed00c716fc1428e8d00d501160818817142200dc0c180270762220c03188d1010e1f4c02280c91b95021e0698ec3044900de0c180270206375401b84ef0586018e0b880d51af900de04787a7004e060c0818dd5006e11ac23280630216028c04381a3009610c406980d505ea026e2d989f70b61023e03180871d863e42043c0270306040c6ea803708d61194031810b014602843e9817110b6086c06e4063806e119423580270306040c26b806302ba021c051814b01f2012c27286290f4e05c418d85430f71021e01b806308d611bc0ae809b010e0fe42aa815f0a01021e23884650306040c3e981710612139404382310b7e045c047415f82be086c3e9415f903a15541fc415d806e11ac2378157865204841fc4063804e018c01c8dd4828708c422c4063804e0dc40818063006a00dc232846b08de060c137804b046a048635d8433065100de0138121028600dc0c1838b0c3a1f943e381030b8e1e0473782d30a66126400f823102b20a240244121830608d4481812106521cdc26c889a82ab060c01386bb003e031c4598d8b06a2229206bc88b1882311432980d6829f156c2a9814d89ea207a0a5c183004e028c139832880a7060c01381030f4e1f4c29c84f50ab61444289838b0146014c75041439cde0e2c16983710e560ae42858d95060e2e3200fc1030d76014c00f40378a16040c0c18e6f069a0c1c01b41398306040c43682af059a0b24454413580fa3bd2002c005047104b6002878a8257001435f4129800a0d9a093c00509e1046e00284fc822700140d840bd800a02f2088c00510c1043600283ea821300142294107800a241207fc0051c8903ee002865081ef001449240f5800a07ca076c0051479) (ReplayFast.packedGroup 6 0x84624802b0026009c0078c3d02062a5c0098027001a0de40108c4900e601ac3808bc10a5a032200bc013004e00340368378801f004c013800d06f200740108c49001e03245e0807d15e9003e0098027001a0de40108c4900ee043462a400d8172004c013800f187a00840068c490ebe1e240488b6b04aa23c4113823518aa02d458781510b6e100c01a400f804e004c2c18527161e003c5e08017006e2a5a00bc58306da00c40108c4901c6018a007c0270026160c2938b0f06da00c40108c49001e03f4113801718c6358c029401798aa151462f4013807200bc0108c49002e004c09a827908c5005e0108c49175a133424280f6802700e462f8013002e00a42938045177a2bac00d803c808b149c0108c49008a110406f40458a4e3104585802107823122014c021189215d45e184cd015e310454987030051005e0098039178600ec0108c49099a049c4b98017046a3104478870316d500f60468bbc802700e40108c4906da160c018803d008a004c07d8bc502f220fc5e48eab18c501162c1852700420114624403d8b06149c01c8021189200f4022c09b15d500f61b680310b0600e40108c49008a03ec5e28a7507ce038c01e40458b06149c01c8027004231240228b6b02062a6c06683e7090a0392022c0310b06008408d8c48807300e40268013008a0db4017804b0062003c2c180270042312407e8233033e015c0588b6b16be017a02bcf2915350136022836d005e00e402580310b0600846248077009a2dac204869d0a1a05e43af8c6305c63aac633404d8042312403b8d6308fe318a025c021189201dc14f8b5f1ac62a0c631801308fd01160108c49007201dc06980390042312403b807f00ce00846248c411c12001c0608973081206145b54039828e00e2017c0211892070401780150032011402d804b16be2dac24281128097007c52640458382008406c8021189200bc0008c5f099a03140108c4908122dac7c882df0195010e09380d8805f00841168c48805701c45b54027804e010c61f4027804e00ec0108c49008a00bc2e6802b1bae36f40258411083212b2025c5cd1bae119c12a88f102ce3e44184889706e2012c33b86a7001e036c018809480972524323402b84aa23c47c884c10c86138c026847d088e04bc08a807d00ae100c2da804b005615c40a48097079d015e1cf8ce1015900ae12a88f11f2216cc02582750056021a026c5cd10b900be0108c49004e011412a8f91007601cc6ae846f005e01342bb85730b9636e41d0839b073a100c23e85b505f6287a026c02f08de39f43c986cb02d2091a025c5b305fa3b0c06e4045808a2daa013c0430042312402b804b009a015c5b580211892009c02b8b6b004231240218409011601cc24e8d5d1a96310a026cb6b004a04a2025cb6b152601160228c63011604b2021c0211892010c5b58f9111e20b7c113805d074e005c05c806b009a041404480ff1ad61bfc1dd85cd0b8e012c0e68c6318be1764054405d80862dac02bc5a71531012e0108c4907c6110411a8c04808700840558c4880732c4400f8bc2805303a45b5402798c6173405e40218086020c0138079004226ac5b5804b09de25cc039806b00523dfc01c404b87b6020c01380791fae1004098855b009500e640c8a7480533dfc5de40218086009c04185a700ba0b5c01c802100f2056c631813114420f7c025840d1fae10c42608057093a161c6ec80290b62199c21a829f13060d84451806f0446089c47780a308aa11c462f828b01ad01be16f80a51aae1f5202bc083004e00e40988a2100963f5c26083df0b4e017401080790086056c631811118be01bc11082230b7a0924451830b00ae028c14f84550aca0344620406f8086020c01380790072044462f815b026228840258fd709820f7c02e8c63044e01cc2b280e7188223d4589404b843e012c24c80f480bb169c03c809d013100e62d380790aa6026405f40278106056c021801f004e017401c85a7011e047c04f84710c3a044408b80f301aa12bc2de823112b60844037409f823e020c0ad80270072169c00f811d08ca035407083110b7a256c04f83d90d22100c03783a11c9601ca08ec11d0105047e0418039027e0476098817b1441044608886f30c39023e1218082807326ac0418043007218ba041c0830086314a005c08f0015022e047808a8203023c0804117811e0a5a08ac08f17c902f604780bc8223023c15b410d811e08aa085c08f0d9d04260478110820b023c0844103811e108a07cc08f0bf903d6047844c81e7023c4bb40f1811e241a077c08f0a5503a604781148083023c02040e3811e3362070c08f02450356047811e8147023c092400f811e003a04ec5510aaa13a473040438656010c051809c80870cac41d804281a7016c003406d80da317a067c0c9178101d600d807b00e900de0098036819b25ec2668a9700262c3a064c01f161d031e0938c4880f3023c0178a730e5e212c237876109c21f642b588af00f1017600f805c80d301a413840bf80420a02059c16b0655028e47d80288103225c04040238046095a050c3b9061d026e09380110255023e0f78059011e1dec24280f701d2130426684031afa3122047c105011d011e2208046811f01640f78c52810b038c69a808480e3276c039406984660872021c043065501865b580f51886)) (q (ReplayFast.packedGroup 5 0x92c2c4804f043238dc00480050af900260018299051e000404985ce800f00040018347000e0194001802d0002001c0dd8571001200340498357040603c4007c2cd113900360048001000e10aa004c0030002001c0dd85730ae20d1c08c87df00aa093c0248201044a1bbc0f682fb0c1636f2003c001049608840018001069e09ac02a4005805a01a411081d30201000e195800180423124001800100ee01ec5b5804116210006001802700423124000840308122dac019825511e200242d880db04ea10e46e2400180060014000857f004a02040098c628003001c000805b001a00140108c490a1a03b463184c10b8a358c17a864f060a1d32001c0070002003400280211892003c5b5829f00f610240088017002a000c2644017953e02ec2ab8a930102318a008c00d000e0084624800f16d6102403d8005072e258c28680ed0142318a001cb6b081201ec14f801500061434076874918c610f4040896b00c1003e000800d004e008462480091ac63e4412a8c6305be132c2428975016d001e0078007000a160400080211892149c0088b6b034e10240cf802312e6005c00c80211892102400080271526042408382f513d100660108c49000e003c00285810a4e00445b584090002069c0cf802300ea005e4b98b0b03d62932008c0050b02149c0078007000200340108c491ac6095463180690996008c4b98658801f001c002858100020084624807700f62dac293825500d2008c5858b13109a2932003c3b5000900065e18007000a003c1da802118920034002800f0b020004631852712e6029c00c400f801a008462480d9003200140008c630102003c4b180410869001e01080c68003001c0028011076a001400885810a4e009c00080210c560984624800d0996005c4bc85c31b060fec023880a802f02ec0288bbc802700340108c4906da0072008c0110026003400280211892036400b801b086a0db42bf801d81c6043c5b5401b801a0084624804100330f145b540178022258c2bf8397153e120c04240138042312400684cb000a00ec00380150026258c06c839705d234ac6044013800a3b1c1da8972800f00140108c49000e01f409a8ec701b1003e0108043189100360028027001a003c0098ec7161d004e00d83b51879003e0068027000a00846248379003a005400c8009187a2a5c58780c912760e5c0208bc118c631644978b6a801b009c0108c49000e01dc03e80ce800b00140088016800b004c013800f187a0db4006837913ce27ac0108c490052000400a8019152e032407c8bc116d631540ca84090172044c00280c11afe1204244850307c21e5c07580c28053) (ReplayFast.packedGroup 3 0x164001802d00020d1c002800b046a007c00488b3031a001c14780930b79001e0018235000207547548200800b0004001802d001a00142c08a2f0cb500160008003001a20ec0038005001a00440018001005a003c119824f033e015477d834f0d0215042aa8e808023000c00985830021004e000883b00050046000858b000600b41a38573001e08cc1558871028a0382007c00300020754101880e801b00040018005005a00341ab82030d1a03c42b8800e801b0014001802d000200342b8861f007e0402006c003000239fc0008003000a00b40778101061602ca004c19902150016003800100060d1c14782950092))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29663 : (runProg 6 (evenMask 217) (s29663,get4 s29663 0) p29663).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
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
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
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
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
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
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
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
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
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
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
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
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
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
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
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
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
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
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6325 := (m.poolC false [12, 51] [15] 0 0 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6327 := (m.poolC false [12, 51] [63] 0 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 36] [15] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 36] [63] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6421 := (m.poolC false [18, 40] [15] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6423 := (m.poolC false [18, 40] [63] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6629 := (m.poolC false [40, 51] [15] 0 0 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6631 := (m.poolC false [40, 51] [63] 0 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [15] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6669 := (m.poolC false [51, 60] [15] 0 0 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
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
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h11 h25 h35 h50 h51 h52 h57 h69 h74 h75 h85 h89 h99 h116 h117 h118 h119
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u25 := posOk (f:=f) (i:=25) ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mpr h25)
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u55 := (R u119 Z2787 119)
  have u17 := (R u49 (R u25 (R u1 Z850 1) 25) 49)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u33 := (R u49 (R u35 (R u1 Z1675 1) 35) 49)
  have good : Claims4 f s29663 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4480,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1016,(R (R Z6546 u52 52) u116 116),Z1016,Z1016⟩,⟨(R Z1976 u118 118),Z7494,(R Z1976 u118 118),(R Z1976 u118 118)⟩,(R (R Z3025 u51 51) u57 57)⟩,⟨⟨Z249,Z5015,Z249,Z249⟩,⟨(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57),Z6792,(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57)⟩,⟨(R u35 (R u11 Z2198 11) 35),Z7753,(R u35 (R u11 Z2198 11) 35),(R u35 (R u11 Z2198 11) 35)⟩,Z3260⟩,⟨⟨Z405,Z5266,Z405,Z405⟩,⟨(R u32 Z1532 32),Z6952,(R u32 Z1532 32),(R u32 Z1532 32)⟩,(R u48 Z2349 48),Z3500⟩,⟨⟨(R Z697 u10 10),Z6046,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R (R Z1736 u33 33) u50 50),Z7136,(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,(R u113 Z2557 113),Z3735⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z4763,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z6646,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨(R u48 Z2047 48),Z7545,(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z3082⟩,⟨⟨(R Z294 u69 69),Z5072,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u25 (R u11 Z1372 11) 25),Z6817,(R u25 (R u11 Z1372 11) 25),(R u25 (R u11 Z1372 11) 25)⟩,⟨(R u48 Z2253 48),(R (R Z7805 u52 52) u116 116),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3323⟩,⟨⟨(R u74 Z508 74),Z5368,(R u74 Z508 74),(R u74 Z508 74)⟩,⟨(R u32 Z1576 32),(R Z6996 u118 118),(R u32 Z1576 32),(R u32 Z1576 32)⟩,(R u112 Z2389 112),Z3559⟩,⟨⟨Z764,Z6130,Z764,Z764⟩,⟨Z1818,(R Z7164 u118 118),Z1818,Z1818⟩,(R u119 Z2822 119),Z3810⟩⟩,⟨⟨⟨Z154,Z4843,Z154,Z154⟩,⟨(R (R Z1170 u21 21) u55 55),Z6704,(R (R Z1170 u21 21) u55 55),(R (R Z1170 u21 21) u55 55)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z7592 u118 118),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,Z3144⟩,⟨⟨(R Z321 u3 3),Z5160,(R Z321 u3 3),(R Z321 u3 3)⟩,⟨(R u32 Z1426 32),Z6867,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2295,(R (R (R Z7835 u52 52) u116 116) u118 118),Z2295,Z2295⟩,Z3385⟩,⟨⟨(R u74 Z607 74),Z5692,(R u74 Z607 74),(R u74 Z607 74)⟩,⟨(R u96 Z1608 96),(R (R Z7026 u52 52) u116 116),(R u96 Z1608 96),(R u96 Z1608 96)⟩,(R u112 Z2435 112),Z3632⟩,⟨⟨Z883,(R (R Z6325 u52 52) u116 116),Z883,Z883⟩,⟨Z1881,Z7416,Z1881,Z1881⟩,(R (R Z2892 u116 116) u118 118),Z3859⟩⟩,⟨⟨⟨Z185,Z4927,Z185,Z185⟩,⟨(R u32 Z1218 32),Z6734,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R Z2162 u10 10),(R (R Z7621 u52 52) u116 116),(R Z2162 u10 10),(R Z2162 u10 10)⟩,(R Z3206 u118 118)⟩,⟨⟨Z353,Z5236,Z353,Z353⟩,⟨(R u25 Z1472 25),(R (R Z6895 u52 52) u116 116),(R u25 Z1472 25),(R u25 Z1472 25)⟩,Z2332,Z3437⟩,⟨⟨(R Z643 u9 9),Z5883,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u96 Z1653 96),(R (R Z7089 u52 52) u116 116),(R u96 Z1653 96),(R u96 Z1653 96)⟩,(R u112 Z2480 112),Z3666⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z6398,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1927,(R Z7469 u118 118),Z1927,Z1927⟩,Z2983,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4572,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1023,Z6602,Z1023,Z1023⟩,⟨(R u35 Z1990 35),Z7499,(R u35 Z1990 35),(R u35 Z1990 35)⟩,Z3042⟩,⟨⟨Z262,Z5059,Z262,Z262⟩,⟨(R u25 Z1312 25),Z6799,(R u25 Z1312 25),(R u25 Z1312 25)⟩,⟨(R u35 (R u11 Z2207 11) 35),(R (R Z7758 u52 52) u116 116),(R u35 (R u11 Z2207 11) 35),(R u35 (R u11 Z2207 11) 35)⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨(R u74 Z486 74),Z5277,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R u96 Z1547 96),Z6958,(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R u48 Z2360 48),Z3506⟩,⟨⟨Z705,Z6070,Z705,Z705⟩,⟨Z1755,Z7149,Z1755,Z1755⟩,(R u119 (R u113 Z2614 113) 119),Z3759⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4773,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1113,(R (R (R Z6656 u52 52) u116 116) u118 118),Z1113,Z1113⟩,⟨(R u112 Z2061 112),Z7551,(R u112 Z2061 112),(R u112 Z2061 112)⟩,(R Z3104 u116 116)⟩,⟨⟨(R Z298 u69 69),Z5127,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u11 Z1380 11),(R Z6843 u118 118),(R u11 Z1380 11),(R u11 Z1380 11)⟩,⟨(R u48 Z2260 48),(R Z7810 u118 118),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3327⟩,⟨⟨(R u11 Z518 11),Z5526,(R u11 Z518 11),(R u11 Z518 11)⟩,⟨(R u32 Z1580 32),(R (R Z7010 u52 52) u116 116),(R u32 Z1580 32),(R u32 Z1580 32)⟩,(R u48 Z2404 48),Z3566⟩,⟨⟨(R Z773 u75 75),(R (R Z6148 u52 52) u116 116),(R Z773 u75 75),(R Z773 u75 75)⟩,⟨(R Z1844 u52 52),Z7171,(R Z1844 u52 52),(R Z1844 u52 52)⟩,(R u119 Z2832 119),Z3827⟩⟩,⟨⟨⟨Z159,Z4878,Z159,Z159⟩,⟨(R u119 (R u85 Z1178 85) 119),Z6716,(R u119 (R u85 Z1178 85) 119),(R u119 (R u85 Z1178 85) 119)⟩,⟨Z2116,(R (R Z7606 u52 52) u116 116),Z2116,Z2116⟩,(R Z3153 u117 117)⟩,⟨⟨Z332,Z5184,Z332,Z332⟩,⟨(R u96 Z1440 96),(R (R Z6872 u52 52) u116 116),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2311,(R (R Z7842 u52 52) u116 116),Z2311,Z2311⟩,Z3394⟩,⟨⟨Z620,Z5704,Z620,Z620⟩,⟨(R u32 Z1631 32),Z7068,(R u32 Z1631 32),(R u32 Z1631 32)⟩,(R u48 Z2457 48),Z3641⟩,⟨⟨(R (R Z906 u17 17) u50 50),(R Z6330 u118 118),(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨Z1891,Z7421,Z1891,Z1891⟩,(R u113 Z2930 113),Z3863⟩⟩,⟨⟨⟨Z189,Z4940,Z189,Z189⟩,⟨(R u96 Z1229 96),Z6741,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2168,(R Z7626 u118 118),Z2168,Z2168⟩,Z3224⟩,⟨⟨Z378,Z5249,Z378,Z378⟩,⟨(R u25 Z1485 25),Z6932,(R u25 Z1485 25),(R u25 Z1485 25)⟩,Z2336,Z3446⟩,⟨⟨Z654,Z5974,Z654,Z654⟩,⟨(R u96 Z1657 96),Z7100,(R u96 Z1657 96),(R u96 Z1657 96)⟩,(R u112 Z2484 112),Z3677⟩,⟨⟨Z968,Z6422,Z968,Z968⟩,⟨Z1943,(R (R (R Z7474 u52 52) u116 116) u118 118),Z1943,Z1943⟩,Z2989,Z4100⟩⟩⟩,⟨⟨⟨⟨Z35,Z4739,Z35,Z35⟩,⟨(R Z1037 u116 116),Z6622,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R u119 Z2013 119),(R (R Z7525 u52 52) u116 116),(R u119 Z2013 119),(R u119 Z2013 119)⟩,Z3048⟩,⟨⟨Z270,Z5064,Z270,Z270⟩,⟨Z1348,Z6805,Z1348,Z1348⟩,⟨(R Z2236 u99 99),Z7766,(R Z2236 u99 99),(R Z2236 u99 99)⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨(R u74 Z492 74),Z5293,(R u74 Z492 74),(R u74 Z492 74)⟩,⟨(R u96 Z1557 96),(R (R Z6965 u52 52) u116 116),(R u96 Z1557 96),(R u96 Z1557 96)⟩,(R u112 Z2375 112),Z3515⟩,⟨⟨Z721,(R Z6082 u118 118),Z721,Z721⟩,⟨Z1761,(R Z7153 u118 118),Z1761,Z1761⟩,(R u49 Z2698 49),Z3763⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4779,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u85 Z1124 85),(R (R Z6669 u52 52) u116 116),(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u112 Z2070 112),(R (R Z7556 u52 52) u116 116),(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z3115⟩,⟨⟨Z304,Z5137,Z304,Z304⟩,⟨(R Z1408 u89 89),(R (R Z6857 u52 52) u116 116),(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R u112 Z2274 112),Z7817,(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3335⟩,⟨⟨(R u11 (R (R Z533 u3 3) u9 9) 11),Z5657,(R u11 (R (R Z533 u3 3) u9 9) 11),(R u11 (R (R Z533 u3 3) u9 9) 11)⟩,⟨(R u96 Z1600 96),Z7015,(R u96 Z1600 96),(R u96 Z1600 96)⟩,(R u48 Z2411 48),Z3613⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z6166,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R Z1866 u99 99),Z7403,(R Z1866 u99 99),(R Z1866 u99 99)⟩,(R u119 (R Z2836 u117 117) 119),Z3831⟩⟩,⟨⟨⟨(R Z165 u3 3),Z4909,(R Z165 u3 3),(R Z165 u3 3)⟩,⟨(R u85 Z1188 85),Z6723,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨Z2134,Z7611,Z2134,Z2134⟩,Z3158⟩,⟨⟨Z336,Z5203,Z336,Z336⟩,⟨(R u96 Z1450 96),Z6881,(R u96 Z1450 96),(R u96 Z1450 96)⟩,Z2315,Z3424⟩,⟨⟨Z627,Z5720,Z627,Z627⟩,⟨(R u96 Z1645 96),(R (R Z7076 u52 52) u116 116),(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R u112 Z2472 112),Z3647⟩,⟨⟨Z922,Z6369,Z922,Z922⟩,⟨(R Z1896 u33 33),(R (R Z7447 u52 52) u116 116),(R Z1896 u33 33),(R Z1896 u33 33)⟩,Z2946,Z3869⟩⟩,⟨⟨⟨Z193,Z4957,Z193,Z193⟩,⟨(R u96 Z1238 96),Z6747,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u74 Z2172 74),(R (R Z7742 u52 52) u116 116),(R u74 Z2172 74),(R u74 Z2172 74)⟩,(R Z3236 u55 55)⟩,⟨⟨Z383,Z5258,Z383,Z383⟩,⟨(R u85 Z1506 85),Z6939,(R u85 Z1506 85),(R u85 Z1506 85)⟩,Z2340,Z3456⟩,⟨⟨(R Z666 u69 69),Z6002,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z7105,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u113 Z2506 113),Z3701⟩,⟨⟨(R Z986 u81 81),(R Z6430 u118 118),(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1955,(R Z7480 u118 118),Z1955,Z1955⟩,Z2994,Z4172⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4752,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1041 u116 116),(R (R Z6631 u52 52) u116 116),(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R u119 Z2023 119),Z7539,(R u119 Z2023 119),(R u119 Z2023 119)⟩,Z3055⟩,⟨⟨Z288,Z5068,Z288,Z288⟩,⟨(R u74 Z1353 74),(R (R Z6812 u52 52) u116 116),(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R (R Z2240 u75 75) u99 99),Z7800,(R (R Z2240 u75 75) u99 99),(R (R Z2240 u75 75) u99 99)⟩,Z3319⟩,⟨⟨(R u74 Z503 74),Z5305,(R u74 Z503 74),(R u74 Z503 74)⟩,⟨(R u96 Z1561 96),Z6970,(R u96 Z1561 96),(R u96 Z1561 96)⟩,(R u112 Z2385 112),Z3551⟩,⟨⟨(R u11 Z737 11),Z6110,(R u11 Z737 11),(R u11 Z737 11)⟩,⟨(R u35 (R (R Z1787 u3 3) u33 33) 35),(R (R (R Z7158 u52 52) u116 116) u118 118),(R u35 (R (R Z1787 u3 3) u33 33) 35),(R u35 (R (R Z1787 u3 3) u33 33) 35)⟩,Z2754,Z3769⟩⟩,⟨⟨⟨(R (R Z139 u75 75) u99 99),Z4817,(R (R Z139 u75 75) u99 99),(R (R Z139 u75 75) u99 99)⟩,⟨Z1138,(R Z6682 u118 118),Z1138,Z1138⟩,⟨(R u112 Z2076 112),Z7566,(R u112 Z2076 112),(R u112 Z2076 112)⟩,(R Z3130 u57 57)⟩,⟨⟨Z314,Z5144,Z314,Z314⟩,⟨(R (R Z1412 u75 75) u89 89),Z6862,(R (R Z1412 u75 75) u89 89),(R (R Z1412 u75 75) u89 89)⟩,⟨(R u112 Z2281 112),(R (R Z7822 u52 52) u116 116),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3357⟩,⟨⟨Z565,Z5674,Z565,Z565⟩,⟨(R u96 Z1604 96),Z7021,(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R u112 Z2431 112),Z3617⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z6310,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1871,Z7409,Z1871,Z1871⟩,(R (R Z2861 u52 52) u55 55),Z3852⟩⟩,⟨⟨⟨Z176,Z4916,Z176,Z176⟩,⟨(R u119 Z1193 119),Z6728,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨Z2141,Z7616,Z2141,Z2141⟩,Z3181⟩,⟨⟨(R Z348 u69 69),Z5217,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R u96 Z1457 96),Z6888,(R u96 Z1457 96),(R u96 Z1457 96)⟩,Z2328,Z3430⟩,⟨⟨Z634,Z5744,Z634,Z634⟩,⟨(R u96 Z1649 96),Z7081,(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R u112 Z2476 112),Z3660⟩,⟨⟨(R Z933 u81 81),(R (R Z6378 u52 52) u116 116),(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R (R Z1920 u69 69) u117 117),(R (R Z7462 u52 52) u116 116),(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,Z2965,Z3875⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4996,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u96 Z1245 96),Z6786,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u74 Z2182 74),(R (R Z7748 u52 52) u116 116),(R u74 Z2182 74),(R u74 Z2182 74)⟩,(R u119 Z3252 119)⟩,⟨⟨Z392,Z5262,Z392,Z392⟩,⟨(R u32 Z1520 32),Z6945,(R u32 Z1520 32),(R u32 Z1520 32)⟩,Z2344,Z3491⟩,⟨⟨Z671,Z6022,Z671,Z671⟩,⟨Z1727,(R (R Z7131 u52 52) u116 116),Z1727,Z1727⟩,(R u113 Z2513 113),Z3708⟩,⟨⟨Z991,Z6444,Z991,Z991⟩,⟨(R Z1971 u118 118),Z7487,(R Z1971 u118 118),(R Z1971 u118 118)⟩,Z2998,Z4236⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17) u33 33),Z4492,(R (R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17) u33 33),(R (R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17) u33 33)⟩,⟨Z1017,(R Z6550 u118 118),Z1017,Z1017⟩,⟨Z1977,(R (R Z7495 u52 52) u116 116),Z1977,Z1977⟩,Z3031⟩,⟨⟨Z258,Z5023,Z258,Z258⟩,⟨(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57),Z6793,(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57)⟩,⟨(R u35 Z2203 35),(R (R (R Z7754 u52 52) u116 116) u118 118),(R u35 Z2203 35),(R u35 Z2203 35)⟩,Z3264⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z5267,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u32 Z1533 32),(R (R Z6953 u52 52) u116 116),(R u32 Z1533 32),(R u32 Z1533 32)⟩,(R u48 Z2350 48),Z3501⟩,⟨⟨(R u74 Z702 74),Z6048,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R (R Z1737 u33 33) u50 50),Z7145,(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,(R u113 Z2558 113),Z3741⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4769,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z6648,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨(R u48 Z2048 48),(R (R Z7546 u52 52) u116 116),(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3088⟩,⟨⟨(R Z295 u69 69),Z5104,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u25 (R u11 Z1374 11) 25),Z6840,(R u25 (R u11 Z1374 11) 25),(R u25 (R u11 Z1374 11) 25)⟩,⟨(R u48 Z2254 48),(R (R Z7806 u52 52) u116 116),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3324⟩,⟨⟨(R u74 Z509 74),Z5448,(R u74 Z509 74),(R u74 Z509 74)⟩,⟨(R u32 Z1577 32),Z6998,(R u32 Z1577 32),(R u32 Z1577 32)⟩,(R u112 Z2390 112),Z3560⟩,⟨⟨Z765,Z6138,Z765,Z765⟩,⟨(R u35 Z1819 35),(R Z7165 u118 118),(R u35 Z1819 35),(R u35 Z1819 35)⟩,(R u119 Z2823 119),Z3813⟩⟩,⟨⟨⟨Z155,Z4848,Z155,Z155⟩,⟨(R (R Z1174 u21 21) u55 55),Z6710,(R (R Z1174 u21 21) u55 55),(R (R Z1174 u21 21) u55 55)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z7595,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,Z3147⟩,⟨⟨(R Z322 u3 3),Z5173,(R Z322 u3 3),(R Z322 u3 3)⟩,⟨(R u32 Z1430 32),Z6868,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2300,(R (R (R Z7836 u52 52) u116 116) u118 118),Z2300,Z2300⟩,Z3388⟩,⟨⟨Z611,Z5694,Z611,Z611⟩,⟨Z1624,(R Z7028 u118 118),Z1624,Z1624⟩,(R u112 Z2436 112),Z3633⟩,⟨⟨Z894,(R (R Z6326 u52 52) u116 116),Z894,Z894⟩,⟨Z1885,(R (R Z7417 u52 52) u116 116),Z1885,Z1885⟩,(R u113 Z2921 113),Z3860⟩⟩,⟨⟨⟨Z186,Z4928,Z186,Z186⟩,⟨(R u32 Z1219 32),Z6735,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2164,(R (R Z7622 u52 52) u116 116),Z2164,Z2164⟩,(R Z3208 u118 118)⟩,⟨⟨Z354,Z5242,Z354,Z354⟩,⟨Z1476,(R Z6896 u118 118),Z1476,Z1476⟩,Z2333,Z3439⟩,⟨⟨(R Z644 u9 9),Z5954,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u96 Z1654 96),(R Z7090 u118 118),(R u96 Z1654 96),(R u96 Z1654 96)⟩,(R u112 Z2481 112),Z3668⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z6410,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1930,Z7471,Z1930,Z1930⟩,Z2984,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4604,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1027,(R (R Z6606 u52 52) u116 116),Z1027,Z1027⟩,⟨(R u35 Z1995 35),Z7500,(R u35 Z1995 35),(R u35 Z1995 35)⟩,Z3044⟩,⟨⟨Z263,Z5060,Z263,Z263⟩,⟨(R u25 Z1316 25),(R (R Z6800 u52 52) u116 116),(R u25 Z1316 25),(R u25 Z1316 25)⟩,⟨(R u35 (R u11 Z2209 11) 35),(R Z7760 u118 118),(R u35 (R u11 Z2209 11) 35),(R u35 (R u11 Z2209 11) 35)⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨(R u74 Z488 74),Z5279,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u96 Z1548 96),Z6961,(R u96 Z1548 96),(R u96 Z1548 96)⟩,(R u48 Z2361 48),Z3509⟩,⟨⟨Z706,Z6074,Z706,Z706⟩,⟨Z1756,Z7150,Z1756,Z1756⟩,(R u113 Z2616 113),Z3760⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4774,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1114,(R (R Z6664 u52 52) u116 116),Z1114,Z1114⟩,⟨(R u112 Z2064 112),(R (R (R Z7552 u52 52) u116 116) u118 118),(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3105⟩,⟨⟨Z300,Z5129,Z300,Z300⟩,⟨Z1395,Z6845,Z1395,Z1395⟩,⟨(R u48 Z2261 48),(R Z7811 u118 118),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3328⟩,⟨⟨(R u11 Z519 11),Z5561,(R u11 Z519 11),(R u11 Z519 11)⟩,⟨(R u32 Z1581 32),(R Z7011 u118 118),(R u32 Z1581 32),(R u32 Z1581 32)⟩,(R u48 Z2405 48),Z3589⟩,⟨⟨Z774,(R Z6150 u118 118),Z774,Z774⟩,⟨Z1857,Z7172,Z1857,Z1857⟩,(R u119 Z2833 119),Z3828⟩⟩,⟨⟨⟨Z160,Z4889,Z160,Z160⟩,⟨(R u85 Z1185 85),Z6717,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨Z2130,(R Z7607 u118 118),Z2130,Z2130⟩,(R Z3155 u117 117)⟩,⟨⟨Z333,Z5185,Z333,Z333⟩,⟨(R u96 Z1444 96),(R (R Z6873 u52 52) u116 116),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2312,(R Z7848 u118 118),Z2312,Z2312⟩,Z3395⟩,⟨⟨Z621,Z5705,Z621,Z621⟩,⟨(R u32 Z1642 32),Z7069,(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R u48 Z2461 48),Z3642⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z6342,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨(R Z1892 u33 33),Z7422,(R Z1892 u33 33),(R Z1892 u33 33)⟩,(R u113 Z2933 113),Z3864⟩⟩,⟨⟨⟨Z190,Z4942,Z190,Z190⟩,⟨(R u96 Z1232 96),(R (R Z6742 u52 52) u116 116),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u74 Z2169 74),Z7630,(R u74 Z2169 74),(R u74 Z2169 74)⟩,(R Z3233 u55 55)⟩,⟨⟨Z379,Z5252,Z379,Z379⟩,⟨(R Z1490 u21 21),Z6933,(R Z1490 u21 21),(R Z1490 u21 21)⟩,Z2337,Z3447⟩,⟨⟨Z657,Z5978,Z657,Z657⟩,⟨(R u96 Z1658 96),(R (R Z7101 u52 52) u116 116),(R u96 Z1658 96),(R u96 Z1658 96)⟩,(R u112 Z2485 112),Z3679⟩,⟨⟨(R Z983 u81 81),Z6423,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1948,(R (R Z7476 u52 52) u116 116),Z1948,Z1948⟩,Z2990,Z4104⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4742,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1038 u116 116),Z6626,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R u119 Z2017 119),(R Z7526 u118 118),(R u119 Z2017 119),(R u119 Z2017 119)⟩,Z3049⟩,⟨⟨Z272,Z5065,Z272,Z272⟩,⟨(R u74 Z1349 74),Z6808,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R (R Z2237 u75 75) u99 99),Z7768,(R (R Z2237 u75 75) u99 99),(R (R Z2237 u75 75) u99 99)⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨(R u74 Z495 74),Z5298,(R u74 Z495 74),(R u74 Z495 74)⟩,⟨(R u96 Z1558 96),(R Z6966 u118 118),(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R u112 Z2376 112),Z3534⟩,⟨⟨Z724,Z6090,Z724,Z724⟩,⟨Z1762,Z7155,Z1762,Z1762⟩,Z2736,Z3764⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4787,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u85 Z1126 85),(R (R Z6670 u52 52) u116 116),(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u112 Z2071 112),(R Z7559 u118 118),(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3119⟩,⟨⟨Z308,Z5140,Z308,Z308⟩,⟨(R (R Z1409 u75 75) u89 89),(R Z6858 u118 118),(R (R Z1409 u75 75) u89 89),(R (R Z1409 u75 75) u89 89)⟩,⟨(R u112 Z2275 112),(R (R (R Z7818 u52 52) u116 116) u118 118),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3337⟩,⟨⟨(R u11 (R (R Z534 u3 3) u9 9) 11),Z5658,(R u11 (R (R Z534 u3 3) u9 9) 11),(R u11 (R (R Z534 u3 3) u9 9) 11)⟩,⟨(R u96 Z1601 96),(R (R Z7016 u52 52) u116 116),(R u96 Z1601 96),(R u96 Z1601 96)⟩,(R u112 Z2428 112),Z3614⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z6294,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R Z1867 u99 99) u116 116),Z7404,(R (R Z1867 u99 99) u116 116),(R (R Z1867 u99 99) u116 116)⟩,(R u119 (R Z2837 u117 117) 119),Z3832⟩⟩,⟨⟨⟨Z172,Z4910,Z172,Z172⟩,⟨(R u119 (R u85 Z1189 85) 119),Z6724,(R u119 (R u85 Z1189 85) 119),(R u119 (R u85 Z1189 85) 119)⟩,⟨Z2135,(R (R Z7612 u52 52) u116 116),Z2135,Z2135⟩,Z3163⟩,⟨⟨Z343,Z5211,Z343,Z343⟩,⟨(R u96 Z1451 96),Z6882,(R u96 Z1451 96),(R u96 Z1451 96)⟩,Z2319,Z3425⟩,⟨⟨Z628,Z5733,Z628,Z628⟩,⟨(R u96 Z1646 96),(R Z7077 u118 118),(R u96 Z1646 96),(R u96 Z1646 96)⟩,(R u112 Z2473 112),Z3649⟩,⟨⟨Z927,Z6370,Z927,Z927⟩,⟨(R Z1897 u33 33),(R Z7448 u118 118),(R Z1897 u33 33),(R Z1897 u33 33)⟩,Z2958,Z3870⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4970,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u96 Z1241 96),Z6779,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u74 Z2177 74),(R Z7743 u118 118),(R u74 Z2177 74),(R u74 Z2177 74)⟩,(R u119 Z3248 119)⟩,⟨⟨Z385,Z5259,Z385,Z385⟩,⟨(R u85 Z1507 85),(R (R Z6940 u52 52) u116 116),(R u85 Z1507 85),(R u85 Z1507 85)⟩,Z2341,Z3467⟩,⟨⟨(R Z668 u69 69),(R (R Z6006 u52 52) u116 116),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1712,Z7106,Z1712,Z1712⟩,(R u113 Z2508 113),Z3703⟩,⟨⟨(R Z988 u81 81),(R Z6432 u118 118),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1957,(R Z7481 u118 118),Z1957,Z1957⟩,Z2995,Z4192⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4756,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u85 Z1070 85),(R (R Z6632 u52 52) u116 116),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R Z2025 u99 99),(R (R Z7540 u52 52) u116 116),(R Z2025 u99 99),(R Z2025 u99 99)⟩,Z3075⟩,⟨⟨Z289,Z5069,Z289,Z289⟩,⟨(R Z1355 u89 89),(R Z6813 u118 118),(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R (R Z2241 u75 75) u99 99),Z7801,(R (R Z2241 u75 75) u99 99),(R (R Z2241 u75 75) u99 99)⟩,Z3320⟩,⟨⟨(R u74 Z504 74),Z5306,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u32 Z1573 32),Z6993,(R u32 Z1573 32),(R u32 Z1573 32)⟩,(R u112 Z2386 112),Z3553⟩,⟨⟨Z739,Z6114,Z739,Z739⟩,⟨(R (R u35 (R (R Z1788 u3 3) u33 33) 35) u51 51),(R (R Z7160 u52 52) u116 116),(R (R u35 (R (R Z1788 u3 3) u33 33) 35) u51 51),(R (R u35 (R (R Z1788 u3 3) u33 33) 35) u51 51)⟩,(R Z2757 u50 50),Z3771⟩⟩,⟨⟨⟨Z141,Z4821,Z141,Z141⟩,⟨(R Z1147 u118 118),(R Z6684 u118 118),(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨Z2083,Z7589,Z2083,Z2083⟩,(R Z3131 u57 57)⟩,⟨⟨Z315,Z5145,Z315,Z315⟩,⟨(R u32 Z1419 32),(R (R Z6863 u52 52) u116 116),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u112 Z2285 112),(R Z7824 u118 118),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3372⟩,⟨⟨(R Z591 u10 10),Z5679,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u96 Z1605 96),(R (R (R Z7022 u52 52) u116 116) u118 118),(R u96 Z1605 96),(R u96 Z1605 96)⟩,(R u112 Z2432 112),Z3618⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z6318,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1873,Z7410,Z1873,Z1873⟩,(R Z2864 u55 55),Z3854⟩⟩,⟨⟨⟨Z177,Z4921,Z177,Z177⟩,⟨(R u32 Z1206 32),Z6729,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2144,Z7617,Z2144,Z2144⟩,Z3182⟩,⟨⟨(R Z349 u69 69),Z5226,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u96 Z1458 96),Z6891,(R u96 Z1458 96),(R u96 Z1458 96)⟩,Z2329,Z3433⟩,⟨⟨Z638,Z5745,Z638,Z638⟩,⟨(R u96 Z1650 96),Z7082,(R u96 Z1650 96),(R u96 Z1650 96)⟩,(R u112 Z2477 112),Z3661⟩,⟨⟨(R Z934 u81 81),(R Z6382 u118 118),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R (R Z1922 u69 69) u117 117),Z7465,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,(R (R Z2971 u50 50) u57 57),Z3878⟩⟩,⟨⟨⟨(R u1 Z207 1),Z5001,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u96 Z1247 96),(R (R Z6787 u52 52) u116 116),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2183,(R Z7749 u118 118),Z2183,Z2183⟩,(R u119 Z3254 119)⟩,⟨⟨Z400,Z5263,Z400,Z400⟩,⟨(R u32 Z1522 32),Z6946,(R u32 Z1522 32),(R u32 Z1522 32)⟩,Z2345,Z3493⟩,⟨⟨Z679,Z6026,Z679,Z679⟩,⟨Z1730,(R Z7132 u118 118),Z1730,Z1730⟩,(R u113 Z2518 113),Z3712⟩,⟨⟨Z992,Z6446,Z992,Z992⟩,⟨(R Z1973 u118 118),Z7488,(R Z1973 u118 118),(R Z1973 u118 118)⟩,Z2999,Z4296⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4496,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1018,(R Z6552 u118 118),Z1018,Z1018⟩,⟨(R u35 Z1978 35),(R Z7496 u118 118),(R u35 Z1978 35),(R u35 Z1978 35)⟩,Z3032⟩,⟨⟨Z260,Z5030,Z260,Z260⟩,⟨Z1307,Z6796,Z1307,Z1307⟩,⟨(R u35 (R u11 Z2204 11) 35),(R (R Z7756 u52 52) u116 116),(R u35 (R u11 Z2204 11) 35),(R u35 (R u11 Z2204 11) 35)⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z5271,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u32 Z1535 32),(R Z6954 u118 118),(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R u48 Z2351 48),Z3503⟩,⟨⟨(R u74 Z703 74),Z6050,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨Z1749,(R (R Z7146 u52 52) u116 116),Z1749,Z1749⟩,(R (R Z2574 u116 116) u118 118),Z3756⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4770,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z6650,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨(R u48 Z2050 48),(R Z7547 u118 118),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3101⟩,⟨⟨(R Z296 u69 69),Z5116,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u25 Z1375 25),Z6841,(R u25 Z1375 25),(R u25 Z1375 25)⟩,⟨(R u48 Z2255 48),(R (R Z7807 u52 52) u116 116),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3325⟩,⟨⟨(R u74 Z510 74),Z5453,(R u74 Z510 74),(R u74 Z510 74)⟩,⟨(R u32 Z1578 32),Z7000,(R u32 Z1578 32),(R u32 Z1578 32)⟩,(R u48 Z2402 48),Z3561⟩,⟨⟨(R Z771 u75 75),Z6142,(R Z771 u75 75),(R Z771 u75 75)⟩,⟨(R u35 Z1820 35),(R Z7166 u118 118),(R u35 Z1820 35),(R u35 Z1820 35)⟩,(R u119 Z2830 119),Z3816⟩⟩,⟨⟨⟨Z156,Z4854,Z156,Z156⟩,⟨(R u85 Z1175 85),Z6712,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z7596,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,Z3150⟩,⟨⟨(R Z326 u3 3),Z5178,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨(R u32 Z1431 32),(R (R (R Z6869 u52 52) u116 116) u118 118),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2305,(R (R Z7840 u52 52) u116 116),Z2305,Z2305⟩,Z3390⟩,⟨⟨(R Z616 u75 75),Z5696,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨(R u32 Z1628 32),(R Z7030 u118 118),(R u32 Z1628 32),(R u32 Z1628 32)⟩,(R u112 Z2437 112),Z3637⟩,⟨⟨Z897,(R (R Z6327 u52 52) u116 116),Z897,Z897⟩,⟨Z1886,(R Z7418 u118 118),Z1886,Z1886⟩,(R u113 Z2924 113),Z3861⟩⟩,⟨⟨⟨Z187,Z4931,Z187,Z187⟩,⟨(R u32 Z1221 32),Z6738,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u74 Z2166 74),(R Z7624 u118 118),(R u74 Z2166 74),(R u74 Z2166 74)⟩,(R Z3210 u118 118)⟩,⟨⟨Z375,Z5247,Z375,Z375⟩,⟨(R u25 Z1478 25),Z6899,(R u25 Z1478 25),(R u25 Z1478 25)⟩,Z2334,Z3443⟩,⟨⟨Z647,Z5958,Z647,Z647⟩,⟨(R u96 Z1655 96),Z7097,(R u96 Z1655 96),(R u96 Z1655 96)⟩,(R u112 Z2482 112),Z3670⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z6418,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1931,Z7472,Z1931,Z1931⟩,Z2985,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4704,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1029,(R (R Z6608 u52 52) u116 116),Z1029,Z1029⟩,⟨(R u119 Z2006 119),Z7523,(R u119 Z2006 119),(R u119 Z2006 119)⟩,Z3046⟩,⟨⟨Z265,Z5061,Z265,Z265⟩,⟨(R Z1333 u10 10),(R Z6801 u118 118),(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨Z2218,(R Z7761 u118 118),Z2218,Z2218⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨(R u74 Z489 74),Z5280,(R u74 Z489 74),(R u74 Z489 74)⟩,⟨(R u96 Z1549 96),Z6963,(R u96 Z1549 96),(R u96 Z1549 96)⟩,(R u48 Z2363 48),Z3512⟩,⟨⟨(R u74 Z714 74),Z6076,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨Z1759,Z7151,Z1759,Z1759⟩,(R u49 Z2686 49),Z3761⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z4775,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R Z1120 u21 21),(R (R Z6666 u52 52) u116 116),(R Z1120 u21 21),(R Z1120 u21 21)⟩,⟨(R u112 Z2065 112),(R (R Z7554 u52 52) u116 116),(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z3108⟩,⟨⟨Z302,Z5132,Z302,Z302⟩,⟨Z1404,Z6846,Z1404,Z1404⟩,⟨(R u112 Z2269 112),Z7815,(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3331⟩,⟨⟨(R u11 Z522 11),Z5597,(R u11 Z522 11),(R u11 Z522 11)⟩,⟨(R u32 Z1582 32),Z7013,(R u32 Z1582 32),(R u32 Z1582 32)⟩,(R u48 Z2407 48),Z3593⟩,⟨⟨(R Z775 u75 75),Z6162,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨Z1859,Z7398,Z1859,Z1859⟩,(R u119 (R Z2834 u117 117) 119),Z3829⟩⟩,⟨⟨⟨Z161,Z4904,Z161,Z161⟩,⟨(R u85 Z1186 85),Z6718,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨Z2131,Z7609,Z2131,Z2131⟩,(R Z3156 u117 117)⟩,⟨⟨Z334,Z5186,Z334,Z334⟩,⟨(R u96 Z1445 96),(R Z6875 u118 118),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2313,Z7852,Z2313,Z2313⟩,Z3397⟩,⟨⟨Z622,Z5706,Z622,Z622⟩,⟨(R u96 Z1643 96),Z7072,(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R u48 Z2466 48),Z3644⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z6344,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨(R Z1893 u33 33),Z7445,(R Z1893 u33 33),(R Z1893 u33 33)⟩,(R u113 Z2936 113),Z3866⟩⟩,⟨⟨⟨Z191,Z4943,Z191,Z191⟩,⟨(R u96 Z1235 96),(R Z6743 u118 118),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2170,Z7631,Z2170,Z2170⟩,Z3234⟩,⟨⟨Z380,Z5253,Z380,Z380⟩,⟨(R u85 Z1500 85),Z6936,(R u85 Z1500 85),(R u85 Z1500 85)⟩,Z2338,Z3451⟩,⟨⟨Z660,Z5990,Z660,Z660⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z7102 u118 118),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u112 Z2487 112),Z3697⟩,⟨⟨(R Z984 u81 81),(R (R Z6426 u52 52) u116 116),(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1951,(R (R Z7477 u52 52) u116 116),Z1951,Z1951⟩,Z2991,Z4124⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4745,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1039 u116 116),(R (R Z6629 u52 52) u116 116),(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨Z2018,Z7529,Z2018,Z2018⟩,Z3050⟩,⟨⟨Z285,Z5066,Z285,Z285⟩,⟨(R u74 Z1350 74),Z6810,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R Z2238 u75 75),(R (R Z7797 u52 52) u116 116),(R Z2238 u75 75),(R Z2238 u75 75)⟩,Z3317⟩,⟨⟨(R u74 Z498 74),Z5303,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u96 Z1559 96),Z6968,(R u96 Z1559 96),(R u96 Z1559 96)⟩,(R u112 Z2377 112),Z3536⟩,⟨⟨(R u11 Z735 11),Z6094,(R u11 Z735 11),(R u11 Z735 11)⟩,⟨Z1763,Z7156,Z1763,Z1763⟩,Z2748,Z3765⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4793,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u85 Z1127 85),(R (R Z6672 u52 52) u116 116),(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u112 Z2073 112),(R Z7560 u118 118),(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3121⟩,⟨⟨Z309,Z5141,Z309,Z309⟩,⟨(R (R Z1410 u75 75) u89 89),Z6860,(R (R Z1410 u75 75) u89 89),(R (R Z1410 u75 75) u89 89)⟩,⟨(R u112 Z2279 112),(R (R Z7820 u52 52) u116 116),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3339⟩,⟨⟨(R u11 (R (R Z536 u3 3) u9 9) 11),Z5666,(R u11 (R (R Z536 u3 3) u9 9) 11),(R u11 (R (R Z536 u3 3) u9 9) 11)⟩,⟨(R u96 Z1602 96),(R Z7017 u118 118),(R u96 Z1602 96),(R u96 Z1602 96)⟩,(R u112 Z2429 112),Z3615⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z6298,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R Z1868 u99 99) u116 116),(R (R Z7405 u52 52) u116 116),(R (R Z1868 u99 99) u116 116),(R (R Z1868 u99 99) u116 116)⟩,(R u119 (R Z2839 u117 117) 119),Z3842⟩⟩,⟨⟨⟨Z173,Z4912,Z173,Z173⟩,⟨(R u119 (R u85 Z1190 85) 119),(R (R Z6725 u52 52) u116 116),(R u119 (R u85 Z1190 85) 119),(R u119 (R u85 Z1190 85) 119)⟩,⟨Z2136,(R Z7613 u118 118),Z2136,Z2136⟩,Z3164⟩,⟨⟨Z344,Z5213,Z344,Z344⟩,⟨(R u96 Z1452 96),Z6886,(R u96 Z1452 96),(R u96 Z1452 96)⟩,Z2326,Z3427⟩,⟨⟨Z632,Z5738,Z632,Z632⟩,⟨(R u96 Z1647 96),Z7079,(R u96 Z1647 96),(R u96 Z1647 96)⟩,(R u112 Z2474 112),Z3651⟩,⟨⟨(R Z930 u81 81),Z6371,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1899,Z7451,Z1899,Z1899⟩,Z2959,Z3871⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4992,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u96 Z1242 96),Z6780,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u74 Z2178 74),Z7745,(R u74 Z2178 74),(R u74 Z2178 74)⟩,Z3250⟩,⟨⟨Z386,Z5260,Z386,Z386⟩,⟨(R u85 Z1512 85),Z6943,(R u85 Z1512 85),(R u85 Z1512 85)⟩,Z2342,Z3488⟩,⟨⟨(R Z669 u69 69),(R (R Z6008 u52 52) u116 116),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1723,Z7129,Z1723,Z1723⟩,(R u113 Z2509 113),Z3704⟩,⟨⟨Z989,Z6438,Z989,Z989⟩,⟨Z1959,(R Z7482 u118 118),Z1959,Z1959⟩,Z2996,Z4204⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4757,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),(R Z6634 u118 118),(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨(R u48 Z2035 48),(R Z7541 u118 118),(R u48 Z2035 48),(R u48 Z2035 48)⟩,(R Z3078 u52 52)⟩,⟨⟨Z292,Z5070,Z292,Z292⟩,⟨Z1360,Z6815,Z1360,Z1360⟩,⟨(R u48 Z2243 48),Z7802,(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3321⟩,⟨⟨(R u74 Z506 74),Z5353,(R u74 Z506 74),(R u74 Z506 74)⟩,⟨(R u32 Z1574 32),Z6994,(R u32 Z1574 32),(R u32 Z1574 32)⟩,(R u112 Z2387 112),Z3555⟩,⟨⟨(R u11 Z743 11),Z6118,(R u11 Z743 11),(R u11 Z743 11)⟩,⟨(R (R u35 (R (R Z1789 u3 3) u33 33) 35) u51 51),(R (R Z7161 u52 52) u116 116),(R (R u35 (R (R Z1789 u3 3) u33 33) 35) u51 51),(R (R u35 (R (R Z1789 u3 3) u33 33) 35) u51 51)⟩,(R Z2759 u50 50),Z3773⟩⟩,⟨⟨⟨Z152,Z4839,Z152,Z152⟩,⟨Z1148,(R Z6686 u118 118),Z1148,Z1148⟩,⟨Z2084,Z7590,Z2084,Z2084⟩,Z3132⟩,⟨⟨Z316,Z5146,Z316,Z316⟩,⟨(R u32 Z1424 32),(R Z6864 u118 118),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u112 Z2286 112),(R Z7826 u118 118),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3375⟩,⟨⟨(R u74 Z605 74),Z5681,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u96 Z1606 96),(R (R Z7024 u52 52) u116 116),(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R u112 Z2433 112),Z3619⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z6322,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1874,Z7413,Z1874,Z1874⟩,(R (R Z2865 u52 52) u55 55),Z3856⟩⟩,⟨⟨⟨Z179,Z4925,Z179,Z179⟩,⟨(R u32 Z1209 32),Z6730,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2150,(R (R (R Z7618 u52 52) u116 116) u118 118),Z2150,Z2150⟩,Z3184⟩,⟨⟨(R Z350 u69 69),Z5229,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨Z1463,Z6893,Z1463,Z1463⟩,Z2330,Z3434⟩,⟨⟨(R Z639 u9 9),Z5746,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u96 Z1651 96),Z7085,(R u96 Z1651 96),(R u96 Z1651 96)⟩,(R u112 Z2478 112),Z3663⟩,⟨⟨Z936,Z6394,Z936,Z936⟩,⟨(R (R Z1923 u69 69) u117 117),Z7466,(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,Z2978,Z3879⟩⟩,⟨⟨⟨(R u1 Z212 1),Z5007,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u25 Z1255 25),(R Z6788 u118 118),(R u25 Z1255 25),(R u25 Z1255 25)⟩,⟨Z2189,Z7751,Z2189,Z2189⟩,(R u119 Z3255 119)⟩,⟨⟨Z403,Z5264,Z403,Z403⟩,⟨(R u32 Z1523 32),Z6949,(R u32 Z1523 32),(R u32 Z1523 32)⟩,Z2346,Z3495⟩,⟨⟨Z680,Z6030,Z680,Z680⟩,⟨(R (R Z1733 u33 33) u50 50),Z7134,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,(R (R u113 (R Z2521 u81 81) 113) u117 117),Z3715⟩,⟨⟨(R Z1013 u52 52),Z6538,(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R Z1974 u118 118),Z7491,(R Z1974 u118 118),(R Z1974 u118 118)⟩,Z3005,Z4352⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4512,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1021,Z6566,Z1021,Z1021⟩,⟨(R u35 Z1984 35),Z7498,(R u35 Z1984 35),(R u35 Z1984 35)⟩,Z3035⟩,⟨⟨Z261,Z5058,Z261,Z261⟩,⟨(R u25 Z1309 25),Z6798,(R u25 Z1309 25),(R u25 Z1309 25)⟩,⟨(R u11 Z2205 11),(R (R Z7757 u52 52) u116 116),(R u11 Z2205 11),(R u11 Z2205 11)⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨(R u65 Z450 65),Z5272,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u96 Z1546 96),Z6957,(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R u48 Z2352 48),Z3505⟩,⟨⟨(R u74 Z704 74),Z6062,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨Z1750,(R Z7147 u118 118),Z1750,Z1750⟩,(R u119 (R u113 Z2612 113) 119),Z3758⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z4772,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨Z1095,(R (R (R Z6654 u52 52) u116 116) u118 118),Z1095,Z1095⟩,⟨(R u112 Z2058 112),Z7550,(R u112 Z2058 112),(R u112 Z2058 112)⟩,(R Z3103 u116 116)⟩,⟨⟨(R Z297 u69 69),Z5122,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u25 (R u11 Z1376 11) 25),(R (R Z6842 u52 52) u116 116),(R u25 (R u11 Z1376 11) 25),(R u25 (R u11 Z1376 11) 25)⟩,⟨(R u48 Z2259 48),(R Z7809 u118 118),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3326⟩,⟨⟨(R u74 Z511 74),Z5459,(R u74 Z511 74),(R u74 Z511 74)⟩,⟨(R u32 Z1579 32),Z7009,(R u32 Z1579 32),(R u32 Z1579 32)⟩,(R u48 Z2403 48),Z3564⟩,⟨⟨(R Z772 u75 75),(R (R Z6146 u52 52) u116 116),(R Z772 u75 75),(R Z772 u75 75)⟩,⟨(R u35 Z1822 35),Z7170,(R u35 Z1822 35),(R u35 Z1822 35)⟩,(R u119 Z2831 119),Z3823⟩⟩,⟨⟨⟨Z158,Z4868,Z158,Z158⟩,⟨(R u85 Z1177 85),Z6713,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨Z2110,Z7605,Z2110,Z2110⟩,(R Z3152 u117 117)⟩,⟨⟨Z331,Z5183,Z331,Z331⟩,⟨(R u32 Z1432 32),(R (R Z6871 u52 52) u116 116),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2306,(R (R Z7841 u52 52) u116 116),Z2306,Z2306⟩,Z3393⟩,⟨⟨Z618,Z5699,Z618,Z618⟩,⟨(R u32 Z1629 32),Z7035,(R u32 Z1629 32),(R u32 Z1629 32)⟩,Z2453,Z3639⟩,⟨⟨(R (R Z905 u17 17) u50 50),(R (R Z6328 u52 52) u116 116),(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1887,Z7420,Z1887,Z1887⟩,(R u113 Z2927 113),Z3862⟩⟩,⟨⟨⟨Z188,Z4932,Z188,Z188⟩,⟨Z1224,Z6740,Z1224,Z1224⟩,⟨Z2167,(R Z7625 u118 118),Z2167,Z2167⟩,Z3211⟩,⟨⟨Z377,Z5248,Z377,Z377⟩,⟨Z1482,Z6900,Z1482,Z1482⟩,Z2335,Z3445⟩,⟨⟨Z651,Z5970,Z651,Z651⟩,⟨(R u96 Z1656 96),Z7099,(R u96 Z1656 96),(R u96 Z1656 96)⟩,(R u112 Z2483 112),Z3671⟩,⟨⟨Z967,Z6421,Z967,Z967⟩,⟨Z1934,Z7473,Z1934,Z1934⟩,Z2988,Z3886⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z4734,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨Z1036,(R Z6610 u118 118),Z1036,Z1036⟩,⟨Z2007,Z7524,Z2007,Z2007⟩,Z3047⟩,⟨⟨Z267,Z5062,Z267,Z267⟩,⟨(R u74 Z1347 74),Z6804,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨Z2227,(R Z7762 u118 118),Z2227,Z2227⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨(R u74 Z491 74),Z5287,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R u96 Z1556 96),Z6964,(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R u48 Z2364 48),Z3514⟩,⟨⟨(R u74 Z715 74),(R (R Z6078 u52 52) u116 116),(R u74 Z715 74),(R u74 Z715 74)⟩,⟨Z1760,(R (R Z7152 u52 52) u116 116),Z1760,Z1760⟩,(R u49 Z2687 49),Z3762⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z4778,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R u85 Z1122 85),(R (R Z6668 u52 52) u116 116),(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u112 Z2067 112),(R (R Z7555 u52 52) u116 116),(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3109⟩,⟨⟨Z303,Z5133,Z303,Z303⟩,⟨(R (R Z1407 u75 75) u89 89),Z6847,(R (R Z1407 u75 75) u89 89),(R (R Z1407 u75 75) u89 89)⟩,⟨(R u112 Z2273 112),Z7816,(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3333⟩,⟨⟨(R u11 Z531 11),Z5603,(R u11 Z531 11),(R u11 Z531 11)⟩,⟨(R u96 Z1599 96),Z7014,(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R u48 Z2409 48),Z3595⟩,⟨⟨Z777,Z6164,Z777,Z777⟩,⟨(R (R Z1865 u99 99) u116 116),Z7401,(R (R Z1865 u99 99) u116 116),(R (R Z1865 u99 99) u116 116)⟩,(R u119 (R Z2835 u117 117) 119),Z3830⟩⟩,⟨⟨⟨(R Z164 u3 3),Z4905,(R Z164 u3 3),(R Z164 u3 3)⟩,⟨(R u119 (R u85 Z1187 85) 119),Z6721,(R u119 (R u85 Z1187 85) 119),(R u119 (R u85 Z1187 85) 119)⟩,⟨Z2133,Z7610,Z2133,Z2133⟩,(R Z3157 u117 117)⟩,⟨⟨Z335,Z5198,Z335,Z335⟩,⟨(R u96 Z1446 96),(R Z6876 u118 118),(R u96 Z1446 96),(R u96 Z1446 96)⟩,Z2314,Z3399⟩,⟨⟨Z626,Z5707,Z626,Z626⟩,⟨(R u96 Z1644 96),Z7075,(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R u48 Z2471 48),Z3645⟩,⟨⟨Z920,Z6350,Z920,Z920⟩,⟨(R Z1894 u33 33),Z7446,(R Z1894 u33 33),(R Z1894 u33 33)⟩,(R Z2942 u89 89),Z3868⟩⟩,⟨⟨⟨Z192,Z4946,Z192,Z192⟩,⟨(R u96 Z1236 96),Z6745,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u74 Z2171 74),Z7741,(R u74 Z2171 74),(R u74 Z2171 74)⟩,(R Z3235 u55 55)⟩,⟨⟨Z382,Z5257,Z382,Z382⟩,⟨(R u85 Z1501 85),Z6938,(R u85 Z1501 85),(R u85 Z1501 85)⟩,Z2339,Z3452⟩,⟨⟨(R Z665 u69 69),Z5998,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z7104,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),Z3699⟩,⟨⟨(R Z985 u81 81),(R (R Z6428 u52 52) u116 116),(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1954,(R (R Z7478 u52 52) u116 116),Z1954,Z1954⟩,Z2993,Z4148⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4751,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1040 u116 116),(R (R Z6630 u52 52) u116 116),(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u119 Z2019 119),Z7530,(R u119 Z2019 119),(R u119 Z2019 119)⟩,Z3051⟩,⟨⟨Z287,Z5067,Z287,Z287⟩,⟨(R u74 Z1352 74),Z6811,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R (R Z2239 u75 75) u99 99),(R Z7798 u118 118),(R (R Z2239 u75 75) u99 99),(R (R Z2239 u75 75) u99 99)⟩,Z3318⟩,⟨⟨(R u74 Z501 74),Z5304,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u96 Z1560 96),Z6969,(R u96 Z1560 96),(R u96 Z1560 96)⟩,(R u112 Z2378 112),Z3539⟩,⟨⟨(R u11 Z736 11),Z6098,(R u11 Z736 11),(R u11 Z736 11)⟩,⟨(R u35 Z1770 35),Z7157,(R u35 Z1770 35),(R u35 Z1770 35)⟩,Z2749,Z3767⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4804,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u85 Z1129 85),(R Z6680 u118 118),(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u112 Z2074 112),Z7564,(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3125⟩,⟨⟨Z310,Z5143,Z310,Z310⟩,⟨(R Z1411 u75 75),Z6861,(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨(R u112 Z2280 112),(R (R Z7821 u52 52) u116 116),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3351⟩,⟨⟨(R u11 (R (R Z538 u3 3) u9 9) 11),Z5671,(R u11 (R (R Z538 u3 3) u9 9) 11),(R u11 (R (R Z538 u3 3) u9 9) 11)⟩,⟨(R u96 Z1603 96),Z7019,(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R u112 Z2430 112),Z3616⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z6300,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R Z1869 u99 99) u116 116),(R Z7406 u118 118),(R (R Z1869 u99 99) u116 116),(R (R Z1869 u99 99) u116 116)⟩,Z2840,Z3848⟩⟩,⟨⟨⟨Z175,Z4915,Z175,Z175⟩,⟨Z1191,(R Z6726 u118 118),Z1191,Z1191⟩,⟨Z2138,Z7615,Z2138,Z2138⟩,Z3165⟩,⟨⟨(R Z347 u69 69),Z5216,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R u96 Z1456 96),Z6887,(R u96 Z1456 96),(R u96 Z1456 96)⟩,Z2327,Z3428⟩,⟨⟨Z633,Z5743,Z633,Z633⟩,⟨(R u96 Z1648 96),Z7080,(R u96 Z1648 96),(R u96 Z1648 96)⟩,(R u112 Z2475 112),Z3656⟩,⟨⟨(R Z932 u81 81),Z6374,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R Z1919 u69 69),Z7452,(R Z1919 u69 69),(R Z1919 u69 69)⟩,Z2962,Z3874⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4993,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u96 Z1244 96),Z6783,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u74 Z2180 74),Z7747,(R u74 Z2180 74),(R u74 Z2180 74)⟩,(R u119 Z3251 119)⟩,⟨⟨Z391,Z5261,Z391,Z391⟩,⟨(R Z1515 u89 89),Z6944,(R Z1515 u89 89),(R Z1515 u89 89)⟩,Z2343,Z3489⟩,⟨⟨(R Z670 u69 69),(R Z6010 u118 118),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1725,Z7130,Z1725,Z1725⟩,(R u113 Z2512 113),Z3706⟩,⟨⟨Z990,Z6442,Z990,Z990⟩,⟨Z1963,Z7486,Z1963,Z1963⟩,Z2997,Z4232⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4762,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),Z6642,(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,⟨(R u48 Z2039 48),Z7544,(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z3081⟩,⟨⟨Z293,Z5071,Z293,Z293⟩,⟨(R u25 (R u11 Z1363 11) 25),Z6816,(R u25 (R u11 Z1363 11) 25),(R u25 (R u11 Z1363 11) 25)⟩,⟨(R u48 Z2249 48),(R (R (R Z7803 u52 52) u116 116) u118 118),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3322⟩,⟨⟨(R u74 Z507 74),Z5362,(R u74 Z507 74),(R u74 Z507 74)⟩,⟨(R u32 Z1575 32),(R (R Z6995 u52 52) u116 116),(R u32 Z1575 32),(R u32 Z1575 32)⟩,(R u112 Z2388 112),Z3557⟩,⟨⟨Z748,Z6120,Z748,Z748⟩,⟨(R (R u35 (R (R Z1791 u3 3) u33 33) 35) u51 51),(R (R Z7162 u52 52) u116 116),(R (R u35 (R (R Z1791 u3 3) u33 33) 35) u51 51),(R (R u35 (R (R Z1791 u3 3) u33 33) 35) u51 51)⟩,(R u119 Z2821 119),Z3774⟩⟩,⟨⟨⟨Z153,Z4840,Z153,Z153⟩,⟨Z1154,(R Z6688 u118 118),Z1154,Z1154⟩,⟨(R (R Z2105 u9 9) u33 33),(R (R Z7591 u52 52) u116 116),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,Z3143⟩,⟨⟨Z320,Z5147,Z320,Z320⟩,⟨(R u32 Z1425 32),Z6866,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u112 Z2287 112),(R (R (R Z7834 u52 52) u116 116) u118 118),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3384⟩,⟨⟨(R u74 Z606 74),Z5684,(R u74 Z606 74),(R u74 Z606 74)⟩,⟨(R u96 Z1607 96),(R (R Z7025 u52 52) u116 116),(R u96 Z1607 96),(R u96 Z1607 96)⟩,(R u112 Z2434 112),Z3620⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z6324,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1879,Z7415,Z1879,Z1879⟩,(R Z2866 u52 52),Z3858⟩⟩,⟨⟨⟨Z184,Z4926,Z184,Z184⟩,⟨(R u32 Z1216 32),Z6733,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2153,(R (R Z7620 u52 52) u116 116),Z2153,Z2153⟩,Z3190⟩,⟨⟨(R Z352 u69 69),Z5230,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1466,Z6894,Z1466,Z1466⟩,Z2331,Z3436⟩,⟨⟨(R Z640 u9 9),Z5790,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u96 Z1652 96),Z7088,(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R u112 Z2479 112),Z3665⟩,⟨⟨Z941,Z6396,Z941,Z941⟩,⟨Z1924,(R (R Z7468 u52 52) u116 116),Z1924,Z1924⟩,Z2979,Z3880⟩⟩,⟨⟨⟨Z247,Z5012,Z247,Z247⟩,⟨(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57),Z6791,(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57)⟩,⟨(R u35 Z2197 35),Z7752,(R u35 Z2197 35),(R u35 Z2197 35)⟩,Z3256⟩,⟨⟨Z404,Z5265,Z404,Z404⟩,⟨(R u32 Z1531 32),Z6951,(R u32 Z1531 32),(R u32 Z1531 32)⟩,Z2347,Z3496⟩,⟨⟨Z695,Z6042,Z695,Z695⟩,⟨(R (R Z1735 u33 33) u50 50),Z7135,(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,(R u113 Z2556 113),Z3733⟩,⟨⟨(R Z1015 u52 52),Z6542,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R Z1975 u118 118),Z7493,(R Z1975 u118 118),(R Z1975 u118 118)⟩,(R (R Z3023 u51 51) u57 57),Z4452⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29663 ok29663)
