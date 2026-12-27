import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1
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
private def s34065 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 3539273) (lf 548875) (lf 548875)) (node (lf 128104984289447) (lf 7895918115857467949080) (lf 128104984289447) (lf 128104984289447)) (node (lf 119310502109321) (lf 9372062995410194464846) (lf 119310502109321) (lf 119310502109321)) (node (lf 59930564993069) (lf 1044925280483049492) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 112710479093893) (lf 3506553) (lf 112710479093893) (lf 112710479093893)) (node (lf 11879686289) (lf 6862999529118679597084) (lf 11879686289) (lf 11879686289)) (node (lf 14698602709) (lf 1157516373229092878) (lf 14698602709) (lf 14698602709)) (node (lf 140204444672243) (lf 7305793449980110340134) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 1253401) (lf 1144000075715338268) (lf 1253401) (lf 1253401)) (node (lf 16845856923) (lf 8043618172535514284062) (lf 16845856923) (lf 16845856923)) (node (lf 16846135515) (lf 1044925284308811812) (lf 16846135515) (lf 16846135515)) (lf 2089087)) (node (node (lf 34636696838159) (lf 1080980466318344259) (lf 34636696838159) (lf 34636696838159)) (node (lf 581699) (lf 7822239241346715402292) (lf 581699) (lf 581699)) (node (lf 1810641) (lf 9076680864566774104072) (lf 1810641) (lf 1810641)) (lf 3473689))) (node (node (node (lf 13355835527) (lf 3424599) (lf 13355835527) (lf 13355835527)) (node (lf 1523884) (lf 9297969744653746339864) (lf 1523884) (lf 1523884)) (node (lf 12249124504285802504204) (lf 141302814277665) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 1135039063399366828) (lf 1062977062656868372) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 43433863536651) (lf 3506559) (lf 43433863536651) (lf 43433863536651)) (node (lf 103366442524836) (lf 8855274910680699322396) (lf 103366442524836) (lf 103366442524836)) (node (lf 5973385285) (lf 90170758299668) (lf 5973385285) (lf 5973385285)) (node (lf 8121147497) (lf 127556503011396) (lf 8121147497) (lf 8121147497))) (node (node (lf 972878685320454280) (lf 900812289283219496) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 16980091061) (lf 9298140884738121613342) (lf 16980091061) (lf 16980091061)) (node (lf 8389369885) (lf 13154394180) (lf 8389369885) (lf 8389369885)) (lf 2105597)) (node (node (lf 1319071) (lf 7379382255796850196496) (lf 1319071) (lf 1319071)) (node (lf 1026932878649892996) (lf 9298239976024551850036) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 15638241477) (lf 9395421196) (lf 15638241477) (lf 15638241477)) (lf 3195173))) (node (node (node (lf 110511187370119) (lf 3195235) (lf 110511187370119) (lf 110511187370119)) (node (lf 130303739076749) (lf 9150566928849641881624) (lf 130303739076749) (lf 130303739076749)) (node (lf 1504253957957607494) (lf 1157552656710696968) (lf 1504253957957607494) (lf 1504253957957607494)) (node (lf 1974385) (lf 15838576662) (lf 1974385) (lf 1974385))) (node (node (lf 44533509398537) (lf 1143993478645571600) (lf 44533509398537) (lf 44533509398537)) (node (lf 135252682408119) (lf 6641584558137745408030) (lf 135252682408119) (lf 135252682408119)) (node (lf 14564384967) (lf 88521021014038) (lf 14564384967) (lf 14564384967)) (lf 69827377979451)) (node (node (lf 120407194837147) (lf 1080959575597277230) (lf 120407194837147) (lf 120407194837147)) (node (lf 12819292335) (lf 7379517376979811090472) (lf 12819292335) (lf 12819292335)) (node (lf 6376054863) (lf 15839010924) (lf 6376054863) (lf 6376054863)) (lf 3482023)) (node (node (lf 1026919682631073957) (lf 8043492064049366286352) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 118211393151111) (lf 9371900852629469298742) (lf 118211393151111) (lf 118211393151111)) (node (lf 1908841) (lf 135249326424076) (lf 1908841) (lf 1908841)) (lf 3506477))) (node (node (node (lf 1155085) (lf 3482023) (lf 1155085) (lf 1155085)) (node (lf 12819226791) (lf 8855148809891132719132) (lf 12819226791) (lf 12819226791)) (node (lf 5436448841) (lf 891801246301208588) (lf 5436448841) (lf 5436448841)) (node (lf 8389599285) (lf 127553684439066) (lf 8389599285) (lf 8389599285))) (node (node (lf 29139004497941) (lf 1134990677303123992) (lf 29139004497941) (lf 29139004497941)) (node (lf 12416622761) (lf 9150395795362336374814) (lf 12416622761) (lf 12416622761)) (node (lf 14564384981) (lf 747686059164614682) (lf 14564384981) (lf 14564384981)) (lf 1144052860663513274)) (node (node (lf 51131384569877) (lf 954863182198366262) (lf 51131384569877) (lf 51131384569877)) (node (lf 1564857) (lf 9371765739143089799212) (lf 1564857) (lf 1564857)) (node (lf 9371950412022486253726) (lf 76974940848136) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3490065)) (node (node (lf 1035923583082487942) (lf 9372080975723843518480) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 99135164195684672269221896) (lf 8043744288718243676218) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 136905372803273) (lf 108861181181966) (lf 136905372803273) (lf 136905372803273)) (lf 3506497)))) (node (node (node (node (lf 1204359) (lf 3457357) (lf 1204359) (lf 1204359)) (node (lf 101716168319113) (lf 6715371531134182948888) (lf 101716168319113) (lf 101716168319113)) (node (lf 8560262142083443769540) (lf 9150666044325327929434) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 68726792233005) (lf 1107976775717404692) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 918828891648401540) (lf 3277179) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 16174686353) (lf 6863008536317934354460) (lf 16174686353) (lf 16174686353)) (node (lf 14698586259) (lf 1157533965415399438) (lf 14698586259) (lf 14698586259)) (node (lf 140204444672215) (lf 9224254833649393369126) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 31337759301641) (lf 837756396606275614) (lf 31337759301641) (lf 31337759301641)) (node (lf 4094124061) (lf 9371783745845017919518) (lf 4094124061) (lf 4094124061)) (node (lf 16846119067) (lf 891803996489564198) (lf 16846119067) (lf 16846119067)) (lf 14093889002893577273406)) (node (node (lf 86441664369572614550765582) (lf 1117010363385823299) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1459212463857246274) (lf 9371765743541136310324) (lf 1459212463857246274) (lf 1459212463857246274)) (node (lf 2105561) (lf 135249057988616) (lf 2105561) (lf 2105561)) (lf 3244315))) (node (node (node (lf 22541666230281) (lf 3359067) (lf 22541666230281) (lf 22541666230281)) (node (lf 59926403915789) (lf 8043600154838469885976) (lf 59926403915789) (lf 59926403915789)) (node (lf 130306155323533) (lf 725157614459142152) (lf 130306155323533) (lf 130306155323533)) (node (lf 17114734799) (lf 1044919782924828694) (lf 17114734799) (lf 17114734799))) (node (node (lf 113811198713999) (lf 711647910458277904) (lf 113811198713999) (lf 113811198713999)) (node (lf 103366442524836) (lf 8043681221830785957916) (lf 103366442524836) (lf 103366442524836)) (node (lf 12544200349672429617172) (lf 107756703195156) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 113643749955258445145505848) (lf 8707908145663846449220) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 50029859676187) (lf 963862685005930536) (lf 50029859676187) (lf 50029859676187)) (node (lf 4228341815) (lf 8043555127638289121320) (lf 4228341815) (lf 4228341815)) (node (lf 14832853149) (lf 1107993271278157892) (lf 14832853149) (lf 14832853149)) (lf 3187075)) (node (node (lf 1351717) (lf 7895891089861657165840) (lf 1351717) (lf 1351717)) (node (lf 47834058006599) (lf 8043618185729653817398) (lf 47834058006599) (lf 47834058006599)) (node (lf 15369543845) (lf 84671790792716) (lf 15369543845) (lf 15369543845)) (lf 3326245))) (node (node (node (lf 110511187435657) (lf 3178857) (lf 110511187435657) (lf 110511187435657)) (node (lf 11142112670088899641358) (lf 6198817663272125448220) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 14027448519) (lf 1125988426656464904) (lf 14027448519) (lf 14027448519)) (node (lf 16175177961) (lf 6125057707475405668378) (lf 16175177961) (lf 16175177961))) (node (node (lf 82209907429036952849072136) (lf 783709902542848024) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 3825655833) (lf 7895963155152276619294) (lf 3825655833) (lf 3825655833)) (node (lf 16577716439) (lf 141298384551958) (lf 16577716439) (lf 16577716439)) (lf 69827243499579)) (node (node (lf 120409073868947) (lf 837768491234181172) (lf 120409073868947) (lf 120409073868947)) (node (lf 17114325167) (lf 9150404808059149271080) (lf 17114325167) (lf 17114325167)) (node (lf 6375989279) (lf 16778535034) (lf 6375989279) (lf 6375989279)) (lf 3211529)) (node (node (lf 1368103) (lf 7527028265980833103888) (lf 1368103) (lf 1368103)) (node (lf 1035941177416278150) (lf 9150666024534118629430) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 66527500509225) (lf 747675606019375118) (lf 66527500509225) (lf 66527500509225)) (lf 3162419))) (node (node (node (lf 42333143965709) (lf 3277173) (lf 42333143965709) (lf 42333143965709)) (node (lf 7583703087) (lf 6641584557038233780252) (lf 7583703087) (lf 7583703087)) (node (lf 5436416017) (lf 1062938032141598732) (lf 5436416017) (lf 5436416017)) (node (lf 204517485248564) (lf 7305658340891777351716) (lf 204517485248564) (lf 204517485248564))) (node (node (lf 1243022086335823893) (lf 783712101566103580) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 16711622825) (lf 7600878300367170224158) (lf 16711622825) (lf 16711622825)) (node (lf 14564368585) (lf 10335035418) (lf 14564368585) (lf 14564368585)) (lf 2072701)) (node (node (lf 121506572230797) (lf 1144014369366499382) (lf 121506572230797) (lf 121506572230797)) (node (lf 1548473) (lf 8855419034664868462636) (lf 1548473) (lf 1548473)) (node (lf 761945) (lf 882780298318872584) (lf 761945) (lf 761945)) (lf 3277077)) (node (node (lf 22542605918217) (lf 6862891440528599253016) (lf 22542605918217) (lf 22542605918217)) (node (lf 114912455614661) (lf 9371927876426256826426) (lf 114912455614661) (lf 114912455614661)) (node (lf 9150666052579048063176) (lf 137448483930126) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3195205)))) (node (node (node (node (lf 13221568645) (lf 3408207) (lf 13221568645) (lf 13221568645)) (node (lf 8560118009301034123428) (lf 8043537104443686584344) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 8560262142083443769480) (lf 9372081016405773746266) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 132507057823917) (lf 1062957271447273492) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1171471) (lf 3416479) (lf 1171471) (lf 1171471)) (node (lf 20535787574) (lf 9150404801462079504412) (lf 20535787574) (lf 20535787574)) (node (lf 16309215379) (lf 17248141326) (lf 16309215379) (lf 16309215379)) (node (lf 140204310421687) (lf 9076689888258703278118) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 84628054252200188107210772) (lf 963857187447791646) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 4094009373) (lf 8043708244528061857822) (lf 4094009373) (lf 4094009373)) (node (lf 6241869901) (lf 1157552658723962918) (lf 6241869901) (lf 6241869901)) (lf 17114783967)) (node (node (lf 999903581619609754) (lf 1117024657037197379) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 125908377215173) (lf 8855355988668131672116) (lf 125908377215173) (lf 125908377215173)) (node (lf 9445732885817342951584) (lf 7231763265011608305676) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3391773))) (node (node (node (lf 1188972293469110281) (lf 3375457) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 11879686285) (lf 8043618169236979400728) (lf 11879686285) (lf 11879686285)) (node (lf 130306960629901) (lf 88519813021704) (lf 130306960629901) (lf 130306960629901)) (node (lf 17114652847) (lf 11006148630) (lf 17114652847) (lf 17114652847))) (node (node (lf 927828394321764486) (lf 810727102260609040) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 7986405399) (lf 8043744272225569259548) (lf 7986405399) (lf 7986405399)) (node (lf 1761367) (lf 141300532297748) (lf 1761367) (lf 1761367)) (node (lf 1153058410315186392) (lf 137452242026566) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 32437673615371) (lf 783720897659125804) (lf 32437673615371) (lf 32437673615371)) (node (lf 4228309023) (lf 7527082322370501181480) (lf 4228309023) (lf 4228309023)) (node (lf 16980353229) (lf 13288611910) (lf 16980353229) (lf 16980353229)) (lf 3260675)) (node (node (lf 160532187643941) (lf 6862891436130552741904) (lf 160532187643941) (lf 160532187643941)) (node (lf 1468220762355195970) (lf 9150485880549023481910) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 15638257863) (lf 7305658327697637818380) (lf 15638257863) (lf 15638257863)) (lf 3309863))) (node (node (node (lf 7379382255801213173892) (lf 3342697) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11879702695) (lf 6715326497336932417564) (lf 11879702695) (lf 11879702695)) (node (lf 13893165199) (lf 141296639574028) (lf 13893165199) (lf 13893165199)) (node (lf 16175145137) (lf 91269800181786) (lf 16175145137) (lf 16175145137))) (node (node (lf 114908697059465) (lf 900803493190197272) (lf 114908697059465) (lf 114908697059465)) (node (lf 8120639541) (lf 6862972508620426952734) (lf 8120639541) (lf 8120639541)) (node (lf 8120901719) (lf 127554154201110) (lf 8120901719) (lf 8120901719)) (lf 13946306040904549089338)) (node (node (lf 981886983818403986) (lf 954862082686738484) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 516145) (lf 9150566937645734903848) (lf 516145) (lf 516145)) (node (lf 17114587355) (lf 1157560359734657128) (lf 17114587355) (lf 17114587355)) (lf 3244301)) (node (node (lf 161631833489447) (lf 7896026197850478526480) (lf 161631833489447) (lf 161631833489447)) (node (lf 48933166964805) (lf 9372080996614564446262) (lf 48933166964805) (lf 48933166964805)) (node (lf 1621361843598065704) (lf 6051225688587089690638) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3309875))) (node (node (node (lf 9887797112474236461066) (lf 3211639) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 3288670225) (lf 8043537106642709839900) (lf 3288670225) (lf 3288670225)) (node (lf 16174948559) (lf 88520215658510) (lf 16174948559) (lf 16174948559)) (node (lf 69827109511255) (lf 8707745998485074772004) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 30238650343447) (lf 900805692213452828) (lf 30238650343447) (lf 30238650343447)) (node (lf 4094124059) (lf 9150404802561591132190) (lf 4094124059) (lf 4094124059)) (node (lf 14564270233) (lf 1157552657918656538) (lf 14564270233) (lf 14564270233)) (lf 68727732019261)) (node (node (lf 990895282853224588) (lf 1080973869248479299) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1515697) (lf 9298276000423524368428) (lf 1515697) (lf 1515697)) (node (lf 1056849) (lf 1044909887320145928) (lf 1056849) (lf 1056849)) (lf 3211543)) (node (node (lf 57727112224777) (lf 6198817661073102192664) (lf 57727112224777) (lf 57727112224777)) (node (lf 128107132035271) (lf 9372080998813587701818) (lf 128107132035271) (lf 128107132035271)) (node (lf 9150666052579047833768) (lf 747682203089190932) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3162439)))) (node (node (node (node (lf 9597689991) (lf 3391829) (lf 9597689991) (lf 9597689991)) (node (lf 8560118009301034107016) (lf 6715425574329711493144) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 59928551661581) (lf 9372081032898448162936) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104127590605) (lf 15570108436) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 43432789811215) (lf 3539325) (lf 43432789811215) (lf 43432789811215)) (node (lf 434197) (lf 7600896313666168111132) (lf 434197) (lf 434197)) (node (lf 133055269994642) (lf 1107974028549603342) (lf 133055269994642) (lf 133055269994642)) (node (lf 9372063017957968363702) (lf 135251071254566) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 101165808427144) (lf 1134993975838007326) (lf 101165808427144) (lf 101165808427144)) (node (lf 12685107373) (lf 9150548917749667250206) (lf 12685107373) (lf 12685107373)) (node (lf 8389369941) (lf 1125991177113255974) (lf 8389369941) (lf 8389369941)) (lf 1056893)) (node (node (lf 270367) (lf 5829855753602429288464) (lf 270367) (lf 270367)) (node (lf 117111747289221) (lf 9298113875234985246772) (lf 117111747289221) (lf 117111747289221)) (node (lf 1990885) (lf 9395404812) (lf 1990885) (lf 1990885)) (lf 3522845))) (node (node (node (lf 84122371432583) (lf 3490145) (lf 84122371432583) (lf 84122371432583)) (node (lf 15906218149) (lf 8855355973274968883224) (lf 15906218149) (lf 15906218149)) (node (lf 1062970472298815628) (lf 891801246032773128) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 139654084739246) (lf 13288128534) (lf 139654084739246) (lf 139654084739246))) (node (node (lf 1187857) (lf 954842291477438480) (lf 1187857) (lf 1187857)) (node (lf 135802102669479) (lf 9371927859933582409756) (lf 135802102669479) (lf 135802102669479)) (node (lf 12618104422856315822150) (lf 141302814277652) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 1153058409375531192) (lf 135255768875116) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 10404224882845128286218) (lf 810743594935025710) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 12819325111) (lf 8043591156435308150824) (lf 12819325111) (lf 12819325111)) (node (lf 6376087639) (lf 1062958374515998790) (lf 6376087639) (lf 6376087639)) (lf 3326211)) (node (node (lf 99517145063557) (lf 6715326490739862650896) (lf 99517145063557) (lf 99517145063557)) (node (lf 113812943986823) (lf 9371864823832450269238) (lf 113812943986823) (lf 113812943986823)) (node (lf 1892519) (lf 107761535320076) (lf 1892519) (lf 1892519)) (lf 3506473))) (node (node (node (lf 7379454317793767399556) (lf 3375473) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 12819226767) (lf 7600770212876601507868) (lf 12819226767) (lf 12819226767)) (node (lf 5436465229) (lf 1157515273583230988) (lf 5436465229) (lf 5436465229)) (node (lf 16846348531) (lf 8707745992987516633114) (lf 16846348531) (lf 16846348531))) (node (node (lf 7674638256168252850316) (lf 963853888912908312) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12416639157) (lf 7379508364282998194206) (lf 12416639157) (lf 12416639157)) (node (lf 8120901705) (lf 135250735710230) (lf 8120901705) (lf 8120901705)) (lf 139105067032763)) (node (node (lf 33537051025429) (lf 1135006070465912884) (lf 33537051025429) (lf 33537051025429)) (node (lf 466993) (lf 7822230229749414133804) (lf 466993) (lf 466993)) (node (lf 14967038111) (lf 630578715964833800) (lf 14967038111) (lf 14967038111)) (lf 3375377)) (node (node (lf 100617059360903) (lf 7527172381168909221904) (lf 100617059360903) (lf 100617059360903)) (node (lf 57729796874309) (lf 9371846811632964010042) (lf 57729796874309) (lf 57729796874309)) (node (lf 132506789388489) (lf 7305793436785970806798) (lf 132506789388489) (lf 132506789388489)) (lf 3375425))) (node (node (node (lf 95118293082253) (lf 3342711) (lf 95118293082253) (lf 95118293082253)) (node (lf 11879702697) (lf 9297933718055750565916) (lf 11879702697) (lf 11879702697)) (node (lf 14027432081) (lf 725164211931660302) (lf 14027432081) (lf 14027432081)) (node (lf 1684415537923154006) (lf 129753378816036) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 1252030385236410391) (lf 981870486714081308) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 12685107355) (lf 7527109338470707314718) (lf 12685107355) (lf 12685107355)) (node (lf 67626341195803) (lf 882795697723179044) (lf 67626341195803) (lf 67626341195803)) (lf 1153060609606910140)) (node (node (lf 52228882915351) (lf 1135019264605519939) (lf 52228882915351) (lf 52228882915351)) (node (lf 2105521) (lf 9371783754641110941742) (lf 2105521) (lf 2105521)) (node (lf 1827025) (lf 91268592222216) (lf 1827025) (lf 1827025)) (lf 3326231)) (node (node (lf 101716168335525) (lf 6862900447727854010392) (lf 101716168335525) (lf 101716168335525)) (node (lf 128106595147913) (lf 9372062992111659581512) (lf 128106595147913) (lf 128106595147913)) (node (lf 68727060930667) (lf 1062934181702746132) (lf 68727060930667) (lf 68727060930667)) (lf 3342663))))) (node (node (node (node (node (lf 17314627594) (lf 3375437) (lf 17314627594) (lf 17314627594)) (node (lf 101716168335497) (lf 8043492068447412797464) (lf 101716168335497) (lf 101716168335497)) (node (lf 128106595131529) (lf 9372081009808703979598) (lf 128106595131529) (lf 128106595131529)) (node (lf 68727060930637) (lf 11140382740) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 112711552966797) (lf 3187075) (lf 112711552966797) (lf 112711552966797)) (node (lf 16174686381) (lf 7379508363183486566428) (lf 16174686381) (lf 16174686381)) (node (lf 16309215445) (lf 882794047180668942) (lf 16309215445) (lf 16309215445)) (node (lf 136905775538391) (lf 107763280150566) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 13745439023113) (lf 783713201077731358) (lf 13745439023113) (lf 13745439023113)) (node (lf 1126004373065261210) (lf 8855274911780210950174) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 14832853147) (lf 1157552658589745188) (lf 14832853147) (lf 14832853147)) (lf 69827243728991)) (node (node (lf 52228882882575) (lf 1117009263874179139) (lf 52228882882575) (lf 52228882882575)) (node (lf 1613893) (lf 7896026217641687826484) (lf 1613893) (lf 1613893)) (node (lf 2105565) (lf 108860778528776) (lf 2105565) (lf 2105565)) (lf 3490073))) (node (node (node (lf 13356032135) (lf 3473751) (lf 13356032135) (lf 13356032135)) (node (lf 1523886) (lf 7379517368183718068248) (lf 1523886) (lf 1523886)) (node (lf 100344827939109294114897932) (lf 137449759055994) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1080994217999302828) (lf 747682203089190934) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 43433863667727) (lf 3539327) (lf 43433863667727) (lf 43433863667727)) (node (lf 12617973941) (lf 9150422815860589019164) (lf 12617973941) (lf 12617973941)) (node (lf 5973385237) (lf 141298250317844) (lf 5973385237) (lf 5973385237)) (node (lf 8121147481) (lf 129755526299716) (lf 8121147481) (lf 8121147481))) (node (node (lf 1269787) (lf 918826688061136936) (lf 1269787) (lf 1269787)) (node (lf 12684992669) (lf 9371927861033094037534) (lf 12684992669) (lf 12684992669)) (node (lf 14832853205) (lf 17248583748) (lf 14832853205) (lf 14832853205)) (lf 2105593)) (node (node (lf 1319069) (lf 7526956208386795044880) (lf 1319069) (lf 1319069)) (node (lf 1026937276696404100) (lf 9372026952319524274228) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 15638241445) (lf 1107962482066112524) (lf 15638241445) (lf 15638241445)) (lf 3227941))) (node (node (node (lf 110512261111943) (lf 3260771) (lf 110512261111943) (lf 110512261111943)) (node (lf 8707709976289488437388) (lf 9298239960631389061144) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12322848423588720590862) (lf 1062938031873163272) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 13577380161132188794928) (lf 16509747222) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 82208726765350394861289480) (lf 702645109250031640) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 135252279746726) (lf 6715371534432717832222) (lf 135252279746726) (lf 135252279746726)) (node (lf 16577667287) (lf 90170758299670) (lf 16577667287) (lf 16577667287)) (lf 68727732002875)) (node (node (lf 102814874558611) (lf 1116988373153112110) (lf 102814874558611) (lf 102814874558611)) (node (lf 12819292319) (lf 7600878305864728363048) (lf 12819292319) (lf 12819292319)) (node (lf 8523604055) (lf 17248911468) (lf 8523604055) (lf 8523604055)) (lf 3514795)) (node (node (lf 1026915284316102788) (lf 6641584550441164013584) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 127008023044231) (lf 8855401025763917086774) (lf 127008023044231) (lf 127008023044231)) (node (lf 66528037642313) (lf 137448349712396) (lf 66528037642313) (lf 66528037642313)) (lf 3522861))) (node (node (node (lf 15944059559947) (lf 3506545) (lf 15944059559947) (lf 15944059559947)) (node (lf 11745419407) (lf 9150296715071022415900) (lf 11745419407) (lf 11745419407)) (node (lf 7583965261) (lf 10805673996) (lf 7583965261) (lf 7583965261)) (node (lf 8120868917) (lf 129752707727386) (lf 8120868917) (lf 8120868917))) (node (node (lf 46731190542357) (lf 1143997876692082712) (lf 46731190542357) (lf 46731190542357)) (node (lf 12416622745) (lf 6863008537417445982238) (lf 12416622745) (lf 12416622745)) (node (lf 14564384969) (lf 1157516374034399258) (lf 14564384969) (lf 14564384969)) (lf 1144052860663316666)) (node (node (lf 85835946946058649289785356) (lf 981884780365242422) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1564849) (lf 8043618180232095678508) (lf 1564849) (lf 1564849)) (node (lf 778333) (lf 78074452492296) (lf 778333) (lf 778333)) (lf 3522833)) (node (node (lf 1035927981128999046) (lf 5829873772398985314328) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 99135754527523827993837576) (lf 8855419042361449857082) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 136905372803241) (lf 127552879132686) (lf 136905372803241) (lf 136905372803241)) (lf 3522881)))) (node (node (node (node (lf 9798992004) (lf 3490125) (lf 9798992004) (lf 9798992004)) (node (lf 128104447385737) (lf 7379454317788934766616) (lf 128104447385737) (lf 128104447385737)) (node (lf 7969930299079227113608) (lf 9298239996915272777818) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 13429788193594314407980) (lf 891820483057057812) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 918828892453732493) (lf 3342715) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 168229171806260) (lf 7379517370382741323804) (lf 168229171806260) (lf 168229171806260)) (node (lf 16309198995) (lf 9529729038) (lf 16309198995) (lf 16309198995)) (node (lf 140204444672183) (lf 108862791794726) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 48929945346057) (lf 900806791725080606) (lf 48929945346057) (lf 48929945346057)) (node (lf 8389107771) (lf 7896107270340352737310) (lf 8389107771) (lf 8389107771)) (node (lf 1126021967399051418) (lf 11141390374) (lf 1126021967399051418) (lf 1126021967399051418)) (lf 14093889002893308837950)) (node (node (lf 122606218076303) (lf 1135024762163740739) (lf 122606218076303) (lf 122606218076303)) (node (lf 117111747322053) (lf 8043618184630142189620) (lf 117111747322053) (lf 117111747322053)) (node (lf 1777825) (lf 137448081276936) (lf 1777825) (lf 1777825)) (lf 3277083))) (node (node (node (lf 40133852274697) (lf 3391835) (lf 40133852274697) (lf 40133852274697)) (node (lf 11068532865974057410572) (lf 9150404799263056248856) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 130306960629957) (lf 1157503178686709768) (lf 130306960629957) (lf 130306960629957)) (node (lf 17114734767) (lf 1107970178647539734) (lf 17114734767) (lf 17114734767))) (node (node (lf 96217938911367) (lf 756683906732064784) (lf 96217938911367) (lf 96217938911367)) (node (lf 1499191) (lf 8043699236229295472668) (lf 1499191) (lf 1499191)) (node (lf 14564368581) (lf 107762944606228) (lf 14564368581) (lf 14564368581)) (node (lf 136905775456473) (lf 127556637229126) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 32437539397643) (lf 1080956277062393896) (lf 32437539397643) (lf 32437539397643)) (node (lf 4228341807) (lf 9297933724652820332584) (lf 4228341807) (lf 4228341807)) (node (lf 14832804045) (lf 1126007669787672644) (lf 14832804045) (lf 14832804045)) (lf 3195139)) (node (node (lf 29140078370853) (lf 5829873768000938803216) (lf 29140078370853) (lf 29140078370853)) (node (lf 12027664488512367419458) (lf 9297996782744185028662) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 1062977070777794724) (lf 6125057699778824273932) (lf 1062977070777794724) (lf 1062977070777794724)) (lf 3162407))) (node (node (node (lf 110512261177481) (lf 3211625) (lf 110512261177481) (lf 110512261177481)) (node (lf 11879702695) (lf 6346391615862070296604) (lf 11879702695) (lf 11879702695)) (node (lf 114912858267791) (lf 725157614727577612) (lf 114912858267791) (lf 114912858267791)) (node (lf 16175177937) (lf 7305649328194964455450) (lf 16175177937) (lf 16175177937))) (node (node (lf 82209907429036952849055752) (lf 810731500307120152) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 8120639543) (lf 8043537107742221467678) (lf 8120639543) (lf 8120639543)) (node (lf 16577650887) (lf 107762944606230) (lf 16577650887) (lf 16577650887)) (lf 13946306041455445885018)) (node (node (lf 837756402579759250) (lf 900818886352986164) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 17114325151) (lf 9371765736944066543656) (lf 17114325151) (lf 17114325151)) (node (lf 8523603999) (lf 17249026170) (lf 8523603999) (lf 8523603999)) (lf 3293449)) (node (node (lf 30239724216359) (lf 6715425569931664982032) (lf 30239724216359) (lf 30239724216359)) (node (lf 1035945575462789254) (lf 9372026953419035902006) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1621361844068098120) (lf 891790796242714638) (lf 1621361844068098120) (lf 1621361844068098120)) (lf 3195187))) (node (node (node (lf 42334217707533) (lf 3309941) (lf 42334217707533) (lf 42334217707533)) (node (lf 3288703017) (lf 6715371533333206204444) (lf 3288703017) (lf 3288703017)) (node (lf 7583965201) (lf 1157554856002420748) (lf 7583965201) (lf 7583965201)) (node (lf 204517216518196) (lf 91270471270436) (lf 204517216518196) (lf 204517216518196))) (node (node (lf 1243039678521868309) (lf 810733699330375708) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 16711622809) (lf 7896026205547059920926) (lf 16711622809) (lf 16711622809)) (node (lf 16711885013) (lf 10805788698) (lf 16711885013) (lf 16711885013)) (lf 8389615725)) (node (node (lf 846764701413228684) (lf 981886979388497978) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1548465) (lf 9150566939844758159404) (lf 1548465) (lf 1548465)) (node (lf 761937) (lf 9126969352) (lf 761937) (lf 761937)) (lf 3293461)) (node (node (lf 57727112241189) (lf 7379400274593406222360) (lf 57727112241189) (lf 57727112241189)) (node (lf 119310502125765) (lf 9298239979323086733370) (lf 119310502125765) (lf 119310502125765)) (node (lf 9150666052579048063144) (lf 108856348950548) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3260741)))) (node (node (node (node (lf 11074117765) (lf 3457359) (lf 11074117765) (lf 11074117765)) (node (lf 8560081976655523119240) (lf 9297915701458217795608) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 8560262142083443753096) (lf 9298276037806919712880) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 139104396091597) (lf 1107993268392067092) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 17043571204107) (lf 3441021) (lf 17043571204107) (lf 17043571204107)) (node (lf 1482805) (lf 9371765730346996776988) (lf 1482805) (lf 1482805)) (node (lf 16309248147) (lf 1044923633766301710) (lf 16309248147) (lf 16309248147)) (node (lf 140204310323415) (lf 9224263840848648126502) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 84628054252200188107210760) (lf 981871586225709086) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 8389107757) (lf 9150512888952648220702) (lf 8389107757) (lf 8389107757)) (node (lf 8389369947) (lf 1062940782329954342) (lf 8389369947) (lf 8389369947)) (lf 9445881521099733975230)) (node (node (lf 8191210140627843104910) (lf 1135039055815114819) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 117111478853765) (lf 9371864822732938641460) (lf 117111478853765) (lf 117111478853765)) (node (lf 876611) (lf 78074720927756) (lf 876611) (lf 876611)) (lf 3440925))) (node (node (node (lf 1188989885655154697) (lf 3408225) (lf 1188989885655154697) (lf 1188989885655154697)) (node (lf 15906250925) (lf 7822320290746845429784) (lf 15906250925) (lf 15906250925)) (node (lf 1062970472298815684) (lf 738678858701897736) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 15503843503) (lf 891803990382395414) (lf 15503843503) (lf 15503843503))) (node (node (lf 927837190414786694) (lf 819734301515366416) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 34638307581975) (lf 8855419025868775440412) (lf 34638307581975) (lf 34638307581975)) (node (lf 65426915254295) (lf 1318932) (lf 65426915254295) (lf 65426915254295)) (node (lf 1153058410315186360) (lf 129757942218856) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 50029859659787) (lf 918828887084392492) (lf 50029859659787) (lf 50029859659787)) (node (lf 4228243487) (lf 7600869298665473605672) (lf 4228243487) (lf 4228243487)) (node (lf 14832738461) (lf 17248600134) (lf 14832738461) (lf 14832738461)) (lf 3285391)) (node (node (lf 160532187676709) (lf 7379400270195359711248) (lf 160532187676709) (lf 160532187676709)) (node (lf 1468220762757849154) (lf 9371846809433940754486) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 15638257831) (lf 91268860657676) (lf 15638257831) (lf 15638257831)) (lf 3326247))) (node (node (node (lf 7379454313395251101828) (lf 3178861) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 12819226791) (lf 6862900449926877265948) (lf 12819226791) (lf 12819226791)) (node (lf 14966972559) (lf 88520081457164) (lf 14966972559) (lf 14966972559)) (node (lf 16174948529) (lf 9076545766473557393434) (lf 16174948529) (lf 16174948529))) (node (node (lf 114908697043081) (lf 918817891968114712) (lf 114908697043081) (lf 114908697043081)) (node (lf 3825541145) (lf 8043564129339985739806) (lf 3825541145) (lf 3825541145)) (node (lf 5973401625) (lf 141302814277654) (lf 5973401625) (lf 5973401625)) (lf 140204713140467)) (node (node (lf 981886983952621714) (lf 963869282075697204) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1056831) (lf 9298140890235679752232) (lf 1056831) (lf 1056831)) (node (lf 14967070879) (lf 1157562558757945448) (lf 14967070879) (lf 14967070879)) (lf 3293453)) (node (node (lf 161631833538599) (lf 9150404794865009737744) (lf 161631833538599) (lf 161631833538599)) (node (lf 57729259987013) (lf 8043681238323460374586) (lf 57729259987013) (lf 57729259987013)) (node (lf 132506789404873) (lf 84671925010446) (lf 132506789404873) (lf 132506789404873)) (lf 3326259))) (node (node (node (lf 9887797121270329483274) (lf 3252619) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 7583703081) (lf 9297915703657241051164) (lf 7583703081) (lf 7583703081)) (node (lf 14027448465) (lf 141296773791758) (lf 14027448465) (lf 14027448465)) (node (lf 69827109511223) (lf 9076680879959936892964) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 47830836387863) (lf 918820090991370268) (lf 47830836387863) (lf 47830836387863)) (node (lf 67624059232283) (lf 9297978755151535980574) (lf 67624059232283) (lf 67624059232283)) (node (lf 16711884953) (lf 1107974029354909722) (lf 16711884953) (lf 16711884953)) (lf 8389500989)) (node (node (lf 1302559) (lf 1117002666804314179) (lf 1302559) (lf 1302559)) (node (lf 1515681) (lf 9372080991117006307372) (lf 1515681) (lf 1515681)) (node (lf 106390194915959185433296928) (lf 84671522357256) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3227927)) (node (node (lf 89464347826477860678582280) (lf 6420178589958019465240) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 114912455614601) (lf 9298140907827865796680) (lf 114912455614601) (lf 114912455614601)) (node (lf 9150666052578913616040) (lf 882790193923571732) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3211591)))) (node (node (node (node (lf 11208302727) (lf 3424597) (lf 11208302727) (lf 11208302727)) (node (lf 12550791341) (lf 7379508360984463310872) (lf 12550791341) (lf 12550791341)) (node (lf 59929625468941) (lf 88519813898248) (lf 59929625468941) (lf 59929625468941)) (node (lf 139104127590573) (lf 15838576660) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 43433863553039) (lf 3359103) (lf 43433863553039) (lf 43433863553039)) (node (lf 33538661720085) (lf 7822257242551085383708) (lf 33538661720085) (lf 33538661720085)) (node (lf 133055538430098) (lf 1157560353694859278) (lf 133055538430098) (lf 133055538430098)) (node (lf 9150697582724241866934) (lf 137450094542886) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 118757994471560) (lf 774711499381112872) (lf 118757994471560) (lf 118757994471560)) (node (lf 12685107357) (lf 9298122870339612098590) (lf 12685107357) (lf 12685107357)) (node (lf 6241820701) (lf 891820489163980868) (lf 6241820701) (lf 6241820701)) (lf 1056889)) (node (node (lf 270365) (lf 6198790635077291409424) (lf 270365) (lf 270365)) (node (lf 125907840311429) (lf 8855419039062914973748) (lf 125907840311429) (lf 125907840311429)) (node (lf 1990887) (lf 1107962482066096140) (lf 1990887) (lf 1990887)) (lf 3359007))) (node (node (node (lf 92918464454791) (lf 3514795) (lf 92918464454791) (lf 92918464454791)) (node (lf 12684992653) (lf 7896134288639582126104) (lf 12684992653) (lf 12684992653)) (node (lf 1062970472097415308) (lf 10805641224) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 131956832059566) (lf 1044943972181000214) (lf 131956832059566) (lf 131956832059566))) (node (node (lf 9346855575561) (lf 963849490866397200) (lf 9346855575561) (lf 9346855575561)) (node (lf 135802505322663) (lf 9298239962830412316700) (lf 135802505322663) (lf 135802505322663)) (node (lf 12617996333166656798742) (lf 141303082745876) (lf 12617996333166656798742) (lf 12617996333166656798742)) (node (lf 2056315) (lf 137454792163436) (lf 2056315) (lf 2056315))) (node (node (lf 10404368998033204142090) (lf 918829986596020270) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 12819325103) (lf 8855247895680004816936) (lf 12819325103) (lf 12819325103)) (node (lf 6376087631) (lf 1126008769299300422) (lf 6376087631) (lf 6376087631)) (lf 3350935)) (node (node (lf 125906229502117) (lf 6862900443329807499280) (lf 125906229502117) (lf 125906229502117)) (node (lf 127008023060679) (lf 7896134305132256542774) (lf 127008023060679) (lf 127008023060679)) (node (lf 16577781959) (lf 108861046964236) (lf 16577781959) (lf 16577781959)) (lf 3522857))) (node (node (node (lf 1006739467) (lf 3408241) (lf 1006739467) (lf 1006739467)) (node (lf 1564847) (lf 7822131141761518780444) (lf 1564847) (lf 1564847)) (node (lf 5436465225) (lf 747686058225090572) (lf 5436465225) (lf 5436465225)) (node (lf 2023667) (lf 9076680874462378754074) (lf 2023667) (lf 2023667))) (node (node (lf 7674638256168252850312) (lf 981868287690825752) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 12416639145) (lf 7822230222052832739358) (lf 12416639145) (lf 12416639145)) (node (lf 5973286937) (lf 141303753916438) (lf 5973286937) (lf 5973286937)) (lf 140204578857147)) (node (node (lf 51129237069845) (lf 837769590745808950) (lf 51129237069845) (lf 51129237069845)) (node (lf 1056817) (lf 9150395803058917769260) (lf 1056817) (lf 1056817)) (node (lf 17114587343) (lf 6124949611188743929864) (lf 17114587343) (lf 17114587343)) (lf 3408145)) (node (node (lf 127005875364007) (lf 7822320286348798918672) (lf 127005875364007) (lf 127005875364007)) (node (lf 57730333745221) (lf 8043699252721969889338) (lf 57730333745221) (lf 57730333745221)) (node (lf 132506789388457) (lf 107761669537806) (lf 132506789388457) (lf 132506789388457)) (lf 3408193))) (node (node (node (lf 112710479126669) (lf 3424633) (lf 112710479126669) (lf 112710479126669)) (node (lf 11879702673) (lf 6862972507520915324956) (lf 11879702673) (lf 11879702673)) (node (lf 16174948553) (lf 738678859104550926) (lf 16174948553) (lf 16174948553)) (node (lf 1684415537923153974) (lf 135250937036836) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 1252047977422454807) (lf 1080949679992627228) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 16845873339) (lf 7600896314765679738910) (lf 16845873339) (lf 16845873339)) (node (lf 1558312547588472923) (lf 891802896977936420) (lf 1558312547588472923) (lf 1558312547588472923)) (lf 1153060609606779068)) (node (node (lf 34636696870927) (lf 963883575726948419) (lf 34636696870927) (lf 34636696870927)) (node (lf 2105505) (lf 9372080992216517935150) (lf 2105505) (lf 2105505)) (node (lf 2105567) (lf 7305793433487435923464) (lf 2105567) (lf 2105567)) (lf 3375385)) (node (node (lf 92919941079177) (lf 7379409281792660979736) (lf 92919941079177) (lf 92919941079177)) (node (lf 128107132035269) (lf 9372081006510169096264) (lf 128107132035269) (lf 128107132035269)) (node (lf 62129722712141) (lf 747687700647411732) (lf 62129722712141) (lf 62129722712141)) (lf 3424585))))) (node (node (node (node (node (lf 1106053) (lf 3391821) (lf 1106053) (lf 1106053)) (node (lf 128105521160359) (lf 9297870665461944008728) (lf 128105521160359) (lf 128105521160359)) (node (lf 128107132035209) (lf 9372081013107238862932) (lf 128107132035209) (lf 128107132035209)) (node (lf 68727060930605) (lf 1044926379994693652) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 774704907479523460) (lf 3219847) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 11879653521) (lf 7527082315773431414812) (lf 11879653521) (lf 11879653521)) (node (lf 14430150803) (lf 1157532865903755278) (lf 14430150803) (lf 14430150803)) (node (lf 136905775538359) (lf 8707745999584586399782) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 31337759301653) (lf 810734798842003486) (lf 31337759301653) (lf 31337759301653)) (node (lf 4094124085) (lf 9150422816960100646942) (lf 4094124085) (lf 4094124085)) (node (lf 16846151899) (lf 1107975679092113444) (lf 16846151899) (lf 16846151899)) (lf 14093889002893577470046)) (node (node (lf 52231030431767) (lf 1135023662652096579) (lf 52231030431767) (lf 52231030431767)) (node (lf 1459208065542299714) (lf 8043600170231632674868) (lf 1459208065542299714) (lf 1459208065542299714)) (node (lf 1810593) (lf 127552476479496) (lf 1810593) (lf 1810593)) (lf 3522841))) (node (node (node (lf 891803995215036551) (lf 3539287) (lf 891803995215036551) (lf 891803995215036551)) (node (lf 1417261) (lf 7600878297068635340824) (lf 1417261) (lf 1417261)) (node (lf 130306155323589) (lf 725156514947497992) (lf 130306155323589) (lf 130306155323589)) (node (lf 1135039063399170220) (lf 891797393312530454) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 9961593097067841052682) (lf 684626312694005776) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 12349513892) (lf 9297996768450533867548) (lf 12349513892) (lf 12349513892)) (node (lf 6241820693) (lf 91270269943828) (lf 6241820693) (lf 6241820693)) (node (lf 8121147449) (lf 135253084520516) (lf 8121147449) (lf 8121147449))) (node (node (lf 17044376608779) (lf 927833887450095656) (lf 17044376608779) (lf 17044376608779)) (node (lf 16980091053) (lf 9298275992726942973982) (lf 16980091053) (lf 16980091053)) (node (lf 14832853197) (lf 1044942876494856260) (lf 14832853197) (lf 14832853197)) (lf 2105585)) (node (node (lf 1319065) (lf 7600743184681767469072) (lf 1319065) (lf 1319065)) (node (lf 1026937276964839556) (lf 9298276004821570879540) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 15906676933) (lf 1125976880844029964) (lf 15906676933) (lf 15906676933)) (lf 3260709))) (node (node (node (lf 110510650499205) (lf 3309923) (lf 110510650499205) (lf 110510650499205)) (node (lf 1433647) (lf 9298275989428408090648) (lf 1433647) (lf 1433647)) (node (lf 1504246261309030414) (lf 1157554855733985288) (lf 1504246261309030414) (lf 1504246261309030414)) (node (lf 13577380161131920359472) (lf 16778215446) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 82209907356971112272592904) (lf 711652308504789016) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 1107989974287311014) (lf 6862945487022662680606) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 135804250415303) (lf 141298250317846) (lf 135804250415303) (lf 135804250415303)) (lf 68727731871803)) (node (node (lf 120409073885339) (lf 1135002771931029550) (lf 120409073885339) (lf 120409073885339)) (node (lf 17114325175) (lf 7896026211044618059816) (lf 17114325175) (lf 17114325175)) (node (lf 6376054815) (lf 16510099574) (lf 6376054815) (lf 6376054815)) (lf 3547567)) (node (node (lf 1026919682362613892) (lf 6715371526736136437776) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 1035945575865450695) (lf 9150548930943806783542) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 66528037642281) (lf 693632409685622798) (lf 66528037642281) (lf 66528037642281)) (lf 3457327))) (node (node (node (lf 42333143932939) (lf 3539313) (lf 42333143932939) (lf 42333143932939)) (node (lf 3288719401) (lf 9297870667660967264284) (lf 3288719401) (lf 3288719401)) (node (lf 5436448785) (lf 17248124940) (lf 5436448785) (lf 5436448785)) (node (lf 8389304373) (lf 135250265948186) (lf 8389304373) (lf 8389304373))) (node (node (lf 46732801155093) (lf 711654507528044572) (lf 46732801155093) (lf 46732801155093)) (node (lf 16711622837) (lf 7379517371482252951582) (lf 16711622837) (lf 16711622837)) (node (lf 16711885015) (lf 882794047985975322) (lf 16711885015) (lf 16711885015)) (lf 1135045111048782010)) (node (node (lf 85837127663781805736280076) (lf 1116992771199623222) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1564833) (lf 9150539918246993887276) (lf 1564833) (lf 1564833)) (node (lf 778329) (lf 738665108095533064) (lf 778329) (lf 778329)) (lf 3178773)) (node (node (lf 1035927981531652230) (lf 6198808653873847435288) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 99135754527527676485877768) (lf 9150566947541339553850) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 132506789159081) (lf 129751902421006) (lf 132506789159081) (lf 132506789159081)) (lf 3547567)))) (node (node (node (node (lf 9463472261) (lf 3539277) (lf 9463472261) (lf 9463472261)) (node (lf 128105521160329) (lf 7527028270378879615000) (lf 128105521160329) (lf 128105521160329)) (node (lf 8560226109437932765320) (lf 9298276025712291807322) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 13429788191944845393964) (lf 13153894420) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 918828892453707908) (lf 3375485) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 20535754804) (lf 7896026204447548293148) (lf 20535754804) (lf 20535754804)) (node (lf 16309248215) (lf 10805690382) (lf 16309248215) (lf 16309248215)) (node (lf 136905775440055) (lf 8560181054193896308774) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 48929945329673) (lf 927828389891956766) (lf 48929945329673) (lf 48929945329673)) (node (lf 4094074925) (lf 8043681222930297585694) (lf 4094074925) (lf 4094074925)) (node (lf 1810525) (lf 17248337958) (lf 1810525) (lf 1810525)) (lf 17114816759)) (node (node (lf 855771900802187406) (lf 1117012562409111619) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 125907840344261) (lf 7822320306140008218676) (lf 125907840344261) (lf 125907840344261)) (node (lf 2105553) (lf 6051171644292049518604) (lf 2105553) (lf 2105553)) (lf 3293467))) (node (node (node (lf 40134926016521) (lf 3490139) (lf 40134926016521) (lf 40134926016521)) (node (lf 90673421238059478307602444) (lf 9371765728147973521432) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 121509793800333) (lf 88519813005320) (lf 121509793800333) (lf 121509793800333)) (node (lf 16174932143) (lf 882795691481792534) (lf 16174932143) (lf 16174932143))) (node (node (lf 113811198828687) (lf 774698305241579536) (lf 113811198828687) (lf 113811198828687)) (node (lf 3691307031) (lf 8043708243428550230044) (lf 3691307031) (lf 3691307031)) (node (lf 14832804037) (lf 107760797122580) (lf 14832804037) (lf 14832804037)) (node (lf 136905775456441) (lf 129755660517446) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 50029725442059) (lf 1116985074618228776) (lf 50029725442059) (lf 50029725442059)) (node (lf 4228341791) (lf 6715425583125804515368) (lf 4228341791) (lf 4228341791)) (node (lf 16980353237) (lf 13288128545) (lf 16980353237) (lf 16980353237)) (lf 3219847)) (node (node (lf 1315079681447624741) (lf 6198808649475800924176) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 12027664488512367419458) (lf 7896107283534492270646) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 1908967) (lf 90169349013516) (lf 1908967) (lf 1908967)) (lf 3211559))) (node (node (node (lf 110512261243017) (lf 3260777) (lf 110512261243017) (lf 110512261243017)) (node (lf 11879702671) (lf 6420178592157042720796) (lf 11879702671) (lf 11879702671)) (node (lf 14966972615) (lf 1157503178955145228) (lf 14966972615) (lf 14966972615)) (node (lf 16175177905) (lf 90170288537626) (lf 16175177905) (lf 16175177905))) (node (node (lf 79724190736521) (lf 819738699561877528) (lf 79724190736521) (lf 79724190736521)) (node (lf 3825639465) (lf 6862963501421172195358) (lf 3825639465) (lf 3825639465)) (node (lf 1108007568621101254) (lf 1318934) (lf 1108007568621101254) (lf 1108007568621101254)) (lf 13946306041455445884986)) (node (node (lf 981871590655615122) (lf 918833285130903604) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 516157) (lf 8043618178033072422952) (lf 516157) (lf 516157)) (node (lf 14967070935) (lf 1062977066213671016) (lf 14967070935) (lf 14967070935)) (lf 3326217)) (node (node (lf 1324087980348211239) (lf 7379508356586416799760) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 1035945575865442438) (lf 9298276005921082507318) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 1621361844068098088) (lf 9529622542) (lf 1621361844068098088) (lf 1621361844068098088)) (lf 3227955))) (node (node (node (lf 42334217805837) (lf 3342709) (lf 42334217805837) (lf 42334217805837)) (node (lf 3288702993) (lf 6862945485923151052828) (lf 3288702993) (lf 3288702993)) (node (lf 14027448525) (lf 1107974028415385612) (lf 14027448525) (lf 14027448525)) (node (lf 204517484953652) (lf 107763145932836) (lf 204517484953652) (lf 204517484953652))) (node (node (lf 1243039680132481045) (lf 819740898585133084) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 9150418326558640242840) (lf 8043600158137004769310) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 14564368537) (lf 10335821850) (lf 14564368537) (lf 14564368537)) (lf 8389615709)) (node (node (lf 990879889489084556) (lf 1116994970222878778) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1548449) (lf 9298239971626505338924) (lf 1548449) (lf 1548449)) (node (lf 729169) (lf 1044909887320129544) (lf 729169) (lf 729169)) (lf 3326229)) (node (node (lf 26940786663433) (lf 7895909108658213191704) (lf 26940786663433) (lf 26940786663433)) (node (lf 128106595147973) (lf 9298276008120105762874) (lf 128106595147973) (lf 128106595147973)) (node (lf 8855486620552901755048) (lf 180244) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3293509)))) (node (node (node (node (lf 13221601413) (lf 3490127) (lf 13221601413) (lf 13221601413)) (node (lf 8560118005452542083208) (lf 7379481339386699038744) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1679437) (lf 9372063014101892137072) (lf 1679437) (lf 1679437)) (node (lf 139104396091565) (lf 13288128532) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 25839664226315) (lf 3473789) (lf 25839664226315) (lf 25839664226315)) (node (lf 3557072917) (lf 7379535384781250838556) (lf 3557072917) (lf 3557072917)) (node (lf 133055538446548) (lf 1157552657113350158) (lf 133055538446548) (lf 133055538446548)) (node (lf 140204310192311) (lf 127554489745446) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 84628054252200188107194376) (lf 1080950779504255006) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 8389107741) (lf 8043735266125826129950) (lf 8389107741) (lf 8389107741)) (node (lf 6241869853) (lf 1107976778603741222) (lf 6241869853) (lf 6241869853)) (lf 2105473)) (node (node (lf 999903581619609742) (lf 1135043453861691459) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 125907571875973) (lf 8043735278220454035508) (lf 125907571875973) (lf 125907571875973)) (node (lf 23757406274) (lf 747674506507747340) (lf 23757406274) (lf 23757406274)) (lf 3473693))) (node (node (node (lf 1188989886728896521) (lf 3440993) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 12684992677) (lf 7896107267041817853976) (lf 12684992677) (lf 12684992677)) (node (lf 990906280989720716) (lf 747686057956655112) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 17114456239) (lf 11140382742) (lf 17114456239) (lf 17114456239))) (node (node (lf 927837191354318991) (lf 918813493921603600) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 65424633159703) (lf 9150566931048665137180) (lf 65424633159703) (lf 65424633159703)) (node (lf 65427317907479) (lf 2105364) (lf 65427317907479) (lf 65427317907479)) (node (lf 1153058410315055288) (lf 135255500439656) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 50031738740763) (lf 1116987273641484332) (lf 50031738740763) (lf 50031738740763)) (node (lf 8523341871) (lf 7822230227550390878248) (lf 8523341871) (lf 8523341871)) (node (lf 16980353181) (lf 1044943976006484038) (lf 16980353181) (lf 16980353181)) (lf 3293443)) (node (node (lf 99517413531813) (lf 8043483056850111528976) (lf 99517413531813) (lf 99517413531813)) (node (lf 118211393167559) (lf 9150503894947532996662) (lf 118211393167559) (lf 118211393167559)) (node (lf 2023655) (lf 9076545758776975998988) (lf 2023655) (lf 2023655)) (lf 3424553))) (node (node (node (lf 7379454317793297612932) (lf 3244397) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 11745419407) (lf 7379409283991684235292) (lf 11745419407) (lf 11745419407)) (node (lf 999913480378695822) (lf 725164211797442572) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 132507057856721) (lf 7305793443383040573466) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 6493974569610265067656) (lf 927825091357073432) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 8120639529) (lf 6715425577628246376478) (lf 8120639529) (lf 8120639529)) (node (lf 5973385289) (lf 129753177489430) (lf 5973385289) (lf 5973385289)) (lf 140204713140443)) (node (node (lf 1286173) (lf 1080962874132160564) (lf 1286173) (lf 1286173)) (node (lf 499769) (lf 9298275998224501112872) (lf 499769) (lf 499769)) (node (lf 14967038159) (lf 1126029660020228204) (lf 14967038159) (lf 14967038159)) (lf 3211535)) (node (node (lf 100617059377319) (lf 9371765723749927010320) (lf 100617059377319) (lf 100617059377319)) (node (lf 40136939708425) (lf 9150485882748046737466) (lf 40136939708425) (lf 40136939708425)) (node (lf 128108608430249) (lf 90169483231246) (lf 128108608430249) (lf 128108608430249)) (lf 3359031))) (node (node (node (lf 9887797121271134789642) (lf 3277175) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 7583703057) (lf 6862963500321660567580) (lf 7583703057) (lf 7583703057)) (node (lf 14027432137) (lf 88520215674894) (lf 14027432137) (lf 14027432137)) (node (lf 66528440148023) (lf 108862657576996) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 47832447000599) (lf 927827290380328988) (lf 47832447000599) (lf 47832447000599)) (node (lf 67624193450011) (lf 9371765731446508404766) (lf 67624193450011) (lf 67624193450011)) (node (lf 1794139) (lf 1157560354500165658) (lf 1794139) (lf 1794139)) (lf 114852675792889672121417788)) (node (node (lf 17044242358287) (lf 1135017065582231619) (lf 17044242358287) (lf 17044242358287)) (node (lf 2105529) (lf 8043618181331607306286) (lf 2105529) (lf 2105529)) (node (lf 1827037) (lf 7231862342004387381256) (lf 1827037) (lf 1827037)) (lf 3277079)) (node (node (lf 89464347826477860678565896) (lf 6641539518842936737816) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 128107668906183) (lf 9371927884122838220872) (lf 128107668906183) (lf 128107668906183)) (node (lf 8255283307) (lf 891797393312530452) (lf 8255283307) (lf 8255283307)) (lf 3260743)))) (node (node (node (node (lf 13355786375) (lf 3473749) (lf 13355786375) (lf 13355786375)) (node (lf 12483674284) (lf 7822230218754297856024) (lf 12483674284) (lf 12483674284)) (node (lf 12249124504285802504260) (lf 88520082333708) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 139104127393965) (lf 16509747220) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 25840603750411) (lf 3383707) (lf 25840603750411) (lf 25840603750411)) (node (lf 3557072917) (lf 7896044218846057807900) (lf 3557072917) (lf 3557072917)) (node (lf 133055538446482) (lf 1125988427059118094) (lf 133055538446482) (lf 133055538446482)) (node (lf 9372058511608756486326) (lf 108864805060676) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 118759605141657) (lf 783718698635870248) (lf 118759605141657) (lf 118759605141657)) (node (lf 16980091067) (lf 8855419026968287068190) (lf 16980091067) (lf 16980091067)) (node (lf 8389369933) (lf 13153894433) (lf 8389369933) (lf 8389369933)) (lf 1056881)) (node (node (lf 270361) (lf 6420151563962208682000) (lf 270361) (lf 270361)) (node (lf 1026937276964864197) (lf 9150566944242804670516) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 16242229476) (lf 747674506507763724) (lf 16242229476) (lf 16242229476)) (lf 3490079))) (node (node (node (lf 110510650499207) (lf 3539297) (lf 110510650499207) (lf 110510650499207)) (node (lf 15906349229) (lf 8043735262827291246616) (lf 15906349229) (lf 15906349229)) (node (lf 8707854109071898083468) (lf 17248092168) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 139654084542638) (lf 1062958370958917654) (lf 139654084542638) (lf 139654084542638))) (node (node (lf 26939175854089) (lf 1116971880478695440) (lf 26939175854089) (lf 26939175854089)) (node (lf 104465954168998) (lf 9298275991627431346204) (lf 104465954168998) (lf 104465954168998)) (node (lf 12618104422856315822102) (lf 135250735710228) (lf 12618104422856315822102) (lf 12618104422856315822102)) (node (lf 69827377979499) (lf 137455463252086) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 10404369013426366930954) (lf 954858784151855150) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 12819325087) (lf 9150395800859894513704) (lf 12819325087) (lf 12819325087)) (node (lf 8523604059) (lf 15570575464) (lf 8523604059) (lf 8523604059)) (lf 3416479)) (node (node (lf 125905692565637) (lf 7379409277394614468624) (lf 125905692565637) (lf 125905692565637)) (node (lf 118210990497927) (lf 9150512902146787754038) (lf 118210990497927) (lf 118210990497927)) (node (lf 16577781927) (lf 127552744914956) (lf 16577781927) (lf 16577781927)) (lf 3391789))) (node (node (node (lf 1812045835) (lf 3441009) (lf 1812045835) (lf 1812045835)) (node (lf 1433743) (lf 7895918118056491204636) (lf 1433743) (lf 1433743)) (node (lf 7583965263) (lf 882794047046451212) (lf 7583965263) (lf 7583965263)) (node (lf 2056435) (lf 108861986488346) (lf 2056435) (lf 2056435))) (node (node (lf 7674638256168252833928) (lf 1080947480969371672) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12416639129) (lf 7896017198347805163550) (lf 12416639129) (lf 12416639129)) (node (lf 8120901657) (lf 137449758998550) (lf 8120901657) (lf 8120901657)) (lf 140204578660539)) (node (node (lf 33537051025421) (lf 900819985864613942) (lf 33537051025421) (lf 33537051025421)) (node (lf 96718788214909369626001440) (lf 9297969755648862617644) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14966972575) (lf 7231754255613330292744) (lf 14966972575) (lf 14966972575)) (lf 3440913)) (node (node (lf 819750800968704134) (lf 9150512881256066826256) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 57729259970569) (lf 8043708259921224646714) (lf 57729259970569) (lf 57729259970569)) (node (lf 136904835899593) (lf 8707745986390446866446) (lf 136904835899593) (lf 136904835899593)) (lf 3440961))) (node (node (node (lf 112711552868493) (lf 3449251) (lf 112711552868493) (lf 112711552868493)) (node (lf 16174686383) (lf 7379481341585722294300) (lf 16174686383) (lf 16174686383)) (node (lf 14027399313) (lf 1157515273717448718) (lf 14027399313) (lf 14027399313)) (node (lf 1684412239320891446) (lf 137449960325156) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 1252047979033067543) (lf 1116978477548462108) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 12819325083) (lf 7822257243650597011486) (lf 12819325083) (lf 12819325083)) (node (lf 1558297154291458074) (lf 11007172644) (lf 1558297154291458074) (lf 1558297154291458074)) (lf 9445872513899808129212)) (node (node (lf 52228882915343) (lf 1117005965339246659) (lf 52228882915343) (lf 52228882915343)) (node (lf 9445588753034933305504) (lf 7379517383576880857140) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1826977) (lf 107761266884616) (lf 1826977) (lf 1826977)) (lf 3408153)) (node (node (lf 128104447402149) (lf 7600770210677578252312) (lf 128104447402149) (lf 128104447402149)) (node (lf 114912455598217) (lf 9372062994310682837068) (lf 114912455598217) (lf 114912455598217)) (node (lf 68726792478797) (lf 891802890870751252) (lf 68726792478797) (lf 68726792478797)) (lf 3457353))))) (node (node (node (node (node (lf 1204357) (lf 3440973) (lf 1204357) (lf 1204357)) (node (lf 128104447402121) (lf 6641584554839210524696) (lf 128104447402121) (lf 128104447402121)) (node (lf 128107668906121) (lf 9372081014206750490710) (lf 128107668906121) (lf 128107668906121)) (node (lf 62129722466349) (lf 1062940778772611092) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 918820095555379332) (lf 3244411) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 16174686377) (lf 8043591149838238384156) (lf 16174686377) (lf 16174686377)) (node (lf 16309248213) (lf 891801246435426318) (lf 16309248213) (lf 16309248213)) (node (lf 140204444672231) (lf 9076680881059448520742) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 48929945346069) (lf 819741998096760862) (lf 48929945346069) (lf 48929945346069)) (node (lf 4094124077) (lf 9297996769550045495326) (lf 4094124077) (lf 4094124077)) (node (lf 14967070875) (lf 882796797234806822) (lf 14967070875) (lf 14967070875)) (lf 115457138711704186634616894)) (node (node (lf 86441664369572614550798350) (lf 981902372551442499) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1459212463588810818) (lf 9297978767246163886132) (lf 1459212463588810818) (lf 1459212463588810818)) (node (lf 1777873) (lf 129751499767816) (lf 1777873) (lf 1777873)) (lf 3195163))) (node (node (node (lf 1122313) (lf 3211609) (lf 1122313) (lf 1122313)) (node (lf 59927477723173) (lf 7896026202248525037592) (lf 59927477723173) (lf 59927477723173)) (node (lf 114912724033677) (lf 1157502079175065608) (lf 114912724033677) (lf 114912724033677)) (node (lf 1135037413527748780) (lf 10334978070) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 9961593105864873598986) (lf 702640711203520528) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 12617949348) (lf 9371783744745506291740) (lf 12617949348) (lf 12617949348)) (node (lf 5704818709) (lf 141298384551956) (lf 5704818709) (lf 5704818709)) (node (lf 8121032793) (lf 137452107808836) (lf 8121032793) (lf 8121032793))) (node (node (lf 32437673631771) (lf 954855485616971816) (lf 32437673631771) (lf 32437673631771)) (node (lf 16980091037) (lf 9372080983420424912926) (lf 16980091037) (lf 16980091037)) (node (lf 16980353243) (lf 1157554859760517188) (lf 16980353243) (lf 16980353243)) (lf 3162371)) (node (node (lf 1319057) (lf 7822104113566684741648) (lf 1319057) (lf 1319057)) (node (lf 1630279) (lf 9372080995515052818484) (lf 1630279) (lf 1630279)) (node (lf 15906676901) (lf 7231817308207136849932) (lf 15906676901) (lf 15906676901)) (lf 3309861))) (node (node (node (lf 110512261111941) (lf 3342691) (lf 110512261111941) (lf 110512261111941)) (node (lf 1360121175547961358) (lf 9372080980121890029592) (lf 1360121175547961358) (lf 1360121175547961358)) (node (lf 12322848423588720590862) (lf 1107974028146950152) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 111225898279994892218925104) (lf 1108013059601661974) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 82209907429036952849072140) (lf 756688304778575896) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 135252682399910) (lf 7379454321087469649950) (lf 135252682399910) (lf 135252682399910)) (node (lf 14967038151) (lf 91270269943830) (lf 14967038151) (lf 14967038151)) (lf 69827243630651)) (node (node (lf 102815008776339) (lf 819754092724666420) (lf 102815008776339) (lf 102815008776339)) (node (lf 12819226783) (lf 8855256902879259574312) (lf 12819226783) (lf 12819226783)) (node (lf 8523604047) (lf 17248993398) (lf 8523604047) (lf 8523604047)) (lf 3178761)) (node (node (lf 1026919682631049348) (lf 7379454313390888255504) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 963883583378350214) (lf 9298140897932261146678) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 62129453998121) (lf 738668406630416398) (lf 62129453998121) (lf 62129453998121)) (lf 3506479))) (node (node (node (lf 24740957921293) (lf 3178869) (lf 24740957921293) (lf 24740957921293)) (node (lf 3288719377) (lf 9371657643955939688476) (lf 3288719377) (lf 3288719377)) (node (lf 7583965257) (lf 1044923633632083980) (lf 7583965257) (lf 7583965257)) (node (lf 204517485248596) (lf 137449289236506) (lf 204517485248596) (lf 204517485248596))) (node (node (lf 46732801187861) (lf 774704902311346204) (lf 46732801187861) (lf 46732801187861)) (node (lf 12416524441) (lf 7527091324072197799966) (lf 12416524441) (lf 12416524441)) (node (lf 14564384921) (lf 891801247240732698) (lf 14564384921) (lf 14564384921)) (lf 1144052310303523002)) (node (node (lf 85837127663781805736230924) (lf 1135007169977540662) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 2105535) (lf 9298113870836938735660) (lf 2105535) (lf 2105535)) (node (lf 778321) (lf 747672307484491784) (lf 778321) (lf 778321)) (lf 3195157)) (node (node (lf 1384489) (lf 6715317487938654404632) (lf 1384489) (lf 1384489)) (node (lf 99135754527527676485861384) (lf 9298140900131284402234) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 136904835670185) (lf 135249460641806) (lf 136904835670185) (lf 136904835670185)) (lf 3178821)))) (node (node (node (node (lf 11074084997) (lf 3359055) (lf 11074084997) (lf 11074084997)) (node (lf 6789194545579406164104) (lf 7895963151853741735960) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 8560262138234951729288) (lf 9372063002007264231514) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 139104396091621) (lf 1044942872669356052) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 7527046286980976582788) (lf 3391869) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 20535787572) (lf 8043600157037493141532) (lf 20535787572) (lf 20535787572)) (node (lf 14698602643) (lf 9530515470) (lf 14698602643) (lf 14698602643)) (node (lf 136905775308983) (lf 8707755006783841157158) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 84626873552489231146975240) (lf 954849988058832926) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 4094074909) (lf 8043699237328807100446) (lf 4094074909) (lf 4094074909)) (node (lf 6241869909) (lf 1044926383820439590) (lf 6241869909) (lf 6241869909)) (lf 17114816703)) (node (node (lf 999887088878043278) (lf 1135026961187029059) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 112713432342661) (lf 8043681235024925491252) (lf 112713432342661) (lf 112713432342661)) (node (lf 1712289) (lf 6124958620587021942796) (lf 1712289) (lf 1712289)) (lf 3375389))) (node (node (node (lf 40134926082057) (lf 3318163) (lf 40134926082057) (lf 40134926082057)) (node (lf 11879686309) (lf 7379535382582227583000) (lf 11879686309) (lf 11879686309)) (node (lf 130305886822541) (lf 141296371138568) (lf 130305886822541) (lf 130305886822541)) (node (lf 17114652879) (lf 891802890870751254) (lf 17114652879) (lf 17114652879))) (node (node (lf 783713206245908614) (lf 783705504496336912) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 7986405415) (lf 8043735265026314502172) (lf 7986405415) (lf 7986405415)) (node (lf 120960776315076) (lf 108862456250388) (lf 120960776315076) (lf 120960776315076)) (node (lf 136904835801273) (lf 135253218738246) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 50031738724379) (lf 1134999473396146216) (lf 50031738724379) (lf 50031738724379)) (node (lf 8523341883) (lf 7379508369780556333096) (lf 8523341883) (lf 8523341883)) (node (lf 14832803997) (lf 13288874054) (lf 14832803997) (lf 14832803997)) (lf 3227907)) (node (node (lf 160531650773029) (lf 6715317483540607893520) (lf 160531650773029) (lf 160531650773029)) (node (lf 1468216364308684866) (lf 8855337975369133785142) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 16577798375) (lf 7231871351402665394188) (lf 16577798375) (lf 16577798375)) (lf 3260711))) (node (node (node (lf 6198790635083801870468) (lf 3309929) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1450159) (lf 6641539521041959993372) (lf 1450159) (lf 1450159)) (node (lf 122609439662223) (lf 88520081440780) (lf 122609439662223) (lf 122609439662223)) (node (lf 16175145169) (lf 7305658335394219212826) (lf 16175145169) (lf 16175145169))) (node (node (lf 97316511015049) (lf 837753098071392280) (lf 97316511015049) (lf 97316511015049)) (node (lf 3825639449) (lf 8043555122140730982430) (lf 3825639449) (lf 3825639449)) (node (lf 5973401673) (lf 2105366) (lf 5973401673) (lf 5973401673)) (lf 13946297033705294348346)) (node (node (lf 981886983952629915) (lf 927840484519862324) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 516153) (lf 9297996775047603634216) (lf 516153) (lf 516153)) (node (lf 14967070927) (lf 1157554862176436328) (lf 14967070927) (lf 14967070927)) (lf 3178765)) (node (node (lf 161631296618535) (lf 7379517363785671557136) (lf 161631296618535) (lf 161631296618535)) (node (lf 1646665) (lf 9372062982216054931510) (lf 1646665) (lf 1646665)) (node (lf 1621357445551554600) (lf 9529638926) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3277107))) (node (node (node (lf 9887652997286160605194) (lf 3162487) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 7583703085) (lf 7379454319987958022172) (lf 7583703085) (lf 7583703085)) (node (lf 14027448521) (lf 1125988426924900364) (lf 14027448521) (lf 14027448521)) (node (lf 2023543) (lf 8560172045895129923620) (lf 2023543) (lf 2023543))) (node (node (lf 1243039680132513813) (lf 837755297094647836) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 1531963) (lf 8855256897381701435422) (lf 1531963) (lf 1531963)) (node (lf 16711885001) (lf 1044923634571608090) (lf 16711885001) (lf 16711885001)) (lf 8389615677)) (node (node (lf 990895282853224602) (lf 954873077803057219) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 2105533) (lf 9372026947921477763116) (lf 2105533) (lf 2105533)) (node (lf 1056857) (lf 9126985736) (lf 1056857) (lf 1056857)) (lf 3162391)) (node (node (lf 57727112241161) (lf 8043483061248158040088) (lf 57727112241161) (lf 57727112241161)) (node (lf 110514274869385) (lf 9372062984415078187066) (lf 110514274869385) (lf 110514274869385)) (node (lf 9150634525732254580904) (lf 127550328324116) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3342661)))) (node (node (node (node (lf 13221798021) (lf 3375445) (lf 13221798021) (lf 13221798021)) (node (lf 8560118009301034123400) (lf 7600842268271616311320) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 59928820162629) (lf 9372081028500401651824) (lf 59928820162629) (lf 59928820162629)) (node (lf 132507057627309) (lf 1044943972181000212) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 25840603766799) (lf 3506557) (lf 25840603766799) (lf 25840603766799)) (node (lf 434213) (lf 7527109337371195686940) (lf 434213) (lf 434213)) (node (lf 119861130461330) (lf 1062938032275816462) (lf 119861130461330) (lf 119861130461330)) (node (lf 9372063017957968363734) (lf 129753513033766) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 119309428007049) (lf 1116979577060089886) (lf 119309428007049) (lf 119309428007049)) (node (lf 12685107381) (lf 8043744273325080887326) (lf 12685107381) (lf 12685107381)) (node (lf 6241820749) (lf 1157560355305472038) (lf 6241820749) (lf 6241820749)) (lf 1056895)) (node (node (lf 1318945) (lf 1144050653250650179) (lf 1318945) (lf 1318945)) (node (lf 125908377247941) (lf 9150539922645040398388) (lf 125908377247941) (lf 125908377247941)) (node (lf 1892581) (lf 891789696731086860) (lf 1892581) (lf 1892581)) (lf 3490077))) (node (node (node (lf 1188989886728962057) (lf 3473761) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 11611185293) (lf 8043681219631762702360) (lf 11611185293) (lf 11611185293)) (node (lf 1062963875027648652) (lf 882794046778015752) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 139654084739278) (lf 13153894422) (lf 139654084739278) (lf 139654084739278))) (node (node (lf 927837191354310790) (lf 927820693310562320) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 93696104730989123407757334) (lf 9298140883638609985564) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 65426780905495) (lf 127554154201108) (lf 65426780905495) (lf 65426780905495)) (node (lf 9445854497302006923448) (lf 137454523727976) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 50031738707979) (lf 1135001672419401772) (lf 50031738707979) (lf 50031738707979)) (node (lf 8523341855) (lf 7896017203845363302440) (lf 8523341855) (lf 8523341855)) (node (lf 1826911) (lf 1157552660871446598) (lf 1826911) (lf 1826911)) (lf 3318163)) (node (node (lf 125905692598437) (lf 6198817656675055681552) (lf 125905692598437) (lf 125905692598437)) (node (lf 127007486189767) (lf 9298077847537477845046) (lf 127007486189767) (lf 127007486189767)) (node (lf 1892551) (lf 7305793435686459179020) (lf 1892551) (lf 1892551)) (lf 3457321))) (node (node (node (lf 7379454317793767399558) (lf 3285391) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 1433767) (lf 7526983236581629083676) (lf 1433767) (lf 1433767)) (node (lf 1712209) (lf 738678858970333196) (lf 1712209) (lf 1712209)) (node (lf 9445818463007429755056) (lf 107762474844186) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 7674566190327676371080) (lf 954846689523949592) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 8120639513) (lf 6862999530218191224862) (lf 8120639513) (lf 8120639513)) (node (lf 5973385241) (lf 141303082745878) (lf 5973385241) (lf 5973385241)) (lf 139105067229371)) (node (node (lf 15944730714125) (lf 1116991671687995444) (lf 15944730714125) (lf 15944730714125)) (node (lf 499761) (lf 9372080988917983051816) (lf 499761) (lf 499761)) (node (lf 17114587351) (lf 1157562559697469558) (lf 17114587351) (lf 17114587351)) (lf 3244303)) (node (node (lf 96218610196615) (lf 8043618164838932889616) (lf 96218610196615) (lf 96218610196615)) (node (lf 57729259986953) (lf 9298059835337991585850) (lf 57729259986953) (lf 57729259986953)) (node (lf 136905372803301) (lf 91268994875406) (lf 136905372803301) (lf 136905372803301)) (lf 3350935))) (node (node (node (lf 95117487743109) (lf 3309943) (lf 95117487743109) (lf 95117487743109)) (node (lf 11879702701) (lf 8043555121041219354652) (lf 11879702701) (lf 11879702701)) (node (lf 16174948557) (lf 141296773808142) (lf 16174948557) (lf 16174948557)) (node (lf 69826975031351) (lf 127554355527716) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 47832447049751) (lf 963856087936163868) (lf 47832447049751) (lf 47832447049751)) (node (lf 8254873627) (lf 7379535385880762466334) (lf 8254873627) (lf 8254873627)) (node (lf 67626206978075) (lf 747687708901818404) (lf 67626206978075) (lf 67626206978075)) (lf 1153060609606910172)) (node (node (lf 34636696870935) (lf 1117004865827602499) (lf 34636696870935) (lf 34636696870935)) (node (lf 1450145) (lf 9297996778346138517550) (lf 1450145) (lf 1450145)) (node (lf 1827033) (lf 90169080578056) (lf 1827033) (lf 1827033)) (lf 3293463)) (node (node (lf 97318121824421) (lf 6715326495137909162008) (lf 97318121824421) (lf 97318121824421)) (node (lf 119310502125705) (lf 9298276015816687157320) (lf 119310502125705) (lf 119310502125705)) (node (lf 1941613) (lf 10334978068) (lf 1941613) (lf 1941613)) (lf 3293511)))) (node (node (node (node (lf 11208351879) (lf 3359063) (lf 11208351879) (lf 11208351879)) (node (lf 1425580) (lf 7896017195049270280216) (lf 1425580) (lf 1425580)) (node (lf 12249052440094493409292) (lf 88520216551438) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 1135039063399366860) (lf 16778215444) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 43432789794827) (lf 3473791) (lf 43432789794827) (lf 43432789794827)) (node (lf 103366442524836) (lf 8043618171436002656284) (lf 103366442524836) (lf 103366442524836)) (node (lf 1744981) (lf 17247158292) (lf 1744981) (lf 1744981)) (node (lf 2039929) (lf 8707755023276515573828) (lf 2039929) (lf 2039929))) (node (node (lf 972878685320454280) (lf 810740296400142376) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 12685058221) (lf 9150566932148176764958) (lf 12685058221) (lf 12685058221)) (node (lf 6241755165) (lf 13154656324) (lf 6241755165) (lf 6241755165)) (lf 2105599)) (node (node (lf 270353) (lf 6715299469142098378768) (lf 270353) (lf 270353)) (node (lf 954875284611965060) (lf 9150666023434607001652) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 15906709733) (lf 891789696731103244) (lf 15906709733) (lf 15906709733)) (lf 3178789))) (node (node (node (lf 92919001325703) (lf 3162467) (lf 92919001325703) (lf 92919001325703)) (node (lf 15906218125) (lf 8855419023669752184856) (lf 15906218125) (lf 15906218125)) (node (lf 1695823) (lf 1044923633363648520) (lf 1695823) (lf 1695823)) (node (lf 139653413453998) (lf 15570108438) (lf 139653413453998) (lf 139653413453998))) (node (node (lf 26939175837705) (lf 1134986279256612880) (lf 26939175837705) (lf 26939175837705)) (node (lf 1107989974287311014) (lf 9372080982320913285148) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 12618104419557713690646) (lf 141303753916436) (lf 12618104419557713690646) (lf 12618104419557713690646)) (lf 69827377979483)) (node (node (lf 10404369013426501148682) (lf 963865983540813870) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 17114325179) (lf 9297969753449839362088) (lf 17114325179) (lf 17114325179)) (node (lf 6376087583) (lf 17248878696) (lf 6376087583) (lf 6376087583)) (lf 3449251)) (node (node (lf 810742502202318980) (lf 7895918111459421437968) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 127008023109831) (lf 8855392018564662329398) (lf 127008023109831) (lf 127008023109831)) (node (lf 15503777959) (lf 129751768203276) (lf 15503777959) (lf 15503777959)) (lf 3457325))) (node (node (node (lf 1812062219) (lf 3457393) (lf 1812062219) (lf 1812062219)) (node (lf 105015105872015) (lf 8043492070646436053020) (lf 105015105872015) (lf 105015105872015)) (node (lf 5436465169) (lf 1157532865769537548) (lf 5436465169) (lf 5436465169)) (node (lf 8389599317) (lf 8560181047596826542106) (lf 8389599317) (lf 8389599317))) (node (node (lf 1269907) (lf 1116976278525206552) (lf 1269907) (lf 1269907)) (node (lf 16711622839) (lf 8043591150937750011934) (lf 16711622839) (lf 16711622839)) (node (lf 103972048106303450790821912) (lf 738678859909857306) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (lf 1144052860663513306)) (node (node (lf 51129237020685) (lf 927841584031490102) (lf 51129237020685) (lf 51129237020685)) (node (lf 1564861) (lf 9150404810258172526636) (lf 1564861) (lf 1564861)) (node (lf 17114587295) (lf 7305541231908302716936) (lf 17114587295) (lf 17114587295)) (lf 3457297)) (node (node (lf 1035927981531660455) (lf 9150548910053085855760) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 99135754527527676485877828) (lf 8043735281518988918842) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 128108474212521) (lf 9076680867865308987406) (lf 128108474212521) (lf 128108474212521)) (lf 3473729))) (node (node (node (lf 95118293049477) (lf 3473785) (lf 95118293049477) (lf 95118293049477)) (node (lf 11879686313) (lf 8043564128240474112028) (lf 11879686313) (lf 11879686313)) (node (lf 16174948497) (lf 747686058359308302) (lf 16174948497) (lf 16174948497)) (node (lf 1684415537855774774) (lf 8707908128071660404772) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 1252047979033116695) (lf 1134992876326379548) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 16845889723) (lf 7896044219945569435678) (lf 16845889723) (lf 16845889723)) (node (lf 12765696389844770185242) (lf 17248321572) (lf 12765696389844770185242) (lf 12765696389844770185242)) (lf 1153060608667254972)) (node (node (lf 52231030431771) (lf 1135020364117164099) (lf 52231030431771) (lf 52231030431771)) (node (lf 565315) (lf 7600878312461798129716) (lf 565315) (lf 565315)) (node (lf 1810649) (lf 8707745983091911983112) (lf 1810649) (lf 1810649)) (lf 3424537)) (node (node (lf 97318121824393) (lf 7822131139562495524888) (lf 97318121824393) (lf 97318121824393)) (node (lf 128107668906181) (lf 9372081008709192351820) (lf 128107668906181) (lf 128107668906181)) (node (lf 68726792478765) (lf 11006148628) (lf 68726792478765) (lf 68726792478765)) (lf 3490121))))))
set_option maxRecDepth 524288 in
private def p34065 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xde41b7843d04860e0c0d481b507ce2d2c400827303ea3efe3a287ba9f6b1c7c66b8a2d0e862ecc013802b1f6a275266bc58906f60dd408e4bc18416070a3a1c743004e162438f872517961c845e88bc11772180c7db837b06ea32ec0908a2d0206335a7d7c38b095d2f0638f85890b063ebc5e087210e3e2f44391865f179d3ec610b8c45804616fc57ac25703c91d0e7db871f0e462f3c3928bcb0e422f441bc83751f7e17042e28b4b0e86311410c860516c206d47d847438e3e1c945e58723179e3efc2e28b4b0e422f4438a8fc1009a012c51689d5033a11ac57a8bb90c063f0c03080cb0ec21d0c43186429f871c7c3928bcb0e422f443018fb718d601a47e34af58e3e1c945e58723179e3efc2e28b4b009627540268a2d1f863f047db858d0b062bd47d7843c9f8f3e8c5494af58e3e1c945e5846b0e462f3c26e819d0e422f4403080cb0eb61d743af873d0e7e1d043c887bd0efe1f7c41b8113030a2a4c0418b610c0a0c4c11541858e421c7c5e887150af60dec1b38521062a15cc0b2835d030a048c0c88af49f7f3eb47df8fbc9f77018403e89d5033e3eea7e2cedb0fe13f0e16a82d7169601345164fc184e609d45a5804b13a93efe7db871f0e4a2f2c3908bd107162ee43018c450806353a7dec5890b0612ba7ddc46b01953ede38f8723179e1c845e885890b063edc2d2865f178312bc5e04fb984ea11ac323488f9122223a7dbc7210e3e1c8c5e78bd106ea0dbc3308b891e2a0aa27dac58d06f60de403e80dc9f671e9c3f6c82f0fd93ec63308b889f5f0e2c7d6c7210e3e2f443918bcf0cbe2f023c2c7450f093eae0da829e997f32fc3508cb89f530e143f3c5950fce3e9e441883e9f4b169c3104fa38b060dec1b781709f430dbc1b387ad06053e7e2da86369f3b16dc1e64f9b806a3e663d5874791061d1a791cf1103a51ece3d98f2307613e5e1568f1e9f2b037c0054f93853a06ca7c7cd431f1e3e4639287210c3d3e3e392871f0b2e18da7c6c71f0ab616427c5c5e30d713e2613f81b5041d29e67c4830b060e29e27c4ca7506262a92268c71b09a214e42b94f8388ea3e0a0a1c14300153e1e0d1816e9f0b15cc383889b10613e060d185291f0127ce04d809913e53e0e1c5840a9f03153c2c84a178a9e285c7b946578e4a11ec32b41d783ae083a62fcc5d18be0df27bfc65905813df63928656942f148c29283a493fb27f404b8a168fb71f6c1ae4f7388de3dcc2c84f7b892e126432e850a9ef3083c10c8f778b6607927b3cf6706b93dd60da82189ee70fac22a4f718772002a7b7c74510793c360ea82bc8ee33c343b84f518e7e21ea0b1cf5102c53db644887bc9033224440c48398e8620e42b94f6986263da27b5c57708a900961dc80249ed31474304822d08461f04405c83b10153d9e3ec889b913a226a3c3c7871ecb22143b84f63842e008c208478990e61e227b0c5a107453d7e2f386b898b309fc18f81b518af316462b837c9ebb19642ce4f5b836a0c7c1504f598b6616727abc59f0b3904660d28118831b06840c64f5589d211d47a9c38b08253d463cb835d0e861f827a7c5310dfd3d360d081a513e13d2e0d2811e9e93068419e818c9e8f16dc2ce4f458b6a16727a1c8730ead3d0638685b50d391c2e38b870a9e7f1c64290835d02ce1f6c79ec8910f213cee38e86451e730d7442f88610fbd221e43988869e6f0fb41e24f35846e021240fc89d103d203e44e880e90a7220c4294f339e22073a420c8410b293cc62da869a9e5f132c34d4f2d8f5e1dd642b87749e57003421e4f298b1a0dec1bc807d01b13c1e32d8f068fef20bc3fb4f279de21eaa792c4b717891cee39d87b29e471cec3fc47ad83921eb432c85b51e0d1cb639683810fe71fcc1d94f0f82ea04fc05387870eab22143aa47ad8f5a1c8438f85990dc20bbc39285970c72091478747ad8e4a1c8438f87ad0c6e18f42cd82450dc20bbc787cf0f1e3d3c8600781c29e3f3c140e94f01855e3c0477a4d3387021c9439185e90bd60f3c0f383af039e1f3e3fb882f0f611cce3e787330e631cc400147ad887e07241b38375057e1c8438f865d0dc20bbc2ce85b70b5a3b043d68d329e3b004400547ad9a8e3bd415787cb0e5a1eb43f981d1075e34fc78dc7250e46171c2e48bc89e330e24394c7e70e521c9e39380029e2f1f9c44187c88f531cec3d44f158e4a1c8478a4ed380063b4c0d9476591061d9209ec05d02ae04f278ac2390c413c4e1f685e89e2316543d6888510813c3e1578ef69e1b22143e54f0b855e3b9e2ca8ee705213c2600a800a9e0f1c8c38f837506ce0af434c4f058f5a1cb43e582909e07055c0774f0183a63bfe76287ca9dfb0a3477dc7cb1df31cb43d681d09def0ab466d4ef5855e0a42421c8430b293bce3e48ef191061e7a777ceed1dce1652776c297051d1d3e441874e9dd70a64774c595051e3b9e4218ee590ae1f3a397c8730e5d3b8e01e80da9dc3033400c80b2980319d46004edf99fe07ac69f4edd8e5e000a76dc8830fcd3b66391871f09961a5a76bc1d31d973b2c3d647378b2a211439ac7370e6a000a76ac0031da71e7c44187269da300640054ecf87663b363f98ecb8e5a1cae39580029d932104763c8850fe53b1644287ac9d871c9438f82570c713b061c08d32973f1c9439185c90b8e2e7a75fc3b50811) (ReplayFast.packedGroup 6 0x16b42f5859f087a090c5ff806b16e5331601f885f080615b464f8ba30e2a218c3224079807e217c2018c9f004e1c8438f872318320dec2c6837901b2012c024806116ae291c16a819d09ba33147de8c0519762dcc03c8abf01c6308408a830f0f062e9c41d87bd0f7206a40fa4cbb8e3e1c845ff8ba30e4a089430386251a4e31f465d4cc58e421c7c3918c1909ba01842c4858300fa01ec5b98abf06223fa4610c0e30a361e422b6c0270e421c7c3918c1917460dec2c685890b060de42b6856b08d6118c4f08bff01b2012c024807d00f601845ab8a4716e62afc16a83110f22038c7f4485f807e327c5d187210e3e1c542c6857b10be191422e84551805217e01f8c9f004e1c8438f872318320dd41b7885f10ca21843f287bb1842291c0268b5705aa07d40d48c4199720aa414e8ba698431e0443f8c211a6e1c8438f872318321c542c4857b05ae13743548c410225327e5d187210e3e09cc13a8b570096278263ec7210e3e16242c18383094e3fa2516c5e90b421ff243dc20b0ffb1c8438f8723183216242c1837506de0aa425781d7974e198c602403f8e421c7c5fd802706f615ec1b38195164e335c52381d7192a00fc66941d78e3e1c8466b8a4717f6009c39287230be2082c3fe87210e3e0dd41b782a903ae2e9a3fec71f0e42335c523857b06ce0dec0ca8b2717f6009c662803f18f9075e390871f0af60d9c1bd8195164e0a7464f8c73007f060c3fe40398e421c7c3918c1917461c541bd85890af60d9c5168bfb08ce170c26c81d7004e00740ca8b271fca325469b8cd303061ff45238039007e27845ab827505aa191442f886110fe310435447fd83321c8438f8723183213645d185c308ce1c542c485830af60b5c0798c07099a19bc354887b10fe220443e8861107620d43fe87830ae60f9c08a84a507063fa62578c049fcb1c8438f857b06ce0dec0eb8195164e066400e802717461c8c60c8a2d17f6170c23387250e2a3fa42f889e1007e09d452386450e421c7c3918c1905ae13645d185c308ce1c542c4857b10be218c430883b10fe1e043ff86a902260f94620c66f096e3f920ebcba30e421c7c3918c19145a2fec2e1837b0b1a16241bc837501b6278408f8a4700563104392872303ae17c2516c58d0af628b41dc84549f8716b431b4a2d8e421c7c6018fed1dc627841bd85890af60dd41b3811f032a291c5938099185600a45ab8a2d0baa3f0a7f6cba308ba1c7c3908ee313c209d40cf872318321c541bd857b06ce009c021819516ae2c9c2e280990c8a03244318feb90761d82771c37b0b1a0de47714fe98e4a1c8c1bd858d06f2036c01e803b0be13f9e13a846b018d3f962668c069fc712140054fe18e461c7c2d7869695731c8438f837506ce2ae25c4cb8916ad3f7e006800a9fbb0b5416b8b57009a291a55cc2c115722f427edc5af0b392ff62ea859c96df2ff45fd4b4b8e4a1c845b78b4a9fb32e8c390871f0c0a019c55f4bcf80220fbc1d04ab98e421c7c5e78ab9180d1e5e41d87969faf16c42094fd18e4a1c8c2d885ea97d30fbc02a4ab981ea336a553c36f06ce0c0a533cbe915722a9c09a8a6697d33f44584812917d13f561c5843c9e733ce43234fd387de014a7e8c12f024e2c8a635c5b70c6d2dbe3128b6f18d53f3e2d483a29f9b067429080e11f5933d667886a119e91ede43087b68f2306743c847dd86ba044c3ee877f90fa1dfa60bc58d06f60de405480da982b1f741ae4ba386ea0dbc15187250e3e2e8c390871f0e4a305c391866118293f2e2d085e89f930a8c0e34fc78e4a1c7c2db863883af1c94391871f06f20dd42d685e90b46075c31c4fc38e4a3f0638f86369f77067408a80cb1f6f1dfc43e875c8fab22743ea4fb591023ece41d878297fb171c5fe4fad862a059a5c4c5c517113d8e3cd88309def15cc764c77f10fa20d23a0c7410ebd1e6e44e879a8f2304543c881669a9f19fc68bc7cb10e322144384bcb85ee3b9a5b7c7250e421c7c5b78bcb182d2ff60168c40979f1c8c390871f183219d46034bcb8c0e2dca5b7c7250e3e2dba5dccef71a2d2dbe301860916dd2ece20183a097273ecc0d847458e8a1d8a5c4c02918810eae1d58b619d9216525a5c71f0e462ff43908bff06ea0dbc33082a3172528b62c6858906f20dd40218f6293ab1f9c1c4483f907e16523c8c79111221df242ec74110bd1ef61ba836f055117ce00682428be317cc2cb85f08e8721fc39fc8610ff91cf61bc83750422085c137c00f1da1061639287230e421c7c38a85890b062f445e58bcf0e862ecc23384d90b863eb40c28b6104de1814323885d0e7e1fec39e875b8eb60f9a39ec73d00c21c7c66b8a2d0e862ecc2c6837b06f2009c01580dd13a91cf638f872517961d0c5d984670e462f3c2e1872117a206145b086050e2a09bc323885b0e7a1ef43308b8906260dd41b7822d152706a415441858e3e1c945e58723179e1d0c5d985c31f6e1c845e8837506de19845c481851772180c6a782a90e4a1c8c0dd81b50be51d6e1c184ae830b1c7c3918bcf19ae28b416b819d0e862ecc26c87251796119c7da8b4b00c2020c03e8a9313aa09d47dd875b0eba1d7c39e873f0e821e443bf87df106e06140894b4b9f6a1c7c3918bcf0e422f443308b8919ae28b416b872517961d0c5d985c309b2119c7db858d0b06)) (q (ReplayFast.packedGroup 6 0x1cbc3ab40598b061624257837506de0aa43918cb51a7e351c6918cff053a129c3508b9680af0164002805696af066c07182d302292d2e015826d00ce3eea593c32302e1103e23f828901b510362068587081d2afe19386fc957311b422a4a4788ea14942c846458e3a1912516c47d01b12786134864290f714b437d485f8e420b9435a4171834605c2400c3150de91ff632c8fda8f7700442d08bb28f670b7408f47838b4a0e823b1c5a507491d862ba857908711346271855508de1642245c5731ec606220c0c19b0622019c0b3412185ae13742b98ec90221047e273811c80731c8438f85890072160c2578180807300e4390871f0e4630641bd858d0b12160c1bc837506de004400a801702e203741548121157e27845d38a4701c230bc331802b180a0e4c5fd40398e421c7c1ba836f0916002c15187fd007101e63d981d080731c7c390837b06ea00e42c48019023e291c00f80790ada17043918c190af60d9c15e8bd109a203d460384cd0b5e3c1a268c4dd05ae067438a811119921e0c157883b11021aa2245c0790e421c7c3918c1906f616241ba836f09a2100c0908a470ec2122c2428fe11571134603c85a10e421c7c392872306f616241ba83a30bd216bc2428ab9023a291a03cc71f0e4201e40c0cc050e46060460c407990be01e401c80910e421c7c3918c19174616342c485c30b8a2fec5ab841107160e4c021804b004e327c5ff800b13c2118c0cf80c90ec61f9441e84850912301c608851109a11d7e1cf83a30b4a10e203ccba30e421c7c3918c1900f22fec2e180390042200400b85a90016037c5d187210e3e1c8c60c8bfb0b8600e4010837506de0d9c3af8fa1060634442df82550b3a3dfc0f2475f99e200e4390871f17e20bdc6a987ad1a2205be12a822280f300e401083ef0f76005c00580df0e421c7c1bd85890b060dd41b781210ebe05bc1518079148d217e390871f06ea0dbc65c82a30ffb0a645d347bb8e421c7c3918c1917460de41ba821916ae1714400456d8e4a1c8c2d8803f87da3f2a01cc039007e15b43dd83ed0ff91eee2b68039007e1c8438f872318322e8c2c4858306f20dd41b782a910022e9c2e28b5704320fbc02687bb095e291c0728c048adb00e4390871f0e4630645d18bfb0b8615b4400cd030e421c7c1ba836f188115b6391803f00721c942d88a2c83af169c78a408f85aa07d201cc03f0e421c7c1bd858d06f20dd41b7803913c2036c06c800f0ada075c2d483a100fa3f2201cc03f011e15b41bd808f001e02e401c858906ea0474028456d87de075e390871f0e4630642c48583095e30140c0c37506de15b2047c03f0e421c7c3918c190b12160c1ba836f0302018400981d717f6023c3af83ed095e1d86602856d8cc615b23afc7210e3e1c8c60c8cbf02c316ec32d8ed8811f1c8438f806103ae2fec1bd83750b12048452380b9007e00e43918c191746160c0b08abf01c6301425783ed011e2e220ebc71f0e420dec1ba85890242291c3918c19174600ac3af8c7d185d060638f872106f60dd42c48121148e06a401f8ba30b060dbc0b881d7157e038c0708c05174e12bc2d4818100ce01a45b98bff036a0e2c5ab8fd116dd06061c187210e3e1c8c60c8ba306ea0d9c613875f00522fec5ab838b18b22d2a01fc7210e3e0dec2c685890b060de41ba836f007e036c4f08181024205c45238abf03ae03842b6c2a3174d075e6288c2f017631ca0c0c7210e3e0dec2bd83670302065459341818e421c7c0c08abf00c216341bc837b007e036c4f0872318322e8c2c483750242291c0eb856d07061d7c5fd84110b421d840148b570baa023c6398cb1012e02646998ec3194d1d8601f871f0e4216341bc837b01b627840c08abf0ada16245d18723183201841ba8121148e0e0c3af8bfb082216840eb8725185630bc04b8099011e2dec60186330bd51d7e26e846b04ea067c2e1802b01960f9c3b187e5100115b638f872106f60dd42c48121148e16342c1840b095e2fec602802b01c630ba0ebc01500261ff20c0c0390e421c7c0c0800b002a020403f8cbb16e506061bd858306de037c0b7416186f6160c1b78180807f00e4390871f0e4630645d1837b0b1a16242c1836f004e00fc2e085c30b8a2fec5ab8c9f081201340258047148e27840ce82d709ba11ac0eb80cb1f761d843b1875f10761f9443087e1107a1e040898161011e06067ca816e811f1c8438f837506de2afc07180e1180a2e9c1c582a9036a023a0b0c7210e3e15ec1b3837b032a2c9c38a858306de31340b8818103062afc1ae81610ae5075e38f872117461c8c60c803f0b862fec2e28b57009627840268a470b1a16242e08409193e009c1bd858306de01842b681d702e22afc03380e116e606d45d341d780c22e8c23587210e3e1c8c60c8a4709ba0b5c0ce8715022a1e0c41d88630c863e8c55f8fd900d22dcc5ff81b50716075a2b6c06117461c7c3908723183200fc2e18bfb0b8a2d5c0268a470ada1eee390871f06ea0dbc1548ca3052e2e9a2b6c7210e3e0dec2c1837506de05c41548079957e03845d3403f8e421c7c3918c19007e3f7401f8c9f10be100c2b6871f0e4201e44f0819f004e331441d87610196349c43287e50f76335c43d8b569a4f2e8c38a864499af079c03087250e461c8438f858d0b060de41b781f50352) (ReplayFast.packedGroup 6 0x11e406d4d118da61672681c1f9058133c629a832702e1336e41a87c899af10b41d24cc5852606fa65fc343032932ee1d183cf076132e608180e899630f541d84ca788e20a1c7be4c038e02300a651c4b1087e0f3264fc26303c1326e19286fe992b0a545f44c89848a190431d407381763b743a8807298430a5c5f4c28d16af3bcc0d94b4b90ba190a593c839114127f62d483a48f8b1f1439c49f38b52005c1d249e1802e071a44ec72b11233b1c1d8488587de007402848838c8621f642e883082c7066c0b1487388d22d2a090c19d024121a60cd8f3e90cf135c610486193e627f242bc4d716ad215638e89e0909700445f4484980223f4a400c719100120ee0cd8fac905f1c8c7c5481585b63c323f2c7231ebd0e261bf83888d531c6c3544165833605920b3c19b02cd1c1e38b87068e131c5c38447058e2e1c12061c19f018503160cf80c4870f0dfc1c3438586fe0e121d6c38107590ec61c083b08197067c06540c7833e031a323c71d0c8d04560ce811482230674088410f833a043a089c19d02251bd638c86f48c871c7432147c38fca1f0a3ccc7e50f311ffe41d88148faf20ec3ff479d90761e72001c7d700051f4e3eb87d28ef31f5c3bc476d8fae1db23a6c7d70e991e36417878c8eef20bc3bb476b905e1daa3a9c82f0ea51d2e417874a90272184409480990c220223e2c8610f891efe43087be904321f4410481b90fa206a3fdc87d0ff520ae448882a900b22444024829913a20a2422c85710d11e2e42b878a8ed3215c3b4483d90e621523a8c8730ea1137e44284de906f22144254749910a1d2241ac88310cd20ce44188488b2b21142ca4573907a15ca418c8370ae5209e41a85728fc320cc2b947df906215ca26fc82709bd0d763f0835c8e731f7c1ae40038e72000a27dc72500763f020ccc7190a7a1afc28984fa830f06640c340c9833e03221d9c381076506260cc818880ff01fc5934ab98a9e2ae243dc72110f52afe3908abe945b069c516411f834a047a63ec0171f9d31de0cf8fe698e71c747dc4c5989d23e0a628c2e11f1131360098f3498831c847a74c2f85c23d6a06ec1a701b9035e0d380d681ab069c06a40db834e036a06cc1a701b105b60d1816c82d7068c0b54195834206520c8c1a10321046e0d2811a823b069408e46ff8e421bfa35cc7230d711ade39186b68d6b1c8c35a46b38e461aca358c7230d61063e0d0818e832706840c947138e3e1c4a37ec7210df91bee39086fa8df31c8437c46f78e421bda207c1a7081d1ece0d287b298573f1c4ef4c278b723b0a3dac87d0f691f8e1ae85731ede1f8a60cc53308651f663ec835c98230d743f287e2980f16dc22880210799301606680889807190431c4c01819a02c203cc38100f12fee76387a097930aac1484bbb85de08941104b1980221042589c23f04412ba612a801f03c92896180822293bf163438f803b0e4a18dc2bd873d8c7218ce12e845486f712dc1d9403b8b6e16e4319873d0e4616242bd837906ea0d9c2d685b50422085c15f800f16262ba4512837b01be002c5d884cd007606145e689df0ce2351a4efcaeb013227421bdc57b0b6a16242668bb10b5a2c4c5748a250e4a1c7c31e836706ea0afc1bc86330422160c68687ad1f42142c1108b731aae061439e80910b361c8438f837b0b1a160c2bd8379043608dc37080d90a16277c5b98d5295d31cf40488bd0944b0d9c1ba82bf06f616242bd8bb1099a04745748a25177603cc5e48cda96271cf4048858d0af611524eecb13012e27724efc72313be1a845e649df8ce619dc58c809913bd1cbe02f872e97931c8c38f8bc9180206125e4c6710cee2ef25cbc37b0b1a0de406d800d01b118ce2dc8632968f006c78e46339a1a16d46a385ad1a7e0d9c2da8375057e1eb45a3873d01220d9c5fd85b506ea0afc2db85ad0c661c8c1bd858d0b1215ec204841100222f2400584cd176206547718b97030a19c45de8bcd95e202644e94bc98b121cf4048836717f616dc2d6858d0812104400885b506ea0afc31987250e461c841bd857b06de002406f84cd176204741818b97030a013c11086711e522f245e68f8f0c062ed25ffc6a10cf92fee2db873d01221c9438f858d0af6115431e4bf18cfa1fd443ac85710e9222642b888897a30dec2bd836703292d1e1578b46972f1c943918b968e7b16e439e43af87020eba5e3c1b30f3f16547d3879e8e7b16dc39e4bc38b0615ec06f850a96e72dcc5b78721030a2dcc3608bc6905b1c943908ba318161b045f1473d8e7a1eb468644fb89f61c1c416883b11412ee600b81c297573b143f4473d8b6a1cf25bdc2f71f2d1cf61b38bab0e4a1c7c1b785ad04ba18f4111843f05de0c0c76080df0e791fce123879d10761f1a39ec36706ea0afc39e8b7b17622d1c6888d5119a63bd43e588851a6e12dc3f94bab8b6a32041ba8367057e16b45d58c949767091478f4bb1976633241588bb8975f0e047674b478e4a1c8c5a38f1b175e17145d84bb3855e2ee25a3c7250e462d1c5a485c316812eae644838119361c9439185890af631dc26682b5096e2f145e185c50b8601e25d3cf1103a12e5e5e18b450b8a2f125c4c2af1e45211e423859496f716342c484090822006478e4b738e4206145d486bf17552dbe36486c500711d5e04c809b15a51cbe0ba80a70006))) (q (q (ReplayFast.packedGroup 6 0x34341bc837506de00340098cb5187a083c67f829f03d20a545984143811a305c0a1905a8f5b0c0438f87210b321b7c3d686e105de13d4392803b0c72091431b843f184e09746718c81161233225b7c00d18092db677881b08f3f19843cf81b096d73d444134b69907a182a5aac02303c52d4e4218b519dca0a325a7c7ed070d2cae122821e80732e8c30180388f0f05d402f813f0f0e03fa594c0191f292c9600d800a9613017c7874abd95fe2b8c07a89f895771afc5844a738de61f8a1d5c6710755291601183ca948708dc00981c28e0b1a843824a41866e1c2251fc66f0e0d21a600d800f03f60152416c00f10d11ef632e859c8adb20d433341d79f9e1832024c7bd1a8e075c67f856d1a7e0124391837506de0a843508297105a2e7c59e4849803a2122509c1eb039d21a60fd81c28adb01241e7803b0e4a1c8c2cf85e8809321a4024856d13bd284614e81b090d31c94390858d0b0601242cf862120aa187a024c0491a7d20b60eb837906ea2d3a024c0490f7b05844ef47159e4e073a186c73b10a101663e98eec80930c340248d4b0b8200ec32e905d00b1162624f8ec089f70c04589430d9a8e1c9439085a50c4208940eb8cff18420ac466742d585560a32168c1e7202101265ea85c10e4a1c842c6858313be01241688b1305aa0c3421a861f0b3241a41da84fa861b16941c78f9085ab3dc427d42d193be30ac39287210b1a16242c1821b0c4a18841c68413086a058e00e8fde8093075c5ea86bb0b8230ac01d87250e4216342c4858306ea0d9c0038009178620b410d86250c420e343de8413086a050c04280cd00962f4402482c1030a078c5d841438012001c2c1836f02863e1a024c061004e1c9439187210e2a0214025804910d21afc1688b55174a2dc46098abd164a2914139830d059a04a419b80e102c50b463908a1105aa29cc5098b3f0a2a0c4416842d58e4a1c842e282d51742290c55d830d09ba038428a879094231c943908b2b0b8a2db2434c72510d228fc5088b690b8a2ca251fc7250e42302c2e28b5294230c4c51f8a711672284429082d185a2290251fc5c505aa2acc51f8b9b0a42290626e80e10f2121a639287230e4230246068b51163e2ad45b58a41173a09cc19b8311059e0384434482d8d762f0c0eb85c118560de41ba8b131f462dcc5eb882d169f309c108482d8e4a1c8c390882d16de1afc5f58bed0b8a2d3a416c721105a2f642e28b530d822d325ecc7230e4230343608be497af2f645eb4b7386ea0d9c5e88255057e2ec45b94bd98e3e053c5338cf497af1c8c38f8c0f16de2fba5eacbd718561c9439187210e3e348c6a3837f0d422fdc5fc86c10d7a2f542ca821b0fda419c3124bd793be169461587250e422f64310821b17ad2f662d28c2b00761c94390859d0c42086c5ec8487091a0e8c5f9c00507952f5e5b787210e3e2f5a5ecc7210e3e2f4c5fa86c117e52f5e5ec86bf17ad41be76d8386a0a34144321506d844a2f1a33cc6a10cf141ae0b8814ca0d316242c18007095e1262833c4150709419602f8734a0c700741e55061847e087a82fc7e7070d41762d3859ca0b700740055059911e1f8282bc2ad1dcd01ce02d80729df33be43d05055847e10d2829c841106e1742765cecb03a1414642e889ea09f07ec826c01b03c13ea61e98fa8a097067c41888270e821dfc064835902294126291850aa08f005c1d05045840a078a821c02303c9064e1a38192a08301341738f4aa07f13a427083c4990b320c6428590a07b197428480df0935173635085cca07702dc058903984f6037281bc2d9058140d6080805499a70d041604cd199a633441be503389ce3d2a818c88f0fb540be15581e2a05b0abc0e8502b856a0742814c4b1204f127c24c50258b5a1672811c50901be3f02810c2b1052104ee398878b0275407e0c880b6a03b0c7c13b837ca03716dc1e45019855e073280bc2af051940563508668a02713b408e501185260712806c1d103ce4032807c8750f5d40367dc81c4a00f16cc803500b88f2014a804c4710791401e0fe81e09ecf3d9c384500585c2085a801c0170b52195c14382830385400625883b29fff165c1e441dd9ef207727afc4031ebd3ff616d870f05813fee32e849b093213047e94ff988923dfa7fbc6e70dbe0c7437f4ff58a1e0e227f9c62d0be13fc616f86b4997711241f883c8858f126c24a8007096232ea161c2c706c20b0a7f7c3d307093fb612281d29fd307bc0e84fe78b420fb41d04fe5856230827f0c2e90d693f7639f88309fb33f1c24d4fd38a0214142c84fd1802a0e827e7c853107d3f2e24c8fc7800e0e927e0c65d09393ef639483849f730a4c1464fad9dca0a427d3c251040207827d0c14d034605a42c84f978d6a17aa7c7c2b11dc53e2e0118f289f1300441f783a29f070b5c3f14f7f87d20f227b7c5b107da0f227b1c1e9035d3d7e0088f609eb711b41d04f298b623ca27a7c2b503a53cfe3ce835c9e6b204c4184f2987da0f2a791cb6107613c7624f83a49e37168400a8f610742138429585909e2b17b42f482e91e1b139435a4f078b421672771c29705193b661e983b09d9f2c9c3844c4186423102764c3d707613b0e15581e703c53b06350866a9aaf0a643354d5381fa1dd43984d518e6a1f441464d3785b60b02699c299051927862d489e09a4f) (ReplayFast.packedGroup 6 0x43a60818ccaa1cf0f741e98c38a1cb0b8416c81e2a1c7004c12081c6a1c3052c2948170a1bf0fe400e83c8937f26fc07889a8a1bb167c81250db84ea11ac3224fb785ae13740898fb70191436604b8333031109e616d827903aa085a86bc55f032943561bf8e9ca1a713a427083caa1a30c8443d50098cae40247be50cf89ca1ac2866c7470069432e253838701da43263b687eea18f11f406d500783f6003c00d85a30b66401c0e2882d03c60d0416c803890d316a40e2443b8036003c43482e305ba10ec0e24a2d846e0882434c04f145a21a2862c413079530362dc8c0ca18308bc86050c38442088c11a822f04a60a9a860c2350b6607f42d1821b200e077c0028339038a0b64153509b846e426a85fc4710c5a087c11782391ef942f611c85a70c4542ee2d187fca137426c10f4bf78a622fda85cc237047210f285bc5510dba1c4a85ac349067e088a859c6ff0dc52fde5fb90810df942c641484fca15f0d1438950ad8ab642ae19f8712a15318dc853c63f04fb09f47be50a58a9a0df427184e118f93f462a68fd0a14708e42d38626a137096c1109091802608dc52190912136071a310c6490c414286002909d8442087c0e181c721260c5c84e509b862e426a84fc5b70c75427619d909b84f20a9a84cc53302e1425e3f48386a12b14bc0b85093838e0b840e15091846e004c52182e1038d423e0048fc1093613842664c3d804630f2846c00f03f6421a845c01f0b72098c0f250898a560df2843c1c3063e0712842c0230799420e11a8220a1030c74110507f84ae41d221dc59703c510de21d8581086d41f63a687eea0f70f541c250438b7e410a83cc103006d319663285d0a08313c482050778a9e155424e4f7384aa007c2dc8f7302dd41d61118319043d41ce1258283043d41c612b821ea0d30be482dc14b203b0c8c1104c13982603f2808c5b9040e41327fdc5b90c7d3f4e36e8bf89fa3138c5234fcf84ae07827d6c25714493e8e01185bf1f4311341e64f9185be1ae27c2c2fb04413e0618d81451f0d3d462df80231ea13dce0f08f71843e0ce416d8d429ea3078416d82230672351e6a382229e370d0c787c55903293b7e12b85b91a9630ac761c33d0329352e2ae855f0c7d351e10f8d4384fe0c641534d3f8b720782691c4a7070d34360fe85b30bdd33fe117821e99eb007c65a4ce3876a1152667c1a7034a006c00781fb009d33260d381a1196b09540574ca7882a0e22651c1a1034a3b1c76283b303a203d407b89f09477069c0d081a5147626a404c8a0093fb005c190861310f627f2648c6210c460c84640c5310df531963fb884e987b16fc1e44c2b84ae088a613c559031d305e07f83b318271de43fc4c0f8b6a1c3434b4c0d8c7218fc65381e098170ab47654b6f819a00345b7808706463e1a346c2df1fe21ae4342868d1ead30263478ff0980b139435b47e585d21f925fecf6d04552fe62ab83450d2a1c4a5fbc3250c3a1bf25fac4f305d63d2a5f7c28901b90c360f785d1061a07425f6c4f302392fae2ef8bfc94d313cc35c4a07940e2cd40718a6897b319647a24bd784ae41825eac42f1fa12f4610f833b04412f0e2d686490c752ec62c0857f0aea0014004801f0046133432d8ba5174614a4297849a974b1494295849a97470234043828101b51d563248622814f1d547b280a7194603fa5d0c2050572078a01cc03920392e7e01c8f1a973b00e47d04b9b80723fea5cbc0391fa5291e01c8a4689a300e42684a178072285a5c9c0391f01164601c8f7286fb00e42c842a780720df2152c2a706d20a92119c233043d2e26394838696f33b947764b7785de088a5b9c14316412cfe0948aa49673016c39a4b0996ee2de435f8b74959f1fb44354acd97260e1a553c43f075d292e1bf873693db089410f49df8f5228424adc4390f5b005421947258a960cdc7c2472394ba03c44f6472194a203cc4f3471f95562c3c0938bda8b1b037c284814c8b07292c567812f159915ee066805086f30c04110437585de0a3a1b7c83710e21744761867c86cf07bc0e74185801a3e520b0cac3168a03cc5044049855a0a3201ccc27007100ee1778fac807300e401d80490f7a352a024c9df1a1a0dd41b381611a8e0afc15781850092350c2fa803b0e4a1c8438f8639048a074c78f8ec50d82259c420414397ce049c55b403980761c8c38f837506ce166401c8d470d32309c15e4039984e1c7c01d87250e42166401c86e11a9619bc0248d430bea18e4122837506ce343415f82af030a074c762884112ce1b044ad40398f5a01246a18d4b0bea00e42d485a10dd6309c392871f007618e4122872106f20dd468682111dbe24bc79940398e4a1c7c01d86390072097464840399a4616342c180490866352c6a187250e3e00ec31c872106f20dd41b7836701222a9c01c841918ca309c10d8d0d02860224045800d00260c0c65a8c3d041e33fc14f8145052a07a459c86bf167d050e392871f007618e410d858d0c6e15ec22a8b9702852a9e2c6871f00761c9431b857b01221154691837f0092350c6a585f50c7209142cc8723184e34345848aa716e61a5c5c48d4696e71c7c01d87250c6e0f047ca4b09984e1634691837f0b0601242198d4b05de2c24632805b1a1a01246a185f50b3200ec391871f0e6a3c2c3e88d4705220aac34c4b09984e)) (q (ReplayFast.packedGroup 6 0xace0d081a301be052c17781c9056606840d1858d1a92069c2fa8d41047e27ac002808480b3076c2be81a70342068c2c78455191a016c02f8c6319d6163406f8d4902960bbc02c8d0b056617d46a0823f010a00344e642b380023b9c1568ccc80b30bbc0d381a3189a33f427a85b917ae095c31f8d410e0217d436880591115076e27a825d043e08940d381a1016a10fc05780210032007c002822305de0acc5128d4906f617d40ed82391a8128be12e80ae94370a5414749eb86e6069c0d18377034a31344e6800d009e01441fc8210939b33340d381a3189a33f4685837306ee0d940d28c3b041e07a415e82ad1966040c50449bd84ba088a159c1a70342068c675805d18c602146268225056526ce2da89a18cb616721bdc36506e6007c15e8021034e06840008d0b1a5e33346a482ad1e3e0a4412287cb0f9a02d47638887087e0ecc1bd86d10962351438085b50cb61a72159c21b016a10fc0edc37306ee083c6858c3b1a5e333467e81b903d2328c3d041d78dd6075a0dccd0b18763d8c67e40938b16069c0d18585034a273404989b3134232cc07184af13b502563bf8c14812732cc0dc800d139a00142c5857d034e06842c78585034a02544fd81db01260acc62f8cb519090ace0d281a1012a27ec0d189eb139a06e40ed81250126004c003800506e60db41598cdf18f6286c66181a1034605340d289fb06e60d942408a3501ee288c66482bc856702540dc801305660e1c3f7876d052a03b2159c1a5034627ac1b9836d1379076e0028007002600340ed81a5034627ac46882b301ce2e22159c37306da069415941db834a234461b8cf903b60bbc39a87d10e4e1d1c01b81e703d207c46838d250b66078c15582950515286e51989bd81ce0ace14f8a1a83b706940d089fb034627ac0a58a2f024e339204ac1b9001a273404a90e9186d02560dc8013001a28dc0148c3103720014009800d03b626f40708a370052025461a8a6f034e068453e837303420db45414095937a00140dc8013001a076c07080e3070e1fbc3d481b306221fa47628a3704e200a4169837303420db4537809505662a0e049829f15b10ace60d819701863fac1ae82b303a502560d381a1048a02540578c28937b06e4009800d137929f665a8c2894df0dfc0d381a300061c9c7de87ef1de210541c3808b01ca08940d94a3783b643bc4dec1a303b60dcc1b6829f052a2a0a0edcc330206330a0dcc9cd06e6069c0d081a306da0ddc1b28c5d03b628dc4de8a55142a2b1c62780e121de2b640dc8c56946f076c4e68c5d06fe001c1b981a70342068c1b6837706ca313c51b82ef212e052c4d98a6f18aa28546128131001e43b43934a37989e076c4e68c5d034e068c53e89b3146e038c8378a8b969e1f4253ecc4f03b6273462e837306da0ddc1b28b41142a29f462d8b2f151629bc1558c25039a003c3d590eda1da315a53ec1db142a313c4e68c5d06e6069c1b6837706ca06948788c25199e015c62b90ef14fa075454550f1989e076c4e68c5d06fe29bc51b906f21e21f42879c733052143b676d8ef1070e03940d8506f81c20a2a50ac1a7034a079c01480571849076e4e68c5d06fe001c00281a70342068c0d289a113d627ec5978a371682288c50a81db21e6314c87684b10796318432d8499093e43d483787f0a1eb0ebc00281a7034210fc04c80b1189543b68768d52a1e706940d189eb146e288c1b983650581425e00381a103460bbc093814b18a928de59780050b1615f40d381a1034a0aac6298a3703ce015c0f18c250b7a16fc63684cd18c212dc4df8029146928de0d28c5321d62cbc4e68c5d146e07ec0dc8c25189e040c01b8a1b0e92039c84b4a37834a06846298b2f139a31741bf8373034e0db41bb836518ae313c87789a113f628dc07b8a35090228cc07381b10f4e43c639a90ed812643b462550ef81c6038456650ed800a3322875c1a1034a2b1c0788a0a965f2cbc6274b41800a069c0d090ee965f06944e68c5d0b16161459790ec946f06940d089fb000e068c0a68a3702523152597d0eb034e069402b8b2e939f069c0d28b41144600a44e750ed895e129c51950eb98b6313c87582ad18a543ae0f38005034e06840d290eb134227ec87690ef848a025c0578c4aa1db273462e837306da0ddc1b290ed184a003c62b81cd0f621eac3f68ef1070e039c0d850ed806e3e640e650eb83ce273462e837306da0ddc1b280e301c22b3462b800f165f43b46124a6f804e273462e8373034e068c1bb81a5136627ac0148a6f14fa091454582ab03aa083c62d81b9039a313c54187b101ca2d3a545c1a5034627ac0d08a55151603c46294a7d8346068452a81a7136600140578a7c939b068c0d28011002a313c61289cd21da27aa53ed0eb14f927360088015184a2cbc0f389cc965f004400a8c25189e2cbc876c10318a543ae04b8c4a965f004400a8c25002e00141b981a703420ddc0d288d11342282c4fd820f006e1d243958093196a312a4e6c015002e2cbc4e68c4f06ca0ddc1b9836d18ae069414f8295143527366278373034e0db40708029053e2732597cc4f06e60db40d28b2e98bf0dcc0d1836d06ee0d940d28c5f002e005462b820f189e309462d81e914de2cbe50580e1053e2cba62fc37306da0ddc1b281a518be341c61b801319f2083c65581e91416) (q (ReplayFast.packedGroup 6 0x270438580c1032e068c1b685850de2151c1a782c905ae2bb458f910b163a11ac5f08a6719aa19bc3478b170a861c1c45088390dfe220266ac58b1fe12f862c5868b1fe1151e0628127034203040d1854706560ca41978ad315da299c0ea82bf0e1a3522593c36d0b0a1bfa2a3c0c5024e1bc40d381a1138203040cb81a306da16145f0826704ea2b4c58e8ab70c5a18ac5868b1114ce42cc23485470dfa1c244408b2697c3031409386f1034e06844e083090e16162c0cb8c1506ba1dfc7f58ab5161a2f843f28b1e97c3031409381a10e16069c4e081970de20c2460a877f06ba3fac55a8b0d156e2c74608889906da161437f80c5024e03040d081a311022c8440086610c0a2b7c6178582956f163c1bb85e51ef92ad60158469104b0454410c15701951bc60d0871d0e362c748858b1e8ddf104c2efc5df0baa1ef2062c1a306da161406286ff156d02560148271012a0452338c027082103160d180c5156a068c1b9836d0cc20a8c54344f78cb21b92062c6e90e16162c1b980c50dc61ae40608d550346069c4da81a114be13dc55986030c0a1c7c53b8671189200ac0148aa90bce29c2338c1a70b1e16140d286710be6179c2018f2b009d17ce0d3836d06ee069402b8051041617ca338c019193a05d466e44f78346069c4da81a52216178453882f380ae00a462440c58b160dcc35a86e90342068c52f870b01821a043458a8f01e21b9466e40c18afa0d9435d80c50e260bcc345868901820bdc0d0858506da1aec37e8b0117ce2f845d480f70dd63352060c6bb0afa0d94389866f0b0a0db437e81a1032e069427b84f906a60eac59f8719018204a44f48abd15fe134c25ec827104212f2060c7190342069c0cb81a314a626c45448a9d01e20b2419884d3097a3354412881f0de21e143ec87df0182044a1a9c1a1034619c2179c0c50b0a0db435d86fd0342068c17983530ce304d409786c514c90d4e35d857d06ca1c4c33781a70346412c1a9867113d204a44d8846b08be2a843148a988ce30eac26e82d70b0a0db435d86fd167e1c6427c84f7034e065c0d1858f06ee19c42e08f7d0dde1f8c5848129136209d45504b09834e06844dd827516050d4e2c2836d0d761bf459f83ab0afa0d94389866f16120d4a825c1a103462c140948aa2967f06840d18b3e9613069c0d189e902520ccc4d88a7b08d618ac55049e9834e06844dd846b08be2c0c3148afa875706840d181a513d204a44fc435386a20d4c27c84f70342065c0d1858f06ee137433888390b82218c7be86eb0c862c0c0948aa085e71aec2c2836d0dfa069c0d081970b1e0ddc0d283ab1efa34e41798b0113ae2f9c5188be517c61c6418a82d709ba09d42358b090e8a1e14608817b02ee2dae63b815702210bce0d381a1032e0bcc17a870b024e2c7c59089c116d62c7269cc1a7032e068c0d28a9f156e2ad44da89ef15660bcc17a8b6b8e320b5c13a846b18222c2643286eb0c850eae35d857d06ca0314389866f0b0a0db437e85c105ee0eaa4b5cab5024e2c7a440c1270a422c82385c1a103460694501812713dd19c638d82d709ba2dac35443ab834e06840cb81a3034a2c044eb8be7153e28c45f287190a420b5c26e86a910fe220442e90db17c618a45ee854908be20e2062c58506da1aec37e81a70342065c0d1858f06ee06945338717220e441458089d717ce2a7c518854b0a420eac13a827104ce2f8c5a68b091efa178c2f2862d17ca2f4c5ee84dd005611a404c883120961d040ab80c48757068c54f858506da1aec37e8be70a420c540d08b010a960cdc0d28a31034e275c38b81970b1e0ddc886835d1822228c385866f221e2f8c7be83ab17ca17845e9846909b61f8a1d5c1a3153e16141b686bb0dfa2f9c29086bd03422c042a581a51462069c4eb896b0e2e065c33884dd17c220e4234845f0dd62f4c1d58bdd076a34e2887c197182221940d28a31034e275c2c5837308d6436c3f185c109ba1adc5f2510d83422c042a581a51462069c4eb87170b16065c16982d7059e2d345f28b8b22162f8c23590fb0b82179c3228bd310c6136c41c510b8b1e0ddc2f18f7ca21303243a087389e7f03c41648f3f0311441e0d081a30d921b045b951058342068c35f8b3f967e2c1a881c251054d440613b8242a18b43dc8624f2387020f4c79150ff8ab2064287ec083213143ee17286b885030a0406e50f980be000a87bc3cb08de0f3287ac5ff0cd943c632c86e6a1db00441cf50e98a4a10e23d6c08b010a14943d650e3906e1e824fec2410b4e438c217862313fa189a852c7310ed23b94077812f051d418e1f79062a12f157c38942598a4a31f423a90a4849b096412682a699af005466b4fd78aee15e41e68fd7078d41be14a8f9f836635065dd828e99cb169c8504cb587d60e8a642c4ab1ec131e63b487a498bf00347684b8986fe27525abc5af1e0d2d0601080b0965f16c41f685a10bd92b6611481ae85670bbc1594ac7834e068467a4a839506016c02f8c549507312c02e8c7894fb1c347cf4a6f83a628de1488a33848a2dda4f5c5b904ae18ea4e6c5b70789222e2fa8594857f0dcc1b282be8da30f3c0f385ee86f7163c2c28f070b3a167c21e42b3852a076e5ab828e80b301640ed81a70346323402d805f18c633ac6268cfd0566342c12b9043043e0aac1128c951965) (ReplayFast.packedGroup 6 0x10f457b42bf8342050c3798afb02fe03141d581cd209613740d18a530a2a065c2a385730f0a1d143ef880f05ae069c4dd858b0b1e2c2415f8ab50d4a2bdc0138411074e1102379c17f018a0eac0e6904b09ba06840d1814314a614540cb85470ae61e143a2883910c60b5c09681a7137624242c583730b1e0ddc314863516062c2415f8645156a171457b8ac50d4a009c20882170e6a410c3e88bc88d4b1e143a288248a8f03140d081430a762bec31a8222891706841da8af70b8634f2198c36d0b0a197437f86e4857f17040a18b0903422c0c06283ab039a412c0d18a530a2a069c4dd80c10b5a2c9c86d8b3f10c6216c7f5888f1002197c33086030c0a2bf456b8af9057e160a0e6c17f0342050c06281a30662122c0e685390a7a2bfc3448a6682ff06840a1836d0b0a1c640bf448b8342050c06283ab0b160dcc26b84db15fa2bdc21e86b905e62c240d08b030662069c4dd85c10bce2b1401480cb1fd6218c322443d8342069c4dd81a314a6163c2c2806100d23f5457c42f38b1e0ddc17943318342069c4dd858f06ee11ac2348b0315ee0bce2f08f7c839b03140d081a30286294c28a81a713760eac0cb858f06ee20e43f08573112e1ee479e87450f0a07345818f7d221617845628af704e20b4c55a41cd818a06840d1814314a614540d389bb075603042c5837306da163c2c2864104ea1bfc35c86b5167e17042d788010c06181457c8583039a2bf415f8ad7059e3f3455a80611faa2bda15fc1a1034e26ec1b9836d057e01840658029055206d456242bf86da163c2c28377048610f42d181b5071617b20e6c1a1034e26ec0d18a5306da0ddc071866510762b5c0308243035206d4562802905a607d20bfc6ff160d050e0d381a3018a04a44d881cd154211ac13a81a102fe299c38b81430a7e0eac060858b06e6065c1b685850e12227c450885d0c8a170412486fd167e144c41c84dd0d72412a124c36d0b0a42ca0e6c1a1034605fc53387170286069c0628129136214fc1d580c10b1e0ddc0d28f7d164e1c2459f86e31142228c2898d55039a412c88585e105e629b20e6c1a7034626c40cb82d709ba20e4379845f18222a64133862d14f505fe0a181a70346031409489b10a7e03042c583730342065c0bf8aa10c5618a45938a7b153202d40e68b3f04ce025c22f8c97193a1c643868c990d6a412c35186a514e505fe0a181a3018a04a41d580c10b160dcc0bf824920962f8454480f119ba1c3435a4249834e068c09489b114f6025c23582750e3a23bc099853f0756065c26e81cd10721f7c3e388630f36092432290d90b8a03c4765417f828603140d381a3025226c4235871d0a7e0eac0cb8635153202640e6817f20962f843448a89153a03c4269848a82ff13740bf41cd83460db42c285130dfe2a920bfc1a7034626c423582750e3a162c0cb858f10721f7c2b98863101e1d143228447019217042e183a7004e104454a4143834e068c0628129136223bc09983ab018206841a8833702f605dc199833114ce29ec544862b17c22a84825846b1f6e00a439a8a6d0f6207540e68d190e1a0afa062c1a103460314580817f17c6050c19b833314ce18ac5ba41438346031454f81a1160205fc5f18b2702860c5429081a51462151c5f284dd05ae1ed40d389d70182065c5208a670a961c2445088a31072304422f826716d72f743168b749483069c4eb81a11602065c315862916ea2f74133854908be1f8a392c54b148105fe0d280c51462151c5f287b503462a7c0d389d703422c040cb836d0b0a443c090c27509ba0b5c18a812102fe05f40bc835d1fd63ecc5b54121862a1484235827509ba0b5c3f1857302f605dc3a28c7702ae04822a3c7b5018a069451881a3153e069c4eb81a1160203042c58373032e0db42c2854705a60b245a68ba922162f845f18a6708d61bfc35a87e5028619bc5e9852109b61c923dac0c503422c040d1836d0b0a1c648874547818a444c8888547034a28c40d18a9f034e275c0d08b010182162c1b9819706da16141bb835d0fb630547f58b1f111e1ed45e9910d169a00a437f86b9028617042f08521100207d45f181a908d618140658b6300c2090a886c0c5222644442a3910ca227068458081a3066e0cc45338be1175144460d180c5153e0684580836d0b0a0c54887c6ff028544360d28a3103462a7c0d389d70b16065c1ae8b1f0fca2f4a58fcfb31fd6136c55a4547834e275c1388275169a442c5f140c58182069c0d0819703461c2c0628127061227042a385650ade134c26d84dd162e2c3458f88210d12299c7959109182209c413a8acb156e2c72884c58b03420b4c3f28aca9e57162c1b988a3183f1c1c33786b48d13162c1b986890d6920860d081a306520cbc57686f197c2299a2a3c1a1018a049c0d389c106121c2c0608373032e068c1b68547159600a413882d30de2299c60f8b1d0e3a11ac04a832915da2f8458f85c510423eec06580e10eba2b7c3da8a93011d20861698271005206840d1836d06ee018403381570b060454121878103521edc047409585a609c4014835d012a3fac4104c1f834e06844e081970c5218ac58880b515a6117c3ab832b183e4422378c70b05a6069c0d08127138209c40148309032e1c5c197809518220d740ab88a31fd6032c2b387088a8f06840628127034e))))) (q (q (q (ReplayFast.packedGroup 6 0x220428f815b0a361c7c08a8b150c26009c1c5896b082617045204121829e031409381a1034e2704184808f0bee158c321896b0242228437a80c10c5218ac3ab8b108243069c0d0814f018a049c4e083090e16023c2fb81a30c2a184c2c18b0f00ce08b40c090ef0845031e0cb80c506121f6c088873910ba1d040d381a1029e049c4e0808f0bee068c063806700d2160c38f8617087a25aa088c1a70342053c062812713820c2404785f703461194235871f12d6185c2c1806717f903160d28a31011e162c06282c905ae20ec3468882818b0694518811101c203145c54111834e275c0b38b6304da05640d28a31029e065c088856f0ad213740c088830f2e444c1ae411186da16140908be70df6069c4eb816716c6019c13681a51462053c2c581a10346163c4398bd3022215ac28f851b1f761c7c5ef802700520e2c3778b4c8223069c4eb81a51462059c5b1887317a6019c136815903422c040a7858b032e06043c887930f2e00a43bf8b4d02221f940bb88830e360d72090c1211106197c5ef86611716069451882d7061e069c4eb816716c6019c1368159029e023c2fb858b06e60db42c282a9095e06a41c5822d17a62c7c3e04121834e275c0b38b6304da04845f1871902b20694518814f0b160dcc0cb86b9222620bc2f08b4d17a60b4c58f835c861f069c4eb816716c609b40908be300ce0694518858b06e6068c5ed808b061e220c35c882f0bc228545a6430f834e275c232816716c6019c136858b06e60db42c286610cbe2e2c5ef82a9095e06a41c18f6882cf069c4eb858b06e60db40b388a1061e09c413a8b4d17c620bc44186611f562e2a187c1671142069c4eb81a11602023c0908be30c2e2f6c2328069061e1d04063809701322daa187c1a713ae023c0b388a102422f8c30b8bdb00d20694518837306da1e547e686c517150486290871902b2069c4eb81a514620684580814f011e17dc2c58373032e068c090846b11061ae488985c118e6218c432885d1fd6304448482c9169a20ec3f28be117a6299c26d854b1061059e0ac81a713ae0694518808f0c2a18745f18bdb00d2147c187879502ce0d540708b8a86ab023c1b9836d0d890c3e0d389d708d609d404785f7169505660a781a713ae0694518808f06aa0d5c188815d061e056418a8b6317162f9c30a8be314b600a46178b4c94b7069c4eb846b034a28c404785f70b16032c7dd8feb09ba218c44186470b8243ea520c27508d63ce2502c1a3034e26d454f814f011e09b413a8a770c2a25aa43ec46b10fa31ca4b5c1a103462acc0938b1c921300a416980cb02ba3042451c58b06e61adc324808e9107053c4418be49143053c0d081a316e5227e1978706910706840d1896a9077053c0d081a317522b8c0948a88904b20d4336436f8d420dba30cc6191a211f1e2de859c8f37167c3cd47b5848a02d23cdc64921ba151c369861e8f1f1c3487847058b5a3c1a379c83510dd1b1611c82a8829f06840d1814f19d5191611c82208a8f19242d6863889ef196c265849c887b09d4321433184ea11ac44142f389ba3e0a15fc8290f1d092628986c509fd075e12b904c811f06840d1814f011e33aa0bfc5f503ad050e0d081a5140a2bcc07a8b1a818b0dcc1b682a28183030436286c11645030655d8b00811f162c1b981a70342065c0d1836d0b0a069406080c5028604d409789e31356023c530871d04ea11ac0bf82bf14ce092419786fd0e12299444f889b0a2621743ef864509ba170435c8a62857f03140a18135025e05fc0d181a1011e298409b80c1039a068c0d381a1135611ac38e88e5032e0db42c287350dfe2994289830b0b2a1f842fc888f0de907360d181a1034a278c26984dd14ba1a24531417f834603140a1812f026a06841b6858502fe0c2c37f8a6482ff050c0628135025e06840d1853d14ce14ec52c8635149a0cac0d289e30a7229743448a6305ae069c4d5808f14c211ac13a88e5026e03040cb8f3b0b8629541da83311a763b341d6408f818a050c09781350342068c047853d0a76299c3148a58811f03140a18135025e07340bf81a10346163c1bb8f7d164e299428987190b82069c4d581a513c603042c58373032e20e441387b90ff6023c52a802b07ce0e0c15f8a6322161ad402b84f718910afe0d081a30b16161432f84af14b5023e0d081a30b1e0ddc7be8b2714ca17040d389ab034a278c1b9836d05e62adc5318a490cc200a4138808f1526293a0e6c1a1034a068c4f184db09ba29541798a6282ff050c0d080c5026a04bc0d18b2714ca0c2c38c81a7135606944f180c1032e159c22f846914b22954314862d05e6299c5268a63065e099c16b8f668287031406081a70342065c0d1836d0b0a0eac0a18a53137605fc0e6904b05ae0afc2b3846b08be2c0c57d86290c5a1bfc5338ad1167e0cd413383151ecd0afe06283ab039a412c26e82d702fe06840d1814314a614540d389bb0182065c15f8a670a7a20e42b988a10e8a1e1421e870906a22ad43528af700522adc562443d818a0eac0e6904b09ba065c0d081a30286294c28a817f057e299c29e883910c622840d389bb01822c0c38290da857f05fc06283ab039a412c26e81a10346050c5298515032e151c2b987850e8a0b5c0d389bb0de62bec15f862b164e2b4459f82670136197c55a80c715fa) (ReplayFast.packedGroup 6 0x14e4533868914b9031e0d081a3209604d453140c58b160dcc35a40bd8b160dcc0d180bd105e2a8a05ec095029e162c1b981a1034604d44178a62812b053c2c58373034e068c04a8a9f136a031c138827514e225ac05e882f110502f60478095018e053c0d18a9f034e26d413a896b017a09c4538826714fe0d640d08a5f034a27bc1b284dd018a044c0788815151d031604a80c7140a22840d181a7136a09b453b808f029e2a7c13a896b0c2e2aac28e846506ae0d6c0d08a5f0bee065c3be877f111e209c37a8549018a2ab205fc17502fa3bdc08940bd8346069c4da827114e2099c53f826d14ee06944f7837306ee009c01580bf017a2aa42f28219042e09041318c4a818f068c04a8a9f029e0bc40d081a3029e025409080c714be069c4da809714fe0264556863514ce1c5c0ac817d02ea2a7c19681a513de162c1b981970222060444181270fb2226c60f418189ba0b5c3ee411182b2068c04a81a114be069c4da80c7012e29fc0a7817d02422a7c19681a513de023c1b9819706ee009c014802b14e22aa408888830e360b5c3ec889b02ce1c2453386d30c622fac82e821882b304841b6858502b1031e090836d0b0a031c0acc6bb0df5031e0d18095153e053c0d08a5f026206944f781a7136a23e40638027005229c439a87a702b20c1c1828a77035e2a1c62881b502de31ea0acc1a5034602544f78121034e26d4063802914e200ac554811111061c6c013808f0b160dcc2c7837702ce05643698beb0822085c10c85bf20b905660d18095153e068452f832d034a27bc0a78373032e0d9453390f10a963cfc0ac416786da161437d41118b161f92063c58b06e6031c0c081a3034e02544da81110342297c0d289ef06e60d947db80f102b30b0454740c78346069c04a89b5022203243ac889b1fd62a7c0d08a5f065a06944f7814f0cde031c4418fb701e203cc0bc8a8f15621c1c34a8a66818f04840d18095153e068452f832d011e065c093816706ba0c1c1828a77150e186c063868102b1059e0d18095153e053c04781a10e3a1c5c611896b14ce1b4c30781598d0e1672093c1a5034602544f782c9059e2a3c5438be1018d048608881a3012a2a7c0a781a114be04c419681a7136a228409085630a3a146438f8aaf024e056453386e302ce08b406487590312226c51f422d834a068c4f781a7136a23e40158aa91f7a0e2c69541898346025454f88a106161c640d08a5f065a06944f7858b06e6065c7f5835d05ae060635a888282cf02540d181a114be069c4da8099155a025c53f814f02b2299c090812702222a7c04785f70c5a1c94828896a82b3068c0d0809514be069c4da8159155a059c04b863514fd059e04a81a302b22ab445081210a322abc0d0814f0a3a1c7c2b18a9f06161c640888a5f065a06944f781a7136a065c79f8a8f17c2220c16b873906ba1d043ce80c90312009c01580f315522ac41da8c5882b3068c04a88a10242146455781a1029e147438f8563153e0c2c38c811114be0cb40d289ef034e26d40cb80991e7e2a3c5f0888305ae1ce43a088130192009c0158aa918b20e9c22141278dda2282090c1a3012a2a7c450830b0e3204440d08a5f065a06944f781a7136a053c0cb81210d82299c0628aad0132152479f82f3151e2f8444140c58d7615f41b281a10346053c4508095153e1b045338713011e162c1b980c51a721ae434090dc8243068c04a8a9f06161c640d08a5f065a06944f7814f011e17dc2c58373032e1bd444688991136304416482d7151e220c5f08a670a96307a088c1a3012a2a7c0d08a5f065a06944f781a7136a053c04785f70b16065c2b8856b08ca11ac22f871f12d62ab430b8613114229e406286f51132304416982c905ae29c454788830bc63e42062c14f0342068c36080c38c52299a04ac14f011e17dc0d381a1018a1c2c09389c1122604440908095069e0bd41958821110613740ac88a111022004449889511321dfc3a08167022a1a94089815708be1cbc0614167829e031409381a1034e27043858111024202541a7808f0bee0bd40ac88811142200444b8b1f161a225442e832b15a60ca4576802700522b2c13c85c10bca31cc4b54159829e031438581270222048404a81a103460cbc533832b15a60ca457681a713820c2404785f70c5625ac23581590b06187458780690a3e059c431880b0841059e0d381a1138211ac21e415988d6019c11587c11eda3fac42d80cb0c8e009c01485c104f22b2a090c1a70342053c06281271382023c0d1871d0e3225ac59086130c2a2c3c0458069183904460d381a1029e031409389c104ce09d4569896b0c56069c0d0814f018a049c4e0827512d6023c0d1826d0b06185c58780690c2a228437180c1162631ba04ac1a1029e031409383090e16065c0d1836d0b0a02542b284d309ba136c58b8883161a1a248848a6718223cac35d86fb220d02560d0814f018a049c385808f0bee068c04a82c905ae0b3c576888315be2f8453380c7114222048838801112e223444d81110a862c5c3478cd48223069c0d0814f018a049c4e08197107211ac383896b0cde228a063c58b06da161442f90f10df502560d381a1029e031409389c106121c2c04785f70b16065c0d1858f0e7230443ed835d0f7e202442e88991e7a3ecc58f8b0d0222025406381210fc6)) (q (ReplayFast.packedGroup 6 0x69c4d5871b011e17dc0cb86c90a7a0cbc0648a650a260c2c37a8897113220e4608846508d609b452b8a610c2e160a064c0bf065e025429e86c9017a053c09781a1034a068c09a89e305ae069c4d5871b011e065c064851114ae184c30e8a610b0609d41838f668193023c0a78095017e04bc09a80c5065e14f436480bd034206940d189e309ba1c6c0cb8ece818b068c0d381a1135611942358a570c262982060c61d044102fe0d381a3012a053c060812913620eac1b68585018a144c288850f167e2a6c37d80bf0052032c53640bf811e053c04a80c5018204a40d18511152e143c54d81a7136202fc550846b04ea02f41d582d709ba17dc064817502262d2c3c040cb83462a5c0d389b10056032c2ef8a948193069c0d189b108d609d42c5858501923fac4318c730b8612bc1c58a948197069c0d189b10b16163c013802b1ea62a52062c1a7034602540a780c1025226c405f8aa10a7e02f41d584dd0e36031404740c78e6a030e3e8828e817f069c0d18095029e030409489b10a7e02f41d582d709ba1c6c04785f70342065c08880bf14da030c2b9883110721d144048897021e29d413680cb152e184c0638b3f14f21afc3f18a67066618ac53d410f83460dcc1b68615167e19847d58a808197069c0d189b10b16163c136806b0196108c013802b07062a542f28412818f04442fb81a30c2e184c53c86f5167d030e04a814f018204a40d181a7136202f41d582d70e36023c0d0846508be2a5c54c861714ea18a41368a67066e031c08740bf811e053c04a81290222069c0d189b10a7e02f41d582d709ba1c6c0d08197017e119422f8a971532184c59f81210d7e030a090c1290346069c4d88197075614fc08880bf08ca2a5c3098b3f0c2e29e401482710bee043c37a817711261dfc08941118346144c2888b3f0c262a5a05fc02904e202fc2b987450191043e0d381a3136217dc0cb856b08ca2a5c30b861314f22cfc60888990de9030605e814f012a0eac16b808f0b16069c0d081a30b0a26ec52980c1158a00a40888a67021e031c232846b15f22c0c30b86130b061b8c188806718de219c21784af15f904460d080c1158a02f404a814f011e27a41d581a1034e26ec01482710346294c28a82d709ba1c6c2fb81970d4a21942b9853b15f604443148b028223171463940c18342069c4dd814f011e068c0608b0904da099c2c18ad10c2e2be4232862b021d030604a81a10346294c28a81a7137602f40a783ab05ae1c6c04785f7032e030453380c7021e1194235845f15f22c0c57d86170c2618b42c18b3f15a20c4437a83352061043e0a780950342068c53380c70a7a294c28a80bd0756137438d808f0bee065c1b685851072225c4008b3f0df6197437340c786da161435d86fb2209030604a81a10346294c28a81a7137602f40a783ab05ae137438d808f0bee065c06080c70b82192443e8b02818f06840d18a53034e26ec2c581970b1e0314581862913d218ac57d87df0ae62b4440787450f0a1a9404d8447156a009c1d3841115ed03162fb8197066103060d0814f012a0eac05e808f0bee159c29d853915f62bfc0608629160606840d18a53034e26ec16b84dd0b16163c245843d10c6219458f86a50ce22bda060c1a10ace17dc2e080c10c8e192458140c1834214ec57d84f90346294c28a81a713760eac16b85f706da1614431885b163e223c57b88010baa2cfc37d86190c6a1e6a05ec095029e023c2fb858b06e6069c0d081970346069405e81290a2a04bc4dd89f9160a03043f286b9105e2bdc2e080c516062c2426d871d18e6218c58f8839059214f4378883a818302540a780bd025206840978ac5029e025405e812f034a068409489f9034e26ec0148271160a023c2fb858b06e6068c35a86b90b5e031406380cb00c2019c034858315f218741bd8b3f0d021a14341865901822af466e40c78342069c4dd83730b161ae406285c1034a27e401482710b0a1d747f5877f0ff6218c42b864715fa2c0c2f08af709b61d6a062c46b08d22c0c2f08af6817b02540a7808f0bee162c1b981a70346031c35c80bd018a0eac4d8810f022211ac2348aa10bc22a52088c1a7034626c4536802904e20444064410f834e068c4d88a6d005209c416981a114a60dcc2c586b90b8217dc0cb836d02ea05ec3248aa10e3a31cc520886310ca3ecc7df810f03ea06a414d82a9150104460d381a3136229b401482710342294c29f83730b161ae42e081970b0a06943ae8feb0e8a1fec43186471542178402b8a951836136c1f385730706143c2578a9a818b0dcc2c580950d721704062866f029e023c0d081a3026a044452481210c922982090c1a1034a068c0a78095026a278c0d389ab005209c416988e5026e023c2fb81970e3a11ac639885910c6219444d8feb1f7e032c0fa87311dba1da43a88121039a299c364889e82433ecc1698839022a14442878f03035601d205ec14f012a031c1b9858b0d72170404785f7017a1f9409081a70342065c0d183ab136223bc5298aa1152a04cc29f871d08d631cc26d802b10c61f5c41c83e70a22143c78c412186e6162c04a86b90b82053c04785f7034e06840cb81a3034a04dc09a89ab11ca278c5308a550e3a11ac63984db0056218c42e87d707ce000c3f78111106214447fa4111812a053c0d081a30a7a) (ReplayFast.packedGroup 6 0x133211dc54d0a160d647c3823b000a006c266858708662e8a11dc54d0016003411d868f8d1e161c266423b8b2e089411d877d17d11a3e10f87ad0496036a0ecc297093e1664118849b09320dfc0ec85010e0e1bb20ecc49f0b3208c424c829703b2126a184c46f0be107662b7868f061207642cb82571856077c17e82051a8d076615581d913da2fa2184c3090476088410f8bd105f2440a347c54d0ade0e0c1bf8795184e142c1ac8f870d1e00143c8822503661e9c39a81db026204ac527468f8b2e0c24347823b17a108c62b7849f07060dfc2cc800701be0a5c3c982310aea15fc26684950a0214a4292843d20da0232118c009000e1e44118823b06c21dfa3c9c56f0f251bb621e86ec8f2b129c6e2479380120c243c2479184421e443ad8433011908ee2cb8225047608c45f482a70556094c0f2479184421d6c046847901091e16004859720fe095c1aa81e504460ce4153477f8012165c112823b17d20a9c3bec2ab20891bb65a982ab0dd91dee19c877a8ebb16642cb875c8ef70cec821475b86363e1a36cc6d90eb51d7626090d309311d6e18e86fa8eb312dc5ff475795160a3a3a6c5750aee12ba3a2c70d0dbd1d0600d81e28c1f16642cb86370c1e1b7a0cac597032a08b41a3863e8e732e0c56a80f314311c962a9818e8e3f1a747c88696830b006c0c244f98a322f5c27c470b8e162b740788a1e8e2f0b7408e470b81ee03d44fa4323810e0c8c04446c989321b2424e44f989f23752384cc951b991c1e00d8bb08de3046c50e46ef868e0652376c59715e91b5e13d80da8da70ed47f946c98a4612ba362c4c107ea08aa360c1b10d4b2d443d2468f86b23e9c153468d8a4e1bda344c15501191a1e12b83368d0b1fbc3d487d30c311a0e7788edb106a06c41c385c90cd51a0666d866c8ce308948384631863a1be2317c70d0d3118763d387d10c3318640d8461b8f521f4c7cf461983ce40bc14646098fa641ba2f5c20700a9178e17486b88bbf0f541c345d983d615c22eacb1320c2160e1778bb28af71ccc7c7457389d61ac22b8c2b503a2403c5ff456b8b2e15aa2b7c4a718e115ae1fa85d906fa154431b45698e9a21422b3c3871f8a0ec22a5c2251655146628c854b1ba91596291837c8ac71a7c179454b8b3e2c4c1778dd71bc607ac14b81b10a873bc43e48eec8a7f00741fc83ca8a730a5c024451b851a07a45b687c8824307ac09045199baa13e42538dcc89f33794245c29708d711ac24583890fde1fac3d4884521ea06ca245c6010bfa06cc223c4470cd911ae1bf8843108e2e2442287a90cda18240d94447908a1e9221ecde90bea379221dc1eb07a62b32211c73b1dce0f9e51981d287573bc47728f9e86f7129c6e3435b8c6a1a721acc23b1f090d5e122863e86ab08c4127821e86a724b4829433186fe3ef20cfc19f06610d46010908e869f07ec21d434d86764242093c5ad024d0d0e1c08002866f3d448214335849633fa197c00d0af5025626e8094842b007c64f4213842a0dc4109432d87fe3212188c23919c90c3e7b9908a861316bc5d043078b46343217ac6591e810bce32c8c0e85e3095c7fd42cf8b6e32ea15bc01d10950a6e1a088148183169c0604279868643fa13ac32321f909c627590fa84db16fc84242678b62437a120c34b212d08b61a590d6845716fc52241f5870243520e6cccf200d06d627787e483570bac534419789ca30220c4c47f17dd06062d28bd482fb0bac5f6417b867e42da0b3c5a9208d01fe297807e82b314d455f414f87ba0e1a09bc2e7023904d62df859c824f19242f54121852e06c2088c25103c9043e25b83b0819713642e186a88193149c37d40c5863a1b5c37d40c1802609040e140bf82260adc3ea877a817b3d5c37f409585ae1aa2047c1a10346023c2fb814f012a02fc09781350192299c06080bd0ac6159c29d8a59018a299418586f5112a21740d181a7034226ac314843d14c103160d081a3029e03245338095017e04d4097808f018202f429d8a590c5e059c369859d0c360882060c36d0b0a1aec37d8352817b06840d1814f0192299c05e8095017e04bc0d2813513c613740d389ab0e36023c2fb819701960d341958a4d021e030453286f5112e20e4235862b14c1030604780bd0e36053c04a80bf025e04d40d081a50346278c26e80cb069a0324533832b149a043c06287c306a2069c4d585f7032e030452b81210222160a090c06b0455043e0d081a306da1614289851114ca295c31886190df5032e0d081a3029e02f404a80bf025e069409a89e309ba069c4d5871b011e17dc0658865021e160c183826d018a15ac289851114ca295c309864314c1031644c85f70342065c0d185730dea0314532410f8346069c0d089ab032e043c2b9846508d6295c30b8a60821f06840d18120819702f40a78095017e04bc0d081a5034604d44f182d7034e26ac38d808f032e043c2c180cb0243144c2888a650c3a295a065c14f0346068404a80bf026a065c05e871b025e069c4d581a513c60b5c087858309ba023c2fb80cb14ca044630a833114c1043e183826d1821032e05e814f012a02fc09781a1034a068c09a89e305ae13740d389ab0e36023c2fb819706161bd4608889704ea09b441c8a610b06119430b8a56819302f40a78095017e04bc0d081a5034604d44f182d709ba))) (q (q (ReplayFast.packedGroup 6 0x3a0a51fc7d7015a38342d28e1a8faf28fc30e8a1f035228fc2fb83a70702002430489ab108e1d2c39a85f50fae2a8409188a300ba2a8c74d8d791bae36cc12e8827019a26f4057845305fe0642551c867191a1e12550caa101be3942550c5f701be33ac3c2461d852e02b44d58aa10246228c551862f1d2a168430e4aa38392219c30e85a11bc52a8653885a101be395a51fca3f143e06a470185f719661e1254fce0310ce373251fca3f1527168470c461d815a3a0c72b88670c3a228c6ed4a858e4a3d2411686e6947f02b470647858f0a28fa40ec73f103929c606f8e6094df037c7144a5d81be389a074c19b033a03a204ac0951f6a044a3c8c0df1bed02b63c8838114ba0f4c05685a714e2037c253829914de3932538ca5d0f220f4c520c4a7148102b652e83d30f2202b41c080df1cc6129c14c8a6f870e1fbc095c76d0fa6000c077812b051d29763c880ad0012001c44c84a7053218244d587ef0ed620e41c380ed079e040452e859f1b0a037c02888151e06228c6de80cd1bc5297644c8009000e3acc6c385eb111e275c74b489994ba169c44c4a5d9d66168c73c4791815a1e4470d85a71bda37fc5388a1f1b322a4c70149ef9d2e219c6f248998b3e39da447ce3f0b3e390240ace630b3e39823c8ce190b3e386a0b5c3811f5102b605685a314de05ac25382990f2220046de83d3070e1fbc3b687d301de0a3c0958342900310644008f028f2305ac14c84a7015a0e0451682ef1dd60a3c3e886338f921fb441a89ef071105ae05685a314de05ac70c83d314b905ae0568a6f02460e0c52a8237043e091451682ef0b4617dc1d38381000e380c3c888991e3e15d42c085f5055e09f470f8e1d0c6629f2056ca6f024617dc1c180ad086e205414c82a502d627b46d6841902ae2a1240ac0ad0bee28fc55040ad94de048c54f8aa1053227b444781451c6202b440a8d76954337fc701837b055a37b254fc867028a228c4d58cfd0f09297652e8d9895371a7c11d40ad874e02b2537ca9f1536168c06f83811b5239841e98a4d0fd21fbc3f68ec71d8a1f4c2ca85f51cce29547288a6f07620aac15784b105ea399254fca9b01be168c7308a2d07a60bbc3ab8df686eb0dd45164a9d8bea387a54dca971533037c7264a9781be27a614b89e91bed2a566e988671ca12a4e6598784951f1cec3e98a6e95170bbc4de47bf8f7e02ca502c17514092a262538f18950f2fc40874a81894e1a0a53fc419066129ee3d087a51d8a3b945098a331dd929e62ae819094ef1cd44d54a75887e4002539c88303d61eac7788a1094e3037c14b838113561dac3f6873500ba016c0328dc510ce275c6f84065894e03bc032838894db01740014a6984523e4a533c7650f91275620c89d482d705ac18d901c94ab165c0048a5494cb0b7c15e4a3f8b2e002451f4a63855a29863d887d114dd297e72488671ba1297620c805d0661296e6c688671b5529661418f7c94af217c2d385a91d51295612b821f036e0782529cef3051d293e38682571819293620c8fee9493017439a4a4585562bd2520cb4f135528fe12b907f043e0784518c27f0485287e29c8eff1105287677f828c943304fc3c687d08eaf129c3ab40498532012250acef91421281625b80fe93f320cc2e8475785321d5a211c423108d223e02f8381094e0a6444787371e3221b44f7c5fd0cd926ae14b89aa86f70a5c1bd49ed852a27a6253846a93af0a5c31749c1855a146a4ddcef9036126d61e983309363079c81a49ab8f4e1f447cf496b855a242614a837a91df17d45e548678012219a451c38120c922860f587a70f62227e0d7854b1425187614a85970012187244dc7d10f4e41ba44cc007108e3ccc3e981e7198a0a3a441c1eb11051e162cb80090f0a095c44bc1e505b60782449c0cd009d223e1c090f8911b1c3431c4883855a0742440c10101f921f615c81e490e7165c85448679992165c12a8ae9042a3dc40b7486583c2079416d8218902b040c40a485f90be16842d28e7e90bf39bc2cf8e708c131ea430447e58fca1e8242ec2b11a9d216e421883f1de23b94837485785ee17d477446fd864a1bf2425c29901d920f60f386c0907703b463c8a10815b02b4413483987aa348a417c4e70235209e3e085750af215dc5b78137071a10242cf8432826f03340048007026d20861ea83ae902b0f5486540ad902a15740c8833d015a088a09bc32f026e014a40ac009019a28ba409c29d094e03b4400d0c907111f963a487d68fc71dfc50847dd83e2040c1ee814f20fa00da3e0c0090f811f662cb870d214e29f23ebc3d70fab07c483c47c384ba087a394c729029d1f060668ee10f7f02c41a381908f5b021404485331f0d10c6218837c8f3b153c82446d38046099c103904d03c6065c369479b85060a240444797810a349c04647958012001c1fc80548f27068c0d380848bb70cfc0ef85db0c711dfe3a587a68efb08140ef470788f210ca347c6eb0d9d18360d9860d107a1e8a317c2ad06f514661e984f986fe417a1bdc28d17d21f2c1128ec51fda087a11dc5990b2e18ba0a2c2a50a32051427c42319f1e076668b8bfe828b2f5c0a2856f0d0d05161bd83830b560a5c0ec849f0b3208c424c849b0ade0dfc11d8185207a10f4836854d04420514347423b893e166424d84990a9a0e0c11d86ed8afe) (ReplayFast.packedGroup 6 0xcda400c2ad16a60b440e84757855e2982089c5b701be01943ab81130bea1e062ce865d1ccd044e3c0875706fe044a3ccc4910b39044e52e879902251d5e03287810eae16741bf865d1c8a0a6442b475780ca167432e84910eae17d46a48e7d094e0a6484d88011b851d5e00483cb079e0dfc3ab8799856210c23abcebd05ee1d5a3c0c06513411c6671582ad1ca51a2615683e68c670f3c833462f909e172a0bcc2ad1dad044e06f8e6480cb02b4089817900ca37aa089c065015a05e408980df1c490f6e3e488351d81044e0bc8065015a044c71d859f0b4638f44f68e2e822705e403280ad0b32165c1ed8e3d20ba044c71743db8b820e0c2fb85ab02f2019405684a7053220041ed8d9e82f305e40328a5c87b7001c11b8a2d05de0a3c3e8876b0fda03bc344838882f305e431742d785320dfc063417982f2019444781131c62169c72041138532129c0328609135629043f7886d0ed60f641ed83dd071219ac78180ed01de147c16b8113084220243c0417982f218be0328dec8b0743e46e641798b0601940bc8a551c69160e0e480650b32165c2538299100205e443382ab055e00246d08e43046e132c34e821f0c6a0f320bcc299094e01942358e30827f0dfc544406582f2169c03280ad1d5a04fc03280ad0b0618cc06f8df48b0704fc0e4817900ca0dfc531873500ba160a0bcc0ad00ca18bc73a4065827e019406f862f1c9a18bc06f806502f22a3c6ea417986fe23ba032c065027d03a61568d5080cb296c2d38e1b14b60ab42cb800906fe129c14c8d330f961f443e48f650ed61fb439a883501de03b40748389070e0194336851f020e0f3c2308719062a10841e5880d100a12c43cc87e101fe05e40b24a77862e0a8a52dc13f14b6037c6fb837f14b6051c4778dcc94bf08dc2628a2c94b70724156886693df038c07c48678b46165c00484a7053234cc3e887c90fda20d41c483870cda0f3c30183c9079642fc24284cb05862efa319c2ad06fe129c14c8d33086218cc5304743855a43ca20bc3cb036a1a6a09fc4170e8604fc2d38e96827f105c09f8867028e375a09fc743082e037c1bf89ef1ca2017c0ba8299094e3b7440090a50f1204fc6d949ef882e380a433c0ad1d151d0e20b862f1cd5105e20b8a5b10ce169c4f78743094e169c06f862f06fe165c44c8e6300be05d43958729156607ec6c347438b4e037c1bf87431bf1219e52d862f10ce37544338a77094e0a9406f862f06fe2b8c54c805f02ea0a648528adb09122b7a52dc417015a296c2d38eac94b718bc0568e74882f295420b474382ea017c2cb80090e621cac7728ab3036e088410f82ef048a4084397843f079a132c70e441781be18bc53b84a7082e297c43382991002296a20bc5f7070616ac2e0862f015a105c02f8a98882f0a64253837f1e321cc400184170ed23b9442287ef01da0a343358387020a041c08182b10d520f963a183e494ef18bc6ff443185322d4a16ac29905a9051e0a38a8e885310a4218462f852e18bc1bf8a7715e62b144d5876b052e06a42cb8009054a2bdc54f8a41094e0f3c07783cb025a123c2428b94952b129c7814a77852e18bc54b8a7701be2a5253bc37f14ee016c06f8e511b522f5c7314a97852e18bc562837f152e048c5798af700ba2be44338ad295f7040c0764af9951e0a5c0d48dc9094e20040a28d8e95ef0dfc53b4ad383522b4a579c05f14ed2b1657982970c5e2b12579c37f015a29dc02f80df1cb91f561ee87d495db132c17a4ae38342063412983368d1310543444ab38012078c0f082ab15652b7626583cc8897113c225837c95af15640584a5b828a296a50cca1905212b4e0a28d92913f07ac44f454b8a9606ba568c05d1b252b160568de110ce3a2a55fc7b103a12af61bf841900b63c6255dca330e5d2ade19286e0827f04fc1778a2c8da71b4c29f4ab58f1604fa559c245014d051e00489bd04ba11440a380b6955b1fb44d54583815a36ec7458237145a0ab4262c583043d0fde26283f7079509e60048c0704c6422c2288279016d110679a8440951f002422889bd180e097405b8a37867a43fa477c2ad0b2e002402f81750e6a1cac3e88a37014d209e34f87010d2d1e161eb810303de00da39ec33d032118762cc8a84815b02b430e873d14ad1d66156873514c11cf630e873d0b5238c4413873d0b52168430e83811bfe39dc14c88570f0a39f473582ad14c20a343e58ee51d8a074c0e8824503de088c6bb82ff0c3a0e0439888a300ba37543ac8dac904f1cf42d4861d15311d6606f83a70012209c0668a79015d1cf60568e37015a2ab42d18a550bee0e047508e8301be0ab472b88ef151e3a9c43c873d0eb23a9239ec3a714aa1c3439e8aaf091e0bcc17a82df057a096c558c2ff04452abe2cc8ff68e7b168c2cb85750b0221cc85f873c955b18740568e6c955729f43ec86530cad295e55585a90b4a39e242fc85f0b46295a555cea30b4e39b23c2ccfd0bee1e12552c8091061187630e8aa50b4202b471b4aa59356187452e88a315492aa611282ef03b52a9614b861d1c7e373c4338e3503d606c44de87a505de2de2550c6e90cd9291606f8e58947f28fc2d085a51c4128fe708859f1c1d1fee3fd88068faf0bbc615461d947e1f5c05685970c3a287c5508a45154719c46104a4580122912550ce970b4a)) (q (ReplayFast.packedGroup 6 0xd444e889e5855a0ac468a49d195160a421a8c1a7034233d466c8cc707ce069c0d08cf5135d018e0d381a119ea1cb43fb835113a20ecc1d8843f016200244d7838106e6069c0d081a306ee06944df8723005600b45008a0f041e1cd4626805900c604945038c5493a326bc25b82ad1a2926be66c82af198d0d463fb81a7034233d41b98365058a0d440d381a513a2289c01583b086a31fdc0d381a119ea0dcc1b282c5070215f40d1858d13ca26bc1d7843f016230441a849e5998212dc67949af870206840d181a5135e279c4fb81250e6926be1c081a70342068c0158735135e04944dc472d986206840d38cf5186a0dcc1b282bd055a2d0461c825d044602d4177843f0e5a30c425884b705ea311a4d6c1a7034606944d6802b13c9312e62780bb18e131267cd81d08f9f074c3e783b0985f069c0d1800d010d307e6738caf02ae31825eecc1f17ba343a611c7f510ea2ffa5fecd0917fa30d260fc1e903de340260ec13d0f123b7260dc58b06e6163c1bb8411042e273a60ac58b0b0a12ba448c8910f951a9614a86a4940f06840d1814c913b0e0444e472d85221cb43e547338e6634ca14fc37706e6083c1b6829f034606946858cb319fa30ec5f781e9140d304602c8734981f32cc14a8cfc981316cc7834bfd87ae343a2bdc373034e068c1b6858f0b0a005c2d48167189a15ec21c4bf18e663bb25d6cb77051d2c2e1f68f6095cb1ebc7728d32946b0dfc68f4a23834206945728a2313f727ec07b8a3495cb2c2c5d680f315c92c2e07a80f116152fbe14c8cb297cf30ec0818cb297b72f9c5ed8d1a97db1a841864be797b634941eb8c369683069c0d08451168107761b9837703b92f961c08d2e97c70e0c5f0c58f0b0a41542194bdf855e30823a2c6590e892f760f881ef19ed1b6e36d863897b7439c61f83d51a692f5627a82ef011d1fae3f787eb0fda1f4c4228595051e1b0c3364b0f8b462c3a08fc2e7023d13b6276811a97a70f3c2f74bd187a6159a5e5c4ef1fe12f2626686c89783040c8654bbf89d61262426c84510992ece27384ed09312ec627687169757139487d4ba989c63afa5c8c28501b928e62d18bc086430c8437d482b81c6039c51c8b9105c6047227fc7e1105613fa5d1c5b920992e862d381c2972b16a40e1407b88f201ec29984388a6b14d437f428988fe0a220b8c16d02e20c6c82d4abf96722afa5c5c5bf04ed2e2616e8f4a830f0ccc0c34b838c9a32425bac14700151ce62d8859c8e171c2c39c47158a4615441be425b83d21c540d8425184a208040ef424f84b6093a5b9c5b920e618e2434c01710d12dbe74b8e83083236ca5b6c5250a152dae2da863a94f3003459240af815e29e40594b638a5e3e1a5a8c17102a10a2614480d8969b0a343e58ec7021d2d2e27786b0960f167c5834b3f8b3e192443dc6230c3e0c9443d4b2b85e62f6417a82df0b421ae2593c52309c215341be4b2387460e947e8849a9643153c1be4b1787460e84270908894bb169c52e4af587021cd20cfc71d033d0d4632e835084ef006c13b45eb803617aa1a7c371069d096612c89f287ef16ec1fb4ac78b722bd2093c59f024d0cbe00c832e910b0044442453f8b6214fa187cac7061d2ba600680cd0032014a2a5c1c70a96070a527c2571a7d09565278b1682df2ba410a816f04aa0ce469b4b1f8c7e2c7685f8638849f093c1534b1b850e4022308c6110c712c5e12b8af503c23ff46064b15848a05e243ecfe91756053a12fc23720e109562de801f04aa332443e825e901b004c40646d38b661b4a19bc023066d2c462d982070e812c0e00f85b316052c3e105800f0389097e10a825504be351a586c2bd05b617c2559c28d17d21f4411287ed15652c2614c8e14943305d41568a18960f19242f44b05847e189a581ccc904aa05bc10a821f05fe08146a14b01855a403257fc4e10d35097e15d825f03c92bf614980ee94db0dfc536468f8bea1a3a57cc00920fe095c2dc822303ca0ce41814af78aa22b8e3248fc2847b08f456fc2f904412b6e14280da95a70abc48444c5898a0882562c6490bd92ad62538ec08a970a4c0f38efc835f07ac0d743e787ce3bd20d7c54b1dea0bbc1108223044a09140d78f272031152e3e587c91d8a3bc42a59018905b3c2c41688469567329c3134a9f9e2e34ca053c175014d2a5e08180fc8de3129c3784a5d800e29723b8c77105192a3e11c90709513079c83c46f1804e040c3784a5d94ba08e41b683731f91297600382392139186e0898e408af70a8c11c81c689231fb40a741138b6e0194089857b052a00242ce861b09221fbc1e583cf1a451c6615887189127002400388928d4b1a94508457b8b6e01942ce865b09221e446f6811306fe301c6e68e1d00be15ea52ac05f02ea29543984a5b80be05d455a87308c331f4c3d480090c3129563ba80fe94830c0c0474277999e09da4d5c2c1181a1a442ce48ef99fa1a1c7354857879e41e2427c3dd03de053c83e9078905b1cec1f34277a11a413c0fd882d03c6071413b834121ca0a9a400c1fd1f9d00e6872803884f3342c84d8db2822709e408980650bea219c70f45839e22200213cc113109e037c6fb885701be09e41bf8583108d215e032800706fe215a433c65d1e8d215e423873b1bda2004701484f822637fa406d09b046e1e4a19bccc904aa) (q (ReplayFast.packedGroup 6 0x6840d1819e8b1b15f41b6858506ca15be181850b011d0a860068c2f17c61e4a14fc1a3034e313212ac0e31195067e06f814a828716a42ce41258b160dcc35c8075079e069c0d1836d0b1e16141bb8365034a0af40928c4d053e09540a18cd118a633644d786a11522274c186806700d230c45af8bb5110a42e20a1c29f024a16dc03a858b034e163c0d2814309621ef41de85a90826003c027800b03ce019469285711a51050e14f82ad034e068c092837306ca0af40d0836d0b1e16141bb81a505422bac48389b913ee2944269856f096a131411c8f7d0dfe2bbc0a18521033e17e4211456f834606840d38907189a31b402d8758854306942c583730d720d9415e829f055a0a840ba856f0d42408c677456fa04633ca150ca2b01e62f1214fc37306ca0af42c586b900ea069c0d081a5198e343c12a8d1505621a845e68a2b15e22ef407983b5178909561b9856e824b0dcc1b282bd0b161ae42db81a106da0a840928cc71a1e33dc14b87bd06a233840ba8ae10d4208ec68a412586e60ddc108836d05420d9415e858b0d7216dc03a81a7034209546688cc303d60a5c56089c3165a02644d78b33076a049212ac37306da0a841b282bd00ea069c0d0829f076a0d442c682ad04aa2b545bf8099139516362c583730d7215be1b282bd0b6e08ec3de43518342068c2c6429f86e60db41508365057a162c35c85b703420694385812520460956156858b06e61ae414b81a11a0a337c68086a102ea2bc2092c6590d3502f663f8c751926287c63d4075817a1a4c03a40bd80ea16c405e83cb0012197460a8498817b0dcc1b280bd09960b0205ecaed00ea16c4622858506da1ef42cc80bd0b46167c2d0858b06e61ad451a825500b2120414f81250dc20bbc685874319990a7e133829e84ab162c1b980750b621ad43de85a30b3e16842cc8585155e04941e48009182a126a092c37306ee0f0431a8629043e17c42f98f7880eb01d411585bf0f7a008c1b98365024a0b0434a825504ae184410f4125988a01d2049c8cd1aa501d60d381a50f6a015c03a8093186230d461f8c3314e630b2049c37306ca0af403a87b517ba04941a8809315da26ba1a8c7b517ba0dcc1b282bd012643ac1b98365057a2f742c5836d0b1e0ddc1a88d0f19ee0ac468a83dd0cb216ec683859d0b4a1ae41508f7d052e2cec2e18b3c8127069c0d2809286a3069c0d082ad06a22b0c4e28099168504965ee806306e6069c1b281a518fe31d415e82ad0127273c4e2802b141101d63da8063034e068c2c78585189a024c002875100ea10e40b381250ade341c62d8c7f1a260f74415c05b14fd04960d381a518ce34946498d4d017610644ec8125139115be2b781a7034a07bc41583dd138e282c0818c4a905707bc641884f18b901d61bb858f000a1d447be81a7034a015c61f899b00ea059c61b475184722e8203ac1a7034631346128063185200141b9836d217a310c03a8225054606fa03ac41906fe016c2c581a5157a3b74198875100ea30b4071882b0b8e28324cdc1a7034631342c785850871024e0d381a3189a1ed4031858f0b0a024c005899b0b52059c0e182390871266e0d381a3189a06943da80570ade266c4d189a71352267c68380650226070c11c8d12935330dc0328113038608e4621499f83de267a4d3cc8300ca044c0e18239192d268e69280650226070c11c8d4c933f1ed4427499b834e068c6268c5d00ca044c0e1823918d1213e0d381a1034a02ec45589b7133603c455f456f834e069402b837306da0ddc1b28c31198e33446298c75133e07bc4d44093834e06943da805700c60dcc1b6837706ca005c2db83c9217e15bc6188cc719a2332c0498c748adf162c2c28017095e069c0d18c4d034a015c4d1856f186a343c6528c5b18fe0f7405d84a713b515be0d381a500ae269c6148c9318e215bc42749a78b16161400b84af034e068c62681a500ae26b40498c67196e02ec08184a7134d26b60d381a3189a3094616805b027e105420c90bd1885024e0d383dd03de024c4d4c0bb138d268e0d381a5186e320c6928d0718ba32ac05d81ef0206266a4cfc37306da0ddc1b28c3119a20f7466547b586e6069c1bb81a5042e084400e800f00a1018e0d381a100c60064517472d855a0a5c36040639682018a349c5b10b421ef21a8c373034e06841b281a5055a0af45048ac3138a03cc0158b45076a273a096c2ad0989049601789a280c7333403186591a5e1cb40d381a119ea0dcc1bb89d107aa04945ab8d072176083c67c81e907aa069c0d08cf50cb22d5c68386930f9619645ab83d5217614e467c41258e5a34bc4e883d700c60e040d381a119ea0dcc0d18377042e2ff41a889ad0b1a33bc349872b00b204940968aca8d27069c0d08ec51946073c21f87b486a32f6c1b98377042e19641a88585005a00bc5ee8c7d002e16a40e18f5d0472267c24086931fed267e0d381a1034a26641b98365135203dc15e899e93a3018c32c83511a5e1cb40d381a119ea0dcc1b289d113ce0af451149e78cb20d441b981a103460d94258858d057a0dcc1bb8217034e068c60d90eb17ba31341568ce118b6017444e49d180c616bc4e887bd04ba1c3411d85d70c7127460d381a119ea0dcc1b282bc86a3162c2c7841116ae102a031cd2f034e068467a858b0afa133403187b10fa2) (ReplayFast.packedGroup 6 0x204e42e9020900f16b42cf8ac48f6b0a5c718479d9bf607bc700479383d6359a3c4c44903491c8e21783a48e2b206c40346db8b7e09b487b854f03491a1e2a785230956112c0d2829f1eb5199e056859c8c23074c2fccf2d01fd17ce52e800a8bd711b41fd83a08b2315541d0846d0af9163e24c879d0939162e32e8f5686e716841d0842706e5016602c84988b0b0024059405980b22c8a01cc0590071093e02c824e8afb016458b457b80b21c522b7c059164d10a602c84288ad70164343444b80b2112a2b2c0590ad5134602c90c286230164188424d80b20932257c0591fa1096602c8258872b0164860437d80b2350a1bbc05921410d3602c834c86e701645cf436d80b22e6a1b2c059172d0a9e02c8a4685430164268429f80b2285a11dc0591f19069e02c8590834b01641be41a380b20a9a0d0c0590a46165c1be87150a9e1a740cf83c505be177435c418b80b2165c1e6854f21ee12643ae85648297165c2fa86eb108621144448667104e1b2a0a4cb11176217aa049c017172a21a42d181670746185c2f685f10b5e13ac17286b48117062c81d406380b216ec29184cb21ee2c841e6405980c601640d081a301be281c0a584f505de022c1c085f88117022c02cc0590be6018a045c093011612c40a48caf00c633341b981a106da0d940d280df0932196c15182c1053d0526049808b195e2f9439887690292127c42541498126022c66680f517ca1cd465780e18fa234ca045c4b1199a052407980f501160dcc0d081a306ca0af45288ccd06e606841b681a519660a8c070870a8117022c7c585bf004606940d3888506e60ddc1b28257208621942d48a8f1355085e2d88f36833f16ec34b41618b2e0edc1d0414980c6069404581a7110a12c41b981a103460db41b28149000a0024011814d057a0a8c3c9808b06e60ddc10b816110d21e220a4c08b09623ca403181a5034e22141b9837706ca067c0a485bf04ae2b1c43282c1163e1a44150414980c612c40458ccd06e606841bb8365034a0af410b81610f12005c0058149140603dc51442118b522ee209dc735024b1f4481040939a5e018c06f808b199a0dcc0d38365034a22145038059024a2f9c46c84cb1a8a0b041588092824b018c06f8a0700b2067c17785f880c715f41b6858506ca018c2b7408f8e462a3203ac5a50745018e045808f002a018c64682111a8a01d45f28ceb00be1cac7b290f90ff215f42c784550422162c2668d2f199a069c0d081a5140a12dc08782b5137e28ec1e78d0b005630ec00d8050811f33ac045823b00ea2f941088ccd011e1cac7638063024a31b464c8cbd02ae04ea092c10f079e15ec66680750422162c2be84cd06e606841b68365034a0aa41608c0f0e15023e11d807517ca018c04740bd8cba1252047c07519ce307c09d8c8680eb023c1b2857d06da16142b7808b0b6e01d41ca87bc811f022c1b68365095e023c18180bd07da01d205ec36d06ca12bc0478303034a022c0d3888504220dcc1608377017a3ec404585a90b1e0ddc0e1875104363df42db86db0b3902f62db81a50116069c442837306ee08641b68365011e0c0c031821105822d5409280bc895f0d9410883730582069404581a7110a162c2be81a306da16141bb850b0cba1ed435b85b70b3a0a8c2d4821916aa1e243088a6b1692282459680e1095d18464f28ccc82c318440b047b58b1a022a3c9cb0b090e16323c5c5a9026918463088ccc8f132f7461f8c3303d630d20b0cccd034206940b046118c2203dc07a8f4c8c2333340d081a5141e03c4564458d8b623c1a11dc06315050846045858b0422163411d848f16562be211dc58d0422022c5a3823a8b1b0db42c2808b1366169437f8365011e1d14181423b8116162c2be858504762cac285423b8422022c4d985a106e616a41bb82190b1e16947be859704ae18e40ef8fd3044508461b98365057a022c4d985a10b161ae41b6823b148201644d98597011616842c583730d7216641b282bd0d3612c42d483770422163c2d28f7d199a132c2c68cfb1a12287c69a458d999a069c0d28381113a2ebc1e7843f00ae18ec58a8bfc895f32dc3508cbc8543022c2d48f44853f0a6438540a580560292099c00f1471022e65982a10c2201642c68c3b1a3e16142c7808b086a0a7c2c584af082a33340d081a5094e040c4098a3d13fe04cc66f46118b0a347c2c7808b086a10cc1bf8415034e068c5898c4d05de04fc5f88ca08543163c2c2808b086a0a8468f458d8116162c2be81a70342068c2c78585086a2f845ce800701090d462588bae8117022c68f413b999a1cc43c5813a83bb040c0ba89f483732aec52d408b811616341a88cea81170dfc2c6808b00ba3b743c4806300ba33346598c8d02ae04ee0ba813917aa04ea045c1a7034618442c680630f26048c1bf837306da0ddc1b2808b18ae2a0c5f8408b8b1a018c3c9808b191a30bc666837f00be05d452d872b09ea3d9404781dd05562f9c07c408b834e068c0458c2f044a018c1bf8c8d00be1c9c77881b88f270bbc3eb837f011e01643938ef1034e068c3c98c630116089461781b88f27069c0d18611989a318a09dc175027516362c6861105de067a308cd1f0b1a17cc02c837f0bf31cd43e88bef051d17ce0d081a301be05320eec1a70346022c14f82a1010e086c00281dc833f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x20741f14b9d855a2e72130c59700120f2c2588ee304c21a925eac0650b4639b23cacb9b1d0109860f387cb04c21e525e6c0651c192f160328ea0977f00241e68ad70f7d26fe1b88369048626fc1104bbd852e102a5dcc4e90af52ed62368b551455142e29287610a152d562aa8ce28a5314a47c0499b8a9e266c2928f7a8593266c1c58c5900420b2236dc52321a61b6a4cec1fd16a9102e0f881b0859315e420541a18b32068205fc2c9017d1c6638c899c93b314244ec4a678cb63cc20f2c5b903c928be16c8a66934f08d451744678b62269a065c4670195267e2a0899e811715e40454b7580422dd2394c37f0e512e7e5cf89e097630e044214abb89d23eba2f5c5eb15751b6e01186da8f270b843c94a238022288a5c5c00f171517ae2d085ea97530ce481b4b738b6e3fe2125c24b16e52c1e2378ba886fb16b458342518b66094213bc00f04ed0b6e16d837c964311445904a478cb6291a51ac5251469266e274899a8db3149c36c43f7803a0fda5d7c30f1dbd15961f885649743092c1194adb88fa012c56d45f3862217ca5cfc0170b521d8c8688626957f16c455f4897912e3a0a5cec2b11d0d2e5e7638b9707612e6e2dc889780122b1c12b907103c2225c1be8222972f3b147b280fd005e07425cac2291ec52dfe7ee83de96db086410982db20852d7e2a780df16d92d0e1528b42969f15542ab863e968f11c431f4b4599e2189a065c4d901952d0e10982ec812b0ab4157809493c70ab46d149a5854a0bb238ec51d0e3a180c82c86f4933b388c1578e2a93330a5c14c8dfc8f3b0d947e0464784e6191a3c9c27f1ee913ce27987930f392186292854d03491c8643089a51332028c4ce408f811e1c8407b80f513c52d062dd84cb07891a06340828e967b2b8459dc50703490aee127822285730aec15c81a295bb00842dd8adc96670a5c3408eec965b00240038a2b0795029e02f80a6964f196c24e407d8f763d7c2018133161e082c03e805716470b8c809434d8b4e2c4c1a690609643008480d4b1f80320334057411985ce046258cc4b702060f5c609810e962f008c2df81e08127082c20180928bd316c41f685a10bd21aac27589a6957f0fb455f49d993b20c04512800b02a602ac58ac3471e1d1e4e0f481f11c091ade11582c28c2b0a0c30a8f7c89e735b43c98d6485d713cc17586b693bf0a7476081eb13be21b257fcf030cda1db44364373802a0dca57cc3d31a452bbe5a586b109560e8a432c28710c92b161798f45158a0bd2575c3810b29062e2cc818a958b167c2cc8197177e3e4218bc2a512ad044618b80230b7e1dec0888ac495c3127424d8ad5898e2b2e25681a49593017460e4ac5a1ca068a561c0ef02aa0542560c0171615276e1e989db1db12afe2d083cb079217ac55dc5a114552a460f38868951b02b40054789889a1e22054c47301511d1e3a3876e91032ffc07f87798ef221e2130cf65110107961308c0d068a0792545c2b116992a1e2de81f90572077a541c6a1096e0ac45434a7f856a1842535c65d2049299e160835f054529462c38f6a948f001c0028a418b76132c51ec49d093228ee1e690f70a9e148c86981a49473196c26586c8833b1504269819d08b60ea425dc7df103e12ea51ac54f08da0692517c22f216a068a515c5550af928a62d080110a7e3d7c5e7826709c214ac2aa85eb03491a1e1f685b10b42132c32d83cb078a00140048b0b0d0e1272513c5a31eb1288e2d48276942f13ac57f4a0f89d60bca30ccd230c321fba095c37f02550f6e14c83db202d215e003828d141a1f2c24f874910ae0e8a506c28d14ce2bea0a4c403002205247af4a0b885e1eea446c5b511190c6e0a9814d06364262504c41920f502a605486d6940f1a8482949c99392073a142c5bf16a9035614280d494070abc7f4484d8d42405442685d09403424c4ffc24f043d036614280d888130154027847d081127de114860c93eb053476181509143124445049f18c96112484f834918d5279e87185d093cb0abc5f649db8962409c1c349d9a07a14241bc830100fe0542186cfe9061a1ec43318b4e93a719ac41a883e8317062c24e49d18bea3c8a4e7ce431397132c71c49c9813600d21a5c3cd21ee08ea13dc27b218d06461a58190909f138c1da884e938f001404649c5803a2f3c1f78ffe938709ec06c49bf86060cec10f49b9864a1be21a4c3490e25098e25689ab1352098c7ec865b076a15d437649b786c61c4a4d7c05d1b31098e25689a913560ed44f985810afe15d42cc85a50b42126c00480ad099a11541318e8b135b26b46f58dfd143e385a4d6ce391cea29cc75546959bea38947258e5f14e6393a131d08b04c61a5460649ab873e0e740038599093526a624a84970b323f1a4d3c5a116163c4c597800505d23c3479449a3874a2c641ce437d86720df218cc31907cb0bfc0d140cb8b860f94065499f8752110a227c74f0f91102e205844f1fad0c9619290808323157c0c8499b8a5611d40d246b589e60bac35a40f1933603c450780f7141103c607880f31689266e56489f101ea2b0a321c4630c85227632d84c9093900e600b80230b7e07845aa8869172a0d0401c4889874a1d8c43946c580460b3c36281a5098e11347eb485d89560692427c46f0821209e0048005095613c45d985990745206e15a84b701f9) (ReplayFast.packedGroup 6 0x20fc36386e90dc23692210cdbf0b3e36f429a85430bfe0f6414b81b10f4a3b9477688450f4e1fb41bf830b871219ac336830b0f3e1b0c28e86f5112a202421045ff852e01942cc8acd093e1a5414b86c103621e843d387ed159a127c2ff8d231b76127c03285990932165c265802306de366a2ffc0650b3212642fcc5f9055a0ac46d884cb1b6917e66ce8d9f055e132c4f145438a6a0a5c6df859f1b7a0f4c2a18af9070e127c2fc85ff03d636522fcc5351b7e167c6de83d30a860e1c24f80650b3217e4307869589621262307c8911dc517e629a8dbf0b3e36f41e98543070e127c57c8297055617e42ffc1b10f423b1c2ff80650c13166424c45ff89623b622fcc59703ce07c40f1801b1ab1150e55685359b7e165c2cc905d1b5912fe03284be8a1f00847ca44bf8996062a250cac50e1a29f4261860f0c960d921e8c4a107a20e1a25dc06502c5128e14a8d411da5119600a8427073d101e1718f4a875315041d484cf09750fd623c80d687cf167c3aa43e38a862ef21d9d0731ef902861c083b30c2203fc60b877501421cc21d9c38107c61fe41d980a3013e3b5a1f1c73b068602740e9435b8b421f642c38b2a8677410c2dd835b04d90ade38682f517561a62056c3cf154d021615783e680cb02b403280850b5238c20a3c3eb09820f2a056c065010a16a40568147056e2e6c73442b7815a051c04285a90b4226b20a3c1470012165c06f80c7010a16a41528065153237546ff829900be05d45cd890501d239aa0b7c16f056e2d943328b70856f198c3308b6682df2d745ad865f16b104862bf84e7065e1d7a032c065039205ba032c16f00ca29ec032812102dd06b6216839e80cb05bc03282ad12122a4c042406580ca02142d08dee80cb0adc14b80850b4216a403280ad0b2e0024152833b07c60f2c83183cf071a0e441098d7103d21a945088b35166206b448f8b37055e1e9c25184a50e9212fc524803510461194404841e87c702142d0833b09962b4c723433b810a16840568e3a856f02142d08a6f010a168405682b701be397a15bc5390f963d9415680850b2e002415b810101fa12c41e582bda0c60fac08d42b7810a168415682970d82079c0f482b71b0905be5cd816e83bb0c9c29a41bb855620f20b7ce03052a02142d482a50b421694056816f1d1e3a34304886d01be1a5471981bb1d220b0c1589015192a251c2ff885a83770a5405680850c1221b42d28e8f0376127c0ee86690d3e0af474989b905ee17d44ac8eee857b02142d085a5000e1c34179848f0e8a2abc298858104c622220eec0850b4a02b474785990dd21bac749870d0e8a1b8424782ff05e6299417a41bb810a16840568e8d0b4a3a3c760866d0cd63a4437486eb0d3e3a4c179848f0e8905be04285a9054a165c0b7800701be39445ba8af31bad05be0048295000e037c7288e3516ea375c0ba8905018f309c7d0818e810b0cec06f80651cae0af404280c707c607740b78175179a0a6406f82ad1a661f2c76281d3048a088c2628f4903762412063c1dd02de017c5e6829901d207740b7805f179a0a64063840700ca0bdc1fa81dd02de017c3998bcc880f0194056879487eb2e6c1558e8915da2e72042c08500ca165c50f889687c70194736434182ea17e2129c1eb04a50cee0328e36857b01942cb889684c30a545298a1084a73b5450842278f960a320d6c7cb0f420a3c5dd81ac83bb051c03280ad1d3905be0328dda823b13c438b4119855e20b2084c1eb1df63b8a053c2af0a3502165e285a300ca02b42cb800901be0a945ea8085052e395470580a705560ab47408b1103c63ddc0b78d7b0232094c6ec818d03b9029e03280ad1caa167c74f8e0b052e165c0038ee317d21b043e587d1044a08a40f38f650442087c6db833b014e35ec0848ae911260334203811d06d21eb2084ce551bb206340ba805f120a1cd2053c1e902063a0407c816f02ea3762042cbc517aa01942cc8597010a17745f583f90212029c2588ee30f963d946be80a9952e3832053c2270012165c1e68065178a2f5404283f90b3217745f5810907ea046c2d182a501be0a5c6108225014e0b0c385855d0e7a0882053c5970b3201945e280850bba2fac0848bd51dc60fe461082250f96089c00483cd01be167c0038285162e09141a080a905820da43d682611b4e029c0b78d9084c301942cb800904522914053816f1bb9089e0048597079a01945e28bd5010a0fe42cc85dd17d6042406f869b0d2e0d141138635162d089e15e8369044e01942cf82970d8207a46bf829700ca001c61086c1044a08a40f48d5d0f5a02a410f42278b3e01940038e8518420894114821f1b5e02a43d6410985560ab415882851e5e3a1a042cbc517aa168c15280df00ca165c00483cb07921304265843f04c2046c14b808505560ac45ce8f771cb6384c6c082450206232c0b7872f1bbd02165e28bd500ca165c00483cb0962098414b8485091e0f242d182a501be3b8c3e58f65010a28fc6b48df3195a32a407e80ff18421b04084810b005e05dc13582270fb62e3c5c688190a1e12a2042cee30f923bc43e58f650b3e01940038c95044a2a5c6bf8a69043e35740548089010a11b460c42618b2e00241e58485091e132c5e28bd50b460a9403286d305862e740138065015a0a5c5c08b8516fa098426a850f0952)) (q (ReplayFast.packedGroup 6 0x5d46ed442986fe01a40758e3709963a941dd82b1076a131c68e8d2109ca17dc258802707e2069420985690a1a162c2148e0d105e179c08188d511a623141ef8459083a15243518aa487e30dfc1e78ea507e211f47508b4b0d422ffc1ef88bd10de00a44fc456986fe01a46dc802701d638dc2658ea507760ac41da84e50826167c2c583930bce01a41bf80eb0776162c1da83bd0ad202ec058c0b11bb515a639f88b2872703745c8818906e23e5a034c0eb09ca01a42158425098e0692034c0eb0b4a13942fb8bcf00d20e4c1ce83ed07d2131c26581a509af1434417839d06fe2d2c2738e1d1c321a844be89771306237c22c84d7083a1c5425444e7873a2d2c41783cf13e615a433987d703e238fc14e810309ce232a339cd771b12361414e83178d420c5a2b4c6731aee36242b48d848ce719cc3ebce771c6239ec3bcc6a10206237a339c7790ce638fc2b4c56914211de61c089cf0ce71f8c83c43938b4a03ac272839307420fa456a44fd91861f64469439380d200141c984fc8bc3055c701453d9b3236b46de8db313be370227ed01b01d501fe03f8b4480d3169407583b5073a0efc03441d982062292034c4830b39019e0ec806700d224ca0ecc8f300d6239a075c4e506fe0e0474e80eb03b2145c08d41d981d60dfc1c08e9d09ca12c427e84ad034a13243d681d909d913f6075838106fe3a742d284e509fa268c7af811a89fb03ac1bf83811d3a1394258842b034a13243d681d9105d03ae1c08e1509fa03ac1bf83811d3a1694272853d0bc20694215867313451cfe5fc8ae28ce70e041bf8e9d1ebe360c323c1031c71179e1208ae28bc30dfc1c08e9d0b4a109428b839d13e6360c1e783fb1cea040c75581f1053a102c4e785698d42279a29ec38109fa03ac1bf8e9d0b4a139424f84ad0902120c0d28457084a145c6c18103021a273c4e5853d07f619540b38e751812188c30f829d1d16089437484471ec514f61c08d2d1a6213942fb837f1d561a84358898d12ee144420e880b100a218c3f0853d0a76265c4be86350c52250c42a89908a2f10941fe80110f0513f60758381096213243d68e391c2a040c6c181d98702385471c837f1d3a0ac414c80fb1d56052404982c3054a251a07dc1d91a6503ae1c08e1506fe0e0474e84e5096203ec34f80eb085610940d284c90f5a38e426fc2b107bf03f43bc867c81d703ec34f837f07023a742d285f711a603ac46b839d074a27cc28b83cf002239d46c183df11aa116420e880b10c6137c75581f10ba215a401b44df8b82179c2f088c70c8e23721efc2a1109e098c24690dc81d7234c07d869f070234b4698837f1d3a139425680eb11aa0a842aa87db0f0606040d28673118503ae22c85f706fe0e04258849f095a120446d85110a7610744018805101e20a43f0844309fa024409183df01d6230c3b3816d09be0f3c0c043df824604a409788c51e92233a07dc3811a5a34c41bf8e9d0bee237c3eb849f095a120446d83df11a61cfc3ed88d501f61dbc3b2884a8fb70dfc1c08e9d09ca0a842aa8181034a36ec23987d980d2229239fc8d30902236c256849f09ca17dc07588c30ece3d9407d88d5054215543c18181034a19ce03f8cf108e2189207dc51106fe0e04258853b08b210744018805101e20a43f0844309fa1a8c4e7817501f50f7e46f87d70902236c24f838106fe3a742d28d2d1a6212c41cc8425071615f451588d10a6e13242ab87ad11aa136447186a11c72116c33983df01fa1cfc3b788310eca145407547d787020dfc74e88d70cbe198c47088cb09ce14c421783211b7633c481e88c302ae3972273c9f3054913961c084e309ca138427387d700ea31f400884c11b06385471c810311ae237c33182a511951f5e26081f48f9f1a8447e47ad898e3aba3cfc23913c11e562538825107d1d562df84990a6a12723a0c5bd09ee132c29a84988e6716dc80489b721511cbe5c190048d231a4485745e58bca2c6a38bc5a31019173e1b38c890b9d15362bb854d08260f1236dc2b50db63d3a37ac2b520561b6e807867e8d8707bc2b845cf83de173a34ac6ad041a049a341c2e9100d07de0fb81f9034505c603281708bff01942cc90768bf3165c31c863b0a87156c38940cf803a12fa057c1a3049a006406780ae8a6b008c36d451d856a12dc210cc231db10f662058bfb1d910c2e5678ab48467068c127823280770ab41e987cf1db209143fa803b0445075e6df85a50616167c6de8535052e0f6436081eb1b5e079c2cb81f103ae35721ecc53506160a5c6df859f1b7a16941ec8daf03d606c43d087a51d8a3b947768a33039d0f66155830b0a6a36fc2cf8dbd0b4a0f6414b8597177a06c46ae81e70e810f663d28ee50fae3bb2185c5351b7e167c6de82970a860c2c0f881eb07b23b8c3e587c910e21a0c540849f1b2a01942cc849909622ffc6ac8d971b36006c25f43d98a8636fc2cf8dbd0a6a0c2c0f5859703ce07c415583d91b62356c00e8421056212fc6da44218a8636fc2cf8dbd0a6a0c2c0f5859703ce07c46ce83d983c60a1400d8d5e86170c2c24f8420861736fc2cf8dbd0a6a150c2ff83d9052e1b040d887a51dca3bb442287a70fda1e844388ef106fe166403284990bf20c2c032859909320f3c2538d9709620aac1bf9043099630f431a8d9b05de16641588679202a) (ReplayFast.packedGroup 6 0x11a615882019c1a036e54b874720f102a61bf84c706e6066c7538e371d4a13040f384b109ca1c0c06d8e83056a40ac3d887770151036e1bf8e371a3a34842e080270702008c10082050d8a0ac416780db1e961434706810311a222941ef846909b22dfa272c37f1c6e0ac433f8e0d10ee1ddc54b437387da0dca26fc2c31199110e2b5821283b3047c0ec4357804616fc7e742879efa09f41438b1683bb0194005419b81d60dfc258865d0982131c26585b70b3a019426f81a50892066c81e849b03ba139471b8e83173a110c17786dd06ae3c7a272c4b101d6132c26084c709be06940ee819b089219742db859d07d20f0c2c68b730b52433c0028213073e11dc635909f0e02091427f84e51c7d13fe27f899112e6171c49644ff89fe24842e1892a89ff17242e2897089cb3ad436d8e9488870b0c1bf8e37173a395c4de81951bb60fc60ba890683bb11241bf8023187a2dcc1f98ea51c6e0ac41f8419b89ca03ac26084c709be069422484cb06fe12c40cd82ab0586008c61e8b730885066e27280690cba03ac2db859d09be120455787010982131c0d2844909960dfc258819b219e3c3417485d70b1a0a1484f8ea51d06091436d419b89ca120407584c1098e137c0d284cb0cba01a425884ff0dca07740cd44ff89ca01a432e80eb0b6e167426f8481155e1c3c38084c1098e069422484cb09620bbc17d84ff0a020fa42c685a9072e27144178c3d168514061bf88131d4913fe0d1824f0ca618ea0cdc5b70b3a2abc38086bb0335139624f80eb0982131c26f81a5089219742db859d06fe38dc1f4858d0b5230f4272419b889216dc2ce837f03363a941f4858d0b5230f475a8e7b143e3a620cdc44908ae0ac4409867f12c625944af88ed10ee14ec38d819b0a2a04bc3bb84ff09ba03f2272c381139e38fc6f68e3113be38d226fc65d01d616dc2ce8065099613041bf84b10b0214041b68ae10a5a3a9471b86df0dca1c0417788128953117404c848d917a197c45f445d922e197c48c40b1816211646f38dd71bc61b0c6b1445982ea2434454809b120502c66fb8dd3016235ca221c3f307e30fc46be425987d20e8c1ce800504b110a61728f0c87870fa400e8f8921da165c12cc46d1efd05be0b7825907861a8475c8e7b045237021e1ceb31cee08a46de42599306255c33289948333259c4b08665128d05de05d88bc81d7096432e85010afe15d4075837f07023a7470a84ad207a126c72e800700ca335c1d28e39099a36ec29885330cde055c371890111f223fc39e819902ee239212cc65d01d601a47fb838106fe3a7424082591cea123c284865d083a01642d08eab0786089411082ef052e0f8c1478d830f961f245928ec51de2227c74543c387020dfc74e848f0cba1204034850904b2107402c85a11d5639d407583c31d5e433c3508983126a326c370899505de19940ed43c387020f0c6dd837f1d3a123c32e848100d2142412c841d00b21684261836508ca0a8455543c387020dfc74e84810a1209641c08e7500c20f0c72e441d870239d472e837f1d3a00546dd83c39c2a05b414e8157054a23aa1aec3fd034905ee0038065074503ae386855701d6001c0328485099a138c1d181f481d71c34380806906fe0e042588e9d1d5e03ac2cb85a10b523aac8678e750cf221bc77888351c2a0e0475586a11d5a0a745088f93081640540f381eb0c0a360c7458991003618ac0f040eb87021c34757870109623854075817b14d63aaa0bdd03d093e1a8433c886f106a355a075c3810cba0dfc74e8e150e1a3abc0348ead0aae1c042588e5d01d6127c27084ad034a05ec1c08eaf06fe3a7400a8427074211ec1fd8eab0d621a8433c8977132221bc301856c82f736ec0b681570e0a3aac35887ce81d70e0472e865d06fe3a7470a80691d5a1c3424d80590a0205ec12c80151cea36ec0b68229053a055c47588e7063e03aa192c3811cba38546dd816d02ae239214dc3250dfd09ce3528e0c84cf0dfc00680131afa39b40c1ca97052a1dc2075d101044503763df80dd20720d8c80f40b182061c82034c06906fe02c425880eb00d20dfc71b84cb1d4a060c35084de830701a41bf818301633a8405880eb0996099c3418f0c84cf02c41be418386fe01a4133850d016203ac2658ea51c6e139425885c10d421ac44b984db1642376c1398483091a260c4c682b101f622042548175030642c440b427386fe01a405880eb1642376c2658ea50d4225cc26d82670a1a38dc68e8d210bee12c47a38065174a0ac44bb888108c2060c552841c84cf0404058806906fe03ac2658ea51c6e131c27284b1034a099c75086b10d4225cc139865d06ba3a0c61e844b08e211cc1588ddb132222f444089650b8e025c496829b12850d76058806906fe03ac2658ea51c6e12c42ec85711cda079c0f7905d1afa0f0c007805484e703ac26584c713e1099e2cf85b10caa3c520aec1031c1902c6075806906fe38dc2658ea5077a0ac41da83cf098e13942fb84b1085235f413383f31d422d2c0d286a111022ffc286897d07be05cc43b886f02021d4c41985d10b96079c169845d04e611640ae88bd013202c20aec37f1b7202e4022815d0122028c4e1894282bb15241bf8d1d1a4200041c084431f2a20443ff8e57100a05dc20e835d02ba01c222cc37f001a3e540278e57019a))) (q (q (ReplayFast.packedGroup 6 0x179431b40db83ea16dc1bf8ea503ce1bd47418023187a1794158909f069207544b440d5809a0dfc0fa84cb1d4a38dc0218db900d210dc6ed819b1d4e3a8c68e8d2108ae036c6be80d50176229445a810b0836112445b820f0e06152446082411151083e1c0844081b707d400e83f30892032e80d81f4809b013426080db15aa047c065888508f211cc4e240cb809a130406d8ad507d2047c034819b095a1bdc24180cb008603541ae820f07be0f8410181030b1a433c1a088df0d423af43758eb887c32384015897487bf16341cdc19b1b1601a46c386eb1b12433c2ab8d84841f22fc45282030206362c3758d86840739043758e4481b7013426384c10196010c0f3819b00d212c40ac80d504060f3c1f683e9034a2d2c107853106e60d7406d83df1b09036e1cd8da101b637021efcd891ade0ac407d439b8176379c6e780db8562036a1b9c48d11710d7670d8e1f1b3235ac6e686eb03b1083e026820307da01a41dd83bd0bca010c0ac884f13e627ac109417789ce386470e8d991ad6373435081768407032c026804302b20354101835d073a00140bd8c7d098e13040cd806906e616c47b7846704b228d432881a50a6627d42b589bf041d0dce026804302b231f4221435d823e00140bd8c7d033601a42cb85990b420e6c1e4849b219e084c346835d08e20a1a1aec31f06820d7446f88d10b8623721aec35d12e622f44bb89910056180c6c3435d8cbe26042e1896e86833adc3758eb2863f23844ca88bf12ea264c01585c31b09080e0bd8c7d02b23d841d1839f042616645d28c3d08da1d7a0acc01107de0f0c7c4817b073e1d7c2cc8ba4809b032c0f383811d5e080c0ac8f5f1d560b842b690cf0d420f3c026898311be21340728e1485c30e040348ead03361bac758415984060e040218dbb1bc201a4756819b1d62360c06a80bb02b21bac45f41599172066c034838102b2229c70a80e701c622c445282e12065080e1c080431b7637840348ead03363ac406584ad0dee1bac0828d8301aa076605d88be820b0e040348ead03363ac437584ad0dee06142b685a1020906161c08eaf08062d2c101410580220e040348ead03363ac43758e150b2615b41d0820b082a39d4114829d0c19032e021819b00d20e0433784cb0992130c4e58eb11d5a37846dd81d9095a041c0d286f71c2a047c01380110dd60ff44708975020a032c1d08bb508f225fc45f80990136061448c40cb83ce0e042c985a10b52178c73a899504522b640658b690f4507661c08043099636ec0348ead03363ac4261865b03b200447af85e30dd60a8403285a9093639d43468229132a261449b866304fe090c18f895885430e046dd865b074a0e8c02c8e1508ea10e406f85310a6639740ab88fe83b30e0402184cb1b7637844e58d8301aa02ec0ec8e1483630e047568eb10dd622fc34686f70a62126c0328fd88087066c034837f0702010c26584c90986272c7588e9d1d5a378437580a9020e06d42c086f7036106d60d284d9035a168420841b1930a11941fd884f15b606d44bf88bf0952026c0c2cb151289041e1c08d831d5a3ac4375837f1d3a12b427686f709ca3852054c38100d2132c756819b1d621324261837f1d3a1bac4e58061004e02a424084ad034a1bdc70a811f08ae109c1fe898f11c225e44ba81070a220f843fd841e81530e047568eb106fe3a74375865b03ce164c7af85e3014a165c03285a9093639d427a868d130a265433181b10f46221c36587010d320aac36040a5802a13641ae83a280870e0405280a9008606140ee81ff1ce9080e2ab8eaa83ff0e0475781e71c720e0470a82b10d49077626084c707de06b40d280d3023e22120c2c0a5015200340f3806906fe12c40fa8ea51bb6007471b81dd1d0616fc1018185040e07fc1588c05184e395c750900902ea245448b89070b8607544858b07213d07761bf81dc80870294054800d03ce0dfc25881fb008607d47528ddb1d06007471b81dd9f2a0ad481583411cad010e05280a9041607ec0068381096216a426c81dd09c60fbc1fe804b00860a846f08eaf1d1606947ca85591cba38e40ba8459048a29fa0eecc7d02ce138424084850906109c570856c81530dfc1c08d831afa130426381dd035a02a40d2842702cd02a626383730426008c0d683de814b009c05485690982131c23480a5035a069421381670426008c1ef41ad802a12b40d643df802a130426381a51fc61192052c469015215a4013837f09623a9471b8ea1014a001400982131c1a047c2df8103056223441ef88cd0b86075443288dc814b02a41bf8ea10ad238dc75281e70962029401185711d050296054837f1bb615a471b8ea508d213047ca8c271cae05d40528e83056a0b0c48340a59216009c00084b1187a0ac421f890701fe2e243b988c51e860292234c0a90ad2079c1bf84b1079e077475284691c6d07761de84c7098200541f481a503ba13622b4c027033601a41c08eb11d5a3abc755856d09c610442c090cf0dee15a22b6c3811d563abc0348ead06fe3a740cd8eb1219e1bac35089950d1a1bdc2968531135515a637585578d422652054c19b00d20dfc1c080a91d623a7475685a109b2385408f8e3902061bdc37588e08a2b1bdc70a85018dd6139608188e089b312b466b40a983ce0dfc25884c706e63a9471b80a9079e) (ReplayFast.packedGroup 6 0x125c70a811b01be040c18a8e5c87c30e04054804d08ea0b2406e83ff04923ac4201810787023ab46c18e391c2a046c14c86eb0206041c465424986ca02f206ec0a907023aac164838f08ea0f3c02683df049210bc21580dd1f2a3b441c08e5d1b7638540b68157053223ac52e82a481bb10442bb8f9501b90f7e1c080090032007c24c8d831d16196c4f28eae849311d41c080a91c7201341648249080206c415390e90aa630020d8c3811d5a125405e865b1d621bac0d8424988ea0e042088d8309de13c470a82990206235c46f88cb0cbe041e62088e081530134603408b8a4a14ac24b404d85920e04026808b1c710136164804d011700847b78b73014901361648129033601a41c08ead1d62041c0548249020a022c173801f0aea132474582c30dee1eb4157804c866f040c463408b859204a408280a505ce100c784808a849301a41c0858108ea11e419b832f1b05041e021819b00d20e641c58107020a006480540a98702066c75880691d5a04a4124857509921d843d68f0905621bdc00f80a88493066c03482e7020a11942c3850b04910b9e25784e30493126c32d84cc8253066c1c0848f090a05ec06f847509c602941f684031cba360c7588e151c72046c17b810311b6233c12488c3025228dc46242c986fe0e0474e8add00423a9416484b100d2131c21b8e3705620f7c005850f05ce1efc298870687bf0dfc1338e0c85cf0dfc1c08e9d1c6e066c75380691d46130426380df1c1a1f046be811b0a010b261bf83811d3a2b74752802105ce09b41e68e830b3616c41578ea10592383471b8a731cda131411b8a5d086d0b2623a8ba5093210d42748c5f05910cde1c0819b1d62010c75686f70dd622fc4ba802d805a24ba197c01116510c560b6815711850b9e01083c685c3028c04d88a8857f231404c88d4854311e436b42738702150425c4255917625ec04c8910849314cc3ad420181760dca0ffc0051e5107d64cb89890cee25920eec9e1212629da0eac4ab036b05ec24b416580ca16720aec175123104be18a8513025e092415f816481971afc48c40a5820a138c0ae841107160e341c7819b00d20e047588ead036a132405280ca836b066c03482e103632fdc0c2415d820a0e2c1c6838f09c6010c0cd80691f12131c26581a50a622bbc417812102b236141a08e3f09ca38620acc82f0086066c034839b03e207bc08580391d320b0c71a86a105622592090c927125e197c496411f8dd624ba082c10509c22b54082852b09c206942ac8397073228ac2b78043033601a41c0811f1d623ab424280510dee38e457486eb1bc225fc48c809902ea22fc72e807b0299047e082852b00d210e2082c415033601a41c08c7d01aa047c7b08005002a256c7b78dbb1c2a14cc2988e751d623ab411486eb0209047e06a817b00d2047c09090e90ec2126c2cd8599079200142be4121823e05ec00a83a30b32126c2608860823f05ec08f80150746166424d856d0986218208fc06908722e9432d856c820b164c47f898501ce183206ac55502f631f40cd806901aa06b42998531174a166432d857d00220a94417810b020a036470d82291b31042e73e8e311aee37fc08188e10dd639e2082c0d91bda3f9470e40d9853a23ac12a895081ab155403481a50982130c4ad85eb0ad903462708aca819b026453f40a9858601363758966809701943cc40478a6627d2021c04d03ea010c5908043009a0dfc0fa84cb09620f3c1dd83b5015235f402580470a1e2efc76840a986fe3a9471b82b103ce0802026c11f033601a41c0804d015215fc2608d8301aa38e2054c043019a2c8402680a90b02034426c8043019a00842ba83b501b20e3c28780dc81b7117448740d9815212b406684cb07da0ed41dd83cf01a213640218021009a079c25889f309ce135c1098e191bfe38746cc8ad906de1e82068c043019a01342d085a9066e084a066c0a9095a16042ba804d023e079c0cd806907023ac47568d831c7213340da865b172236ec0668e7515b21e843a480d100ca168424d81b108221a3437583e081a3196c25683811c2a41e41e7817b174a0e72066c38100d23ab40cd8eb1002e0332054c3810086013405480d11c72360c034811f033603561c08ead0a2a3ac2068c4c70042112c0d28f6f1efe0fa42df8c7d042502a60268043033601a40288ad500422dca028c381020e38e2026c11f00860144026801109c61384090404d8086047c028804d095a2b540d284c901510136026815901aa02a2028c01100320ff4068805081ab0e0402680691d5a066c758801100861bac15080651da103362d480cb8dd60a82054c381009a36ec03481ff099a041473a876113e501360218019023e0cbc05481dd019a138c266855515ad010e0f3806906fe12c4021804d03ea3a8c6dc84c1099638dc75280cb02020b9c7a582b101fa1dbc3ba8ef10f5e2b648158e6d03f63a0a065c04301aa036402681f506fe132c7528e37008636e46ed81e701960f041da82b101b635f4028800f04e639b206dc37f0176057445240cb809a07d426384c101aa0694286837f09963a9471b80431b7201a421b8ddb03363a9c68e8d2103ce12c406d87030216032c61e801d1d0635f415a80bb1892229445a88b709b61184107410b896201a40cd804d03ea131c265837f1c6e036c38085b7077a)) (q (ReplayFast.packedGroup 6 0x92405e850514a210042788d831c72063c081811c80f7041c06b8381019639740268de10102385403d81b5093e0e5c0ad852b026e3ac432e8e3902ea05742af8f490dcd05761c08e1505320c9418a890482b70a64040838105ee0a3c3e8876b1e061a046dd86eb022310bc756407b8102035c08380cb0222154c28283811d62013455c85251cba37846988d2d010238540ae842f1d5a1a343758975131625fc48c845b013205d41d488bf02b601ec47f415d8702385472e804d1bc236ec0b6832502ae23d404c80a3114e270c47441118a4a04dc0bd8f7a820f032c1c08081084e36ec23c846d0af2160472e804d1bc238540b6815711ea229c04c809b064a064c47440d7809a0e040658de1010201a40cd81071d5a3ac406b81050b0211e437b86eb117e25fc04c8c271231035e1c080cb03363ac40348ead1cba01346f0808108ea138c05284031b061bac088842d0a6236ec06b81d882230e040cd8eb100d23ab437581a50dee156448c81751c71032e04080cb022211d41f680a48223013404080cb184e132c021819b00d204142c08477165e433c37b84ff1bc6398471f834102b9041e040804d08da2d5408240cb810201340658107022214942a781a70361044632d85bb08da13dc24a806507162cb2083c0810196041c1f681b0820f020406581070b6e0af40d841078102032c08885b70362418c1f586b1020d044604081110b6e418a088c0cb009a02040ea83cf071a0e2c1c783b707720a7c05e8497018e2d2c10781291c8638fc7138d6f1bda391410089e505320bdc71a895712da28bc0884129842a0374350812881bb03744c442159b0a040c70c420f91be231410081751cca1a8453842019c861a8471f41d5819602040d8c46d0b6e11341e581370012022c7bd40cb81962732094cd890206387208ec04d11aa231415f80a3114a0a844644107809a37346b18de31bce1de46e740cb8102085c1368475071a0e2c1c783ef019600247ce40cd81ea03cc48340cb810201340458499092e3dec2cd865b0aa20b0c57790a9085e035c31b86130196379c6c482011b81032e02681f50d420dcc6f18d85017636f2040c37f1c6e0dfc066846d019601346ed83811d3a020421985250a56022c09484950012037c2db8e830cb6395c06380f7855a03da040c37f019a11b406583811d3a041c1158023025210d40d88f95002602045238e0d1cda0a947528abb052a0ac406c811d128d06c6066810702520dfc1c08e9d019608ac0d8899b1576125a0d8c10706fe0e0474e85bf0392225a094c0cb1736022a083c37f019a11b4065804d1bb60e0474e8e83055a041c21a85250a56022c24a800901be16dc32d8e57018e03de16183f0819b03341bf80cb01ee0024045843508660e0474e8e3704da3a0c083c2ad0ba903de1bf8e3701ee032c1c08e9d04da3a0c0268ddb079a16ec75282b5020e037c16183f11cad041e1bf80cb07023a741e685b10b360f1c066808b093210d47ef8f5481ef0334065837f07023a74026822d1f3a16dc004801d078a022c2198ae30c7e104c2bb86ee819b0dfc06583811d3a11d44e640cb86fe0e0474e8e3709963a9402184b1009a376c70680cb08da11d423c8c3d1d06033478d87b300ae35f408180d5857e2292066c2b512be22cc04d80cc81970dfc1c08e9d1c6e132c752819b1d4e01a421b84c1096201346ed843310c21434298852b0562099c06a80f7077a0eec06540f786fe0e0474e84cb1d4a38dc1588d1d1a4230f4161895d12be25844b1845b09aa14ec10740d586fe0e0474e84cb1d4a38dc158819b1d4e12c40268ddb077e0f04065cf951cae031c17b81751026032c3c3404d86fe0e0402680d508a23a7206ac04d08da0e040d885a103aa035424f8399071612ac09b8a2b1c2a157414c80f7003205247458e39055a34cc3e587d11d8a1dac0e889b1109503de1c08e15093e360c71c811b0206283446c80f7118903560ea804d08da114c08380d502520b9a083c04d03623d7c1c081d51b0611b4083857f07fe0cb463e895b13320a9470a837d17ea191c46541d583620134236802107da041479441b1809a0e040d884511d5506c6026846d014a0e046038453026e041c2bf81b103aa12647bd865b065e3abc6c186a1042a31f44cc8e75054a07c44ab891f05d21aca10ac3cf071e0f7c7ca41d5870201342368453026e01940bd849316be385471c840109e22f646c18eaf0b3a040c15885b909bd06c61c0849503aa385432d84ef080213c471c8eaf0ef2360a083c381180e01342368453026e28d40d28249092e10ac758817b0362041a09bc52b10b9037607989168153005c2f9404d8592013405480dd07320e5c295838b095608542178427026e1e747688050826f0e0470a82991c7204dc6c184ed0206232c18ac80d054908561c08e150532127c71c8d311a5a02446dd8215062a037c2448e5d02da055c57f88f511ee23c447c8541099e116c4cf85131e690c5614c831507020f8415683f38f8e3a2a1f0c299070228347688d82842b0e0410a8e38862b0e0432d82159d5e0ac4506828d1b061f44197876b1e06397206ec381015238e402682c901ba05ec63e84991cea166c32d82971d5e0ac415286c1128e079c10a82c281bb0e040548e39009a0b2423a80dd07fe100c6c183e1085e10ac6dd81a515ee) (q (ReplayFast.packedGroup 6 0xffc2778eab03e22ef414b87a10d8220dc15585d10d42299c75740c9895600b40bd839d0b32168424c84c30ad902665e7859720c502060408245013203242cb859900ca0e4424c83b50c75032604c83e9005a020c0408245019204444f940cb8b76196c593869700120d2a064c02d048a01d404c83cf07d20fbc068811d010602040908b6d04260d8c1b5837104fe09b482180c904c608ec160865b033d03262df802304da00b4041807506ca14d42a780c901961c4c3128c0c824300b4122807501320f3c1f483ef01a204740418081162e041474a8e771b0a07a42db892d125218ec3de859d0c72113432d823b0d223ad415284ad04c6149c33a8198823b0fa40418b4b0d7216ec523865b05be0e9434e84ad069615ec08e4105805a0f3c1f483ef01060444082411d80122c9a088c4ad034a113484f4105962e00b403a80d1010609244d483a51f960014523859b079a153c0d285270c3e036e08d810b024213cc0f8867281a300b42c98043098e132c0688b1713e6139c8678e191c3a13cc3508352813300b40418099073a0e8400285b716e62b541e540c5808608ac1094099805a020c04082450b2e16640328099000a0e7c05884490c7502c62568ad50f3a2cf42c783c48133169403285990b2e00b40418075079612fc0cd8043098e433c58b84ff1c7e3a5475a834116e618e415a8ae1034a2fe42938966810712ac1f5817b073a0e7c002875c810301d4040802108a2301c5b98add00d2066c2638732810301d42db80810106131c7d040838b6e02045b9809907de103c0418147005a069425680b11352140c29380cb0e4a0312065ca47097e0e92062cb4b06e6025c06d40b196e616dc04c806903360ed42658732814b335c0bb4099828e00b40b383cb00d2131c2658ad5201229640d289ab06d60dc40d686b10a4e0aa40b740838b6e2dcc0168de30106059c1e58dd5096201a426582871bce373c2ec8dd68107378c2db814716e600b41f78d630106113442781a5095a098c4f982490a0637546f48dd305ee0f8a041cde316e63e7425880690996373c14390031bce375c2ec8dd4810316dc122802d000a0074011840f010201a42d2864b0f061d8c4d983cf07d60ee45a584ad0c7e13b40d282c30abe020c04c8dcf1ac6375c6f382b517d90266122872104aa0b84066820113b9020612280808107378c71f82150e4102062db821f04460a0c52c86570af211c431f83c516820cfc0cd871280f700742078023001200142db802d0cae3df41cf83a10b0215e42c38471032a046c31f83c5168212c40cd84810d621bdc389833f02a605640588203125d01d601685a107da16c41ce83a1000a3dbc79490d300862cbc2388ad4809b16a4521402d809a01ec040802d014a01d2016c043005901d6026807b01be0204811808b00ea127c1cc83970956026409b8b3d0a0e22742cd9063078a1adc276855d02a6053418d82ef018a020c21781dd02160a9414b8b330e16080a04cc04d08da273203ac0a501be126404c80750b362fca052c0df011611d41c583eb1676125a016c04d010201a40cd84cb014a00b423a8477165e433c27f83408133037c04584970932141c2cd859904b206944ad8cb4805b013404084cb013202942c0847508ee11e41e186f712ea2cbc45f802d0735029604080a507da041204cc04d0982132c040852b07162b5437b847708f22cbc42490cf09da0c7a026c0cb00860134040838105260a5c4348e74809b0e04065819b1d62020403d80df013201a475686eb0086013470a8107093e126c2cc89b912b20a9440682110ec209d44fa41078cda1a0443582ef0ed62b0a065c381010201ec06f80990116125c593849d1c2a127c1cc839707163abc2cd829901963ab421780dd051e1f2477888350cd63b0434f8eab0bde079c50885f31ce90376177823d16a1032e1c0807b01be026470a8299092e127c8118eb10dd61a04177822104ea054204cc38100f614247588081082a164c04c8069095e1204756810518fa1bac2138e751b760a5c4fb4099813201ec1c080df0196126432d80d99d5e035e1588e38819702641c0807b0a123ac4283804d157234c4040849f071604dc70a8425084e0a64756868d1b76035c375886b12ea262c4bf876b109603bc07a815f0339026603d80df0702032c04c865b0932385469982990f9220d406b40cb81020e0403484af09023ab40828c7d084e39d46dd8229192a385204cc3811d5e01ec284804d157234c46968081013205cc0a0824101ba385469982990f961f247b2883501ae31f40658e75054a03e408080d881bb01ec1c080810a0e01341c782a7065a13bc75586a1197e07d204cc381010201ec283804d157237840838099071e0a9c19684ef080213c4755811d0d42037204cc381010201ec06f804d1572378470a8d3305321f2441a80d718fa12641528599129e24141d18099002a00441fa88b081af0e0403d85091d62141c06b8080820f0e0471c40d7893e04dc33684250dd63ab2065cc7d054a253c4a9894b12a2116c25283a880f70e040658e150702032c06b808100f60e2c72e81071d620bdc0268de100020a640ad828f0f961f443e68f650f1a221c08884f5092a196c71c8eaf02ea0ac44f78138822302041c0813d0d1e04446dd4107810201ec1c5810701ae01341c080cb1bc2) (ReplayFast.packedGroup 6 0x2384088812f119d01ae016807b01a2020c35885b7078a0fa47ce80090f3a01d437b81210722001424f8c070086025c08d809b021601ac082827b01020d7c1b48323058a0d74854829d04820a94385408180f6301c2db83c5005a010c04b808301a21ac408d809b0722127c7ce800507d201ac08282a505860bb4127406b800200b4207865704fa29643cd893b115e24c4035853c80f700b40418043012e046c03a80690336131c0d283e908922dcc0038167164230f40028fe7073e12041d086b10dee026c0ca812109fe103c329807b093e01a40168081010e05c45b180890436054a043c02d010e4404033853c8103066c03486f7005a41a4191816d0a7a0e6c1ae8103022101d62db802d0086025c04185750b0212b44f9808100ea0084603845116423dbc034819b1696046c04d80db0df20d7c38990a880eb020401684ad13e6160402180970106026413183650a4e2e4c03a862d165e046c04d86b101b6169430f4075805a27cc02180970106000403a891d127a23a427980e701c624e420388c88133020401684ad13e6010c04b80830002046c04c8075123a232449e84f301ca0a9449c4099895a16042ba802d0106026406882491f3a0d240028888813312b42c08575005a066c1a48099000a3f9c44440998aea066c1a48069095a16042db802d0086025c7b783c910e62d2c13d80a481030d5c021c02d0086026406880f7018a084c011826d0052301c22681a7095a02041d240cb895a032a09cc7b50402255a07bc02d0106010c06885e302ce27cc1f484ad019604e404c85a9034a41042db844d01ee1ef418883770dee42a43c9812105860904094870b11be198447040cb8b76196c34b8bb9019504e601680830086059c1f489f3095a3e8c0d241218402080c4ca4111805a13f207bc44d1f3903ce489898701e6236a040c56b010103460ff8fe6818f00b447988fb0c0623fa033c02d00cd02de8018166811b005404640b185ee0a3a051c5f7005a25344aa86030536256204dce951c3239dc6c28e3f03d20cda04bc08300222f3c4e283ef003a014c0b0859900ca11cc058839e80db18241d2406780ce22d4453806d1159020600280171e52084a014c065031500061bf802907023a742db82450002376c0108451180e2b7405b863f03360902000c37f00520e0474e85b7048a024411182ef000212c402184c70996012c58b8ea5058638dc7618e83055e241c40980a3012e1c044af88b30c720f041448fdf081d00061bf83811d3a16dc11182ef0b2615ac10f8e83044a000406f90231d4e02042ce849d031613d471b801d055a35f414887cb0f921f347628ef1110e3fa47b186cf0dd6217a040c37f0002408c75383811d3a16dc111821f044a15ac74182ef0b26196c7528ef517be1f243e68e6d10a6221c11c8ea30dd61b34601860a80030dfc1c08e9d0b6e15ac74180911cae000400480650b3a38dc063865b01ed00061bf8e5707023a74111856b1d0641d417780811f8213d40008e3681030dfc72b83811d3a16dc181833d067e020431f8ea50cb6163a040c37f07023a7419c877b1d0638dc15a83f0806f15e42a6400180022862003c00700ca0e82014c081048a00b41c0802900221eec7558037095612b40688e750b52059c08881e710d2421c138809b0f7a3ac419081211d5a400c37589930b8a265204dc3810b6a16e47578e8b0d42072c04d8964822300b40b383cf07021eec75581110b6a16e47578e8b0d421744428873b20590446016816707fa06942d483810f7a3ac40908ead02221bdc37584c9030904862d487bd005a047e11c8b9e82230e0475683fd034a00b43dd8eb10dee1bac0c2892f0cb61c442f1869681a30e0401b8e15095a12ac24f802d0f763aac14e811101a228443d288451d8219b43358eaf0d3e196c2da869705e61c4475881a50dd6145c75640d18702079c0684111870201a40cd80431d5a3ac437b86eb125e03460f58ba31d1500de1c0802d00221eec75589f321da0e943b18e7508020ff42cb859900ca3ab424d849906ca010c758868d209a1bac74581eb125d00a60408381005a360c01481671cea00dc75581f101a226ac0bd839d0b32169424c8ead0336010c758868d023d03460f88381093e385414e8a1101931e9c3b58afb1c7100de1c0802d02ce39d42d0839d074229ac70a849f002a3ac459f8dbb1d5a0a74375844714d100a604083811b060324122802d079e00a42d085ad07f600dc06889f31f960e9473a82a5052e196c00a894d1d5e0e4c6dd88b100d602ec6108bdf1bc20aac8458e8a81a300a42d08a6b005a2cfc040805081370b6415140378702360c034819b00a20e040348ead008616b42d0802d13e60e9473a8e15000a00540f08dbb1d1607a45ca89270f421e943a48ee5044600dc17780e5051d00a604083811b06032401684111d56160423e847b013601a40cd80431d5a00a44f98e7503e224ac49186030c0e24bc37e891a80530e040cd8eb100d23ab40218d8309da1bdc37588bf125e00a4470409b848a02041c08d8301921044237847b0136166c31d409b870211ec122846f0c7a11f422b8eab005a03447578b4b0d4225dc4c888bd12fa09a404d84451bc2203c05a858510b2090424e86430daa180c4ca40d188f611bc1228b6a81930e0401684ab13e639d406483cf09c6))))) (q (q (q (ReplayFast.packedGroup 6 0x37dc051c299012d01ee0368e4d1c4e0ab403d865d1cce026c2fa8e63013b08e4262409b80020ab4041407b80da01ec7264083886237da036c0830962132c7138e65056201b472b8a291ae6060c6fb406d8962132c732806d1ca2389c1588ee30da61f2c6b98f65011f2a5c6fb40838b6214fc6b982970106395c0478e651c4e2704728822b00d60f3c04cc6190f21025e2538a0c811f14fc043cd73052e029c7288e2705622a8a041c53f1ae63e2c3438e511cca07a4040c2af00ff28546fb4033855a39740e980e1000209141ea81030fee1d2c3bb8735104200cc07c809d087e02e40b980b51ba501267138e510f5e3b94024407b8b461ce203acafb1c4d01b67138df7056a129c14e89df08d6146c4dd8e61102a35cc0f385b10a7e0fe425885ef0d3e19ac379867c80d7196c3a040698b4a0d6a033c3d31055014e258849f17a1014621f85ce809b16d438682f309d61c7a021c295107500b678281d080570abc1568e42801343840a940078e6e00061bf800700023a0c1bf8381000e15ac74e4001800200240e987af1dca0a341bf800705323832004c37f000e0ab471b400780a2010c1c080091c2a127c016802b1d5a169400381670742060473a801100fe36ec6c1804d044a03240d9404d805a188c0c48066800f010c1c0802b1d5a169402880091c2a12b40168007009a189c37d832721a20c7411e88eb162639740ab8dba809b010c1c0802d00563ab4003811f1cea002425684ab0b4a21ec23d81a500a2089411f81b30f4a01347728e5d01be141c06e8eec800f010c1c0802b1d5a01a400484ab005a001c85e8a5d0c961e72003c043070200ac75680692046397402685a50f7a014400480071d5e00b473a81b3044a188c2e98573062e3aaa026c043070200ac75685a500a2002470a849f005a1e9c3d2876b108a3c0c3368dbb0dd22c12015c05100860e04004849f000e3abc016804d1d621974029802b0f4a2114760806d1d561684783806b074101b602180eb20460024256841c8057010c1c080531cea01440268eb101d6408c00481b3005608947c28b6280d7014c021838100a20024256849f000e3abc3d288451d823aac2e982a50145014e021838100a2013475880eb204639742fb80091c2a12b424f802d02ce16a440687bd1b7605b457f81570dd2031c2e980b680a3010c1c08b08809b002425685f70d761bdc02183810dd6385424f8007005a19b4435886d0ed61ea40778155005639d40b3818500a100ae02183811c2a00b40d98a69044a02346dd400980860e0401689f31cea001c75782970012079c06b86c080130e04021802d13e639d414b82a5123e00ac74581e9001200446c1402b80860e0401689f31cea0a5c015867117d100ae0218381000e0362004c043005a0e044f983a51cea16840f58eaa800f0e040218e1500860e0400380691d5a066c75886eb0532002417b8e5d01be00ac24f8481020d00ae0218381000e066c758800905ee397406f829900d23ab4375865b005a27cc24d82a50d1a2562004c04307020a640348ead03363ac4375802d0d02127c4f982a512b218c44a440078cb6010c1c08e15000e019471c83f300020ab40264007800e196c0218381164e126425684ab034a1e742bd85071d623974004871f0b7a3a2c0158e38809b2b940e9402b80022dea004c043000e196c24c84ab0f3a00b43dd802d167e0142003c65b000e1264015849f0099001e2c3857900860e0470a802d0012001c06f846f08fa0ff471c811b0f7e063c6c1810301aa3782026c043070200b470a80010f7616841fd85af1b060e840b380151cea36ec14e805303ce28443d087a51d8a21140e7866b1d161a7c0264053853a0e042f785ed0d3e19543358ead10da1ea4534402b893e115c02183811d5600ac23783fd1b06014c035827110d239d44cc81f1123d01ae0218381005a38543378d311a5a00040268e8b03de0d9c491892d125224943d887ab0d4e1504139876b1de2207c50887df1cea147c57e886880a70e0475585871c2a00042f1804d1d160d9c3d78ee505aa299a026c65b070216f434d82990556283471c402b80860e04755849f0b0e00b470a865b0002059c73a829d009a00ac0f38a110f421e947628ee514263a2c2de82d50d3500ae0218381005a059c73a800109fe11fc015810101da1d9c3b48ec50f4a284c2058e8b1b06004400d805280570e0402b8d8303e222ac490802b118d01361c08eab093e19bc34f85e30d7206ac13882df0cd6232c4a9894b123e251c43684d3005e07ac07a87d3051e0ca405f4043808601341f4844916810136021865b099600b4041804d00ca13dc0d08498809b010c52384cb0d0e00b404183a5074204740654043805a020c03a878900f609b47ce8043000a00240364043805a020c03d80d10d62301c0218097023601d42db8f9d078a00241f483910f3a06940268f47090e21ec161864d06220a945a1813900d618ac2b08347034608f40c6406b8002232449f8d4b0199013603d802d010616dc1e283e91f3a00243ce80d10d6201d402180010dee01ac05b804d123a25144a189410b8a0d02026c07b1f3a001402185b7078a0e44035908710d20844016808307d200243ce80750dee069429b80d10d62301c04b811b009a09ec09090950436093c85482d9177209040798129011e) (ReplayFast.packedGroup 6 0x7c401a879114221f947134035807239746b980751cc20f5c72681f1005e196c337801f19d233b424c849f1bee0a54508804307b21e843d387a50206043476387490ed621141d7803501de150422f84bd0a4219b203ac02f0cb600e472e85af0cce00bc6b9865b1c9a007c01c8e5d0932127c6fb829500da177c3f7876d00e901b65ab8e56805f393401c8e5d1cca00bc0368e57010205247308e27056212dc11840819c9a021c732406d9cca00e472e806d1cc20f4c5418e2680db39342e0806d005e2c441558df700ff0a5c25389ed1a66205473187c9156620d4550406d807239747328e4d1ae60f5414b8a8b1c4d00be7328e4d01aa394200fc0391cba12c403f809b003e00bc2de84c31c4e0204730806d1ae6003c0fd801b1446102472b810118263b62036c0811cc200e472e8e27013612c40364081805e01fc32d8a27003d01b6764804b814e1fd2017c09b0962399405b801f005e395c732809b00fe00e472e81fd10d2389c1498429060e0f3c5a6402f9cca007c04d807f096200e472e802f039a1084730402f896200e472e80811ae5007e03f84b100723974726801f1cc200bc2de806d1cae0a5c1ec8d730022012c592406d8072397400f80dd1cc100be726801f1cc2026c2588e6517fe21e43e98ee2803f393404d807f0962007c713802f1cae05246b98df7152e3d943e58d32805f01fc71380391cba19bc2e0809b039212c40178027052e308414686c104d61f2c3e887c91eca1fb441a80fd07a20b4c0f987b90f6e3ecc43f81150d52129c335402f8072397404d84b11ae60f54307401f9c9a007c03f85b3013601b41038197052e020c017859d0cba0384733402f8292395c2e0802e810700045a9406d8002393400f807f013635cc0cb806d1cae302432e8e671bee10c435285f503ce049c731406d852e399401c8e5d00da01fa017c9e91029007e000807f0b66026c25880391cba2c446b982971c4e3544360828d03ce1f2c0f18ec71eca007c07f80fd1ba6027c01783ac80db16cc2e0809b0962020c658806d0cba1fd47338ee510ea0a2c363867e813701fc15580c9013607ec00d81e30b7a038a04dc00101920aac03f84b1007239746b980db1cc23b241eb87f11d8e3b6c41988410136399432d85bd0b3a41742d48e631cae274483d8e670bf62a6c2e540db9c4e0ac4732865b144d032603f84b10072397472680c91cae0a5c06d8e6107b235cc008801b01c6196c2de86670015038e04d8e6481b7032472b809b01b23992064ce4d007239740648e6107a6036c73282971bee0c2c69140db80723974155807f096216f476c87f11de2038c6b9801b03c6079c06d40e3852e0f62064ce4d055601fc2e082970136399415280e5102a032471384c301c601fa072c65b1eb1038e5888d730de237da064c49f08d5026e1588e2680db00040364083800200e472e83d519621fc47638ef11db621040d983850c02026a03fc4b11ca2020c73080c901c6395c03f8e4d0b5202644d98e6480ff07ac03f40e38106398401c8e5d01bb12c41e98ed90fe23b6c6918df681b728446fb40c981ba3942041ce510192395c06c85ad0105036632d8b568107000406e85a101b2398c5358e670bea020a06cc0dd019a39343cf80391cba03742d084b1052610a406c82268193394406485ad0b46268406e85a3096200e472e8a6b1cce02046b98b0f041610a406d80e1824e17d4731408187aa02042b340dd855a389a06ccec701b1036e0008aeb10821fdc06ccec507621b440e840d78002274a064c5ad0191035615780cd921237da064c0c91cca02fe726865b017d032e202864f0be103267268e510192127c241848b21ba398a064ce4d055e00e472e82971376079c2e084b11bee0a9425389ed1702159c40a819717a502fe86e89e91cc5026e40a859c8103129c6fb407b8206206a036cb61196100e6000806d1cc2020472b807b0b7e008c05f822b04da418c01483cf1ae6026c726803903ce03245038e650cb601ac20b8df71c4e0aac14c8856819316fc0118147026a197473385f51cc61e24215811e813735cc5de81f10f421d246fb90791c4d01ee2db806d0102395c728807b1cc2418c6b9809b0b5203244d08e6481930abc50187af1dca34cc6fb409b80da398472880b51c9901ee2db84cb1cca389c2588e6100f615c472681ef0b5235cc2ce84831f11020603683830102026c2df8023017e08ac01483cf171635cc862857f0aee13a47bd87911c4e0a645e040bf80da398425884cb1c4e39941588098813702040368e51017e16dc04d40c7893e0f6a04dce611c4e0ab404d8d7307ba3fa41868a1c81370ab400e800f0052152c04d87810bea08e473140c5894e0f6a05fce511c4e132c73282b5096201b405bce61013303ec6fb408180da398472680990b7e16ec7288e6503d6020204cce4d00da398467480b7004602fc11583cf052e389c0628e65013201aa062c001052e0ac43508f8f17d22d4c3e587d10f9220dc438836f0fda20d42e5867b096612d41c2901508c61af4189871c817f398472684b10996389c73282b1046102de72880b5943e389a053c775011d01ee25884cb0bb23992036c06d1c9a01ec72b8ac1002e1a1c514849f157e35cc6fb802305321c645068e2680f701b472685a30b62389c03d8e51171626746b982ab014b)) (q (ReplayFast.packedGroup 6 0xa5402441d58f8a091a0e6caf50fa1072e328824280c7018c0ddc25d137a087c0dcc2ef044a069e14b81da80c7018c00f80df034d06d602d8dba8367016c6dc408780b6021a0d8c5a114d506be14b89c11c85014e81180532079069e0318145003d062e3de85ad1c3105f632c870d156e06620bdc835019105164ec902280c70514031817d00ca017c5ec818a828b05ec031c06302fa018c32e8dcd1b9e0a540748193028a376c5ab8ad31bcd051656981451bcd05f66e68dcf14e6378a097c565168103ae3c48b4080c703ac031805f01ba023c76287a7025e07a45088e19110637b2097cd85025e35aa075c06301d6017c04787a701ba3b143a480e70ff2197486e85ad1e0e05f46be81a71c1905f60be8d6b13da361a075c06300be023c3d380d91dca06c434981af01d506c670a81a71b0506be32e84cb1472283c24c41ad8b621ef20d3c1e91421046624f84f5070e0f3c1e2843f0231050e38685b5168e2232042c73b0fa60212043c29501d1018e02f80d901ba3b9403181a7031616d40a181eb1c3238fc14a82ad010e0a2a0c5c0dd1d8a062c0f5902d025e38720c5ce1903163ad20d3c05f01b23b9432e85c1034e1ff45ab85390359021e1778086835b37b444789ed1c6d069e02f81a681d714e4075411d852a0472031c05f01ba3b1432e81ad034e018c71c88831d55069e0d380ea835b017c32e81ab1c7203ac06787388357017c0d3c0d91dca14e2075cded0316390a043c0dd010e03aa0d0c4b7056a2202031c01d09ee132c1fb806309310226258816e807b08fc2178181007a02220cec1af1c7d01a65ec8b2b14a201a20cdc24f1562068a0ccc70d0cb21e3c37085270dfd065e13d8088832b287c6e7419380be2b420c8c2ad01e5063e86680da831b016c0a84145828a1ff20c5c29503130abc08e41858b6a0ada0c1c5630ba105fe02f8151811e1f4414b81511dd905f60f4882107aa27220bdc06514d505e6047889a81fb0ab407e417380be05ca057c0af049a2ac20bbc05d02e7023c3ab4171852e04720b7c2b501e5051e0a380cc82db032414a83ab0199058619c821903bd057e12b8bc30a8e42b4615415d811e04420adc70d04ae0bc44468471076505660878151977603aa05ac29d0169029615580a4829b06ec563414b811e1f420a4c2b10239051e1d580c882873b14763870d03a2073c155824505ea29d431f41418996196c27b8499095641242a8871e8187023c061413d9db6032209dc65b1ead00de265865b09ee163c24c8a3b2092007401b400180021e5209cc001094504be0008252825300045644121800204ea08fc001140d04760008d50823300040dc41158002052a088c0011115043e0008bf0821b00043f5410b80022922083c001167104160008a5a820300043ac40ff800205e2074c00101d103f6000842281f7000482b40f780021d0a07ac0010b0503ce0008a5481df000421840eb80023b4a073c00121f10396000817e81c7000460540e18002354a06ec0010e55036e000872681b3000439840d58002211a066c00110850326000883e817f00042ca40b780022102001c001000501ce0008072816b00045e340a780023baa052c0011dcd028e122888c813f019432c84a0812b137404a409b83de00e201fcb2f007e17a47f040118022007483183ef0b220f2204cc5a50b39024e403863307cd023e0008734810f08947628fed04390206000811880fb201c5e58126809700040bf86eb082a3c7433640499422096c3d282451dca2eb201cc001174d00ce38b83110c9208e416790bd1f4a14c421a402f8002275200fc04b005e007c2d489b2803f00bc00f800f009600e472e80331ca216f400d8a8d04ed00ce01c8e5d1cae01f473083d31c4e0ab46fb8a9f1a45007e025865b005e00cc2de8143003e012c0198e270b7a35cc32d80391cba395c1ea8049081a37dc08180a305561a6c34e817d032227ea024cd731cae00cc713802f01b60292019cd730072397472880331bee389c15680491cc21e147cc8fe880ff3bfc7f4404981b2012a019cdf71ca2389c72b8039009200ca03ec02f0096196c036404b80723974732804b00fa01fc0a48e611c4e0ac425b809880ff00bc03e804b1cca00e472e8e51055e389c25b80b700eb2c3c7af8b2300e901f60258e65005e00e472e8e571c4e01f472881cd1cc20f4c541407d9cca00e472e8e27096e0ac472b802f009602846e9801900fa1474730407d8562003c587820b05262a2c14683cf0f9601547b281011035012e732802f007239746b9804b00fa394471382b1096e37dc58c8a971cc23d940fe87cb1f7221a203ec02f0096005c2d48d731cca00e472e82af1c4e12dc5cb87cb16021ec43bb808e8097399472b8d73007239741ea8e27056212dc025810e80eb082c3dd8403012601f43b0813708f2015a036c5a31fb5010e1eb89e4806b00043f38838805f00e472e8e4d005e196c02187911c4e00d47308a731ca216f433340359c4e00d4726806d1cae052472882ad019901b605f802e808700d4017865b1c9a007c01c8e5d0932127c0218e611bee0a540368e57002201d45928e5080eb393402180b51cc101b621d83d31ca20e1c2de801b0d09010e017865b00da37dc00f802f0b5e170432d84991c9a0e0c3648a17055601fa01ace4d007239746b980751cc2) (ReplayFast.packedGroup 6 0x33c1568a39207e13ac0cf8635043e088c11b82ef052203dc3e8805b0fda35840a78dbc811700ac52f808b1b8101b675381151d450156023802500aa051400f865d008e01340e4802502ea16dc03687bd20ba0b0c752861d1d7200ac52f8dc1086e1064573405580da390a023c04700aa0132075ce450bea3902070c0ef1bd9011e023804d01a30ad40128a5f0102027404480c5820e1d5a045c05b020102266e185f51b7d01fe2fa8ea2808f013402380559c6e38fc0628dec808f01340e4866f0b6e0b0c3de80650cba0ad40a2801f01d605d402380890231011e032866f1d42011c35084b115e215cc24c404d804a01342db856b1d063a64265865b20ba3a5c089808b1d06044c0ec865b0996126424f84f7004a2af46d98237145a14a44e3404d804a01342b58e951c6a1a8474d82b100aa17d474b834d1b66016c06e812110e201ae363867a80ab03bc701404d8cde015474182c3009a38d202ac0250b6e197482e866f03c9013615881451d2a1a8432e866f004a007c02f8175009a35e439484a71c05013600e800f150a2bc41758b4b0d66082402a40479d420ac4440402580d6011c012807f1cf600dc343804c80ff011c07980250cde01fc5148d771c6237fc15a8103007e034400a84b11b5a016c070407f808e39dc0798025055e03c473e86a10b6e021443c80d50cfa19ec25886c720c63bd403f8d7681e303cc02382af1cee19bc0e4802504520b0c35085b704061ef400e8d77042607bc5a4814505d6433c30e80f0808f03cc012804700c600dc0878a29035e3622087c063006e3ad450f8e42808f03cc0318025006e043c08e803f01a2193c00284b10982131c0d28f6f008e007c02f816f0f6a0622087c0f3033a0ad41bd40f391de03cc012810f006e15ac74c410f804a1a4c087804d1d31043e2df8023040503ce337802501e60514087811d0ad6192474d8e03058638d41528e9713720a5415886eb170d043e07981450ad63a6c74a8e3505620a5c3508f8f01061f2c3e48871106a19ec35e901481e705fc00f4025804a01ae6ea856b1bae373c15684c5044a1c22012c06b004a38c2059c2ab010f052c148402580d6021c2b58e371c6a037c2db83a70166273c721865b1e8a12640678025093e35bc4508e3e81672b4c6f64087803e017c04382f7021d025e3f68d231c05021e035808704523912043c023040101ae079806b148e021c0a28e7b1cfa15ac0aa8e6a810f15ac52380df012e3a6405981631c3a021c6e0409785620dec1588e831c060a540a4805b1b66003404b8d7880d703cc06f85b700d639b40a28e7d0ad639ac156800b003a35dc0aa8e7b0996196c09784991cee127c43e4155855a0214080805b1b5a175473c85f501a901ae4eb806a81670ab46c481e90d4a3872035c0f301be16dc05984cb0cb601ac0ec84991d060074097849f046102ce06f856b1d320ac4005801d1af202cc02d8db306aa0a5c7c78c210fa208943b5879702aa32e470140f3803e05940798e6b02e2091c73e417182ca007c0798e6b03ba39b2079c05f01e639f417b808f04921f4473d82910996196c155833a81e7008c2db87bd005212fc25880f31cf5059600f81ab003e017c0b282f7011e1f44148828f0556094c14a84cb0cb60cec701416580be16dc0b280650f7a08b44d98ebc82cb017c0b880231d360594115417183b2094c02f817084a7017c04787a705560ac474c828503ce284470e424980be0bdc090424780be0bdc07b4241851e3b94066423b852a017c17b80c28463380c6bc87dd1d2908b604787d10292408414a82f71c3d08ae0318e99016702cc70142299c62018c71a42279bb6044c6f241fb8c3638da0b2c06b0b7604bc02640eb984e1c947e040378cb616ec34380eb02ca00da075c4cb0cb6037c27b84990a06141c255807707d203aa01cc03905a2020a0f1c1fb03c5086e157854a83f712ec5c541e3803a07ec1a785bf209e334c0f14219801e17ca10bc5bb025d08563758bb680db1974036804c81c7038c074821185262a420fac2390622169c2db879f002207d4107c72f042107564dc8bb681ff03fc0c480e301ee09941958305059a07520eec145003e046425881908233039c3f785b70f7a019432e8fc1023212620a0c491017d04be32d8f45004b132c29f865b00ca00a427b84990a4604bc01287890d56285c0cf83450c522c32097c06509ee196c26584990a4604ba01fc03f1616034432781dc8117022c0a040d1807e193c0684141886611d423683c4806f050401b42079922079c32085cc83cb008c0f28ac71a06293a101c7bd16e6019401481dd06d903ce15880f284030a5c0a6c14d149d0136265865b17b20134032849883ff1054851417b8cea05ec33441fd804616c440041f5802e2afa0f9c23904420bbc810828f053238220f8c7d11a66381a026c6590099078614e8a80830b19640c2403d801a00f20eec4ab15a9076632d8a40827716bc09d41698bee075a031c1a900c504562cc8114812b0b2c04a41378cb62b1208ec687007f16c401f40d19e52085c0688005089a04dc58540b385620472023c50301be011c1314077834a037c28184970a5e27d2022c0df0aea05a428189f4804316dc5ba845116420974010863b0166087c23d804500ee0a020a2c0df028900c60818030813f027c4d9404983d2))) (q (q (ReplayFast.packedGroup 6 0x8bc17e81a2806f1694046401b861e0052001cdd50006004473a40038006004400a80371cd6011432d85b51e8a199c00d815300d203dc05284b1098638c41b282ad02ea050c1228610808b39ac73d80451cf6054c0404037800600542d289b31cd639ec15785d5006d000e0088e75000601dc5ec80151cd603dc02f80870b56017c5ec80dd1d8a01f425881910451021e04f843f0cba16d43338351026d01f617a82f30556175c05181d280ef00540018e7b1cd601160a28173003d000e0018153002a39ac00dc0b71d8a38c434480fa800739b400a801b0cb63d142da86670bee39ac02281d700b6000c01f8898808b08fc0968e308037006c73d4037818a36b200dc01b1c62008e15784b70141006e7358015823a3754011811d04ae2ebc5cd8037002a16e41d380450cb6167403e801f025e41a400d907104460bf4043813b020204d4839824b04fe094452885ff0d162fe41848076810f39b42dc859d173639dc6bb803f010e000c0a9805b17ae05a203ec023023a16e4022865b0b3a095c5cd8037002a039c736803f1cee04ec0aa835520fe088c08082b90bb5011608e8257175e2e6c01b85b9013a4044079906904460bf408c81a3040a077c03e8ba905ba1be402240f38046047412b814b003d027608e802304ae0054097801b04460bbc07980e1013903ce7398e6f1c5a35d41eb8054813b39ec7188055896e224481040378046047401b80f700aa03cc2dc865d0cce027405284f51c620414177817d04ae087204ec05f01ba3d9473d809d1c610296386865d01fe126a01bc145002a008c08e80370b721974333801f01ce39dc01fc7ef0ff2276a01bc11d1cd9005601f8023074e053c01b8015014a169421781810ec612ac59f887b0c961042052c11d029e41fc37c812f054a046c022cd771cfa38c473c8dff02061bac14c8a20806f053c0ac80a50b4a26cc02280df0b722ebc0978121000a1d8c2568487006d02960ac811d029e054c06f85b9175e095c83490710446090c177827f014a077a0acc14f02b216944d985b904ae057c5d0907f04460c0c1b0816082b3007c0a781558046047412b85b911461f4473e82f705220aac83f90711462077a0a9ce7d0bea39e20a7c023023a1974022870501ee095c0ad814b8446228c17787d11cf640847184139973629e209ad07f026a41c44f59073048504d62dc825720fe0d5411182fd0201048683882570c2e088c31c89eb05fa150a080c2b90efa068a07fc7450a5a2aba04ccdc117b2370a022c5b90131008e080856b004604846e54023804600fe00d812e804715ac07f8eb1026a04e470a8295007e08ec00f804502963a7401182ef16263ab470a8d831c72040c75882a50dee1bac2538a2109da2e620a6c40b0efe1f520a5ce151b0638e40818eb10706026c0a582a50dee1bac510811b904e046a01fc56b007e385209cc5f517ae3ab209acdbb026a016c3e881391c29052e756809b1d39048614a8120826b06d4047413180be0562097c25720e22b1c52782db0445048612b9071044a2ddc0ed411d84ae41c40dc822282330dc41608250822b016c0bc410f80b6043a089c0150b4a1c8a087c0bb031d03fe07f81018ad639d207fc56b01ee05fc6f040f7828a007a078c2ab01e103ce2dc87bc81e3073414840e187a60f546c24037806e054a06cc13b1cf5034602887691529023626c842f047e2c4c3ad808c819f11d4874409d8562281204dc015085e060411f819720c1022e0bb8dac80db0f4c036408787aa01b605b8ec7076240a427c40558b66162a028c05d01b1011e1eb8046809b05d40d0404780a20eba01fc295029900de17c906a80670bbc043402f849a088a014c2991c0500962fa8eb680470a541204001853a0002008c02100210076253802e8023004401280231bce16ec00e85a9006d007600880231bce16ec32d8dcf148e132c0128ddb20ba089c3aa8499147a375c24f801d055a358c43e8de30b4642ec21e80f4804700440128023002e16a46e782b1006615ac6eb802901e900ce00880251b9e16a432e8145101a00cc00f8dd70326038a019c78b0049008e0088dcf0022376c01282b1004615ac6eb80810053027421e402380220ac46458c8f004a051400f80231bae297c0c980fe8047051400f865d00220ac433780250b7e008c0fe81e3026a378c6b1802907ba12c41b788810f96037409890208023013401280330b52004472185bb006f3d7401b4011809a009401985a90cde00fc71f80470ad638d415785b703ea0044075809b1add01360198047004a005c2b581f50b52203402680f50112016c071404d9b663a6c74b805b02b900fe0128017007d011e01280330b52219a019c047009a015403680250b4600cc7a3865b005603ac070406d80aa0134012804703fa168c036808b058620340198437019e3af46e08eb9055a1bac20c81d4819f01340688054811700940fe821680db015401280470b4620340d9810080ab009402381fd1c6a009402381fd009a3a6c2d18f47101a196c6d98e990586016c158808f0fa207cc0f889b916de10dc10a404d804a011c2d181ac808f00941d3804700aa01344e7806d0b76196c82e81fb01d638dc71f81d90932007424f81411add01b60238e43009b009402680550b6e011c045865b20ba132c7a2806509ee13d424c849f00da) (ReplayFast.packedGroup 6 0x4c00580090082003c10487511bae00745168199001208246eb8db31d32016c02788690526052471a404f8012003c10487511d062dbc09f8e02803b00241778301003e017c00e8e8305ae380a00ec209003a21a2020c033001600246bc40198016006484182ba8033002c17d8019045e27fa019c00b066a00cc00c84d08067002c00981f90b7241c412b8fad03be08dc11182ab014a00ca00cc2fb07c9004e187800b00121f0c12e89bd044a08bc0098a2505de35e4004800f003208241378065038a0a4c171804f017209e400f8e0300ba055c147844f00dd002e005804100c635dc031800304ba289400f89bd05de1f0c029823f1bfe36b402b8129111a050c27a86150e89015e0458e7a80a7018c001825d144a007c4de82ff0f86028473d82af14c2042c58f8dac80a3069c735404d82a2000a020c01b1cd6051400f80159c060a54098803f1bad002e00a800b1af2002c0318d76801706c402685ad002a010432c870d00a2000c0318dd700a6002c17782fb0602093c00f80110d5a017c74580f10d31014e0288223111a194438685ad0c7e050c17d82ff034600443568455169e0bca028c7c304ba26f483a8a25111a0bfc3288b1f04850106020801596060052020c04d008239ac7418e9713da380a020c04d0082018c00187c304ba41d4512824306e202ba020c65d204a0d641aa819b041a0104028806500ae045c35a80cb00a5015e1068ae9002a0b0c032805701a60a9417686af00a70d9424d405186b20d540cd820d00822ba400a85ad054a1d343de8065058604045d984eb05d901061ac83550336083453580650bba04e47ef82c300822692026c5ad0b15012e3f68092808f188464083e6808702343898546807f26f455487c2807317cc74b402f81be01b474a402b831a36ca012c16d1c05008e5e181cb0c75007614980c2802708d401740098022004c11b8009025a37b2009c0090026007470a806504de168c2d385a9001238346cc8e1b1c32019c6e6401d80123854009800f0012008c706801d136638746cc841901022a745358e1900a626bc4da40238026003c00480231c3608e44d9821b1c39008e00480751c3226cc70e86a1055e003c57785f7039200e454e8145017a007c011826f1b9a01346f64023858637b42428f248027002470a80090026168c2d385a91c1a36646b58e1b1c3203dc02181ef153a01e470e401d8be6386a009c0091c2a004c3e180091366373470e80231bd9004e11c80090026386c70a8e0d1b3235ac4d980f71c3a2a74021818a802708e411280090026386c4d98a6b00122a7400b8009016e032476288351c3a387c81682110095004e00489b31c2a002470c80091ad6010c70e400b82fa0882004c009046e004c14c800b14be20341558a2d043e168c1778245051e1f2c76281cf03ce06fc0c2802a80170a641a680d714be0ab407540098012051400f800b003a0a6402e80e900a2129c71b401d8cba0a640088dbb1b72129c00e80650b4636f4095803e803b1aec535809907b636f2005c009028a007c32e8299002216a400b80a9001601740718e3900ba0d0c02887f9093e0e8c1d280cf058d002e00b85a90d7629ac5ec80991b7a031c05e40098012007c00e80250016017414c80510186129c17b8ea680170a646dc8dc3094e0bdc340810d0015009614c802500fe03440444025853203bc06a82ad0eda1f4c6d08a9501623a9a00ec009003e005c2f985a905320074044805d01d9007600b85a90532004406a80f50fa63684058805d06863ac2004c299019a002411c8221025a0bbc14787d10f921fb441a8e3701fe129c005c6e903fe0e22004c0cd053200440d480091d763a8c75684a7012a04341c3883915f20f3c6c380251132003c58785ad041617bc06282e500d1002606680df002200742cb85a3001201fc04485f500fa00942538a4d157a1fa421e826f008d002606f80cd01de02fc05382ad05de36841108223020e08d40de80090016028c05580951bb50076066801d00fe02242fa84a7083226cc1c48ebd010a1fba00ec0cd01de0ab46d0801d1c6d033609182990b52005c2f980ed019a36fc02d8de51652361c07c8e40819b0a642d480170be603b409180cd011217d402d8de91652362c07c8e44819b0a6400b80df0016033407e88451c8a005c2d480e7009503b600381891366021a06bc0cd1dca0dd205ec01107460e943b0847521d210e437680bc812b0a6425380c901de035c27c80350eca0f4c04a80ec8233037c00f410f8b4e08e4107879e820b0354536801e820716a44f082071e4103ce37585f5104a0322028c0f300a104060088bc881ff129c3364053803e014c70c40f9855a34cc08187cb1eca3b1454b80f903a607442a2833303da1fcc0c340fb83ce0a4c0e040f7827a2822079c7691e05039e112837680ff01fc7534045849e0112016c2ad0059031611a8ade814b064c00f4045808a087a051c0111c7101e632c8078805f0c64017407987a616d4386807905560bd434c84b10d3e319476c407983a201e43d584b11066060a050c88d0286296204fc25d043e19645ec8b57111a050c2d28a58813b079c0874025804a3aca046cbc30ab6151a043cebd0bea3ae203ecead0bea3ac2023c8371d8a3b1c7588eb7008e362a03bc1c503860a4c112804a80d3093c50080458446)) (q (ReplayFast.packedGroup 6 0x3a5c0008e6b003227f40608e951d06079c1e9811e8003002c00b80111d16005432d8e990cba3a6c00e8e9700020a5c74180c91416044c41a85891d29005e00f80111d1600540138e830cba3a6c00e8e970032043a00ac0151d06005c00fc0211cd5005600580111d1600a47358015003e0064017401580160044745802b1d2a00540128e82802b002c05f8123002a3a5c01b80228057004474580191cd60004741801521ba3a5a00cc0191d06005e00b80150071006600585a31c0600ac74b80191d3605140828278805700447458027047204ca014c0111d1600060058e03016a380c25380290712002c1128415094e146474a800113da1ba474b859f0c4d00a6005813c804f002c6bc80351c05009657583d3012d008e0858db2803b380c00cc00b002a3a0c0088e8b094e0064149829d1cd600d427c8d7907a62c3c74a4019802a3a0c25380f2802b002c00c801d1d32196c00a8e9b002e16a47018299001603cc053849f05ee046402c401d804239ac2d4801c8043002c012401d80223a2c00a8e9b003a127c01480f2803b002c57587f70dd6005c1d183a5079e10540728225038e0a4c1d8817b010500560058015003a203400c401d801616a400cc0251cd500566d98145003e0174003400d801636cc02d8dd700ba007c0068e8301be09bc6bc80111d160504791816b093e12c420a8b6f092e191436c90a2801b002c0088e8b01be09bc6bc83d7028a3a6c0548e031d2e38d45d88111108a1d2c54485a90019004e0058a4a801f0a5c0058146801b005c03b4007800e002e00c800d0026005473585a7101a08e46d9800b00b61f0c6eb400b8016004c00a8019001a39ac2d3880d1b6608e43e18dd7017638d406e874904420bbc701800f01f600c2009c0190352006c71a801d02f20a540d4801b003200340058027007e375c02f805b003e36cc11e84fb047e026c741814d00263a5200ec1a90036380c00cc00b003200740f4872d1bd900760048dff0033002c004800d0032000c01089bd05de38c473a802d14c607bc3bb8e7700f6036200cc0490015005601d800c8027167c023400f801a169c0048dd70186016c13c400d801a004c00c8091001e3eb42dc825704be0294111907505de0bfc0fb8014801f002c00c800d0026003c74b801d1b6608dc4068a2d0e2e0de42d482ef1d2a007c74183dd00be1ca419880c3011e198c2fd862e803b003c00680131d2e002c00c806100b6008c00f8379044a023c039886b082a2dbc2fe801d13e60a4c24f866c8047002c00c80bb00b6003c74b80db0e9e00ac30080228057016c06d874f0176178403740238bc201c200ec061082a2dbc0b38869079e027200cc00d0026003c00580191d2e375c12e87c3137a0084512823705de3a2c00f8db300ba023c06d87d11db62824741809f1d32408471a4019801a004c7d6830f04ae097c0528223009e0bbc386808f1b9e04946f340158166077a009c00d028a007c007801b002a39aa007c00d0392002400782ad0451003e32e80630012000c0108e75137a0bbc0058a6105221fb43e58ec51fd239dc3828e6d107237fa006c013001a002c0048153001e0064122829504b50066009800d0012054c007821f0446089415940138036095c2b5807d20e2013c11189a70e020bbc07581f9150e004c40980868027095c2dc801b066a077c83a82b901d612dc043400d9d3617d474b400b801a002c00c80431d363aec0048013003a000a00cc00b001a003c00680430bea3a5c00480130006002c00c400d8096086400980030086008c6eb800d005636cc589823f05de380c14a817904c20a3c02f81e70fa21f2400f87ed1f2a00f4741809303c23a52015c0230086012c10c80131bae00cc001400d8046010c02582190026375c001800d005500ce08a8e02804700cc0298055055a008c830805680470154156800b00960024009800300a2007c11e805300b6008c12280571c7e2c4c1778a1316f21eba02bc05b1b410156005804b0012004c0018051003e08f4029805b004617540848dbc8047167c011824f0d2a011c112823f17be3702029c00900a2007c11e80130096002c0298de300aa008e011822280ab002400980531bc6002c6f48051003e08f40258245049e1a541068de7024e0abc0428f010d3e21e403540538012004c0ca800280a3002400980330326017c11f812d1b9d012e02880090026000c6b1818d00a2002400980031ac22c4c04d823f05de35f46b582611436079c0f587d100963612028cd790087006c54782570b72006c0979071000a010c027804d134d013e00d907104ae088c1ca85b9163a0bc2026c1f9150e077c51781c48087002c075801b20e2095c111839505de15ac03e907f0b72413c19a85a9036e01fc0ef80e105720154043404184be006a01dca8f003500ce00480130099008e2a3833f04660834019401384ba41d44de82ef0f86008400580130376054c73a8e3120c2298c01687f703ce00ec73b85ad004602b4403403b837638c400580210026298c3f68e7d0bea39d46ff803b15f2295a01dc00b002606ec7188a6304ba054c8308dad1aee042c00f803b065e39b201dc1bb1c6200840098e75007612dc4d98e7a8067049c3568042803b002c2fb8a9d003325ac07540138f8608944de82ef00360142007ca9d1c35002e00c83690066) (q (ReplayFast.packedGroup 2 0xbbc004800b1bfd000600380010b7204bc020830f20fe41c4027801b04ae00ec00280a5008a2894111804d06c22a1c1ca85f9215615e41d9400b8016029a000c01f0016000400b80150cb63a6432e8e9b003a3a5c00c8e95001a032411c88330206004c74140018016004474580150cb63a6432e8e9b003a) (ReplayFast.packedGroup 0 0x1e00040048003137a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34065 : (runProg 6 (evenMask 217) (s34065,get4 s34065 0) p34065).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1.H1 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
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
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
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
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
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
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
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
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 44] [32] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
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
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 44] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 44] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4279 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4283 := (m.poolC true [19, 38] [32] 0 0 (by decide))
  have Z4287 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 44] [32] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [28, 44] [32] 0 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 44] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4699 := (m.poolC true [44, 59] [32] 0 0 (by decide))
  have Z4703 := (m.poolC true [44, 61] [32] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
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
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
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
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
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
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 36] [63] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6195 := (m.poolC false [9, 33] [63] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6319 := (m.poolC false [12, 36] [63] 0 0 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6537 := (m.poolC false [33, 36] [15] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [63] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [15] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h25 h37 h50 h51 h57 h58 h69 h74 h75 h85 h89 h101 h105 h117 h119 h122
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u25 := posOk (f:=f) (i:=25) ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mpr h25)
  have u37 := negOk (f:=f) (i:=37) (fun eq => h37 ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u41 := (R u105 Z2083 105)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u55 := (R u119 Z2787 119)
  have u17 := (R u49 (R u25 (R u1 Z850 1) 25) 49)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u97 := (R u113 (R u105 (R u65 Z1705 65) 105) 113)
  have good : Claims4 f s34065 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),Z3660,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1022,Z4931,Z1022,Z1022⟩,⟨Z1859,Z5836,Z1859,Z1859⟩,⟨Z2744,(R Z7209 u74 74),Z2744,Z2744⟩⟩,⟨⟨Z291,Z3863,Z291,Z291⟩,⟨(R u96 Z1241 96),Z5116,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u105 Z2110 105),Z6120,(R u105 Z2110 105),(R u105 Z2110 105)⟩,⟨Z3026,Z7588,Z3026,Z3026⟩⟩,⟨⟨Z565,Z4187,Z565,Z565⟩,⟨(R u85 Z1512 85),Z5263,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨(R u105 Z2327 105),Z6378,(R u105 Z2327 105),(R u105 Z2327 105)⟩,Z3211⟩,⟨⟨Z741,Z4659,Z741,Z741⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5591,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u112 Z2478 112),Z6846,(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3436⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3719,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z4989,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨(R Z1948 u37 37),Z5930,(R Z1948 u37 37),(R Z1948 u37 37)⟩,⟨(R Z2782 u117 117),(R Z7278 u74 74),(R Z2782 u117 117),(R Z2782 u117 117)⟩⟩,⟨⟨Z316,Z3885,Z316,Z316⟩,⟨(R (R Z1355 u89 89) u122 122),Z5144,(R (R Z1355 u89 89) u122 122),(R (R Z1355 u89 89) u122 122)⟩,⟨(R u58 Z2150 58),(R Z6178 u74 74),(R u58 Z2150 58),(R u58 Z2150 58)⟩,⟨(R u58 Z3054 58),(R (R Z7742 u37 37) u101 101),(R u58 Z3054 58),(R u58 Z3054 58)⟩⟩,⟨⟨(R Z617 u74 74),Z4275,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u96 Z1558 96),Z5305,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2364 48),(R (R Z6539 u37 37) u101 101),(R u48 Z2364 48),(R u48 Z2364 48)⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4741,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R Z1761 u97 97),Z5648,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u113 Z2551 113),(R (R (R Z6924 u37 37) u75 75) u101 101),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3489⟩⟩,⟨⟨⟨Z176,Z3767,Z176,Z176⟩,⟨Z1140,Z5048,Z1140,Z1140⟩,⟨(R (R Z1998 u37 37) u55 55),Z6008,(R (R Z1998 u37 37) u55 55),(R (R Z1998 u37 37) u55 55)⟩,⟨Z2840,(R (R (R Z7372 u37 37) u75 75) u101 101),Z2840,Z2840⟩⟩,⟨⟨Z372,Z4047,Z372,Z372⟩,⟨(R (R Z1409 u75 75) u89 89),Z5195,(R (R Z1409 u75 75) u89 89),(R (R Z1409 u75 75) u89 89)⟩,⟨(R u105 Z2217 105),(R Z6234 u75 75),(R u105 Z2217 105),(R u105 Z2217 105)⟩,Z3109⟩,⟨⟨Z648,Z4407,Z648,Z648⟩,⟨(R u96 Z1603 96),Z5353,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2406 48),(R (R Z6610 u37 37) u101 101),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3335⟩,⟨⟨(R Z931 u81 81),Z4779,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1809,Z5692,Z1809,Z1809⟩,⟨Z2628,(R (R Z7014 u37 37) u101 101),Z2628,Z2628⟩,Z3533⟩⟩,⟨⟨⟨Z247,Z3830,Z247,Z247⟩,⟨(R u119 Z1192 119),Z5069,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨(R u48 Z2041 48),Z6066,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u58 Z2959 58),(R (R Z7462 u37 37) u101 101),(R u58 Z2959 58),(R u58 Z2959 58)⟩⟩,⟨⟨Z471,Z4115,Z471,Z471⟩,⟨(R u96 Z1450 96),Z5244,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2269 112),Z6298,(R u112 Z2269 112),(R u112 Z2269 112)⟩,(R Z3153 u117 117)⟩,⟨⟨Z690,Z4487,Z690,Z690⟩,⟨(R u96 Z1644 96),Z5453,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2453,(R (R Z6723 u37 37) u101 101),Z2453,Z2453⟩,Z3397⟩,⟨⟨(R Z985 u81 81),Z4903,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1840,Z5738,Z1840,Z1840⟩,⟨Z2671,(R (R Z7137 u37 37) u101 101),Z2671,Z2671⟩,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3675,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1029,Z4940,Z1029,Z1029⟩,⟨Z1865,Z5863,Z1865,Z1865⟩,⟨Z2754,(R Z7225 u74 74),Z2754,Z2754⟩⟩,⟨⟨(R Z296 u69 69),Z3870,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u96 Z1247 96),Z5127,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u105 Z2116 105),Z6136,(R u105 Z2116 105),(R u105 Z2116 105)⟩,⟨Z3031,Z7596,Z3031,Z3031⟩⟩,⟨⟨Z573,Z4211,Z573,Z573⟩,⟨(R u32 Z1522 32),Z5267,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u105 Z2340 105),Z6414,(R u105 Z2340 105),(R u105 Z2340 105)⟩,(R Z3235 u55 55)⟩,⟨⟨Z749,Z4683,Z749,Z749⟩,⟨(R (R Z1737 u2 2) u50 50),Z5597,(R (R Z1737 u2 2) u50 50),(R (R Z1737 u2 2) u50 50)⟩,⟨(R u112 Z2482 112),(R (R Z6861 u37 37) u101 101),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3445⟩⟩,⟨⟨⟨Z158,Z3733,Z158,Z158⟩,⟨Z1114,Z4997,Z1114,Z1114⟩,⟨Z1966,Z5958,Z1966,Z1966⟩,⟨(R u119 Z2821 119),(R Z7301 u75 75),(R u119 Z2821 119),(R u119 Z2821 119)⟩⟩,⟨⟨Z336,Z3983,Z336,Z336⟩,⟨(R (R Z1359 u74 74) u122 122),Z5152,(R (R Z1359 u74 74) u122 122),(R (R Z1359 u74 74) u122 122)⟩,⟨(R Z2158 u41 41),(R Z6193 u74 74),(R Z2158 u41 41),(R Z2158 u41 41)⟩,⟨Z3077,Z7754,Z3077,Z3077⟩⟩,⟨⟨Z622,Z4291,Z622,Z622⟩,⟨(R u32 Z1573 32),Z5322,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2378 112),Z6562,(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3318⟩,⟨⟨Z883,Z4745,Z883,Z883⟩,⟨Z1770,Z5658,Z1770,Z1770⟩,⟨(R u113 Z2558 113),(R (R Z6938 u37 37) u101 101),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3496⟩⟩,⟨⟨⟨Z185,Z3793,Z185,Z185⟩,⟨(R Z1173 u55 55),Z5057,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨(R u119 Z2009 119),Z6026,(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨(R u119 Z2867 119),Z7398,(R u119 Z2867 119),(R u119 Z2867 119)⟩⟩,⟨⟨Z378,Z4067,Z378,Z378⟩,⟨(R u32 Z1419 32),Z5202,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u105 Z2227 105),(R Z6244 u75 75),(R u105 Z2227 105),(R u105 Z2227 105)⟩,Z3121⟩,⟨⟨Z663,Z4427,Z663,Z663⟩,⟨(R u96 Z1607 96),Z5360,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2410 48),(R (R Z6626 u37 37) u101 101),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3352⟩,⟨⟨Z936,Z4790,Z936,Z936⟩,⟨(R Z1814 u97 97),Z5702,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨Z2648,(R Z7040 u74 74),Z2648,Z2648⟩,Z3553⟩⟩,⟨⟨⟨Z262,Z3847,Z262,Z262⟩,⟨(R u32 Z1210 32),Z5075,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u48 Z2048 48),Z6082,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u58 (R (R Z2968 u50 50) u57 57) 58),Z7492,(R u58 (R (R Z2968 u50 50) u57 57) 58),(R u58 (R (R Z2968 u50 50) u57 57) 58)⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z4135,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨(R u96 Z1457 96),Z5250,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2279 112),(R (R Z6317 u37 37) u101 101),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3158⟩,⟨⟨Z706,Z4511,Z706,Z706⟩,⟨(R u96 Z1648 96),Z5499,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2461 48),(R Z6754 u74 74),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3417⟩,⟨⟨Z992,Z4910,Z992,Z992⟩,⟨Z1845,Z5746,Z1845,Z1845⟩,⟨Z2675,(R (R Z7151 u37 37) u101 101),Z2675,Z2675⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3682,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1037,Z4947,Z1037,Z1037⟩,⟨Z1869,Z5868,Z1869,Z1869⟩,⟨Z2773,(R Z7252 u74 74),Z2773,Z2773⟩⟩,⟨⟨Z300,Z3875,Z300,Z300⟩,⟨(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57),Z5135,(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57)⟩,⟨(R u105 Z2125 105),(R (R Z6140 u37 37) u101 101),(R u105 Z2125 105),(R u105 Z2125 105)⟩,⟨Z3038,Z7603,Z3038,Z3038⟩⟩,⟨⟨Z588,Z4231,Z588,Z588⟩,⟨(R u32 Z1533 32),Z5287,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2350 48),Z6428,(R u48 Z2350 48),(R u48 Z2350 48)⟩,(R u119 Z3254 119)⟩,⟨⟨(R Z773 u75 75),Z4711,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨Z1752,Z5621,Z1752,Z1752⟩,⟨(R u112 Z2487 112),Z6891,(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3452⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3758,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨(R u85 Z1124 85),Z5007,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z1970,(R Z5966 u75 75),Z1970,Z1970⟩,⟨(R u119 Z2831 119),(R (R (R Z7312 u37 37) u75 75) u101 101),(R u119 Z2831 119),(R u119 Z2831 119)⟩⟩,⟨⟨(R Z348 u69 69),Z3999,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R u25 Z1376 25),Z5178,(R u25 Z1376 25),(R u25 Z1376 25)⟩,⟨Z2189,(R Z6200 u74 74),Z2189,Z2189⟩,⟨(R Z3099 u122 122),(R (R Z7775 u37 37) u101 101),(R Z3099 u122 122),(R Z3099 u122 122)⟩⟩,⟨⟨Z632,Z4315,Z632,Z632⟩,⟨(R u32 Z1578 32),Z5343,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2388 112),(R (R Z6571 u37 37) u101 101),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3323⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4757,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R (R Z1789 u3 3) u51 51),Z5669,(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨(R u113 Z2604 113),Z6962,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3505⟩⟩,⟨⟨⟨Z189,Z3800,Z189,Z189⟩,⟨(R u119 Z1181 119),Z5061,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨(R u119 Z2022 119),(R Z6036 u74 74),(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨(R u119 Z2873 119),(R (R Z7415 u37 37) u101 101),(R u119 Z2873 119),(R u119 Z2873 119)⟩⟩,⟨⟨Z386,Z4083,Z386,Z386⟩,⟨(R u32 Z1426 32),Z5224,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2248 48),(R Z6270 u75 75),(R u48 Z2248 48),(R u48 Z2248 48)⟩,(R Z3131 u57 57)⟩,⟨⟨(R Z669 u69 69),Z4443,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u32 Z1629 32),Z5409,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2430 112),Z6668,(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3375⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4843,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1820,Z5707,Z1820,Z1820⟩,⟨(R (R Z2652 u50 50) u51 51),Z7068,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3560⟩⟩,⟨⟨⟨(R Z269 u2 2),Z3852,(R Z269 u2 2),(R Z269 u2 2)⟩,⟨(R u32 Z1218 32),Z5083,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2064 112),(R Z6102 u74 74),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3005,Z7526,Z3005,Z3005⟩⟩,⟨⟨Z518,Z4151,Z518,Z518⟩,⟨(R u25 Z1472 25),Z5255,(R u25 Z1472 25),(R u25 Z1472 25)⟩,⟨(R u112 Z2286 112),Z6328,(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3167⟩,⟨⟨(R Z723 u74 74),Z4575,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u96 Z1652 96),Z5506,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2468 48),(R Z6773 u75 75),(R u48 Z2468 48),(R u48 Z2468 48)⟩,Z3424⟩,⟨⟨Z1005,Z4921,Z1005,Z1005⟩,⟨Z1850,Z5752,Z1850,Z1850⟩,⟨Z2679,(R Z7189 u74 74),Z2679,Z2679⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3708,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1041,Z4979,Z1041,Z1041⟩,⟨Z1943,Z5872,Z1943,Z1943⟩,⟨Z2777,(R (R (R Z7266 u37 37) u74 74) u101 101),Z2777,Z2777⟩⟩,⟨⟨Z309,Z3879,Z309,Z309⟩,⟨(R u58 (R u25 Z1317 25) 58),Z5140,(R u58 (R u25 Z1317 25) 58),(R u58 (R u25 Z1317 25) 58)⟩,⟨(R u105 (R Z2133 u97 97) 105),Z6162,(R u105 (R Z2133 u97 97) 105),(R u105 (R Z2133 u97 97) 105)⟩,⟨Z3047,(R (R Z7610 u37 37) u101 101),Z3047,Z3047⟩⟩,⟨⟨(R (R Z612 u74 74) u75 75),Z4247,(R (R Z612 u74 74) u75 75),(R (R Z612 u74 74) u75 75)⟩,⟨(R u96 Z1547 96),Z5300,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2360 48),Z6446,(R u48 Z2360 48),(R u48 Z2360 48)⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4734,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1756,Z5636,Z1756,Z1756⟩,⟨(R u113 Z2508 113),(R (R (R Z6909 u37 37) u74 74) u101 101),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3458⟩⟩,⟨⟨⟨Z172,Z3762,Z172,Z172⟩,⟨(R u85 Z1128 85),Z5025,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R Z1974 u101 101),Z5994,(R Z1974 u101 101),(R Z1974 u101 101)⟩,⟨(R u119 (R Z2835 u117 117) 119),(R (R (R Z7362 u37 37) u75 75) u101 101),(R u119 (R Z2835 u117 117) 119),(R u119 (R Z2835 u117 117) 119)⟩⟩,⟨⟨Z353,Z4023,Z353,Z353⟩,⟨Z1395,Z5186,Z1395,Z1395⟩,⟨(R Z2210 u41 41),(R Z6212 u74 74),(R Z2210 u41 41),(R Z2210 u41 41)⟩,⟨(R Z3104 u122 122),(R (R Z7810 u37 37) u101 101),(R Z3104 u122 122),(R Z3104 u122 122)⟩⟩,⟨⟨(R Z639 u9 9),Z4371,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u96 Z1599 96),Z5347,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2402 48),Z6582,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3327⟩,⟨⟨Z923,Z4772,Z923,Z923⟩,⟨Z1798,Z5679,Z1798,Z1798⟩,⟨(R u119 (R u113 Z2614 113) 119),(R (R Z6993 u37 37) u101 101),(R u119 (R u113 Z2614 113) 119),(R u119 (R u113 Z2614 113) 119)⟩,Z3514⟩⟩,⟨⟨⟨Z193,Z3826,Z193,Z193⟩,⟨(R u85 Z1188 85),Z5065,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u48 Z2032 48),Z6048,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u113 Z2930 113),Z7448,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z403,Z4099,Z403,Z403⟩,⟨(R u96 Z1440 96),Z5237,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2259 48),(R Z6286 u75 75),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3141⟩,⟨⟨Z677,Z4463,Z677,Z677⟩,⟨(R u32 Z1636 32),Z5436,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2434 112),(R Z6714 u74 74),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3392⟩,⟨⟨Z979,Z4859,Z979,Z979⟩,⟨Z1830,Z5716,Z1830,Z1830⟩,⟨Z2666,Z7128,Z2666,Z2666⟩,Z3614⟩⟩,⟨⟨⟨Z287,Z3857,Z287,Z287⟩,⟨(R u96 Z1232 96),Z5100,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2071 112),Z6110,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R (R Z3020 u51 51) u57 57),(R (R Z7541 u37 37) u101 101),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4171,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u85 Z1500 85),Z5259,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨Z2311,Z6362,Z2311,Z2311⟩,(R Z3206 u122 122)⟩,⟨⟨Z737,Z4615,Z737,Z737⟩,⟨(R u96 Z1656 96),Z5541,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2474 112),(R (R Z6810 u37 37) u101 101),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3430⟩,⟨⟨Z1017,Z4926,Z1017,Z1017⟩,⟨Z1854,Z5787,Z1854,Z1854⟩,⟨Z2736,(R Z7197 u74 74),Z2736,Z2736⟩,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17),Z3671,(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17)⟩,⟨Z1023,Z4932,Z1023,Z1023⟩,⟨Z1860,Z5837,Z1860,Z1860⟩,⟨Z2748,(R (R (R Z7219 u37 37) u74 74) u101 101),Z2748,Z2748⟩⟩,⟨⟨Z293,Z3866,Z293,Z293⟩,⟨(R u96 Z1242 96),Z5117,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u105 Z2112 105),Z6130,(R u105 Z2112 105),(R u105 Z2112 105)⟩,⟨Z3028,(R (R Z7589 u37 37) u101 101),Z3028,Z3028⟩⟩,⟨⟨Z567,Z4199,Z567,Z567⟩,⟨(R Z1515 u89 89),Z5264,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u105 Z2328 105),Z6380,(R u105 Z2328 105),(R u105 Z2328 105)⟩,Z3223⟩,⟨⟨Z742,Z4663,Z742,Z742⟩,⟨Z1712,Z5592,Z1712,Z1712⟩,⟨(R u112 Z2479 112),(R (R Z6848 u37 37) u101 101),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3437⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3721,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z4992,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨Z1950,Z5951,Z1950,Z1950⟩,⟨(R Z2783 u117 117),(R Z7294 u75 75),(R Z2783 u117 117),(R Z2783 u117 117)⟩⟩,⟨⟨Z320,Z3886,Z320,Z320⟩,⟨(R (R (R Z1356 u74 74) u89 89) u122 122),Z5145,(R (R (R Z1356 u74 74) u89 89) u122 122),(R (R (R Z1356 u74 74) u89 89) u122 122)⟩,⟨(R u58 Z2152 58),(R Z6180 u74 74),(R u58 Z2152 58),(R u58 Z2152 58)⟩,⟨(R u58 Z3055 58),(R (R Z7743 u37 37) u101 101),(R u58 Z3055 58),(R u58 Z3055 58)⟩⟩,⟨⟨Z618,Z4279,Z618,Z618⟩,⟨(R u96 Z1559 96),Z5306,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2375 112),(R (R Z6540 u37 37) u101 101),(R u112 Z2375 112),(R u112 Z2375 112)⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4742,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R Z1762 u97 97),Z5649,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u113 Z2552 113),(R Z6930 u75 75),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3491⟩⟩,⟨⟨⟨Z177,Z3771,Z177,Z177⟩,⟨Z1147,Z5052,Z1147,Z1147⟩,⟨(R Z1999 u37 37),Z6010,(R Z1999 u37 37),(R Z1999 u37 37)⟩,⟨(R Z2864 u55 55),(R (R (R Z7375 u37 37) u75 75) u101 101),(R Z2864 u55 55),(R Z2864 u55 55)⟩⟩,⟨⟨Z374,Z4051,Z374,Z374⟩,⟨(R (R Z1410 u75 75) u89 89),Z5196,(R (R Z1410 u75 75) u89 89),(R (R Z1410 u75 75) u89 89)⟩,⟨(R u105 Z2218 105),(R Z6238 u75 75),(R u105 Z2218 105),(R u105 Z2218 105)⟩,Z3114⟩,⟨⟨Z650,Z4411,Z650,Z650⟩,⟨(R u96 Z1604 96),Z5355,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2407 48),(R (R Z6612 u37 37) u101 101),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3337⟩,⟨⟨(R Z932 u81 81),Z4786,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1811,Z5694,Z1811,Z1811⟩,⟨Z2645,(R (R Z7015 u37 37) u101 101),Z2645,Z2645⟩,Z3534⟩⟩,⟨⟨⟨Z249,Z3831,Z249,Z249⟩,⟨(R u119 Z1193 119),Z5070,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨(R u48 Z2044 48),(R (R Z6070 u37 37) u101 101),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u58 Z2962 58),(R (R Z7463 u37 37) u101 101),(R u58 Z2962 58),(R u58 Z2962 58)⟩⟩,⟨⟨Z472,Z4119,Z472,Z472⟩,⟨(R u96 Z1451 96),Z5247,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2273 112),Z6300,(R u112 Z2273 112),(R u112 Z2273 112)⟩,(R Z3155 u117 117)⟩,⟨⟨Z692,Z4495,Z692,Z692⟩,⟨(R u96 Z1645 96),Z5459,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2456 48),(R (R Z6740 u37 37) u101 101),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3399⟩,⟨⟨(R Z986 u81 81),Z4904,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1842,Z5743,Z1842,Z1842⟩,⟨Z2672,(R (R Z7146 u37 37) u101 101),Z2672,Z2672⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3677,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨Z1031,Z4942,Z1031,Z1031⟩,⟨Z1866,Z5864,Z1866,Z1866⟩,⟨(R Z2756 u50 50),(R Z7248 u74 74),(R Z2756 u50 50),(R Z2756 u50 50)⟩⟩,⟨⟨(R Z297 u69 69),Z3872,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u25 (R (R Z1275 u9 9) u17 17) 25),Z5128,(R u25 (R (R Z1275 u9 9) u17 17) 25),(R u25 (R (R Z1275 u9 9) u17 17) 25)⟩,⟨(R u105 Z2119 105),(R (R Z6137 u37 37) u101 101),(R u105 Z2119 105),(R u105 Z2119 105)⟩,⟨Z3032,(R (R Z7597 u37 37) u101 101),Z3032,Z3032⟩⟩,⟨⟨Z574,Z4215,Z574,Z574⟩,⟨(R u32 Z1523 32),Z5271,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R Z2345 u101 101),(R (R Z6418 u37 37) u101 101),(R Z2345 u101 101),(R Z2345 u101 101)⟩,(R Z3236 u55 55)⟩,⟨⟨Z765,Z4687,Z765,Z765⟩,⟨Z1749,Z5603,Z1749,Z1749⟩,⟨(R u112 Z2483 112),(R (R Z6862 u37 37) u101 101),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3446⟩⟩,⟨⟨⟨Z159,Z3735,Z159,Z159⟩,⟨(R Z1119 u21 21),Z4999,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨Z1967,Z5960,Z1967,Z1967⟩,⟨(R u119 Z2822 119),(R Z7305 u75 75),(R u119 Z2822 119),(R u119 Z2822 119)⟩⟩,⟨⟨Z343,Z3987,Z343,Z343⟩,⟨Z1360,Z5160,Z1360,Z1360⟩,⟨(R u105 Z2164 105),(R Z6194 u74 74),(R u105 Z2164 105),(R u105 Z2164 105)⟩,⟨Z3086,(R (R Z7770 u37 37) u101 101),Z3086,Z3086⟩⟩,⟨⟨Z626,Z4299,Z626,Z626⟩,⟨(R u32 Z1574 32),Z5325,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2385 112),Z6566,(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3319⟩,⟨⟨Z894,Z4751,Z894,Z894⟩,⟨(R Z1786 u51 51),Z5661,(R Z1786 u51 51),(R Z1786 u51 51)⟩,⟨(R Z2574 u122 122),Z6946,(R Z2574 u122 122),(R Z2574 u122 122)⟩,Z3498⟩⟩,⟨⟨⟨Z186,Z3794,Z186,Z186⟩,⟨(R u85 Z1175 85),Z5058,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z2010,Z6030,Z2010,Z2010⟩,⟨(R u119 Z2869 119),Z7402,(R u119 Z2869 119),(R u119 Z2869 119)⟩⟩,⟨⟨Z379,Z4071,Z379,Z379⟩,⟨(R u32 Z1420 32),Z5203,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u105 Z2229 105),(R Z6254 u75 75),(R u105 Z2229 105),(R u105 Z2229 105)⟩,(R Z3126 u57 57)⟩,⟨⟨(R Z665 u69 69),Z4431,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u96 Z1608 96),Z5362,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2411 48),(R (R Z6628 u37 37) u101 101),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3357⟩,⟨⟨Z941,Z4826,Z941,Z941⟩,⟨(R Z1815 u97 97),Z5704,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R (R Z2649 u50 50) u51 51),(R Z7044 u74 74),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,Z3555⟩⟩,⟨⟨⟨Z263,Z3848,Z263,Z263⟩,⟨(R u32 Z1212 32),Z5076,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u48 Z2050 48),Z6084,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u58 (R (R Z2970 u50 50) u57 57) 58),(R (R Z7493 u37 37) u101 101),(R u58 (R (R Z2970 u50 50) u57 57) 58),(R u58 (R (R Z2970 u50 50) u57 57) 58)⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z4139,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨(R u96 Z1458 96),Z5252,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2280 112),(R (R Z6318 u37 37) u101 101),(R u112 Z2280 112),(R u112 Z2280 112)⟩,(R u58 Z3163 58)⟩,⟨⟨(R Z718 u74 74),Z4535,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u96 Z1649 96),Z5500,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2462 48),(R (R (R Z6756 u37 37) u74 74) u101 101),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3418⟩,⟨⟨Z993,Z4911,Z993,Z993⟩,⟨Z1846,Z5748,Z1846,Z1846⟩,⟨Z2676,(R (R Z7179 u74 74) u75 75),Z2676,Z2676⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3684,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1038,Z4950,Z1038,Z1038⟩,⟨Z1870,Z5869,Z1870,Z1870⟩,⟨Z2774,(R Z7255 u74 74),Z2774,Z2774⟩⟩,⟨⟨Z302,Z3876,Z302,Z302⟩,⟨Z1307,Z5137,Z1307,Z1307⟩,⟨(R u105 Z2128 105),Z6146,(R u105 Z2128 105),(R u105 Z2128 105)⟩,⟨Z3042,Z7604,Z3042,Z3042⟩⟩,⟨⟨Z590,Z4235,Z590,Z590⟩,⟨(R u32 Z1534 32),Z5289,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2351 48),Z6430,(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3260⟩,⟨⟨Z774,Z4715,Z774,Z774⟩,⟨Z1753,Z5624,Z1753,Z1753⟩,⟨(R u49 Z2500 49),(R (R Z6893 u37 37) u101 101),(R u49 Z2500 49),(R u49 Z2500 49)⟩,Z3454⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3759,(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,⟨(R u85 Z1125 85),Z5014,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R Z1971 u101 101),Z5974,(R Z1971 u101 101),(R Z1971 u101 101)⟩,⟨(R u119 Z2832 119),(R Z7323 u75 75),(R u119 Z2832 119),(R u119 Z2832 119)⟩⟩,⟨⟨(R Z349 u69 69),Z4003,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨Z1377,Z5183,Z1377,Z1377⟩,⟨Z2199,(R (R (R Z6202 u37 37) u74 74) u101 101),Z2199,Z2199⟩,⟨(R Z3100 u122 122),(R (R Z7803 u37 37) u101 101),(R Z3100 u122 122),(R Z3100 u122 122)⟩⟩,⟨⟨Z633,Z4335,Z633,Z633⟩,⟨(R u32 Z1580 32),Z5344,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2389 112),(R (R Z6572 u37 37) u101 101),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3324⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4758,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R (R Z1791 u3 3) u51 51),Z5671,(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨(R u113 Z2605 113),(R (R Z6963 u37 37) u101 101),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3506⟩⟩,⟨⟨⟨Z190,Z3810,Z190,Z190⟩,⟨(R u85 Z1185 85),Z5062,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨(R u119 Z2023 119),(R Z6038 u75 75),(R u119 Z2023 119),(R u119 Z2023 119)⟩,⟨(R u119 Z2876 119),Z7421,(R u119 Z2876 119),(R u119 Z2876 119)⟩⟩,⟨⟨Z392,Z4087,Z392,Z392⟩,⟨(R u32 Z1430 32),Z5230,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2249 48),(R Z6272 u75 75),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3132⟩,⟨⟨(R Z670 u69 69),Z4447,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u32 Z1631 32),Z5410,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u112 Z2431 112),Z6672,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3378⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4846,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1821,Z5712,Z1821,Z1821⟩,⟨Z2660,(R (R Z7074 u37 37) u101 101),Z2660,Z2660⟩,Z3561⟩⟩,⟨⟨⟨(R Z270 u2 2),Z3854,(R Z270 u2 2),(R Z270 u2 2)⟩,⟨(R u32 Z1219 32),Z5086,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 Z2065 112),(R Z6104 u74 74),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3006,Z7529,Z3006,Z3006⟩⟩,⟨⟨Z519,Z4155,Z519,Z519⟩,⟨Z1476,Z5256,Z1476,Z1476⟩,⟨(R u112 Z2287 112),Z6342,(R u112 Z2287 112),(R u112 Z2287 112)⟩,(R u58 Z3176 58)⟩,⟨⟨Z724,Z4579,Z724,Z724⟩,⟨(R u96 Z1653 96),Z5508,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2471 48),(R (R Z6785 u37 37) u101 101),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3425⟩,⟨⟨Z1014,Z4923,Z1014,Z1014⟩,⟨Z1851,Z5781,Z1851,Z1851⟩,⟨Z2680,(R Z7192 u74 74),Z2680,Z2680⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3710,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u85 Z1070 85),Z4981,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1944,Z5875,Z1944,Z1944⟩,⟨Z2778,(R (R (R Z7267 u37 37) u74 74) u101 101),Z2778,Z2778⟩⟩,⟨⟨Z310,Z3880,Z310,Z310⟩,⟨Z1324,Z5141,Z1324,Z1324⟩,⟨(R u105 (R Z2134 u97 97) 105),Z6164,(R u105 (R Z2134 u97 97) 105),(R u105 (R Z2134 u97 97) 105)⟩,⟨Z3049,(R (R Z7611 u37 37) u101 101),Z3049,Z3049⟩⟩,⟨⟨(R (R Z613 u74 74) u75 75),Z4255,(R (R Z613 u74 74) u75 75),(R (R Z613 u74 74) u75 75)⟩,⟨(R u96 Z1548 96),Z5301,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2361 48),Z6534,(R u48 Z2361 48),(R u48 Z2361 48)⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4735,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1757,Z5643,Z1757,Z1757⟩,⟨(R u113 Z2512 113),(R Z6915 u74 74),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3460⟩⟩,⟨⟨⟨Z173,Z3763,Z173,Z173⟩,⟨(R u85 Z1129 85),Z5030,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R Z1975 u101 101),(R (R Z5998 u37 37) u101 101),(R Z1975 u101 101),(R Z1975 u101 101)⟩,⟨(R u119 (R Z2836 u117 117) 119),(R Z7364 u75 75),(R u119 (R Z2836 u117 117) 119),(R u119 (R Z2836 u117 117) 119)⟩⟩,⟨⟨Z354,Z4027,Z354,Z354⟩,⟨Z1404,Z5188,Z1404,Z1404⟩,⟨(R Z2211 u41 41),(R Z6216 u74 74),(R Z2211 u41 41),(R Z2211 u41 41)⟩,⟨Z3105,(R (R Z7811 u37 37) u101 101),Z3105,Z3105⟩⟩,⟨⟨(R Z640 u9 9),Z4387,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u96 Z1600 96),Z5348,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2403 48),Z6598,(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3328⟩,⟨⟨Z927,Z4773,Z927,Z927⟩,⟨Z1799,Z5681,Z1799,Z1799⟩,⟨(R u113 Z2615 113),(R (R Z7001 u37 37) u101 101),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3515⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3827,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u119 (R u85 Z1189 85) 119),Z5066,(R u119 (R u85 Z1189 85) 119),(R u119 (R u85 Z1189 85) 119)⟩,⟨(R u48 Z2035 48),Z6050,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u113 (R u105 Z2933 105) 113),Z7451,(R u113 (R u105 Z2933 105) 113),(R u113 (R u105 Z2933 105) 113)⟩⟩,⟨⟨Z404,Z4103,Z404,Z404⟩,⟨(R u96 Z1444 96),Z5240,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2260 48),(R Z6288 u75 75),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3144⟩,⟨⟨Z678,Z4471,Z678,Z678⟩,⟨(R u32 Z1640 32),Z5440,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u112 Z2435 112),Z6718,(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3393⟩,⟨⟨Z980,Z4861,Z980,Z980⟩,⟨Z1832,Z5720,Z1832,Z1832⟩,⟨Z2667,(R (R Z7129 u37 37) u101 101),Z2667,Z2667⟩,Z3615⟩⟩,⟨⟨⟨Z288,Z3860,Z288,Z288⟩,⟨(R u96 Z1235 96),Z5104,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2073 112),Z6114,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R (R Z3021 u51 51) u57 57),(R (R Z7544 u37 37) u101 101),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4175,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u85 Z1501 85),Z5260,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨(R (R Z2316 u37 37) u41 41),Z6366,(R (R Z2316 u37 37) u41 41),(R (R Z2316 u37 37) u41 41)⟩,(R Z3207 u122 122)⟩,⟨⟨Z738,Z4627,Z738,Z738⟩,⟨(R u96 Z1657 96),Z5586,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2475 112),Z6839,(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3432⟩,⟨⟨Z1018,Z4927,Z1018,Z1018⟩,⟨Z1856,Z5788,Z1856,Z1856⟩,⟨Z2737,(R Z7202 u74 74),Z2737,Z2737⟩,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3672,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1024,Z4935,Z1024,Z1024⟩,⟨Z1863,Z5852,Z1863,Z1863⟩,⟨Z2749,(R Z7221 u74 74),Z2749,Z2749⟩⟩,⟨⟨(R Z294 u69 69),Z3868,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u96 Z1244 96),Z5118,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u105 Z2113 105),Z6132,(R u105 Z2113 105),(R u105 Z2113 105)⟩,⟨Z3029,Z7592,Z3029,Z3029⟩⟩,⟨⟨Z568,Z4203,Z568,Z568⟩,⟨(R u32 Z1520 32),Z5265,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u105 Z2333 105),Z6394,(R u105 Z2333 105),(R u105 Z2333 105)⟩,(R Z3232 u55 55)⟩,⟨⟨Z743,Z4667,Z743,Z743⟩,⟨(R (R Z1735 u2 2) u50 50),Z5593,(R (R Z1735 u2 2) u50 50),(R (R Z1735 u2 2) u50 50)⟩,⟨(R u112 Z2480 112),(R (R Z6857 u37 37) u101 101),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3439⟩⟩,⟨⟨⟨(R Z139 u75 75),Z3724,(R Z139 u75 75),(R Z139 u75 75)⟩,⟨Z1095,Z4994,Z1095,Z1095⟩,⟨Z1962,Z5954,Z1962,Z1962⟩,⟨(R Z2784 u117 117),(R Z7298 u75 75),(R Z2784 u117 117),(R Z2784 u117 117)⟩⟩,⟨⟨(R Z322 u3 3),Z3975,(R Z322 u3 3),(R Z322 u3 3)⟩,⟨(R (R (R Z1357 u74 74) u89 89) u122 122),Z5146,(R (R (R Z1357 u74 74) u89 89) u122 122),(R (R (R Z1357 u74 74) u89 89) u122 122)⟩,⟨(R u58 Z2155 58),(R Z6182 u74 74),(R u58 Z2155 58),(R u58 Z2155 58)⟩,⟨(R u58 Z3056 58),(R (R Z7746 u37 37) u101 101),(R u58 Z3056 58),(R u58 Z3056 58)⟩⟩,⟨⟨Z620,Z4283,Z620,Z620⟩,⟨(R u96 Z1560 96),Z5310,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2376 112),Z6546,(R u112 Z2376 112),(R u112 Z2376 112)⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4743,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R Z1763 u97 97),Z5650,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u113 Z2554 113),(R Z6931 u75 75),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3493⟩⟩,⟨⟨⟨Z180,Z3773,Z180,Z180⟩,⟨Z1148,Z5054,Z1148,Z1148⟩,⟨(R (R Z2000 u37 37) u55 55),Z6012,(R (R Z2000 u37 37) u55 55),(R (R Z2000 u37 37) u55 55)⟩,⟨(R Z2865 u55 55),(R (R (R Z7376 u37 37) u75 75) u101 101),(R Z2865 u55 55),(R Z2865 u55 55)⟩⟩,⟨⟨Z375,Z4055,Z375,Z375⟩,⟨(R Z1411 u75 75),Z5197,(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨Z2223,(R Z6240 u75 75),Z2223,Z2223⟩,Z3115⟩,⟨⟨Z654,Z4415,Z654,Z654⟩,⟨(R u96 Z1605 96),Z5357,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2408 48),(R (R Z6622 u37 37) u101 101),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3339⟩,⟨⟨(R Z933 u81 81),Z4787,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R Z1812 u97 97),Z5695,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨Z2646,(R Z7038 u74 74),Z2646,Z2646⟩,Z3540⟩⟩,⟨⟨⟨Z256,Z3832,Z256,Z256⟩,⟨(R u32 Z1206 32),Z5071,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u48 Z2045 48),(R (R Z6072 u37 37) u101 101),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u58 Z2965 58),(R (R Z7466 u37 37) u101 101),(R u58 Z2965 58),(R u58 Z2965 58)⟩⟩,⟨⟨Z475,Z4123,Z475,Z475⟩,⟨(R u96 Z1452 96),Z5248,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2274 112),Z6310,(R u112 Z2274 112),(R u112 Z2274 112)⟩,(R Z3156 u117 117)⟩,⟨⟨Z695,Z4503,Z695,Z695⟩,⟨(R u96 Z1646 96),Z5491,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2457 48),(R Z6750 u74 74),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3412⟩,⟨⟨(R Z988 u81 81),Z4905,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1843,Z5744,Z1843,Z1843⟩,⟨Z2673,(R (R Z7147 u37 37) u101 101),Z2673,Z2673⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3679,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1035,Z4943,Z1035,Z1035⟩,⟨Z1867,Z5866,Z1867,Z1867⟩,⟨(R Z2759 u50 50),(R (R (R Z7249 u37 37) u74 74) u101 101),(R Z2759 u50 50),(R Z2759 u50 50)⟩⟩,⟨⟨(R Z298 u69 69),Z3873,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57),Z5132,(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57)⟩,⟨(R u105 Z2121 105),(R (R Z6138 u37 37) u101 101),(R u105 Z2121 105),(R u105 Z2121 105)⟩,⟨Z3034,Z7599,Z3034,Z3034⟩⟩,⟨⟨Z580,Z4223,Z580,Z580⟩,⟨(R u32 Z1530 32),Z5272,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2348,(R (R Z6420 u37 37) u101 101),Z2348,Z2348⟩,(R u119 Z3248 119)⟩,⟨⟨(R Z771 u75 75),Z4699,(R Z771 u75 75),(R Z771 u75 75)⟩,⟨Z1750,Z5610,Z1750,Z1750⟩,⟨(R u112 Z2484 112),Z6887,(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3447⟩⟩,⟨⟨⟨Z160,Z3739,Z160,Z160⟩,⟨Z1121,Z5001,Z1121,Z1121⟩,⟨Z1968,(R Z5962 u74 74),Z1968,Z1968⟩,⟨(R u119 Z2823 119),(R Z7310 u75 75),(R u119 Z2823 119),(R u119 Z2823 119)⟩⟩,⟨⟨Z346,Z3991,Z346,Z346⟩,⟨(R u25 Z1374 25),Z5167,(R u25 Z1374 25),(R u25 Z1374 25)⟩,⟨(R u105 Z2167 105),(R Z6195 u74 74),(R u105 Z2167 105),(R u105 Z2167 105)⟩,⟨Z3087,(R (R Z7771 u37 37) u101 101),Z3087,Z3087⟩⟩,⟨⟨Z627,Z4303,Z627,Z627⟩,⟨(R u32 Z1575 32),Z5340,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2386 112),(R (R Z6569 u37 37) u101 101),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3320⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4752,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R Z1787 u3 3),Z5666,(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨(R u119 (R u113 Z2602 113) 119),(R (R Z6951 u37 37) u101 101),(R u119 (R u113 Z2602 113) 119),(R u119 (R u113 Z2602 113) 119)⟩,Z3500⟩⟩,⟨⟨⟨Z187,Z3797,Z187,Z187⟩,⟨(R u85 Z1177 85),Z5059,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u119 Z2020 119),Z6032,(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨(R u119 Z2870 119),(R (R Z7403 u37 37) u101 101),(R u119 Z2870 119),(R u119 Z2870 119)⟩⟩,⟨⟨Z380,Z4075,Z380,Z380⟩,⟨(R u32 Z1424 32),Z5211,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R Z2240 u75 75),(R (R (R Z6262 u37 37) u75 75) u101 101),(R Z2240 u75 75),(R Z2240 u75 75)⟩,(R Z3127 u57 57)⟩,⟨⟨(R Z666 u69 69),Z4435,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u32 Z1627 32),Z5368,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2428 112),Z6654,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3359⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z4828,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R Z1817 u97 97),Z5705,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R (R Z2650 u50 50) u51 51),(R (R (R Z7045 u37 37) u74 74) u101 101),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,Z3557⟩⟩,⟨⟨⟨Z267,Z3849,Z267,Z267⟩,⟨(R u32 Z1215 32),Z5077,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u112 Z2058 112),Z6094,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u58 (R (R Z2971 u50 50) u57 57) 58),(R (R Z7523 u37 37) u101 101),(R u58 (R (R Z2971 u50 50) u57 57) 58),(R u58 (R (R Z2971 u50 50) u57 57) 58)⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4143,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨Z1463,Z5253,Z1463,Z1463⟩,⟨(R u112 Z2281 112),(R (R Z6319 u37 37) u101 101),(R u112 Z2281 112),(R u112 Z2281 112)⟩,(R u58 Z3164 58)⟩,⟨⟨(R Z719 u74 74),Z4543,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u96 Z1650 96),Z5504,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2465 48),(R Z6758 u74 74),(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3420⟩,⟨⟨Z995,Z4915,Z995,Z995⟩,⟨Z1847,Z5750,Z1847,Z1847⟩,⟨Z2677,(R (R (R (R Z7180 u37 37) u74 74) u75 75) u101 101),Z2677,Z2677⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3686,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1039,Z4969,Z1039,Z1039⟩,⟨Z1924,Z5870,Z1924,Z1924⟩,⟨Z2775,(R (R (R Z7257 u37 37) u74 74) u101 101),Z2775,Z2775⟩⟩,⟨⟨Z303,Z3877,Z303,Z303⟩,⟨(R u25 Z1315 25),Z5138,(R u25 Z1315 25),(R u25 Z1315 25)⟩,⟨(R u105 (R Z2130 u97 97) 105),Z6148,(R u105 (R Z2130 u97 97) 105),(R u105 (R Z2130 u97 97) 105)⟩,⟨Z3044,(R (R Z7606 u37 37) u101 101),Z3044,Z3044⟩⟩,⟨⟨Z591,Z4239,Z591,Z591⟩,⟨(R u32 Z1535 32),Z5293,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2352 48),Z6442,(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3264⟩,⟨⟨(R Z775 u75 75),Z4723,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨Z1754,Z5633,Z1754,Z1754⟩,⟨(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57),(R Z6904 u74 74),(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57)⟩,Z3455⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3760,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R u85 Z1126 85),Z5015,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R Z1972 u101 101),Z5978,(R Z1972 u101 101),(R Z1972 u101 101)⟩,⟨(R u119 Z2833 119),(R (R (R Z7324 u37 37) u75 75) u101 101),(R u119 Z2833 119),(R u119 Z2833 119)⟩⟩,⟨⟨(R Z350 u69 69),Z4015,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨Z1380,Z5184,Z1380,Z1380⟩,⟨Z2208,(R (R (R Z6204 u37 37) u74 74) u101 101),Z2208,Z2208⟩,⟨(R Z3101 u122 122),(R (R Z7806 u37 37) u101 101),(R Z3101 u122 122),(R Z3101 u122 122)⟩⟩,⟨⟨Z634,Z4359,Z634,Z634⟩,⟨(R u32 Z1581 32),Z5345,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2390 112),Z6578,(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3325⟩,⟨⟨Z920,Z4763,Z920,Z920⟩,⟨Z1796,Z5677,Z1796,Z1796⟩,⟨(R u119 (R u113 Z2612 113) 119),Z6969,(R u119 (R u113 Z2612 113) 119),(R u119 (R u113 Z2612 113) 119)⟩,Z3510⟩⟩,⟨⟨⟨Z191,Z3813,Z191,Z191⟩,⟨(R u85 Z1186 85),Z5063,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R Z2025 u101 101),Z6042,(R Z2025 u101 101),(R Z2025 u101 101)⟩,⟨Z2878,Z7444,Z2878,Z2878⟩⟩,⟨⟨Z400,Z4091,Z400,Z400⟩,⟨(R u32 Z1431 32),Z5235,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2253 48),(R Z6274 u75 75),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3134⟩,⟨⟨Z671,Z4455,Z671,Z671⟩,⟨(R u32 Z1632 32),Z5415,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2432 112),Z6686,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3384⟩,⟨⟨Z967,Z4848,Z967,Z967⟩,⟨Z1822,Z5714,Z1822,Z1822⟩,⟨Z2664,(R (R Z7087 u37 37) u101 101),Z2664,Z2664⟩,Z3572⟩⟩,⟨⟨⟨(R Z272 u2 2),Z3855,(R Z272 u2 2),(R Z272 u2 2)⟩,⟨(R u32 Z1221 32),Z5091,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2067 112),(R Z6106 u75 75),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3009,(R (R Z7531 u37 37) u101 101),Z3009,Z3009⟩⟩,⟨⟨Z522,Z4159,Z522,Z522⟩,⟨Z1482,Z5257,Z1482,Z1482⟩,⟨Z2295,Z6344,Z2295,Z2295⟩,Z3182⟩,⟨⟨Z735,Z4583,Z735,Z735⟩,⟨(R u96 Z1654 96),Z5537,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2472 112),Z6796,(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3427⟩,⟨⟨Z1015,Z4924,Z1015,Z1015⟩,⟨Z1852,Z5782,Z1852,Z1852⟩,⟨(R u49 Z2686 49),(R Z7193 u74 74),(R u49 Z2686 49),(R u49 Z2686 49)⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z3712,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),Z4984,(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,⟨(R Z1945 u37 37),Z5879,(R Z1945 u37 37),(R Z1945 u37 37)⟩,⟨Z2780,(R (R (R Z7270 u37 37) u74 74) u101 101),Z2780,Z2780⟩⟩,⟨⟨Z314,Z3881,Z314,Z314⟩,⟨(R u58 Z1327 58),Z5142,(R u58 Z1327 58),(R u58 Z1327 58)⟩,⟨(R u105 (R Z2135 u97 97) 105),Z6166,(R u105 (R Z2135 u97 97) 105),(R u105 (R Z2135 u97 97) 105)⟩,⟨Z3051,(R (R Z7733 u37 37) u101 101),Z3051,Z3051⟩⟩,⟨⟨(R (R Z614 u74 74) u75 75),Z4259,(R (R Z614 u74 74) u75 75),(R (R Z614 u74 74) u75 75)⟩,⟨(R u96 Z1549 96),Z5303,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2362 48),(R (R Z6537 u37 37) u101 101),(R u48 Z2362 48),(R u48 Z2362 48)⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4737,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R Z1759 u97 97),Z5644,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117),(R Z6919 u75 75),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117)⟩,Z3465⟩⟩,⟨⟨⟨Z174,Z3764,Z174,Z174⟩,⟨(R u85 Z1130 85),Z5037,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨Z1976,(R (R Z6000 u37 37) u101 101),Z1976,Z1976⟩,⟨(R u119 (R Z2837 u117 117) 119),(R Z7365 u75 75),(R u119 (R Z2837 u117 117) 119),(R u119 (R Z2837 u117 117) 119)⟩⟩,⟨⟨Z359,Z4039,Z359,Z359⟩,⟨(R (R Z1407 u75 75) u89 89),Z5190,(R (R Z1407 u75 75) u89 89),(R (R Z1407 u75 75) u89 89)⟩,⟨(R Z2212 u41 41),(R Z6226 u74 74),(R Z2212 u41 41),(R Z2212 u41 41)⟩,⟨Z3107,(R (R Z7817 u37 37) u101 101),Z3107,Z3107⟩⟩,⟨⟨(R Z643 u9 9),Z4395,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u96 Z1601 96),Z5349,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2404 48),(R (R Z6606 u37 37) u101 101),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3331⟩,⟨⟨Z928,Z4774,Z928,Z928⟩,⟨Z1800,Z5684,Z1800,Z1800⟩,⟨(R u113 Z2616 113),(R (R Z7010 u37 37) u101 101),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3528⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3828,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u119 (R u85 Z1190 85) 119),Z5067,(R u119 (R u85 Z1190 85) 119),(R u119 (R u85 Z1190 85) 119)⟩,⟨(R u48 Z2038 48),Z6062,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u113 (R u105 Z2936 105) 113),(R (R Z7453 u37 37) u101 101),(R u113 (R u105 Z2936 105) 113),(R u113 (R u105 Z2936 105) 113)⟩⟩,⟨⟨Z405,Z4107,Z405,Z405⟩,⟨(R u96 Z1445 96),Z5241,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2261 48),(R Z6290 u75 75),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3147⟩,⟨⟨Z679,Z4475,Z679,Z679⟩,⟨(R u32 Z1642 32),Z5441,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2436 112),Z6721,(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3394⟩,⟨⟨(R Z983 u81 81),Z4880,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1834,Z5727,Z1834,Z1834⟩,⟨Z2668,Z7132,Z2668,Z2668⟩,Z3616⟩⟩,⟨⟨⟨Z289,Z3861,Z289,Z289⟩,⟨(R u96 Z1236 96),Z5105,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2074 112),Z6116,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R (R Z3023 u51 51) u57 57),(R (R Z7545 u37 37) u101 101),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4179,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u85 Z1506 85),Z5261,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨(R (R Z2317 u37 37) u41 41),(R (R Z6370 u37 37) u101 101),(R (R Z2317 u37 37) u41 41),(R (R Z2317 u37 37) u41 41)⟩,Z3208⟩,⟨⟨Z739,Z4639,Z739,Z739⟩,⟨(R u96 Z1658 96),Z5588,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2476 112),(R (R Z6840 u37 37) u101 101),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3433⟩,⟨⟨Z1019,Z4929,Z1019,Z1019⟩,⟨Z1857,Z5815,Z1857,Z1857⟩,⟨Z2742,(R Z7206 u74 74),Z2742,Z2742⟩,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3674,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1025,Z4939,Z1025,Z1025⟩,⟨Z1864,Z5862,Z1864,Z1864⟩,⟨Z2750,(R Z7222 u74 74),Z2750,Z2750⟩⟩,⟨⟨(R Z295 u69 69),Z3869,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u96 Z1245 96),Z5122,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u105 Z2115 105),Z6134,(R u105 Z2115 105),(R u105 Z2115 105)⟩,⟨Z3030,Z7595,Z3030,Z3030⟩⟩,⟨⟨Z569,Z4207,Z569,Z569⟩,⟨(R u32 Z1521 32),Z5266,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u105 Z2334 105),Z6410,(R u105 Z2334 105),(R u105 Z2334 105)⟩,Z3234⟩,⟨⟨Z748,Z4675,Z748,Z748⟩,⟨(R (R Z1736 u2 2) u50 50),Z5596,(R (R Z1736 u2 2) u50 50),(R (R Z1736 u2 2) u50 50)⟩,⟨(R u112 Z2481 112),(R (R Z6858 u37 37) u101 101),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3443⟩⟩,⟨⟨⟨Z141,Z3726,Z141,Z141⟩,⟨Z1113,Z4996,Z1113,Z1113⟩,⟨Z1963,Z5956,Z1963,Z1963⟩,⟨(R Z2785 u117 117),(R (R (R Z7299 u37 37) u75 75) u101 101),(R Z2785 u117 117),(R Z2785 u117 117)⟩⟩,⟨⟨(R Z326 u3 3),Z3979,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨(R (R (R Z1358 u74 74) u89 89) u122 122),Z5147,(R (R (R Z1358 u74 74) u89 89) u122 122),(R (R (R Z1358 u74 74) u89 89) u122 122)⟩,⟨(R u58 Z2156 58),(R Z6184 u74 74),(R u58 Z2156 58),(R u58 Z2156 58)⟩,⟨(R u58 Z3066 58),(R (R Z7747 u37 37) u101 101),(R u58 Z3066 58),(R u58 Z3066 58)⟩⟩,⟨⟨Z621,Z4287,Z621,Z621⟩,⟨(R u96 Z1561 96),Z5312,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2377 112),Z6552,(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3317⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4744,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1765,Z5652,Z1765,Z1765⟩,⟨(R u113 Z2555 113),Z6936,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3495⟩⟩,⟨⟨⟨Z183,Z3774,Z183,Z183⟩,⟨(R (R Z1172 u21 21) u55 55),Z5056,(R (R Z1172 u21 21) u55 55),(R (R Z1172 u21 21) u55 55)⟩,⟨(R Z2002 u55 55),Z6022,(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨Z2866,(R Z7386 u75 75),Z2866,Z2866⟩⟩,⟨⟨Z377,Z4059,Z377,Z377⟩,⟨(R (R Z1412 u75 75) u89 89),Z5198,(R (R Z1412 u75 75) u89 89),(R (R Z1412 u75 75) u89 89)⟩,⟨(R u105 Z2226 105),(R Z6242 u75 75),(R u105 Z2226 105),(R u105 Z2226 105)⟩,Z3120⟩,⟨⟨Z656,Z4423,Z656,Z656⟩,⟨(R u96 Z1606 96),Z5359,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2409 48),(R (R Z6624 u37 37) u101 101),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3351⟩,⟨⟨(R Z934 u81 81),Z4789,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R Z1813 u97 97),Z5700,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨Z2647,(R Z7039 u74 74),Z2647,Z2647⟩,Z3542⟩⟩,⟨⟨⟨Z261,Z3842,Z261,Z261⟩,⟨(R u32 Z1209 32),Z5072,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u48 Z2047 48),Z6078,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u58 (R (R Z2967 u50 50) u57 57) 58),(R (R Z7467 u37 37) u101 101),(R u58 (R (R Z2967 u50 50) u57 57) 58),(R u58 (R (R Z2967 u50 50) u57 57) 58)⟩⟩,⟨⟨Z478,Z4131,Z478,Z478⟩,⟨(R u96 Z1456 96),Z5249,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2275 112),Z6314,(R u112 Z2275 112),(R u112 Z2275 112)⟩,(R Z3157 u117 117)⟩,⟨⟨Z697,Z4507,Z697,Z697⟩,⟨(R u96 Z1647 96),Z5492,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2458 48),(R Z6751 u74 74),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3413⟩,⟨⟨Z989,Z4909,Z989,Z989⟩,⟨Z1844,Z5745,Z1844,Z1844⟩,⟨Z2674,(R (R Z7150 u37 37) u101 101),Z2674,Z2674⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3680,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1036,Z4946,Z1036,Z1036⟩,⟨Z1868,Z5867,Z1868,Z1868⟩,⟨Z2771,(R Z7251 u74 74),Z2771,Z2771⟩⟩,⟨⟨Z299,Z3874,Z299,Z299⟩,⟨(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57),Z5133,(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57)⟩,⟨(R u105 Z2122 105),(R (R Z6139 u37 37) u101 101),(R u105 Z2122 105),(R u105 Z2122 105)⟩,⟨Z3035,Z7600,Z3035,Z3035⟩⟩,⟨⟨Z586,Z4227,Z586,Z586⟩,⟨(R u32 Z1531 32),Z5280,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2349 48),Z6426,(R u48 Z2349 48),(R u48 Z2349 48)⟩,(R u119 Z3252 119)⟩,⟨⟨(R Z772 u75 75),Z4703,(R Z772 u75 75),(R Z772 u75 75)⟩,⟨Z1751,Z5612,Z1751,Z1751⟩,⟨(R u112 Z2485 112),Z6888,(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3451⟩⟩,⟨⟨⟨Z161,Z3756,Z161,Z161⟩,⟨(R u85 Z1122 85),Z5002,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z1969,(R Z5964 u74 74),Z1969,Z1969⟩,⟨(R u119 Z2830 119),(R Z7311 u75 75),(R u119 Z2830 119),(R u119 Z2830 119)⟩⟩,⟨⟨(R Z347 u69 69),Z3995,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R u25 Z1375 25),Z5173,(R u25 Z1375 25),(R u25 Z1375 25)⟩,⟨(R (R Z2188 u74 74) u122 122),(R Z6198 u74 74),(R (R Z2188 u74 74) u122 122),(R (R Z2188 u74 74) u122 122)⟩,⟨Z3098,(R (R Z7774 u37 37) u101 101),Z3098,Z3098⟩⟩,⟨⟨Z628,Z4307,Z628,Z628⟩,⟨(R u32 Z1576 32),Z5342,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2387 112),(R (R Z6570 u37 37) u101 101),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3321⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4756,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R (R Z1788 u3 3) u51 51),Z5668,(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨(R u113 Z2603 113),Z6961,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3503⟩⟩,⟨⟨⟨Z188,Z3799,Z188,Z188⟩,⟨(R u119 (R u85 Z1178 85) 119),Z5060,(R u119 (R u85 Z1178 85) 119),(R u119 (R u85 Z1178 85) 119)⟩,⟨Z2021,(R Z6034 u74 74),Z2021,Z2021⟩,⟨(R u119 Z2872 119),Z7414,(R u119 Z2872 119),(R u119 Z2872 119)⟩⟩,⟨⟨Z385,Z4079,Z385,Z385⟩,⟨(R u32 Z1425 32),Z5217,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2247 48),(R (R (R Z6264 u37 37) u75 75) u101 101),(R u48 Z2247 48),(R u48 Z2247 48)⟩,(R Z3130 u57 57)⟩,⟨⟨(R Z668 u69 69),Z4439,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u32 Z1628 32),Z5371,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2429 112),Z6656,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3372⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4839,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1818,Z5706,Z1818,Z1818⟩,⟨(R (R Z2651 u50 50) u51 51),(R (R (R Z7060 u37 37) u75 75) u101 101),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3559⟩⟩,⟨⟨⟨(R Z268 u2 2),Z3850,(R Z268 u2 2),(R Z268 u2 2)⟩,⟨(R u32 Z1216 32),Z5078,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u112 Z2061 112),Z6098,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2999,Z7525,Z2999,Z2999⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4147,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨Z1466,Z5254,Z1466,Z1466⟩,⟨(R u112 Z2285 112),Z6326,(R u112 Z2285 112),(R u112 Z2285 112)⟩,(R u58 Z3165 58)⟩,⟨⟨(R Z720 u74 74),Z4563,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u96 Z1651 96),Z5505,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2466 48),(R (R (R Z6771 u37 37) u75 75) u101 101),(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3422⟩,⟨⟨Z999,Z4916,Z999,Z999⟩,⟨Z1848,Z5751,Z1848,Z1848⟩,⟨Z2678,(R (R Z7182 u74 74) u75 75),Z2678,Z2678⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3707,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1040,Z4971,Z1040,Z1040⟩,⟨Z1936,Z5871,Z1936,Z1936⟩,⟨Z2776,(R Z7259 u74 74),Z2776,Z2776⟩⟩,⟨⟨Z308,Z3878,Z308,Z308⟩,⟨(R u58 (R u25 Z1316 25) 58),Z5139,(R u58 (R u25 Z1316 25) 58),(R u58 (R u25 Z1316 25) 58)⟩,⟨(R u105 (R Z2131 u97 97) 105),Z6150,(R u105 (R Z2131 u97 97) 105),(R u105 (R Z2131 u97 97) 105)⟩,⟨Z3046,(R (R Z7607 u37 37) u101 101),Z3046,Z3046⟩⟩,⟨⟨Z611,Z4243,Z611,Z611⟩,⟨(R u96 Z1546 96),Z5298,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2359 48),Z6444,(R u48 Z2359 48),(R u48 Z2359 48)⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨Z777,Z4727,Z777,Z777⟩,⟨Z1755,Z5635,Z1755,Z1755⟩,⟨(R u113 Z2506 113),(R Z6908 u74 74),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3456⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3761,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R u85 Z1127 85),Z5016,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R Z1973 u101 101),Z5990,(R Z1973 u101 101),(R Z1973 u101 101)⟩,⟨(R u119 (R Z2834 u117 117) 119),(R (R (R Z7354 u37 37) u75 75) u101 101),(R u119 (R Z2834 u117 117) 119),(R u119 (R Z2834 u117 117) 119)⟩⟩,⟨⟨(R Z352 u69 69),Z4019,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1385,Z5185,Z1385,Z1385⟩,⟨Z2209,(R Z6210 u74 74),Z2209,Z2209⟩,⟨Z3103,(R (R Z7807 u37 37) u101 101),Z3103,Z3103⟩⟩,⟨⟨Z638,Z4363,Z638,Z638⟩,⟨(R u32 Z1582 32),Z5346,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2401,Z6580,Z2401,Z2401⟩,Z3326⟩,⟨⟨Z922,Z4768,Z922,Z922⟩,⟨Z1797,Z5678,Z1797,Z1797⟩,⟨(R u119 (R u113 Z2613 113) 119),Z6992,(R u119 (R u113 Z2613 113) 119),(R u119 (R u113 Z2613 113) 119)⟩,Z3512⟩⟩,⟨⟨⟨Z192,Z3823,Z192,Z192⟩,⟨(R u119 (R u85 Z1187 85) 119),Z5064,(R u119 (R u85 Z1187 85) 119),(R u119 (R u85 Z1187 85) 119)⟩,⟨Z2030,Z6046,Z2030,Z2030⟩,⟨Z2892,(R (R Z7445 u37 37) u101 101),Z2892,Z2892⟩⟩,⟨⟨Z401,Z4095,Z401,Z401⟩,⟨(R u32 Z1432 32),Z5236,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2255 48),(R Z6276 u75 75),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3138⟩,⟨⟨Z676,Z4459,Z676,Z676⟩,⟨(R u32 Z1633 32),Z5417,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2433 112),Z6712,(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3385⟩,⟨⟨Z968,Z4854,Z968,Z968⟩,⟨Z1828,Z5715,Z1828,Z1828⟩,⟨Z2665,(R (R Z7099 u37 37) u101 101),Z2665,Z2665⟩,Z3613⟩⟩,⟨⟨⟨Z285,Z3856,Z285,Z285⟩,⟨(R u96 Z1229 96),Z5097,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2070 112),(R Z6108 u75 75),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3018,(R (R Z7540 u37 37) u101 101),Z3018,Z3018⟩⟩,⟨⟨Z531,Z4167,Z531,Z531⟩,⟨(R u25 Z1485 25),Z5258,(R u25 Z1485 25),(R u25 Z1485 25)⟩,⟨Z2305,Z6350,Z2305,Z2305⟩,(R Z3205 u122 122)⟩,⟨⟨Z736,Z4611,Z736,Z736⟩,⟨(R u96 Z1655 96),Z5540,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2473 112),(R (R Z6798 u37 37) u101 101),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3428⟩,⟨⟨Z1016,Z4925,Z1016,Z1016⟩,⟨Z1853,Z5786,Z1853,Z1853⟩,⟨Z2734,(R (R (R Z7194 u37 37) u74 74) u101 101),Z2734,Z2734⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z3716,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z4985,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨(R Z1946 u37 37),Z5883,(R Z1946 u37 37),(R Z1946 u37 37)⟩,⟨(R Z2781 u117 117),(R (R (R Z7271 u37 37) u74 74) u101 101),(R Z2781 u117 117),(R Z2781 u117 117)⟩⟩,⟨⟨Z315,Z3884,Z315,Z315⟩,⟨(R (R Z1354 u74 74) u89 89),Z5143,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨Z2136,(R (R Z6172 u74 74) u75 75),Z2136,Z2136⟩,⟨Z3052,Z7736,Z3052,Z3052⟩⟩,⟨⟨(R Z616 u75 75),Z4263,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨(R u96 Z1556 96),Z5304,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2363 48),(R (R Z6538 u37 37) u101 101),(R u48 Z2363 48),(R u48 Z2363 48)⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4739,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R Z1760 u97 97),Z5647,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u113 Z2549 113),(R Z6923 u75 75),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3488⟩⟩,⟨⟨⟨Z175,Z3765,Z175,Z175⟩,⟨(R u85 Z1131 85),Z5047,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨Z1977,Z6006,Z1977,Z1977⟩,⟨(R u119 (R Z2839 u117 117) 119),(R (R (R Z7371 u37 37) u75 75) u101 101),(R u119 (R Z2839 u117 117) 119),(R u119 (R Z2839 u117 117) 119)⟩⟩,⟨⟨Z365,Z4043,Z365,Z365⟩,⟨(R Z1408 u89 89),Z5192,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R Z2213 u41 41),(R Z6228 u74 74),(R Z2213 u41 41),(R Z2213 u41 41)⟩,Z3108⟩,⟨⟨(R Z644 u9 9),Z4399,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u96 Z1602 96),Z5350,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2405 48),(R (R Z6608 u37 37) u101 101),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3333⟩,⟨⟨(R Z930 u81 81),Z4778,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1808,Z5689,Z1808,Z1808⟩,⟨(R u113 Z2617 113),(R (R Z7011 u37 37) u101 101),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3531⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3829,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨Z1191,Z5068,Z1191,Z1191⟩,⟨(R u48 Z2039 48),Z6064,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u58 Z2958 58),Z7455,(R u58 Z2958 58),(R u58 Z2958 58)⟩⟩,⟨⟨(R u105 (R u65 Z450 65) 105),Z4111,(R u105 (R u65 Z450 65) 105),(R u105 (R u65 Z450 65) 105)⟩,⟨(R u96 Z1446 96),Z5242,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2266,Z6294,Z2266,Z2266⟩,(R Z3152 u117 117)⟩,⟨⟨Z689,Z4483,Z689,Z689⟩,⟨(R u96 Z1643 96),Z5451,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2437 112),Z6722,(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3395⟩,⟨⟨(R Z984 u81 81),Z4891,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1839,Z5733,Z1839,Z1839⟩,⟨Z2670,Z7135,Z2670,Z2670⟩,Z3617⟩⟩,⟨⟨⟨Z290,Z3862,Z290,Z290⟩,⟨(R u96 Z1238 96),Z5110,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2076 112),Z6118,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R (R Z3025 u51 51) u57 57),Z7552,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4183,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u85 Z1507 85),Z5262,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨(R Z2319 u37 37),(R (R Z6372 u37 37) u101 101),(R Z2319 u37 37),(R Z2319 u37 37)⟩,(R Z3210 u122 122)⟩,⟨⟨Z740,Z4643,Z740,Z740⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5590,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u112 Z2477 112),Z6843,(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3434⟩,⟨⟨Z1021,Z4930,Z1021,Z1021⟩,⟨Z1858,Z5816,Z1858,Z1858⟩,⟨Z2743,(R (R (R Z7207 u37 37) u74 74) u101 101),Z2743,Z2743⟩,Z3658⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34065 ok34065)
