import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1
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
private def s35331 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3440993) (lf 9224173762259030786074) (lf 90117)) (node (lf 1378133375436873762) (lf 7600896313666168111132) (lf 1378133375436873762) (lf 1378133375436873762)) (node (lf 1071978771065200842) (lf 137449759055994) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 2056439) (lf 10335649818) (lf 2056439) (lf 2056439))) (node (node (lf 10035389090458612408334) (lf 711647910458277904) (lf 9076743930354720194596) (lf 10035389090458612408334)) (node (lf 16711622837) (lf 9371765736944066543656) (lf 16711622837) (lf 16711622837)) (node (lf 12618104422856315822162) (lf 1157555955514064908) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 1702428837122097210) (lf 130855977467986) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 10478164998020239958028) (lf 1144008871808360492) (lf 8560235103986494619698) (lf 10478164998020239958028)) (node (lf 9371806279240076607646) (lf 9372080992216517935150) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 9224362949183415074970) (lf 1125990077601628196) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3293443) (lf 8560090967907697573900) (lf 3293443) (lf 3293443))) (node (node (lf 10920940896786848227364) (lf 1135026961187029059) (lf 1044946171472969802) (lf 10920940896786848227364)) (node (lf 128106595147973) (lf 9372062984415078187066) (lf 128106595147973) (lf 128106595147973)) (node (lf 23757078562) (lf 1157552661676752978) (lf 23757078562) (lf 23757078562)) (node (lf 3195187) (lf 945853783786012686) (lf 3195187) (lf 3195187)))) (node (node (node (lf 1613957) (lf 3162479) (lf 9002920919765170602010) (lf 1613957)) (node (lf 103915996995749) (lf 9298239962830412316700) (lf 103915996995749) (lf 103915996995749)) (node (lf 14027448465) (lf 17248583748) (lf 14027448465) (lf 14027448465)) (node (lf 16980549845) (lf 137449960325156) (lf 16980549845) (lf 16980549845))) (node (node (lf 116558702772356) (lf 1143993478645571600) (lf 8560172046994641551398) (lf 116558702772356)) (node (lf 12819325083) (lf 8855401018067335692328) (lf 12819325083) (lf 12819325083)) (node (lf 1777753) (lf 111061479538702) (lf 1777753) (lf 1777753)) (node (lf 68727329366077) (lf 135256305746036) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 999903581619609754) (lf 1135006070465789987) (lf 9224263857341322543172) (lf 999903581619609754)) (node (lf 1515681) (lf 8043618185729653817398) (lf 1515681) (lf 1515681)) (node (lf 16980353237) (lf 1157555957258895398) (lf 16980353237) (lf 16980353237)) (node (lf 3408145) (lf 9076689873965052117004) (lf 3408145) (lf 3408145))) (node (node (lf 1523884) (lf 8855139796094808195088) (lf 1099005860212736104) (lf 1523884)) (node (lf 12175256455500754599946) (lf 8855419052257054507084) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1117024664621220008) (lf 141303753916524) (lf 1117024664621220008) (lf 1117024664621220008)) (node (lf 3440961) (lf 108858899480590) (lf 3440961) (lf 3440961)))) (node (node (node (lf 42334217707533) (lf 3211639) (lf 9224470999834437779482) (lf 42334217707533)) (node (lf 11437512784544570728498) (lf 7600896314765679738910) (lf 11437512784544570728498) (lf 11437512784544570728498)) (node (lf 14698602707) (lf 17248977012) (lf 14698602707) (lf 14698602707)) (node (lf 16712130775) (lf 127555295051826) (lf 16712130775) (lf 16712130775))) (node (node (lf 117659959230598) (lf 927828389891694622) (lf 9224281855247157641254) (lf 117659959230598)) (node (lf 8389107741) (lf 8043735273822407524396) (lf 8389107741) (lf 8389107741)) (node (lf 16711885013) (lf 141304022384654) (lf 16711885013) (lf 16711885013)) (node (lf 69826975227967) (lf 6051225687487578062860) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 10773096719422698307588) (lf 1144024264971190339) (lf 1098986069003436100) (lf 10773096719422698307588)) (node (lf 11953868501719538221060) (lf 9298122883533751631926) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 14967070935) (lf 1157536168062566468) (lf 14967070935) (lf 14967070935)) (node (lf 3391773) (lf 891797393312530446) (lf 3391773) (lf 3391773))) (node (node (lf 11142328850567662002214) (lf 6862900447727854010392) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 114912724082829) (lf 9371927887421373104206) (lf 114912724082829) (lf 114912724082829)) (node (lf 1648379043718479918) (lf 107761535320076) (lf 1648379043718479918) (lf 1648379043718479918)) (node (lf 3342663) (lf 1108013059601661966) (lf 3342663) (lf 3342663)))) (node (node (node (lf 7527046286980976582788) (lf 3277179) (lf 9076599815166644076580) (lf 7527046286980976582788)) (node (lf 3825655861) (lf 8855419026968287068190) (lf 3825655861) (lf 3825655861)) (node (lf 134704738771141) (lf 1157522970164740108) (lf 134704738771141) (lf 134704738771141)) (node (lf 136905775554793) (lf 115462009143366) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10404368998033204142090) (lf 1080956277062172707) (lf 882803390747803698) (lf 10404368998033204142090)) (node (lf 4228309039) (lf 8043699246124900122670) (lf 4228309039) (lf 4228309039)) (node (lf 121510733439179) (lf 1157562553523453978) (lf 121510733439179) (lf 121510733439179)) (node (lf 1056895) (lf 7748371178268217606156) (lf 1056895) (lf 1056895))) (node (node (lf 1324087979945549858) (lf 1135020364117164099) (lf 9224317901636362715206) (lf 1324087979945549858)) (node (lf 1468220762757849154) (lf 8043708259921224646714) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 106390194915959185433296928) (lf 1157555959406379078) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3260711) (lf 1098968476816801806) (lf 3260711) (lf 3260711))) (node (node (lf 7583703057) (lf 7895918118056491204636) (lf 7583703057) (lf 7583703057)) (node (lf 61028197556295) (lf 9372026971011221946454) (lf 61028197556295) (lf 61028197556295)) (node (lf 62129856913457) (lf 13556596750) (lf 62129856913457) (lf 62129856913457)) (node (lf 3457359) (lf 7305658335394219212826) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 548875) (lf 3539297) (lf 8560172040397571784730) (lf 548875)) (node (lf 102266796671155) (lf 8855274910680699322396) (lf 102266796671155) (lf 102266796671155)) (node (lf 5436465225) (lf 10335035418) (lf 5436465225) (lf 5436465225)) (node (lf 2056371) (lf 137449289236506) (lf 2056371) (lf 2056371))) (node (node (lf 114361021759633) (lf 783705504496336912) (lf 9076870031144286797860) (lf 114361021759633)) (node (lf 1531963) (lf 9150422822457658785832) (lf 1531963) (lf 1531963)) (node (lf 135804250415303) (lf 1157562552583929868) (lf 135804250415303) (lf 135804250415303)) (node (lf 17114816731) (lf 15570141288) (lf 17114816731) (lf 17114816731))) (node (node (lf 14832345229) (lf 927837185984978990) (lf 9003056040948131495986) (lf 14832345229)) (node (lf 466993) (lf 9371864822732938641460) (lf 466993) (lf 466993)) (node (lf 8389369947) (lf 1157532867514368038) (lf 8389369947) (lf 8389369947)) (node (lf 3416479) (lf 9076599801972504543244) (lf 3416479) (lf 3416479))) (node (node (lf 128105521160359) (lf 1135039055815114787) (lf 9003083075740035301450) (lf 128105521160359)) (node (lf 128107668906181) (lf 9371873840927309676616) (lf 128107668906181) (lf 128107668906181)) (node (lf 62129453998121) (lf 1157560358258262098) (lf 62129453998121) (lf 62129453998121)) (node (lf 3326259) (lf 1098976173398310926) (lf 3326259) (lf 3326259)))) (node (node (node (lf 13356032135) (lf 3285391) (lf 8781596019677272358938) (lf 13356032135)) (node (lf 16443154611) (lf 8043537107742221467678) (lf 16443154611) (lf 16443154611)) (node (lf 16174948553) (lf 17248632906) (lf 16174948553) (lf 16174948553)) (node (lf 139104933028021) (lf 111061815083046) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 10671562887) (lf 711654507528044572) (lf 9076680881059448520742) (lf 10671562887)) (node (lf 16845856923) (lf 9298140890235679752232) (lf 16845856923) (lf 16845856923)) (node (lf 5973401625) (lf 127554154201102) (lf 5973401625) (lf 5973401625)) (node (lf 1153060609606975708) (lf 738667307118739468) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 270361) (lf 1080963973643788342) (lf 9002920942854914785348) (lf 270361)) (node (lf 2105505) (lf 9150485880549023481910) (lf 2105505) (lf 2105505)) (node (lf 16980353181) (lf 1157532868319674418) (lf 16980353181) (lf 16980353181)) (node (lf 3522833) (lf 9076707888363561631756) (lf 3522833) (lf 3522833))) (node (node (lf 11068316686594672459788) (lf 8855148803294062952464) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 14631403723) (lf 9372026965513663807564) (lf 14631403723) (lf 14631403723)) (node (lf 68726792233005) (lf 1157560360137310318) (lf 68726792233005) (lf 68726792233005)) (node (lf 3547567) (lf 945866977925742606) (lf 3547567) (lf 3547567)))) (node (node (node (lf 81000834017453136196747268) (lf 3375481) (lf 7305658340891777351716) (lf 81000834017453136196747268)) (node (lf 12416639143) (lf 8855274911780210950174) (lf 12416639143) (lf 12416639143)) (node (lf 64327403610195) (lf 16778535034) (lf 64327403610195) (lf 64327403610195)) (node (lf 17114783959) (lf 135251876560946) (lf 17114783959) (lf 17114783959))) (node (node (lf 1261056277933719577) (lf 963857187447791646) (lf 9002956955159259398182) (lf 1261056277933719577)) (node (lf 16980091067) (lf 9150666019036560490540) (lf 16980091067) (lf 16980091067)) (node (lf 16711884953) (lf 882794047985975322) (lf 16711884953) (lf 16711884953)) (node (lf 115457138711701987074490430) (lf 7305604284502109274124) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 95119098552453) (lf 1117004865827602467) (lf 9076897070334237114436) (lf 95119098552453)) (node (lf 117111747289221) (lf 9372026953419035902006) (lf 117111747289221) (lf 117111747289221)) (node (lf 14967038159) (lf 1044942876494856260) (lf 14967038159) (lf 14967038159)) (node (lf 3440927) (lf 1098962979258581006) (lf 3440927) (lf 3440927))) (node (node (lf 12819226791) (lf 9371864807339775852568) (lf 12819226791) (lf 12819226791)) (node (lf 114912724033677) (lf 9298276019115222040654) (lf 114912724033677) (lf 114912724033677)) (node (lf 132507191861423) (lf 127552744914956) (lf 132507191861423) (lf 132507191861423)) (node (lf 3490121) (lf 1108016358136594446) (lf 3490121) (lf 3490121)))) (node (node (node (lf 43432789811215) (lf 3416479) (lf 7748515306650433257508) (lf 43432789811215)) (node (lf 3825639465) (lf 9298239963929923944478) (lf 3825639465) (lf 3825639465)) (node (lf 14832804037) (lf 909804095509110796) (lf 14832804037) (lf 14832804037)) (node (lf 9445854497302812360920) (lf 134153707094086) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 120407194837147) (lf 783720897659125804) (lf 7453376416366379712562) (lf 120407194837147)) (node (lf 8523341871) (lf 8043708253324154880046) (lf 8523341871) (lf 8523341871)) (node (lf 122610245066955) (lf 882795697723179044) (lf 122610245066955) (lf 122610245066955)) (node (lf 2105599) (lf 7231871351402665394188) (lf 2105599) (lf 2105599))) (node (node (lf 100617059360903) (lf 981902372551442467) (lf 1107994367904022598) (lf 100617059360903)) (node (lf 963883583378350214) (lf 8043744288718243676218) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 2105567) (lf 945866977925742625) (lf 2105567) (lf 2105567)) (node (lf 3424553) (lf 882796790993436686) (lf 3424553) (lf 3424553))) (node (node (lf 16174686383) (lf 9297870667660967264284) (lf 16174686383) (lf 16174686383)) (node (lf 61028197523471) (lf 9298239996915272777818) (lf 61028197523471) (lf 61028197523471)) (node (lf 111225898279995991730552880) (lf 15972810766) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (node (lf 3227987) (lf 747682207786909722) (lf 3227987) (lf 3227987))))) (node (node (node (node (lf 1089541) (lf 3260771) (lf 9076680874462378754074) (lf 1089541)) (node (lf 33538661834789) (lf 8855355975473992138780) (lf 33538661834789) (lf 33538661834789)) (node (lf 7583965261) (lf 11007172644) (lf 7583965261) (lf 7583965261)) (node (lf 68727597867093) (lf 108862657576996) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 14295474329) (lf 954842291477438480) (lf 7305712385186817523750) (lf 14295474329)) (node (lf 67624193450011) (lf 9298059825442386935848) (lf 67624193450011) (lf 67624193450011)) (node (lf 14967038163) (lf 91268122460174) (lf 14967038163) (lf 14967038163)) (node (lf 1144052860663316666) (lf 137454523727976) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 34636696870927) (lf 1080959575597105187) (lf 9076870038840868192306) (lf 34636696870927)) (node (lf 1564849) (lf 9371873829932193398836) (lf 1564849) (lf 1564849)) (node (lf 6241820701) (lf 909818394999078950) (lf 6241820701) (lf 6241820701)) (node (lf 3547567) (lf 7748515293456293724172) (lf 3547567) (lf 3547567))) (node (node (lf 8560118009301034123428) (lf 1135043453861691427) (lf 9224471026222716846154) (lf 8560118009301034123428)) (node (lf 1044953874766045380) (lf 9298239987019668127816) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 136905372803273) (lf 1157559260223012968) (lf 136905372803273) (lf 136905372803273)) (node (lf 3408183) (lf 945863679390810126) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1812062219) (lf 3408241) (lf 1071941381092376602) (lf 1812062219)) (node (lf 16443220149) (lf 8043564129339985739806) (lf 16443220149) (lf 16443220149)) (node (lf 50033618231379) (lf 884769) (lf 50033618231379) (lf 50033618231379)) (node (lf 69827109511255) (lf 130853024677926) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 14429659271) (lf 981870486713819164) (lf 891803992932794406) (lf 14429659271)) (node (lf 4094124077) (lf 9372062974519473537064) (lf 4094124077) (lf 4094124077)) (node (lf 8120901705) (lf 130852689133582) (lf 8120901705) (lf 8120901705)) (node (lf 1153060609204125884) (lf 891789696731037708) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 1319065) (lf 927843783054745658) (lf 945863681135755332) (lf 1319065)) (node (lf 614467) (lf 8043708257722201391158) (lf 614467) (lf 614467)) (node (lf 8523604059) (lf 1157540564901183538) (lf 8523604059) (lf 8523604059)) (node (lf 3473689) (lf 9076842996352382992396) (lf 3473689) (lf 3473689))) (node (node (lf 11879686285) (lf 9371864802941729341456) (lf 11879686285) (lf 11879686285)) (node (lf 59928551710789) (lf 8043744299713359953998) (lf 59928551710789) (lf 59928551710789)) (node (lf 1639378441399271468) (lf 1157562559563251828) (lf 1639378441399271468) (lf 1639378441399271468)) (node (lf 3260741) (lf 1107996566926999566) (lf 3260741) (lf 3260741)))) (node (node (node (lf 95118293049477) (lf 3473785) (lf 8781397866791225835556) (lf 95118293049477)) (node (lf 12282388647) (lf 8043681222930297585694) (lf 12282388647) (lf 12282388647)) (node (lf 12544200349672429731908) (lf 725164211797442572) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 1144050661371592886) (lf 115461874925636) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 14564139161) (lf 1144001175226703902) (lf 1107976775717978150) (lf 14564139161)) (node (lf 12684992669) (lf 7896026214343152943150) (lf 12684992669) (lf 12684992669)) (node (lf 52232909905995) (lf 1157536165243994138) (lf 52232909905995) (lf 52232909905995)) (node (lf 140204310388959) (lf 9002704739286475030540) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 98967590600869) (lf 1144026463994478659) (lf 8781560015069509140550) (lf 98967590600869)) (node (lf 116561655931012) (lf 8043681238323460374586) (lf 116561655931012) (lf 116561655931012)) (node (lf 14966972575) (lf 1157559257807093828) (lf 14966972575) (lf 14966972575)) (node (lf 3195173) (lf 801730896981164046) (lf 3195173) (lf 3195173))) (node (node (lf 1450033) (lf 6346391615862070296604) (lf 1450033) (lf 1450033)) (node (lf 936861435992506508) (lf 9298140914424935563348) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 131957436039342) (lf 135249326424076) (lf 131957436039342) (lf 131957436039342)) (node (lf 3244363) (lf 7305649328194964455450) (lf 3244363) (lf 3244363)))) (node (node (node (lf 43433863536651) (lf 3359103) (lf 9224254832549881741348) (lf 43433863536651)) (node (lf 8120639529) (lf 8855211866882985787432) (lf 8120639529) (lf 8120639529)) (node (lf 48934106587207) (lf 945844441829752844) (lf 48934106587207) (lf 48934106587207)) (node (lf 9445854496202495295672) (lf 127556905664586) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 119857371906203) (lf 927836086473351212) (lf 8781541989675883348018) (lf 119857371906203)) (node (lf 12819325087) (lf 9371873826633658515502) (lf 12819325087) (lf 12819325087)) (node (lf 138003407855819) (lf 1157536165915082788) (lf 138003407855819) (lf 138003407855819)) (node (lf 3162371) (lf 8560036924712169029644) (lf 3162371) (lf 3162371))) (node (node (lf 100066833784966) (lf 1135024762163740739) (lf 9076897071433748742214) (lf 100066833784966)) (node (lf 1646665) (lf 9371909862027747311674) (lf 1646665) (lf 1646665)) (node (lf 2105565) (lf 141300801044554) (lf 2105565) (lf 2105565)) (node (lf 3375405) (lf 91266713174030) (lf 3375405) (lf 3375405))) (node (node (lf 11879653521) (lf 6715398554930970476572) (lf 11879653521) (lf 11879653521)) (node (lf 131405666967755) (lf 9298276037806919712880) (lf 131405666967755) (lf 131405666967755)) (node (lf 1153054011731804368) (lf 90170288537626) (lf 1153054011731804368) (lf 1153054011731804368)) (node (lf 3391829) (lf 7231925402294775332890) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1155205) (lf 3309929) (lf 891797395863027738) (lf 1155205)) (node (lf 11363716799950966136868) (lf 8855419025868775440412) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 7583965201) (lf 11945787425) (lf 7583965201) (lf 7583965201)) (node (lf 1675407239156768852) (lf 11006738468) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 12147990661) (lf 1080943082922598416) (lf 9224173768856100552742) (lf 12147990661)) (node (lf 103916399648923) (lf 7896134297435675148328) (lf 103916399648923) (lf 103916399648923)) (node (lf 135804653068487) (lf 107762944606222) (lf 135804653068487) (lf 135804653068487)) (node (lf 68727732084797) (lf 16778215532) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 12819095707) (lf 1144009971319816227) (lf 891820485607211076) (lf 12819095707)) (node (lf 1548465) (lf 9371927873127721943092) (lf 1548465) (lf 1548465)) (node (lf 14832853197) (lf 91266713174049) (lf 14832853197) (lf 14832853197)) (node (lf 3211535) (lf 7453376395475658784780) (lf 3211535) (lf 3211535))) (node (node (lf 1044936280432255140) (lf 1144052852273938499) (lf 1108000964973789266) (lf 1044936280432255140)) (node (lf 12175256455500821782594) (lf 9372081006510169096264) (lf 12175256455500821782594) (lf 12175256455500821782594)) (node (lf 136355549880520) (lf 141303216980076) (lf 136355549880520) (lf 136355549880520)) (node (lf 3391803) (lf 1107993268392067086) (lf 3391803) (lf 3391803)))) (node (node (node (lf 24740152582155) (lf 3506545) (lf 9003083049351756234778) (lf 24740152582155)) (node (lf 31339772796967) (lf 9150404802561591132190) (lf 31339772796967) (lf 31339772796967)) (node (lf 1522266157846519874) (lf 15973228654) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 1684415537923154006) (lf 107764085456946) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 14429905055) (lf 1144000075715338268) (lf 909818391442309158) (lf 14429905055)) (node (lf 4094074909) (lf 9150503889449974857772) (lf 4094074909) (lf 4094074909)) (node (lf 14564384969) (lf 135247849332750) (lf 14564384969) (lf 14564384969)) (node (lf 69827243728959) (lf 76973061816332) (lf 69827243728959) (lf 69827243728959))) (node (node (lf 417827) (lf 1080966172667043898) (lf 9224317900536851087428) (lf 417827)) (node (lf 42336097181701) (lf 9150539923744552026166) (lf 42336097181701) (lf 42336097181701)) (node (lf 6376054815) (lf 1157559256599134258) (lf 6376054815) (lf 6376054815)) (node (lf 3244315) (lf 738675003700232206) (lf 3244315) (lf 3244315))) (node (node (lf 846773498580074636) (lf 9372080975723843518480) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 59928551661581) (lf 9371909873022863589454) (lf 59928551661581) (lf 59928551661581)) (node (lf 62129856700463) (lf 84671790792716) (lf 62129856700463) (lf 62129856700463)) (node (lf 3211591) (lf 1071972167417741326) (lf 3211591) (lf 3211591)))) (node (node (node (lf 774704907479523460) (lf 3187075) (lf 7231925407792333471780) (lf 774704907479523460)) (node (lf 16577454263) (lf 8043708244528061857822) (lf 16577454263) (lf 16577454263)) (node (lf 121510330785989) (lf 747686058225090572) (lf 121510330785989) (lf 121510330785989)) (node (lf 66528440393785) (lf 134153572876356) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 32437539397643) (lf 927833887450095656) (lf 9224471006431507546150) (lf 32437539397643)) (node (lf 4228341815) (lf 9371783754641110941742) (lf 4228341815) (lf 4228341815)) (node (lf 67626072694811) (lf 1157555956453589018) (lf 67626072694811) (lf 67626072694811)) (node (lf 9445881521099733975230) (lf 6567779557548658819084) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1368103) (lf 981897974504865827) (lf 945864780647383110) (lf 1368103)) (node (lf 12027664488512367419458) (lf 8855355991966666555450) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 761945) (lf 1157540566243360838) (lf 761945) (lf 761945)) (node (lf 3326245) (lf 945846087204503566) (lf 3326245) (lf 3326245))) (node (node (lf 3288702993) (lf 6862900449926877265948) (lf 3288702993) (lf 3288702993)) (node (lf 1695823) (lf 9150566962934502342742) (lf 1695823) (lf 1695823)) (node (lf 62129856946281) (lf 11140382734) (lf 62129856946281) (lf 62129856946281)) (node (lf 3391821) (lf 9002749782979330211866) (lf 3391821) (lf 3391821)))) (node (node (node (lf 9961593105864873598986) (lf 3473791) (lf 9076707901557701165092) (lf 9961593105864873598986)) (node (lf 12416639129) (lf 9150368779262130241576) (lf 12416639129) (lf 12416639129)) (node (lf 65426781003847) (lf 1157552656979132428) (lf 65426781003847) (lf 65426781003847)) (node (lf 68727731871803) (lf 135253487173706) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 1286173) (lf 1080958476085461027) (lf 8560199075189475590194) (lf 1286173)) (node (lf 17114325175) (lf 9371927869829187059758) (lf 17114325175) (lf 17114325175)) (node (lf 9224371956933029675210) (lf 141298250907684) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3227907) (lf 9224119711366920847372) (lf 3227907) (lf 3227907))) (node (node (lf 57727112241189) (lf 1080983764853276739) (lf 8781596046065551425610) (lf 57727112241189)) (node (lf 12101532530700077023300) (lf 9371927876426256826426) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 1777825) (lf 1107996569813041226) (lf 1777825) (lf 1777825)) (node (lf 3440943) (lf 1125991174495322126) (lf 3440943) (lf 3440943))) (node (node (lf 32439284441139) (lf 8043591149838238384156) (lf 32439284441139) (lf 32439284441139)) (node (lf 131406606491851) (lf 10805583886) (lf 131406606491851) (lf 131406606491851)) (node (lf 2023669) (lf 108861986488346) (lf 2023669) (lf 2023669)) (node (lf 3391835) (lf 801725403315453978) (lf 3391835) (lf 3391835)))))) (node (node (node (node (node (lf 286725) (lf 3473761) (lf 7305793443383040573466) (lf 286725)) (node (lf 102816619602099) (lf 7822257242551085383708) (lf 102816619602099) (lf 102816619602099)) (node (lf 1071978771065200838) (lf 10805673996) (lf 1071978771065200838) (lf 1071978771065200838)) (node (lf 2023635) (lf 130852219371546) (lf 2023635) (lf 2023635))) (node (node (lf 10035389090458612408332) (lf 756683906732064784) (lf 9224317882944665042980) (lf 10035389090458612408332)) (node (lf 12416524441) (lf 7379535391378320605224) (lf 12416524441) (lf 12416524441)) (node (lf 12618104422856315822150) (lf 1107962482066202636) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 1702429936633724986) (lf 134154512400466) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 10537361549) (lf 819750794189783086) (lf 8781596032871411892274) (lf 10537361549)) (node (lf 516153) (lf 9150404814656219037748) (lf 516153) (lf 516153)) (node (lf 9224371956382669815962) (lf 1157562554194542628) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3318163) (lf 801717706734059532) (lf 3318163) (lf 3318163))) (node (node (lf 97318121824421) (lf 1144034160575987747) (lf 9003056054142271029322) (lf 97318121824421)) (node (lf 128107132035271) (lf 9371864833728054919240) (lf 128107132035271) (lf 128107132035271)) (node (lf 1908841) (lf 141301337915474) (lf 1908841) (lf 1908841)) (node (lf 3227955) (lf 1044932977064558606) (lf 3227955) (lf 3227955)))) (node (node (node (lf 13221798021) (lf 3211631) (lf 9076707896060143026202) (lf 13221798021)) (node (lf 12685058227) (lf 9372026939125384740892) (lf 12685058227) (lf 12685058227)) (node (lf 14027432137) (lf 13288874054) (lf 14027432137) (lf 14027432137)) (node (lf 16980549813) (lf 97867675353126) (lf 16980549813) (lf 16980549813))) (node (node (lf 116560313417880) (lf 756688304778575896) (lf 882796793678037030) (lf 116560313417880)) (node (lf 16845889723) (lf 9150548923247225389096) (lf 16845889723) (lf 16845889723)) (node (lf 5973401685) (lf 141300800765966) (lf 5973401685) (lf 5973401685)) (node (lf 114852675792889672658288700) (lf 137455329034356) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1318945) (lf 1144013269854871604) (lf 7748542345840383574084) (lf 1318945)) (node (lf 2105529) (lf 9150422830154240180278) (lf 2105529) (lf 2105529)) (node (lf 14832803997) (lf 1157559255793827878) (lf 14832803997) (lf 14832803997)) (node (lf 3440913) (lf 7748542315054057996300) (lf 3440913) (lf 3440913))) (node (node (lf 1523886) (lf 6862900443329807499280) (lf 1108013059601694824) (lf 1523886)) (node (lf 120410416455883) (lf 9298140910026889052236) (lf 120410416455883) (lf 120410416455883)) (node (lf 68727060930637) (lf 137449758998636) (lf 68727060930637) (lf 68727060930637)) (node (lf 3473729) (lf 1098987168514752526) (lf 3473729) (lf 3473729)))) (node (node (node (lf 42334217805837) (lf 3252619) (lf 9224480007033692536858) (lf 42334217805837)) (node (lf 11437512784544570728486) (lf 7822257243650597011486) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 119861130461395) (lf 16510099574) (lf 119861130461395) (lf 119861130461395)) (node (lf 140204444672215) (lf 11946262578) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 117659959279750) (lf 927828389891956766) (lf 8560235097389424853030) (lf 117659959279750)) (node (lf 12685107381) (lf 9150548925446248644652) (lf 12685107381) (lf 12685107381)) (node (lf 14564368537) (lf 1157515274522755098) (lf 14564368537) (lf 14564368537)) (node (lf 115457138711704186634747966) (lf 6125012663782550487052) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 10773132748219717271556) (lf 981896874993221667) (lf 1107993268392394820) (lf 10773132748219717271556)) (node (lf 11953868503918561476612) (lf 9150566945342316298294) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 14967070927) (lf 945863679390810145) (lf 14967070927) (lf 14967070927)) (node (lf 3440925) (lf 945840589646282766) (lf 3440925) (lf 3440925))) (node (node (lf 11142328850567662002190) (lf 8043492068447412797464) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 121509793849541) (lf 9150666037728258162766) (lf 121509793849541) (lf 121509793849541)) (node (lf 1648386740299874350) (lf 108861046964236) (lf 1648386740299874350) (lf 1648386740299874350)) (node (lf 3408201) (lf 1126027458379579406) (lf 3408201) (lf 3408201)))) (node (node (node (lf 25839664226315) (lf 3309947) (lf 9224173767756588924964) (lf 25839664226315)) (node (lf 3825655849) (lf 9150566932148176764958) (lf 3825655849) (lf 3825655849)) (node (lf 14564368581) (lf 882794047046451212) (lf 14564368581) (lf 14564368581)) (node (lf 136905775456473) (lf 127556637229126) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 10404369013426366930954) (lf 1080956277062393896) (lf 8781532982476628590642) (lf 10404369013426366930954)) (node (lf 4228309023) (lf 9298077843139431333934) (lf 4228309023) (lf 4228309023)) (node (lf 121510733439131) (lf 747687700647411745) (lf 121510733439131) (lf 121510733439131)) (node (lf 1056893) (lf 8560027917512914272268) (lf 1056893) (lf 1056893))) (node (node (lf 1324087980348203042) (lf 1144027563506122787) (lf 9224416980828165046342) (lf 1324087980348203042)) (node (lf 118211393167559) (lf 9298086856935755857978) (lf 118211393167559) (lf 118211393167559)) (node (lf 1827037) (lf 1157559257941311558) (lf 1827037) (lf 1827037)) (node (lf 3309863) (lf 1107975676205760526) (lf 3309863) (lf 3309863))) (node (node (lf 11879702701) (lf 8043492070646436053020) (lf 11879702701) (lf 11879702701)) (node (lf 43435743043599) (lf 9298276023513268551766) (lf 43435743043599) (lf 43435743043599)) (node (lf 62129722695761) (lf 14093533198) (lf 62129722695761) (lf 62129722695761)) (node (lf 3490127) (lf 7453232287984164061210) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 1161964990027087876) (lf 3162467) (lf 882790196608270362) (lf 1161964990027087876)) (node (lf 1482805) (lf 9150422815860589019164) (lf 1482805) (lf 1482805)) (node (lf 7583965263) (lf 10805788698) (lf 7583965263) (lf 7583965263)) (node (lf 1728691) (lf 91270471270436) (lf 1728691) (lf 1728691))) (node (node (lf 936845490254913676) (lf 918813493921341456) (lf 9224471005331995918372) (lf 936845490254913676)) (node (lf 67624059232307) (lf 7600959370658021179432) (lf 67624059232307) (lf 67624059232307)) (node (lf 14564384967) (lf 88521021014030) (lf 14564384967) (lf 14564384967)) (node (lf 17114816699) (lf 130857453863016) (lf 17114816699) (lf 17114816699))) (node (node (lf 14832607389) (lf 954858784151855150) (lf 1071954575231909938) (lf 14832607389)) (node (lf 96718788214909369626001440) (lf 8043708256622689763380) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6241869853) (lf 891803990382395425) (lf 6241869853) (lf 6241869853)) (node (lf 3449251) (lf 9224173754562449391628) (lf 3449251) (lf 3449251))) (node (node (lf 128104984289445) (lf 1135039055815114819) (lf 9076870052035007725642) (lf 128104984289445)) (node (lf 8560262142083443769540) (lf 8855401035659521736776) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 66527500509225) (lf 1157562557281550418) (lf 66527500509225) (lf 66527500509225)) (node (lf 3391797) (lf 1107983372787269646) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1006739467) (lf 3309935) (lf 9002956948562189631514) (lf 1006739467)) (node (lf 12416622757) (lf 6862963501421172195358) (lf 12416622757) (lf 12416622757)) (node (lf 14027399313) (lf 14094180434) (lf 14027399313) (lf 14027399313)) (node (lf 136905641074869) (lf 115459861659686) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 12282224793) (lf 756690503801831452) (lf 9224254833649393369126) (lf 12282224793)) (node (lf 9224227824150620029082) (lf 9298239969427482083368) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 5973385289) (lf 141302814277646) (lf 5973385289) (lf 5973385289)) (node (lf 1153060609606975676) (lf 747674506507698188) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 270353) (lf 1116992771199623222) (lf 9076707919149887209540) (lf 270353)) (node (lf 9445588753034933305504) (lf 9371846809433940754486) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1826911) (lf 1157533967831318578) (lf 1826911) (lf 1826911)) (node (lf 3375385) (lf 945832894810177548) (lf 3375385) (lf 3375385))) (node (node (lf 11068532865974057410596) (lf 9371765723749927010320) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 14631420107) (lf 9298276018015710412876) (lf 14631420107) (lf 14631420107)) (node (lf 1639378441600868428) (lf 1157562559160598638) (lf 1639378441600868428) (lf 1639378441600868428)) (node (lf 3178821) (lf 1044946171204288526) (lf 3178821) (lf 3178821)))) (node (node (node (lf 95118293082253) (lf 3408249) (lf 7453232293481722200100) (lf 95118293082253)) (node (lf 16577405111) (lf 9150422816960100646942) (lf 16577405111) (lf 16577405111)) (node (lf 51132995625029) (lf 16778272890) (lf 51132995625029) (lf 51132995625029)) (node (lf 17114783927) (lf 137450899849266) (lf 17114783927) (lf 17114783927))) (node (node (lf 1515673) (lf 981871586225446942) (lf 9076743931454231822374) (lf 1515673)) (node (lf 12685058221) (lf 9372026947921477763116) (lf 12685058221) (lf 12685058221)) (node (lf 1794139) (lf 1157532866709061658) (lf 1794139) (lf 1794139)) (node (lf 140204578889967) (lf 7748326142271943819276) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 99517145063557) (lf 1135019264605519907) (lf 9224480030123436720196) (lf 99517145063557)) (node (lf 116561924391109) (lf 9298276005921082507318) (lf 116561924391109) (lf 116561924391109)) (node (lf 17114587351) (lf 1157552660737228868) (lf 17114587351) (lf 17114587351)) (node (lf 3490079) (lf 1107970178647539726) (lf 3490079) (lf 3490079))) (node (node (lf 16040452263) (lf 8855419023669752184856) (lf 16040452263) (lf 16040452263)) (node (lf 121509793800333) (lf 9372062995410194464846) (lf 121509793800333) (lf 121509793800333)) (node (lf 140203773255855) (lf 9396125708) (lf 140203773255855) (lf 140203773255855)) (node (lf 3539273) (lf 1108019656671526926) (lf 3539273) (lf 3539273)))) (node (node (node (lf 43433863553039) (lf 3473789) (lf 882795694166409252) (lf 43433863553039)) (node (lf 3825639449) (lf 9372026940224896368670) (lf 3825639449) (lf 3825639449)) (node (lf 16443416773) (lf 909815644810723340) (lf 16443416773) (lf 16443416773)) (node (lf 9445854497302812360888) (lf 135253218738246) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 120409073885339) (lf 900814488306475052) (lf 7748524321546269409330) (lf 120409073885339)) (node (lf 8523341855) (lf 8855364992568851546158) (lf 8523341855) (lf 8523341855)) (node (lf 122610245066907) (lf 1157532867380150308) (lf 122610245066907) (lf 122610245066907)) (node (lf 2105597) (lf 7305658327697637818380) (lf 2105597) (lf 2105597))) (node (node (lf 819750800968704134) (lf 981902372551442499) (lf 1126008766681940038) (lf 819750800968704134)) (node (lf 113263121064070) (lf 8855401027962940342330) (lf 113263121064070) (lf 113263121064070)) (node (lf 1826977) (lf 945866983227408458) (lf 1826977) (lf 1826977)) (node (lf 3457321) (lf 891803990382395406) (lf 3457321) (lf 3457321))) (node (node (lf 11879686313) (lf 9371657643955939688476) (lf 11879686313) (lf 11879686313)) (node (lf 100949364644900102929465414) (lf 9372026973210245202010) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 111225898279994892218925104) (lf 16375513102) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (node (lf 3277139) (lf 9002758790178584969242) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 2483134469) (lf 3309923) (lf 9224254827052323602458) (lf 2483134469)) (node (lf 64325524299827) (lf 9371864809538799108124) (lf 64325524299827) (lf 64325524299827)) (node (lf 5436448785) (lf 17248321572) (lf 5436448785) (lf 5436448785)) (node (lf 68727597867061) (lf 111061680865316) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 12147957893) (lf 963849490866135056) (lf 801732000385220646) (lf 12147957893)) (node (lf 67623924949019) (lf 9371846801737359360040) (lf 67623924949019) (lf 67623924949019)) (node (lf 135804116164807) (lf 141298384551950) (lf 135804116164807) (lf 135804116164807)) (node (lf 2072701) (lf 15972810860) (lf 2072701) (lf 2072701))) (node (node (lf 52228882915343) (lf 1080959575597277230) (lf 9224443991430813040690) (lf 52228882915343)) (node (lf 1564833) (lf 8855419039062914973748) (lf 1564833) (lf 1564833)) (node (lf 8389369933) (lf 1157536166049300518) (lf 8389369933) (lf 8389369933)) (node (lf 3178765) (lf 9002893890470824935436) (lf 3178765) (lf 3178765))) (node (node (lf 1044931881915957412) (lf 1135043453861691459) (lf 9224480033421971603530) (lf 1044931881915957412)) (node (lf 1663051) (lf 9372026963314640552008) (lf 1663051) (lf 1663051)) (node (lf 136905372803241) (lf 1157560359734657128) (lf 136905372803241) (lf 136905372803241)) (node (lf 3424567) (lf 107759387836430) (lf 3424567) (lf 3424567)))) (node (node (node (lf 5033287691) (lf 3441009) (lf 1098962979259252762) (lf 5033287691)) (node (lf 16443154597) (lf 6862999530218191224862) (lf 16443154597) (lf 16443154597)) (node (lf 12470404365078758056002) (lf 1319020) (lf 12470404365078758056002) (lf 12470404365078758056002)) (node (lf 69827109511223) (lf 134151559610406) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 14429905049) (lf 1080949679992365084) (lf 8781541983078813581350) (lf 14429905049)) (node (lf 4094124061) (lf 9371765739143089799212) (lf 4094124061) (lf 4094124061)) (node (lf 5973286937) (lf 141303216979982) (lf 5973286937) (lf 5973286937)) (node (lf 2089087) (lf 909804095508955148) (lf 2089087) (lf 2089087))) (node (node (lf 1319057) (lf 963872580610506787) (lf 8781596042767016542276) (lf 1319057)) (node (lf 680003) (lf 8855364996966898057270) (lf 680003) (lf 680003)) (node (lf 6376087583) (lf 1157552659529269298) (lf 6376087583) (lf 6376087583)) (node (lf 3490073) (lf 1107962482066817036) (lf 3490073) (lf 3490073))) (node (node (lf 12684992677) (lf 9371873810140984098832) (lf 12684992677) (lf 12684992677)) (node (lf 42336231399437) (lf 8855401038958056620110) (lf 42336231399437) (lf 42336231399437)) (node (lf 1957999) (lf 1126035157578367094) (lf 1957999) (lf 1957999)) (node (lf 3293509) (lf 1126010965704917006) (lf 3293509) (lf 3293509)))) (node (node (node (lf 112710479093893) (lf 3506553) (lf 9002758795676143108132) (lf 112710479093893)) (node (lf 135801968418983) (lf 9150485867354883948574) (lf 135801968418983) (lf 135801968418983)) (node (lf 12544308438262711230532) (lf 1157509776025010188) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 2039929) (lf 127556503011396) (lf 2039929) (lf 2039929))) (node (node (lf 1269787) (lf 1144001175226966046) (lf 1125991174495895590) (lf 1269787)) (node (lf 16980091053) (lf 9150404811357684154414) (lf 16980091053) (lf 16980091053)) (node (lf 67626341195803) (lf 1157540563290570778) (lf 67626341195803) (lf 67626341195803)) (node (lf 140204310388927) (lf 9076491715581447454732) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 94569275629700) (lf 954876376337989699) (lf 9002920943954426413126) (lf 94569275629700)) (node (lf 116561924366468) (lf 8855337977568157040698) (lf 116561924366468) (lf 116561924366468)) (node (lf 17114587295) (lf 1157560357318737988) (lf 17114587295) (lf 17114587295)) (node (lf 3227941) (lf 882795691481792526) (lf 3227941) (lf 3227941))) (node (node (lf 3288719405) (lf 6420178592157042720796) (lf 3288719405) (lf 3288719405)) (node (lf 990906280989769868) (lf 9150666041026793046100) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 1144046262788145326) (lf 137448349712396) (lf 1144046262788145326) (lf 1144046262788145326)) (node (lf 3260747) (lf 7453223280784909303834) (lf 3260747) (lf 3260747)))) (node (node (node (lf 43433863667727) (lf 3383707) (lf 7748524313849688014884) (lf 43433863667727)) (node (lf 8120639513) (lf 7379481348182792060968) (lf 8120639513) (lf 8120639513)) (node (lf 65426915254343) (lf 945832896219463692) (lf 65426915254343) (lf 65426915254343)) (node (lf 2056315) (lf 13556875338) (lf 2056315) (lf 2056315))) (node (node (lf 981886983952629915) (lf 954857684640038947) (lf 9002902918560800620594) (lf 981886983952629915)) (node (lf 17114325179) (lf 9150548926545760272430) (lf 17114325179) (lf 17114325179)) (node (lf 120410684874907) (lf 945846087204503585) (lf 120410684874907) (lf 120410684874907)) (node (lf 3187075) (lf 747674511205515276) (lf 3187075) (lf 3187075))) (node (node (lf 100067236438150) (lf 1144031961552699427) (lf 9224471024023693590598) (lf 100067236438150)) (node (lf 48933166964805) (lf 8855419042361449857082) (lf 48933166964805) (lf 48933166964805)) (node (lf 1810593) (lf 1157555959674814538) (lf 1810593) (lf 1810593)) (node (lf 3391789) (lf 1071947978161569806) (lf 3391789) (lf 3391789))) (node (node (lf 16174686377) (lf 6862972507520915324956) (lf 16174686377) (lf 16174686377)) (node (lf 131405666967751) (lf 9372063014101892137072) (lf 131405666967751) (lf 131405666967751)) (node (lf 1153054011731607728) (lf 91269800181786) (lf 1153054011731607728) (lf 1153054011731607728)) (node (lf 3359063) (lf 7305712378589747757082) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 11074117765) (lf 3342697) (lf 9002902905366661087258) (lf 11074117765)) (node (lf 101716973740197) (lf 9150566931048665137180) (lf 101716973740197) (lf 101716973740197)) (node (lf 14027448525) (lf 11946696754) (lf 14027448525) (lf 14027448525)) (node (lf 1675407239156768820) (lf 130852890460196) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 14295474309) (lf 1080943082922860560) (lf 7305793449980110340134) (lf 14295474309)) (node (lf 12685107355) (lf 8855364989270316662824) (lf 12685107355) (lf 12685107355)) (node (lf 14967038151) (lf 141300398063630) (lf 14967038151) (lf 14967038151)) (node (lf 68727732019293) (lf 134156391448686) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 14966579355) (lf 1144009971319988270) (lf 8781541999571487998020) (lf 14966579355)) (node (lf 1548449) (lf 9298239976024551850036) (lf 1548449) (lf 1548449)) (node (lf 16980353243) (lf 91268123033638) (lf 16980353243) (lf 16980353243)) (node (lf 3244303) (lf 891789699281633292) (lf 3244303) (lf 3244303))) (node (node (lf 12550791341) (lf 5829873768000938803216) (lf 1126015363751706706) (lf 12550791341)) (node (lf 99739700883462732043010058) (lf 8043735291414593568844) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 136355549880488) (lf 134151224066156) (lf 136355549880488) (lf 136355549880488)) (node (lf 3350935) (lf 1126007667169984526) (lf 3350935) (lf 3350935)))) (node (node (node (lf 24740957888523) (lf 3539313) (lf 9076870025646728658970) (lf 24740957888523)) (node (lf 34638307680295) (lf 9371765731446508404766) (lf 34638307680295) (lf 34638307680295)) (node (lf 120410953392339) (lf 17248927854) (lf 120410953392339) (lf 120410953392339)) (node (lf 1684415537923153974) (lf 108863597101106) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 100066162573446) (lf 756691603313459230) (lf 8781559997477323096102) (lf 100066162573446)) (node (lf 8389107765) (lf 9371864818334892130348) (lf 8389107765) (lf 8389107765)) (node (lf 16711885015) (lf 135250735710222) (lf 16711885015) (lf 16711885015)) (node (lf 69827243663455) (lf 1098955282677088268) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 1351717) (lf 1135009369000796218) (lf 9003056050843736145988) (lf 1351717)) (node (lf 46734412128261) (lf 9371900852629469298742) (lf 46734412128261) (lf 46734412128261)) (node (lf 8523604047) (lf 1157560356110778418) (lf 8523604047) (lf 8523604047)) (node (lf 3277083) (lf 747682203089190926) (lf 3277083) (lf 3277083))) (node (node (lf 1433647) (lf 5829873772398985314328) (lf 1433647) (lf 1433647)) (node (lf 100344237589254090412032012) (lf 8855419053356566134862) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 69826438094895) (lf 90169349013516) (lf 69826438094895) (lf 69826438094895)) (node (lf 3227975) (lf 1098993765584617486) (lf 3227975) (lf 3227975)))) (node (node (node (lf 918820095555379332) (lf 3195259) (lf 7453286336677250744356) (lf 918820095555379332)) (node (lf 16577388711) (lf 9371873817837565493278) (lf 16577388711) (lf 16577388711)) (node (lf 14832804051) (lf 747674512614801420) (lf 14832804051) (lf 14832804051)) (node (lf 113643749955258445950812216) (lf 135253084520516) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 50031738724379) (lf 954855485616971816) (lf 7305793456577180106802) (lf 50031738724379)) (node (lf 4228341807) (lf 7600959373956556062766) (lf 4228341807) (lf 4228341807)) (node (lf 67626072629275) (lf 1098966830100152346) (lf 67626072629275) (lf 67626072629275)) (node (lf 9445881521099197104318) (lf 7231862344203410636812) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 30239724216359) (lf 1080977167783411747) (lf 8781596043866528170054) (lf 30239724216359)) (node (lf 12027664488512367419458) (lf 9298077849736501100602) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 761937) (lf 1157552660871446598) (lf 761937) (lf 761937)) (node (lf 3162407) (lf 1044925280483049486) (lf 3162407) (lf 3162407))) (node (node (lf 7583703085) (lf 7379409283991684235292) (lf 7583703085) (lf 7583703085)) (node (lf 44535523139655) (lf 9298140915524447191126) (lf 44535523139655) (lf 44535523139655)) (node (lf 62129856946257) (lf 11945787406) (lf 62129856946257) (lf 62129856946257)) (node (lf 3457357) (lf 9076536759274302636058) (lf 3457357) (lf 3457357)))) (node (node (node (lf 26939175854093) (lf 3506559) (lf 9224281854147646013476) (lf 26939175854093)) (node (lf 16711622839) (lf 7379517376979811090472) (lf 16711622839) (lf 16711622839)) (node (lf 65427317907527) (lf 88520082161676) (lf 65427317907527) (lf 65427317907527)) (node (lf 69827243499579) (lf 137452510462026) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 33537051025421) (lf 1080958476085649452) (lf 909824988512075826) (lf 33537051025421)) (node (lf 12819226783) (lf 9150666020136072118318) (lf 12819226783) (lf 12819226783)) (node (lf 8191345281055680184474) (lf 1157555957124677668) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3252619) (lf 7305712370893166362636) (lf 3252619) (lf 3252619))) (node (node (lf 57727649128487) (lf 1117012562409111587) (lf 9002956974950468698186) (lf 57727649128487)) (node (lf 12101532535098593321028) (lf 9150666026733141884986) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 2105553) (lf 1157560357721391178) (lf 2105553) (lf 2105553)) (node (lf 3457327) (lf 882803388063301646) (lf 3457327) (lf 3457327))) (node (node (lf 11289668611578937106466) (lf 6863008536317934354460) (lf 11289668611578937106466) (lf 11289668611578937106466)) (node (lf 131406606491847) (lf 141300398063649) (lf 131406606491847) (lf 131406606491847)) (node (lf 2056437) (lf 111061009776666) (lf 2056437) (lf 2056437)) (node (lf 3318163) (lf 8781451904489196240922) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 548869) (lf 3490145) (lf 7453367395972985421850) (lf 548869)) (node (lf 12550840499) (lf 7896044218846057807900) (lf 12550840499) (lf 12550840499)) (node (lf 1712209) (lf 17248124940) (lf 1712209) (lf 1712209)) (node (lf 2023603) (lf 134150754304026) (lf 2023603) (lf 2023603))) (node (node (lf 96767761850508) (lf 774698303698001936) (lf 9076843009546522525732) (lf 96767761850508)) (node (lf 16711622825) (lf 8043618178033072422952) (lf 16711622825) (lf 16711622825)) (node (lf 119311441748167) (lf 1107974028415385612) (lf 119311441748167) (lf 119311441748167)) (node (lf 17114833147) (lf 135254024044626) (lf 17114833147) (lf 17114833147))) (node (node (lf 12684861595) (lf 918829986596020270) (lf 1044932977333436466) (lf 12684861595)) (node (lf 516145) (lf 9371765743541136310324) (lf 516145) (lf 516145)) (node (lf 6241869909) (lf 1157522971909570598) (lf 6241869909) (lf 6241869909)) (node (lf 3326211) (lf 8781451896792614846476) (lf 3326211) (lf 3326211))) (node (node (lf 101716168335525) (lf 1144034160575987779) (lf 9076843030437243453514) (lf 101716168335525)) (node (lf 128107668906183) (lf 8855365006862502707272) (lf 128107668906183) (lf 128107668906183)) (node (lf 66528037642313) (lf 1157555960211685458) (lf 66528037642313) (lf 66528037642313)) (node (lf 3277107) (lf 97863783038990) (lf 3277107) (lf 3277107)))) (node (node (node (lf 1368199) (lf 3244399) (lf 8560235090792355086362) (lf 1368199)) (node (lf 12148170917) (lf 9372062967922403770396) (lf 12148170917) (lf 12148170917)) (node (lf 16174948557) (lf 17248600134) (lf 16174948557) (lf 16174948557)) (node (lf 16443416757) (lf 107763280150566) (lf 16443416757) (lf 16443416757))) (node (node (lf 116560313385092) (lf 981868287690563608) (lf 8781532975879558823974) (lf 116560313385092)) (node (lf 12550824091) (lf 8855419032465845207080) (lf 12550824091) (lf 12550824091)) (node (lf 5973401673) (lf 115459526115342) (lf 5973401673) (lf 5973401673)) (node (lf 114852675792889672121417788) (lf 137455463252086) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 270367) (lf 927841584031490102) (lf 909834884116725828) (lf 270367)) (node (lf 1450145) (lf 9297996782744185028662) (lf 1450145) (lf 1450145)) (node (lf 16980353229) (lf 1157560355305472038) (lf 16980353229) (lf 16980353229)) (node (lf 3457297) (lf 8560199054298754662412) (lf 3457297) (lf 3457297))) (node (node (lf 1417261) (lf 7600770206279531741200) (lf 9076897090125446414440) (lf 1417261)) (node (lf 119860593524939) (lf 9150666036628746534988) (lf 119860593524939) (lf 119860593524939)) (node (lf 68727060930605) (lf 141304022384748) (lf 68727060930605) (lf 68727060930605)) (node (lf 3506497) (lf 1107994367903711246) (lf 3506497) (lf 3506497)))) (node (node (node (lf 81000834017446539126980612) (lf 3277175) (lf 6567788577942053109796) (lf 81000834017446539126980612)) (node (lf 101717107957927) (lf 7896044219945569435678) (lf 101717107957927) (lf 101717107957927)) (node (lf 1744981) (lf 17248993398) (lf 1744981) (lf 1744981)) (node (lf 140204444672183) (lf 130853829984306) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 1261056277933719577) (lf 954849988058832926) (lf 945847188461338662) (lf 1261056277933719577)) (node (lf 12685107373) (lf 8855419034664868462636) (lf 12685107373) (lf 12685107373)) (node (lf 16711885001) (lf 1157516374034399258) (lf 16711885001) (lf 16711885001)) (node (lf 115457138711704186634616894) (lf 6567734521552385032204) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 10773132750418740527108) (lf 1080976068271767587) (lf 1126007667170312260) (lf 10773132750418740527108)) (node (lf 117111747322053) (lf 9298140897932261146678) (lf 117111747322053) (lf 117111747322053)) (node (lf 17114587355) (lf 945863682545041476) (lf 17114587355) (lf 17114587355)) (node (lf 3359007) (lf 84669643309070) (lf 3359007) (lf 3359007))) (node (node (lf 11879702695) (lf 9371765728147973521432) (lf 11879702695) (lf 11879702695)) (node (lf 112713566560397) (lf 9298239990318203011150) (lf 112713566560397) (lf 112713566560397)) (node (lf 140203907735759) (lf 111060070252556) (lf 140203907735759) (lf 140203907735759)) (node (lf 3424585) (lf 135247849947150) (lf 3424585) (lf 3424585)))) (node (node (node (lf 43431850270731) (lf 3342715) (lf 7305793448880598712356) (lf 43431850270731)) (node (lf 3825655833) (lf 9298140884738121613342) (lf 3825655833) (lf 3825655833)) (node (lf 16443449557) (lf 1157532865769537548) (lf 16443449557) (lf 16443449557)) (node (lf 136905641238745) (lf 13288439878) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 10404369013426501148682) (lf 1116985074618228776) (lf 9002893911361545863218) (lf 10404369013426501148682)) (node (lf 8523341879) (lf 9371864819434403758126) (lf 8523341879) (lf 8523341879)) (node (lf 138003542139083) (lf 747687706754334756) (lf 138003542139083) (lf 138003542139083)) (node (lf 1056889) (lf 9076536751577721241612) (lf 1056889) (lf 1056889))) (node (node (lf 100617059377319) (lf 1144027563506122819) (lf 1071965570348187718) (lf 100617059377319)) (node (lf 113812943986823) (lf 9371873833230728282170) (lf 113812943986823) (lf 113812943986823)) (node (lf 1827033) (lf 1157560357452955718) (lf 1827033) (lf 1827033)) (node (lf 3326247) (lf 1125990074983677966) (lf 3326247) (lf 3326247))) (node (node (lf 11879702697) (lf 8855148809891132719132) (lf 11879702697) (lf 11879702697)) (node (lf 61028197556239) (lf 9372062999808240975958) (lf 61028197556239) (lf 61028197556239)) (node (lf 62129722695729) (lf 15570108430) (lf 62129722695729) (lf 62129722695729)) (node (lf 3162451) (lf 7748380193164053757978) (lf 3162451) (lf 3162451))))) (node (node (node (node (lf 1106053) (lf 3195235) (lf 8781532969282489057306) (lf 1106053)) (node (lf 31339638579237) (lf 9297996768450533867548) (lf 31339638579237) (lf 31339638579237)) (node (lf 5436465169) (lf 10335821850) (lf 5436465169) (lf 5436465169)) (node (lf 1126035163149123762) (lf 97867541135396) (lf 1126035163149123762) (lf 1126035163149123762))) (node (node (lf 10537345157) (lf 927820693310300176) (lf 9224480012531250675748) (lf 10537345157)) (node (lf 67624059232283) (lf 7896107275837910876200) (lf 67624059232283) (lf 67624059232283)) (node (lf 16577667287) (lf 90170758299662) (lf 16577667287) (lf 16577667287)) (node (lf 140204578660539) (lf 134155988795496) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 8117414157133615939724) (lf 963865983540813870) (lf 1098976173398786098) (lf 8117414157133615939724)) (node (lf 1564861) (lf 9150512901047276126260) (lf 1564861) (lf 1564861)) (node (lf 6241820749) (lf 891803994342080550) (lf 6241820749) (lf 6241820749)) (node (lf 3482023) (lf 7305793435686459179020) (lf 3482023) (lf 3482023))) (node (node (lf 128105521160357) (lf 1144046255204073507) (lf 9224444004624952574026) (lf 128105521160357)) (node (lf 972891882211819716) (lf 9150548940839411433544) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 1621357445551554600) (lf 141302814310504) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3424565) (lf 891820483057057806) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1812045835) (lf 3342703) (lf 9076743924857162055706) (lf 1812045835)) (node (lf 16443187381) (lf 8043555122140730982430) (lf 16443187381) (lf 16443187381)) (node (lf 16174948497) (lf 17248698450) (lf 16174948497) (lf 16174948497)) (node (lf 1135043461982617780) (lf 127554489745446) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 14429708441) (lf 918820090991108124) (lf 7453376409769309945894) (lf 14429708441)) (node (lf 1548349) (lf 9372026945722454507560) (lf 1548349) (lf 1548349)) (node (lf 8120901717) (lf 10805411854) (lf 8120901717) (lf 8120901717)) (node (lf 9445872513900345000124) (lf 801717702841450508) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1319071) (lf 1135007169977540662) (lf 9224281871739832057924) (lf 1319071)) (node (lf 565315) (lf 9371864823832450269238) (lf 565315) (lf 565315)) (node (lf 6376087639) (lf 909824992068845618) (lf 6376087639) (lf 6376087639)) (node (lf 3408153) (lf 9002956940865608237068) (lf 3408153) (lf 3408153))) (node (node (lf 90673421238059478307602444) (lf 8043618164838932889616) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1679437) (lf 9372062994310682837068) (lf 1679437) (lf 1679437)) (node (lf 1639378441600868396) (lf 1108019659557224564) (lf 1639378441600868396) (lf 1639378441600868396)) (node (lf 3195205) (lf 111057922768910) (lf 3195205) (lf 3195205)))) (node (node (node (lf 112710479126669) (lf 3424633) (lf 7748380198661611896868) (lf 112710479126669)) (node (lf 105015642841255) (lf 9297996769550045495326) (lf 105015642841255) (lf 105015642841255)) (node (lf 64327672045651) (lf 17249026170) (lf 64327672045651) (lf 64327672045651)) (node (lf 16577650871) (lf 108864805060676) (lf 16577650871) (lf 16577650871))) (node (node (lf 1777817) (lf 1080950779503992862) (lf 9224317884044176670758) (lf 1777817)) (node (lf 12685058205) (lf 9298276000423524368428) (lf 12685058205) (lf 12685058205)) (node (lf 67626206978123) (lf 1157533966220705818) (lf 67626206978123) (lf 67626206978123)) (node (lf 140204578824383) (lf 693631315676971020) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 99517413499013) (lf 1135019264605519939) (lf 7748542346939895201862) (lf 99517413499013)) (node (lf 954875284611965060) (lf 9372062982216054931510) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 14967038111) (lf 141300398391364) (lf 14967038111) (lf 14967038111)) (node (lf 3522847) (lf 1125984577425457166) (lf 3522847) (lf 3522847))) (node (node (lf 16040583343) (lf 9372026936926361485336) (lf 16040583343) (lf 16040583343)) (node (lf 990906280989769924) (lf 9372081009808703979598) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 139654084813006) (lf 130851279847436) (lf 139654084813006) (lf 139654084813006)) (node (lf 3162443) (lf 6125057707475405668378) (lf 3162443) (lf 3162443)))) (node (node (node (lf 25840603750411) (lf 3506557) (lf 8781532974780047196196) (lf 25840603750411)) (node (lf 8120639541) (lf 9298275992726942973982) (lf 8120639541) (lf 8120639541)) (node (lf 9003002018649834406084) (lf 909804099200434188) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 9445854497302812229816) (lf 137452242026566) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 120409073901723) (lf 918828887084204067) (lf 8560181060790966075442) (lf 120409073901723)) (node (lf 12819325111) (lf 9150512897748741242926) (lf 12819325111) (lf 12819325111)) (node (lf 138003676356811) (lf 1157533966891794468) (lf 138003676356811) (lf 138003676356811)) (node (lf 2105593) (lf 7453232280287582666764) (lf 2105593) (lf 2105593))) (node (node (lf 100067236446375) (lf 1117010363385823299) (lf 9076870049835984470086) (lf 100067236446375)) (node (lf 117661167575174) (lf 9150548933142830039098) (lf 117661167575174) (lf 117661167575174)) (node (lf 1810649) (lf 1157540566511796298) (lf 1810649) (lf 1810649)) (node (lf 3506473) (lf 909818389160312846) (lf 3506473) (lf 3506473))) (node (node (lf 11879686289) (lf 8043537106642709839900) (lf 11879686289) (lf 11879686289)) (node (lf 100949364644900102929432590) (lf 9298276025712291807322) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 132507192074449) (lf 16509747214) (lf 132507192074449) (lf 132507192074449)) (node (lf 3293523) (lf 9076545766473557393434) (lf 3293523) (lf 3293523))))) (node (node (node (node (lf 4630618117) (lf 3342691) (lf 7453376403172240179226) (lf 4630618117)) (node (lf 64324987412517) (lf 8043708243428550230044) (lf 64324987412517) (lf 64324987412517)) (node (lf 7583965257) (lf 11141390374) (lf 7583965257) (lf 7583965257)) (node (lf 66528305913909) (lf 115459727441956) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 14295441541) (lf 963849490866397200) (lf 8781451911086266007590) (lf 14295441541)) (node (lf 11584834534455804051482) (lf 8855355982071061905448) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 14430134471) (lf 97867339808782) (lf 14430134471) (lf 14430134471)) (node (lf 68727732084845) (lf 16375513196) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 10551960982613844549658) (lf 1135002771930857507) (lf 7453376426261984362564) (lf 10551960982613844549658)) (node (lf 2105535) (lf 9150566944242804670516) (lf 2105535) (lf 2105535)) (node (lf 8389369885) (lf 1157540564095877158) (lf 8389369885) (lf 8389369885)) (node (lf 3244301) (lf 9076680866765797359628) (lf 3244301) (lf 3244301))) (node (node (lf 1044936279962468516) (lf 1144050653250650179) (lf 9003056058540317540434) (lf 1044936279962468516)) (node (lf 43435877294091) (lf 9298276015816687157320) (lf 43435877294091) (lf 43435877294091)) (node (lf 132506789159081) (lf 1126027460996972648) (lf 132506789159081) (lf 132506789159081)) (node (lf 3473719) (lf 1071964470836232206) (lf 3473719) (lf 3473719)))) (node (node (node (lf 5033385995) (lf 3457393) (lf 1107970178648211482) (lf 5033385995)) (node (lf 9002857885867424759972) (lf 8043591150937750011934) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1522263958689046594) (lf 1056876) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 66528440148023) (lf 135251071254566) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 12282224775) (lf 1116978477548462108) (lf 9224263840848648126502) (lf 12282224775)) (node (lf 8389107771) (lf 8043618180232095678508) (lf 8389107771) (lf 8389107771)) (node (lf 8120901657) (lf 134151224066062) (lf 8120901657) (lf 8120901657)) (node (lf 69827243729007) (lf 945832893064790028) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 303139) (lf 981886979388424227) (lf 9002956971651933814852) (lf 303139)) (node (lf 1613893) (lf 9150512902146787754038) (lf 1613893) (lf 1613893)) (node (lf 6376054863) (lf 141299190431794) (lf 6376054863) (lf 6376054863)) (node (lf 3522841) (lf 9076897039547911536652) (lf 3522841) (lf 3522841))) (node (node (lf 11611185293) (lf 8043744265628499492880) (lf 11611185293) (lf 11611185293)) (node (lf 59928551710733) (lf 9150548944137946316878) (lf 59928551710733) (lf 59928551710733)) (node (lf 69826572574799) (lf 1157562559697469558) (lf 69826572574799) (lf 69826572574799)) (node (lf 3342661) (lf 1044950569250865166) (lf 3342661) (lf 3342661)))) (node (node (node (lf 112711552835717) (lf 3539321) (lf 9076545771971115532324) (lf 112711552835717)) (node (lf 16577388723) (lf 8855355976573503766558) (lf 16577388723) (lf 16577388723)) (node (lf 119311307530437) (lf 1157515273583230988) (lf 119311307530437) (lf 119311307530437)) (node (lf 66528440393833) (lf 13154222148) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 32437673631771) (lf 774711499381112872) (lf 9076870032243798425638) (lf 32437673631771)) (node (lf 16980091037) (lf 8043618181331607306286) (lf 16980091037) (lf 16980091037)) (node (lf 67626072694859) (lf 1157552657918656538) (lf 67626072694859) (lf 67626072694859)) (node (lf 9445881521099734106334) (lf 9224065668171392303116) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 98967322140804) (lf 963883575726948387) (lf 9076707920249398837318) (lf 98967322140804)) (node (lf 1630279) (lf 9150485882748046737466) (lf 1630279) (lf 1630279)) (node (lf 778329) (lf 1157562556342026308) (lf 778329) (lf 778329)) (node (lf 3260709) (lf 891802890870751246) (lf 3260709) (lf 3260709))) (node (node (lf 3288719377) (lf 6641539521041959993372) (lf 3288719377) (lf 3288719377)) (node (lf 990904631520952460) (lf 9372026969911710318676) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 139654017433774) (lf 10334978062) (lf 139654017433774) (lf 139654017433774)) (node (lf 3293515) (lf 7748371185964799000602) (lf 3293515) (lf 3293515)))) (node (node (node (lf 9961593097067841052682) (lf 3408255) (lf 7748542328248197529636) (lf 9961593097067841052682)) (node (lf 12416639157) (lf 7600842277067709333544) (lf 12416639157) (lf 12416639157)) (node (lf 52232641470535) (lf 1157540562351046668) (lf 52232641470535) (lf 52232641470535)) (node (lf 69827377979483) (lf 130855440597066) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 119859250954395) (lf 981879282806915107) (lf 9076689894855773044786) (lf 119859250954395)) (node (lf 12819292335) (lf 9371909855430677545006) (lf 12819292335) (lf 12819292335)) (node (lf 138003407855771) (lf 945846090358997028) (lf 138003407855771) (lf 138003407855771)) (node (lf 3195139) (lf 9002758782482003574796) (lf 3195139) (lf 3195139))) (node (node (lf 1384489) (lf 1144031961552699459) (lf 8560235117180634153034) (lf 1384489)) (node (lf 57729259987013) (lf 9150566947541339553850) (lf 57729259987013) (lf 57729259987013)) (node (lf 1777873) (lf 1098989370558283850) (lf 1777873) (lf 1777873)) (node (lf 3359023) (lf 1098969576328445966) (lf 3359023) (lf 3359023))) (node (node (lf 16174686353) (lf 8043564128240474112028) (lf 16174686353) (lf 16174686353)) (node (lf 122609439695047) (lf 9372081028500401651824) (lf 122609439695047) (lf 122609439695047)) (node (lf 9445818464106941382832) (lf 97866870046746) (lf 9445818464106941382832) (lf 9445818464106941382832)) (node (lf 3424599) (lf 7748434236359582302234) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 13221601413) (lf 3178861) (lf 9076689881661633511450) (lf 13221601413)) (node (lf 12416622771) (lf 9298140883638609985564) (lf 12416622771) (lf 12416622771)) (node (lf 14027448521) (lf 17248436274) (lf 14027448521) (lf 14027448521)) (node (lf 1675405039931916340) (lf 134151425392676) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 14295670941) (lf 1134986279256350736) (lf 7453367402570055188518) (lf 14295670941)) (node (lf 16845873339) (lf 9150512894450206359592) (lf 16845873339) (lf 16845873339)) (node (lf 16577650887) (lf 108862456250382) (lf 16577650887) (lf 16577650887)) (node (lf 68727732019261) (lf 135255903092846) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 122608365592731) (lf 918833285130780707) (lf 9002902928456405270596) (lf 122608365592731)) (node (lf 2105533) (lf 9372026952319524274228) (lf 2105533) (lf 2105533)) (node (lf 14832853149) (lf 141298385125414) (lf 14832853149) (lf 14832853149)) (node (lf 3293455) (lf 8781541968785162420236) (lf 3293455) (lf 3293455))) (node (node (lf 12483674284) (lf 6862891436130552741904) (lf 9076870056433054236754) (lf 12483674284)) (node (lf 12175202411205714526218) (lf 9371900864724097204300) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 131957033337000) (lf 141303619682412) (lf 131957033337000) (lf 131957033337000)) (node (lf 3375425) (lf 909835981346619406) (lf 3375425) (lf 3375425)))) (node (node (node (lf 24740957921293) (lf 3178869) (lf 9224443978236673507354) (lf 24740957921293)) (node (lf 65424633258023) (lf 7379535385880762466334) (lf 65424633258023) (lf 65424633258023)) (node (lf 14430150867) (lf 16375513121) (lf 14430150867) (lf 14430150867)) (node (lf 1684412239320891446) (lf 111062620389426) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 117658348617862) (lf 783713199668355102) (lf 9002920926362240368678) (lf 117658348617862)) (node (lf 4094009373) (lf 7896134299634698403884) (lf 4094009373) (lf 4094009373)) (node (lf 14564384921) (lf 141303753916430) (lf 14564384921) (lf 14564384921)) (node (lf 69827243663423) (lf 1107962482066046988) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 29139809902597) (lf 1080973869248479299) (lf 9076843027138708570180) (lf 29139809902597)) (node (lf 11953868503918762827842) (lf 8855401025763917086774) (lf 11953868503918762827842) (lf 11953868503918762827842)) (node (lf 6375989279) (lf 1157562555134066738) (lf 6375989279) (lf 6375989279)) (node (lf 3293467) (lf 801725399422943246) (lf 3293467) (lf 3293467))) (node (node (lf 61026049777679) (lf 6862891440528599253016) (lf 61026049777679) (lf 61026049777679)) (node (lf 100344827939109294114897932) (lf 9150566958536455831630) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1648386740367253582) (lf 91268860657676) (lf 1648386740367253582) (lf 1648386740367253582)) (node (lf 3260743) (lf 1108000964973576206) (lf 3260743) (lf 3260743)))) (node (node (node (lf 918828892453732493) (lf 3219847) (lf 7748434241857140441124) (lf 918828892453732493)) (node (lf 9076653869361651925158) (lf 8043735266125826129950) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14295916741) (lf 1157516373094875148) (lf 14295916741) (lf 14295916741)) (node (lf 113643749955258445145505848) (lf 137452107808836) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 50031738740763) (lf 963862685005930536) (lf 7453367409167124955186) (lf 50031738740763)) (node (lf 4228341791) (lf 8855337970971087274030) (lf 4228341791) (lf 4228341791)) (node (lf 104576584825608357357961290) (lf 1157559254988521498) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 9445881518900173848766) (lf 7305649320498383061004) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 10846928735012546469922) (lf 1080977167783411779) (lf 9002956972751445442630) (lf 10846928735012546469922)) (node (lf 1468216364308684866) (lf 9371864826031473524794) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 1056857) (lf 108862456561734) (lf 1056857) (lf 1056857)) (node (lf 3211559) (lf 90167201529870) (lf 3211559) (lf 3211559))) (node (node (lf 3288670225) (lf 7600770212876601507868) (lf 3288670225) (lf 3288670225)) (node (lf 61028331806795) (lf 9371927891819419615318) (lf 61028331806795) (lf 61028331806795)) (node (lf 62129856946225) (lf 13153894414) (lf 62129856946225) (lf 62129856946225)) (node (lf 3490125) (lf 9224110711864247484442) (lf 3490125) (lf 3490125)))) (node (node (node (lf 44531361898509) (lf 3539327) (lf 945846088949710884) (lf 44531361898509)) (node (lf 12416622761) (lf 8855256902879259574312) (lf 12416622761) (lf 12416622761)) (node (lf 103367511432038939215151174) (lf 141296640294924) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1702429936701104218) (lf 127557442535506) (lf 1702429936701104218) (lf 1702429936701104218))) (node (node (lf 10478164998020239958042) (lf 1135001672419213347) (lf 8781560004074392862770) (lf 10478164998020239958042)) (node (lf 17114325167) (lf 9372026949020989390894) (lf 17114325167) (lf 17114325167)) (node (lf 9224371956933029675162) (lf 1157559255659610148) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3260675) (lf 7453286323483111211020) (lf 3260675) (lf 3260675))) (node (node (lf 10920724719606218145828) (lf 1117012562409111619) (lf 9076743951245441122378) (lf 10920724719606218145828)) (node (lf 114912455614661) (lf 9298239979323086733370) (lf 114912455614661) (lf 114912455614661)) (node (lf 1712289) (lf 1126010968322555978) (lf 1712289) (lf 1712289)) (node (lf 3506479) (lf 891810587452260366) (lf 3506479) (lf 3506479))) (node (node (lf 1378131176279400482) (lf 9150404801462079504412) (lf 1378131176279400482) (lf 1378131176279400482)) (node (lf 8781650092566125297862) (lf 141300800765985) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2007251) (lf 115459056353306) (lf 2007251) (lf 2007251)) (node (lf 3375457) (lf 9002812833374113513498) (lf 3375457) (lf 3375457)))))) (node (node (node (node (node (lf 286731) (lf 3514795) (lf 7748515301152875118618) (lf 286731)) (node (lf 12550856883) (lf 8043618171436002656284) (lf 12550856883) (lf 12550856883)) (node (lf 5436465229) (lf 1318926) (lf 5436465229) (lf 5436465229)) (node (lf 2056403) (lf 135250265948186) (lf 2056403) (lf 2056403))) (node (node (lf 936845490254913676) (lf 783705503086960656) (lf 1107975676206350372) (lf 936845490254913676)) (node (lf 16711622809) (lf 8855274917277769089064) (lf 16711622809) (lf 16711622809)) (node (lf 14564384979) (lf 1157560353560641548) (lf 14564384979) (lf 14564384979)) (node (lf 139105067032763) (lf 137453047332946) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 12684861581) (lf 927837185984806947) (lf 8781695112063214223410) (lf 12684861581)) (node (lf 1056831) (lf 8043618184630142189620) (lf 1056831) (lf 1056831)) (node (lf 6241869901) (lf 882796797234806822) (lf 6241869901) (lf 6241869901)) (node (lf 3350935) (lf 9002812825677532119052) (lf 3350935) (lf 3350935))) (node (node (lf 128104447402149) (lf 1117024657037197379) (lf 9224416983027188301898) (lf 128104447402149)) (node (lf 128107132035269) (lf 9150512912042392404040) (lf 128107132035269) (lf 128107132035269)) (node (lf 66528037642281) (lf 1157559258746617938) (lf 66528037642281) (lf 66528037642281)) (node (lf 3309875) (lf 1071954575231434766) (lf 3309875) (lf 3309875)))) (node (node (node (lf 1630343) (lf 3260783) (lf 945840591391571994) (lf 1630343)) (node (lf 134702322573477) (lf 6862945487022662680606) (lf 134702322573477) (lf 134702322573477)) (node (lf 14027432081) (lf 13556596769) (lf 14027432081) (lf 14027432081)) (node (lf 139104933028053) (lf 108862791794726) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 116560313417860) (lf 1143997876692082712) (lf 9002893904764476096550) (lf 116560313417860)) (node (lf 16845856947) (lf 9150566937645734903848) (lf 16845856947) (lf 16845856947)) (node (lf 8120901719) (lf 141301337702414) (lf 8120901719) (lf 8120901719)) (node (lf 114852675792886373586534460) (lf 693631310173945868) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 270365) (lf 981884780365135907) (lf 8781560013969997512772) (lf 270365)) (node (lf 2105521) (lf 8855337975369133785142) (lf 2105521) (lf 2105521)) (node (lf 14832738461) (lf 1157562554328760358) (lf 14832738461) (lf 14832738461)) (node (lf 3490065) (lf 9002920912068589207564) (lf 3490065) (lf 3490065))) (node (node (lf 59926403915789) (lf 8043492064049366286352) (lf 59926403915789) (lf 59926403915789)) (node (lf 13826097355) (lf 9298239989218691383372) (lf 13826097355) (lf 13826097355)) (node (lf 62129722466349) (lf 1157559260625666158) (lf 62129722466349) (lf 62129722466349)) (node (lf 3522881) (lf 1126008766681628686) (lf 3522881) (lf 3522881)))) (node (node (node (lf 81000834017453136398098442) (lf 3342711) (lf 7231871364596804927524) (lf 81000834017453136398098442)) (node (lf 12416639155) (lf 8043618172535514284062) (lf 12416639155) (lf 12416639155)) (node (lf 48933972369477) (lf 16778215457) (lf 48933972369477) (lf 48933972369477)) (node (lf 136905775308983) (lf 134152364916786) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1261056277933719577) (lf 963857187447529502) (lf 8781596026274342125606) (lf 1261056277933719577)) (node (lf 12685107357) (lf 9298140892434703007788) (lf 12685107357) (lf 12685107357)) (node (lf 14564270233) (lf 1157522971104264218) (lf 14564270233) (lf 14564270233)) (node (lf 115457138711704186097745982) (lf 7231817308207136849932) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 99517413531813) (lf 1080976068271767619) (lf 9224444001326417690692) (lf 99517413531813)) (node (lf 112713432342661) (lf 9150666024534118629430) (lf 112713432342661) (lf 112713432342661)) (node (lf 14967070879) (lf 1157540566109143108) (lf 14967070879) (lf 14967070879)) (node (lf 3408159) (lf 1071941381091704846) (lf 3408159) (lf 3408159))) (node (node (lf 16040468655) (lf 8043618169236979400728) (lf 16040468655) (lf 16040468655)) (node (lf 121509793849485) (lf 9372026966613175435342) (lf 121509793849485) (lf 121509793849485)) (node (lf 140203907735727) (lf 115458116829196) (lf 140203907735727) (lf 140203907735727)) (node (lf 3457353) (lf 137447141638158) (lf 3457353) (lf 3457353)))) (node (node (node (lf 25840603766799) (lf 3391869) (lf 7453367401470543560740) (lf 25840603766799)) (node (lf 8120639543) (lf 9371927861033094037534) (lf 8120639543) (lf 8120639543)) (node (lf 134705007206597) (lf 891801246301208588) (lf 134705007206597) (lf 134705007206597)) (node (lf 136905641238713) (lf 130855172161606) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 102815008792731) (lf 1144006672785104936) (lf 9224254840246463135794) (lf 102815008792731)) (node (lf 4228243487) (lf 7896134300734210031662) (lf 4228243487) (lf 4228243487)) (node (lf 121510733373595) (lf 1157522971775352868) (lf 121510733373595) (lf 121510733373595)) (node (lf 1056881) (lf 6567788564747913576460) (lf 1056881) (lf 1056881))) (node (node (lf 96218610196615) (lf 1144030862041055299) (lf 1098987168515063878) (lf 96218610196615)) (node (lf 117661570236615) (lf 8043735281518988918842) (lf 117661570236615) (lf 117661570236615)) (node (lf 1827025) (lf 1157562556476244038) (lf 1827025) (lf 1827025)) (node (lf 3375401) (lf 801731996492808206) (lf 3375401) (lf 3375401))) (node (node (lf 11879702673) (lf 9150296715071022415900) (lf 11879702673) (lf 11879702673)) (node (lf 52232104501263) (lf 9150666044325327929434) (lf 52232104501263) (lf 52232104501263)) (node (lf 111225898279995991998988336) (lf 884750) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (node (lf 3195219) (lf 8560036932408750424090) (lf 3195219) (lf 3195219))))) (node (node (node (node (lf 1097860) (lf 3228003) (lf 9002893898167406329882) (lf 1097860)) (node (lf 64325255864371) (lf 9371783744745506291740) (lf 64325255864371) (lf 64325255864371)) (node (lf 5436448841) (lf 17248239642) (lf 5436448841) (lf 5436448841)) (node (lf 2007157) (lf 107763145932836) (lf 2007157) (lf 2007157))) (node (node (lf 12147990681) (lf 927820693310562320) (lf 7231925408891845099558) (lf 12147990681)) (node (lf 67624193450035) (lf 8043681228427855724584) (lf 67624193450035) (lf 67624193450035)) (node (lf 122609976631495) (lf 91270269943822) (lf 122609976631495) (lf 122609976631495)) (node (lf 16846119099) (lf 135255500439656) (lf 16846119099) (lf 16846119099))) (node (node (lf 1302559) (lf 981880382318559267) (lf 9003083062545895768114) (lf 1302559)) (node (lf 1564857) (lf 9298086853637220974644) (lf 1564857) (lf 1564857)) (node (lf 8389369941) (lf 1157533967026012198) (lf 8389369941) (lf 8389369941)) (node (lf 3514795) (lf 7453367388276404027404) (lf 3514795) (lf 3514795))) (node (node (lf 828759099802173604) (lf 1144046255204073539) (lf 9076897073632771997770) (lf 828759099802173604)) (node (lf 1044953874766045382) (lf 8855419050058031251528) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 1621361843598065704) (lf 1157555961688080488) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3359031) (lf 909834881834975246) (lf 3359031) (lf 3359031)))) (node (node (node (lf 5033271307) (lf 3375473) (lf 9003056027753991962650) (lf 5033271307)) (node (lf 12685058213) (lf 6862972508620426952734) (lf 12685058213) (lf 12685058213)) (node (lf 1728595) (lf 17248878696) (lf 1728595) (lf 1728595)) (node (lf 2023543) (lf 11140956198) (lf 2023543) (lf 2023543))) (node (node (lf 12282175623) (lf 963856087936163868) (lf 8560181054193896308774) (lf 12282175623)) (node (lf 4094124085) (lf 9298275998224501112872) (lf 4094124085) (lf 4094124085)) (node (lf 5973385241) (lf 17247862798) (lf 5973385241) (lf 5973385241)) (node (lf 1153060609606779068) (lf 882782497342078988) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 1319069) (lf 1144014369366499382) (lf 8560235113882099269700) (lf 1319069)) (node (lf 581699) (lf 7896134305132256542774) (lf 581699) (lf 581699)) (node (lf 6376087631) (lf 1157536166854606898) (lf 6376087631) (lf 6376087631)) (node (lf 3424537) (lf 9076743917160580661260) (lf 3424537) (lf 3424537))) (node (node (lf 11879686309) (lf 9150485859658302554128) (lf 11879686309) (lf 11879686309)) (node (lf 44535388921925) (lf 9372081008709192351820) (lf 44535388921925) (lf 44535388921925)) (node (lf 1639371844329504812) (lf 1157560360539963508) (lf 1639371844329504812) (lf 1639371844329504812)) (node (lf 3227973) (lf 1098989367538040846) (lf 3227973) (lf 3227973)))) (node (node (node (lf 112711552868493) (lf 3449251) (lf 747687705345048612) (lf 112711552868493)) (node (lf 12819292339) (lf 9371783745845017919518) (lf 12819292339) (lf 12819292339)) (node (lf 64327135158341) (lf 88520081391628) (lf 64327135158341) (lf 64327135158341)) (node (lf 140204310192311) (lf 111063828348996) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 14564139161) (lf 1080950779504255006) (lf 1098969576329019430) (lf 14564139161)) (node (lf 16980091061) (lf 9372080991117006307372) (lf 16980091061) (lf 16980091061)) (node (lf 67626206978075) (lf 909815645750247450) (lf 67626206978075) (lf 67626206978075)) (node (lf 140204578693311) (lf 8781343810401557757964) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 810742502202318980) (lf 1144026463994478627) (lf 909835983628353606) (lf 810742502202318980)) (node (lf 112163609419908) (lf 9372080996614564446262) (lf 112163609419908) (lf 112163609419908)) (node (lf 17114587343) (lf 1157555959272161348) (lf 17114587343) (lf 17114587343)) (node (lf 3178789) (lf 747687700647411726) (lf 3178789) (lf 3178789))) (node (node (lf 1071961176731410598) (lf 6198817663272125448220) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 8117504253868195217548) (lf 8855419056655101018196) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 139654084812974) (lf 134149814779916) (lf 139654084812974) (lf 139654084812974)) (node (lf 3195211) (lf 7231862351899992031258) (lf 3195211) (lf 3195211)))) (node (node (node (lf 43432789794827) (lf 3539325) (lf 9076680879959936892964) (lf 43432789794827)) (node (lf 3825541145) (lf 9372062969021915398174) (lf 3825541145) (lf 3825541145)) (node (lf 1761367) (lf 945832893064945676) (lf 1761367) (lf 1761367)) (node (lf 9445854497302006923448) (lf 115462277578826) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 102265185861787) (lf 918828887084392492) (lf 891810590002561074) (lf 102265185861787)) (node (lf 12819325103) (lf 9298086850338686091310) (lf 12819325103) (lf 12819325103)) (node (lf 122610245001371) (lf 909817295487451172) (lf 122610245001371) (lf 122610245001371)) (node (lf 2105585) (lf 7748380185467472363532) (lf 2105585) (lf 2105585))) (node (node (lf 95668787273862) (lf 1135024762163740707) (lf 9224444002425929318470) (lf 95668787273862)) (node (lf 117661570228358) (lf 9298122885732774887482) (lf 117661570228358) (lf 117661570228358)) (node (lf 1810641) (lf 1157552661139882058) (lf 1810641) (lf 1810641)) (node (lf 3522857) (lf 945847186716147726) (lf 3522857) (lf 3522857))) (node (node (lf 16174686381) (lf 8043555121041219354652) (lf 16174686381) (lf 16174686381)) (node (lf 114912858300615) (lf 9372063002007264231514) (lf 114912858300615) (lf 114912858300615)) (node (lf 132507192074417) (lf 16778215438) (lf 132507192074417) (lf 132507192074417)) (node (lf 3342675) (lf 9224119719063502241818) (lf 3342675) (lf 3342675))))) (node (node (node (node (lf 4630814725) (lf 3211625) (lf 7748524308352129875994) (lf 4630814725)) (node (lf 11363464596172608782372) (lf 8043744272225569259548) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 5436416017) (lf 17248337958) (lf 5436416017) (lf 5436416017)) (node (lf 68727329169461) (lf 127554355527716) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 14295670937) (lf 981863889644052496) (lf 9076599816266155704358) (lf 14295670937)) (node (lf 12685107379) (lf 9371864816135868874792) (lf 12685107379) (lf 12685107379)) (node (lf 16577650899) (lf 141299189956622) (lf 16577650899) (lf 16577650899)) (node (lf 68727732084829) (lf 16509747308) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 10551960982613844549646) (lf 1135002771931029550) (lf 7748524331441874059332) (lf 10551960982613844549646)) (node (lf 1548473) (lf 9298140896832749518900) (lf 1548473) (lf 1548473)) (node (lf 14832853205) (lf 1157552658723962918) (lf 14832853205) (lf 14832853205)) (node (lf 3326221) (lf 9224254819355742208012) (lf 3326221) (lf 3326221))) (node (node (lf 1044936280432255142) (lf 1144052852273938467) (lf 9076843034835289964626) (lf 1044936280432255142)) (node (lf 50032947060747) (lf 9372062992111659581512) (lf 50032947060747) (lf 50032947060747)) (node (lf 136904835670185) (lf 1157562558757945448) (lf 136904835670185) (lf 136904835670185)) (node (lf 3522871) (lf 1098986069003108366) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1155085) (lf 3482023) (lf 1125984577426128922) (lf 1155085)) (node (lf 1499191) (lf 8043600158137004769310) (lf 1499191) (lf 1499191)) (node (lf 1522266157712302146) (lf 2105452) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 69826975031351) (lf 137450094542886) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 14429708423) (lf 1134992876326117404) (lf 7748542329347709157414) (lf 14429708423)) (node (lf 4094074925) (lf 8043699245025388494892) (lf 4094074925) (lf 4094074925)) (node (lf 14564384981) (lf 141303619682318) (lf 14564384981) (lf 14564384981)) (node (lf 69827243728991) (lf 1044912086343335948) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 319523) (lf 981886979388497978) (lf 9076743947946906239044) (lf 319523)) (node (lf 46734412161093) (lf 9298086854736732602422) (lf 46734412161093) (lf 46734412161093)) (node (lf 8523604055) (lf 1157555958064201778) (lf 8523604055) (lf 8523604055)) (node (lf 3195163) (lf 9224470992137856385036) (lf 3195163) (lf 3195163))) (node (node (lf 12684992653) (lf 9372026932528314974224) (lf 12684992653) (lf 12684992653)) (node (lf 59928820162573) (lf 9298122896727891165262) (lf 59928820162573) (lf 59928820162573)) (node (lf 69826572574767) (lf 9395355660) (lf 69826572574767) (lf 69826572574767)) (node (lf 3162439) (lf 115455969345550) (lf 3162439) (lf 3162439)))) (node (node (node (lf 112711552966797) (lf 3162491) (lf 9224119724561060380708) (lf 112711552966797)) (node (lf 12819292327) (lf 9371864810638310735902) (lf 12819292327) (lf 12819292327)) (node (lf 14564368595) (lf 747674506507853836) (lf 14564368595) (lf 14564368595)) (node (lf 66528440393817) (lf 130855037943876) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 50029859676187) (lf 900812289283219496) (lf 9224443984833743274022) (lf 50029859676187)) (node (lf 1564735) (lf 9297996778346138517550) (lf 1564735) (lf 1564735)) (node (lf 50033349713947) (lf 141297579819034) (lf 50033349713947) (lf 50033349713947)) (node (lf 9445881521099734106302) (lf 6125057699778824273932) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 98967590576260) (lf 963883575726948419) (lf 9224281872839343685702) (lf 98967590576260)) (node (lf 47834058006599) (lf 8043699252721969889338) (lf 47834058006599) (lf 47834058006599)) (node (lf 778321) (lf 1157536168196784198) (lf 778321) (lf 778321)) (node (lf 3309861) (lf 909817289648668686) (lf 3309861) (lf 3309861))) (node (node (lf 7583703087) (lf 6715326497336932417564) (lf 7583703087) (lf 7583703087)) (node (lf 990906280989720716) (lf 8855419057754612645974) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 1974385) (lf 11006148622) (lf 1974385) (lf 1974385)) (node (lf 3342667) (lf 738675008532152346) (lf 3342667) (lf 3342667)))) (node (node (node (lf 9961593105863934074890) (lf 3441023) (lf 9002920925262728740900) (lf 9961593105863934074890)) (node (lf 12416639145) (lf 8855220874082240544808) (lf 12416639145) (lf 12416639145)) (node (lf 65427317907539) (lf 1044923633632083980) (lf 65427317907539) (lf 65427317907539)) (node (lf 69827377979451) (lf 134153975529546) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 119859250970779) (lf 981879282807103532) (lf 9224263847445717893170) (lf 119859250970779)) (node (lf 12819292319) (lf 8855419035764380090414) (lf 12819292319) (lf 12819292319)) (node (lf 138003407790235) (lf 1157540563961659428) (lf 138003407790235) (lf 138003407790235)) (node (lf 3219847) (lf 9076545758776975998988) (lf 3219847) (lf 3219847))) (node (node (lf 26940786663461) (lf 1080983764853276707) (lf 945866979670638666) (lf 26940786663461)) (node (lf 99135754527527676485877828) (lf 9298140900131284402234) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 2105561) (lf 1157559258209747018) (lf 2105561) (lf 2105561)) (node (lf 3408175) (lf 1107976775717404686) (lf 3408175) (lf 3408175))) (node (node (lf 1466419) (lf 6862999529118679597084) (lf 1466419) (lf 1466419)) (node (lf 131405532717255) (lf 9372081032898448162936) (lf 131405532717255) (lf 131405532717255)) (node (lf 1153054011328954544) (lf 107762474844186) (lf 1153054011328954544) (lf 1153054011328954544)) (node (lf 3359067) (lf 8560090975604278968346) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1351813) (lf 3244397) (lf 9224263834251578359834) (lf 1351813)) (node (lf 134702591025331) (lf 9371927859933582409756) (lf 134702591025331) (lf 134702591025331)) (node (lf 16174948559) (lf 13154656324) (lf 16174948559) (lf 16174948559)) (node (lf 1675407238955171892) (lf 135250937036836) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 98966516727940) (lf 1143993478645309456) (lf 7748515307749944885286) (lf 98966516727940)) (node (lf 12819325107) (lf 8043744278822639026216) (lf 12819325107) (lf 12819325107)) (node (lf 9076798002144061571270) (lf 141300532297742) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 68727329366109) (lf 137454926381166) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14966841503) (lf 981883680853491747) (lf 9076689904751377694788) (lf 14966841503)) (node (lf 1515697) (lf 9372062981116543303732) (lf 1515697) (lf 1515697)) (node (lf 14832804045) (lf 1071947978161569825) (lf 14832804045) (lf 14832804045)) (node (lf 3326223) (lf 9002902897670079692812) (lf 3326223) (lf 3326223))) (node (node (lf 1425580) (lf 8043483056850111528976) (lf 9076897078030818508882) (lf 1425580)) (node (lf 12175256454401242972170) (lf 9371909871923351961676) (lf 12175256454401242972170) (lf 12175256454401242972170)) (node (lf 136355079848104) (lf 135250735710316) (lf 136355079848104) (lf 136355079848104)) (node (lf 3408193) (lf 945864778902454286) (lf 3408193) (lf 3408193)))) (node (node (node (lf 42333143965709) (lf 3277173) (lf 9076897047244492931098) (lf 42333143965709)) (node (lf 11437260579666835947558) (lf 7527109338470707314718) (lf 11437260579666835947558) (lf 11437260579666835947558)) (node (lf 14698586323) (lf 16375881844) (lf 14698586323) (lf 14698586323)) (node (lf 1684415537855774774) (lf 115460666966066) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 117659959279768) (lf 783713201077731358) (lf 9076707902657212792870) (lf 117659959279768)) (node (lf 8389107757) (lf 9371873825534146887724) (lf 8389107757) (lf 8389107757)) (node (lf 14564368585) (lf 137449758998542) (lf 14564368585) (lf 14564368585)) (node (lf 69826975227999) (lf 1125976880843964428) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 10773132750418941878306) (lf 1117002666804314179) (lf 1071964470836559940) (lf 10773132750418941878306)) (node (lf 11953832472922519257092) (lf 9150548930943806783542) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 8523603999) (lf 1157533969039278148) (lf 8523603999) (lf 8523603999)) (node (lf 3326235) (lf 882790193923571726) (lf 3326235) (lf 3326235))) (node (node (lf 11142112670088899641358) (lf 8043483061248158040088) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 114912724082885) (lf 9298140911126400680014) (lf 114912724082885) (lf 114912724082885)) (node (lf 1648386740367253550) (lf 97865930522636) (lf 1648386740367253550) (lf 1648386740367253550)) (node (lf 3293511) (lf 1126015363751493646) (lf 3293511) (lf 3293511)))) (node (node (node (lf 918828892453707908) (lf 3244411) (lf 8560090981101837107236) (lf 918828892453707908)) (node (lf 1515577) (lf 8043744273325080887326) (lf 1515577) (lf 1515577)) (node (lf 16443416787) (lf 801729253753634828) (lf 16443416787) (lf 16443416787)) (node (lf 113643749955257345633878072) (lf 111063962566726) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 50031738707979) (lf 981877083783626787) (lf 7748515314347014651954) (lf 50031738707979)) (node (lf 8523341883) (lf 9150485876150976970798) (lf 8523341883) (lf 8523341883)) (node (lf 104576584825608357357895706) (lf 1157560354500165658) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2105473) (lf 7453223273088327909388) (lf 2105473) (lf 2105473))) (node (node (lf 1324083581899038754) (lf 1117005965339246659) (lf 9076743949046417866822) (lf 1324083581899038754)) (node (lf 1468220762355195970) (lf 7896134307331279798330) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 729121) (lf 141300532609094) (lf 729121) (lf 729121)) (node (lf 3227943) (lf 1071946878649925646) (lf 3227943) (lf 3227943))) (node (node (lf 7583703081) (lf 7822131141761518780444) (lf 7583703081) (lf 7583703081)) (node (lf 52232104534087) (lf 9150666042126304673878) (lf 52232104534087) (lf 52232104534087)) (node (lf 62129856913489) (lf 13288128526) (lf 62129856913489) (lf 62129856913489)) (node (lf 3359055) (lf 7231871359099246788634) (lf 3359055) (lf 3359055)))) (node (node (node (lf 82209907429036952849072140) (lf 711647908310794256) (lf 9002956954059747770404) (lf 82209907429036952849072140)) (node (lf 12416622745) (lf 9150404808059149271080) (lf 12416622745) (lf 12416622745)) (node (lf 12617996333166656897094) (lf 1071945231396356108) (lf 12617996333166656897094) (lf 12617996333166656897094)) (node (lf 1702429936701104186) (lf 14093746258) (lf 1702429936701104186) (lf 1702429936701104186))) (node (node (lf 85837127663781805736280076) (lf 1135001672419401772) (lf 9076707909254282559538) (lf 85837127663781805736280076)) (node (lf 17114325151) (lf 9372062977818008420398) (lf 17114325151) (lf 17114325151)) (node (lf 9224371956933029609626) (lf 1157560355171254308) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3285391) (lf 7748434228663000907788) (lf 3285391) (lf 3285391))) (node (node (lf 10920940896786848227366) (lf 1135026961187029027) (lf 9224317903835385970762) (lf 10920940896786848227366)) (node (lf 119310502125765) (lf 9298276008120105762874) (lf 119310502125765) (lf 119310502125765)) (node (lf 9445732885817342951584) (lf 1157562556744679498) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3162419) (lf 909824986230177806) (lf 3162419) (lf 3162419))) (node (node (lf 1378133375302656034) (lf 9371765730346996776988) (lf 1378133375302656034) (lf 1378133375302656034)) (node (lf 999913480378728646) (lf 141301337702433) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 2007219) (lf 127553684439066) (lf 2007219) (lf 2007219)) (node (lf 3408225) (lf 9076599809669085937690) (lf 3408225) (lf 3408225)))))))
set_option maxRecDepth 524288 in
private def p35331 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1dca94fc2d9253d4abe097852700ae0432956c7ff255721a43f848058e1e20142b047dd900e1f72954c2610c6e0c2c93c92a78f3a21c64398870a54b0e8c27d52a3a106135c83d529f855e09840fc830b253e085a950c8690f154a7e3c588690f3d4a7601481728e73210c39c529b8ada0e4294cc1c903454a5e2cb8670a52b0bb40d14d019a02340c1955293820208643a1884f0f194a460a3928f859608d2946c2cb03d60caa945c34507214a2629286b0a50f08ac0c28154a50b089404f528387c6445a38cc71910ba1f3a900d2010eb94a0659c87e8a4ff1fec431471b8e361eea93ed1b10f9d1c6e421871aa4f70a9c0d146c98dc214ec36452798dc21b2293bc8690e8149d637385e9061620d441b87a2906321a441852738fd249c6421885ea4df0e041b3526d836a016223ec56108fa1ff43f9c8730fe51f7e41788730fbd207642c881ca4d708cc0ab5269a436057a57ec80d0b012b9637786eb0dd22c0457e85a315c9499e26c924aa4cb0c9c18e8023151300740dc4a878af60ca4193804f010d2a0e37786ed15122a0c2c28a868def182437b5255a4aa0d723dfc7fb0f7d47768ee83a08df31be40055263846e030a3add1ed0eb549861ec91d6a49b1bbc376924ca4bf002c380c7030e011c1e3838764a4bb1d941b087070f811bde30086f6a4b70ccc924525990ba1c62928c4950df7009c06146f78dee1bbc37486fb0b99493e1059207888a029a8fec32f07c6475a3e8c13723fa058a37dcc1d02b20c54191825d0dee04dc37786eb0dd20f649278691051217ec30385cf0376066c90391f71b12337c6b28cbd1b5e0ccc1fb80311af6135c1d087d10df61be43c1800b03fe47a4008820b02ae33fa8fbc137047a47dc8f95207988a08f48f9920724a1495e19781370dde1bb42cc859b06e205d41ae815f24ab1efc3fd8762a49f0f6460e86f7249e13c41fb83a3184a311419781370dde1bb4374823d0b9e06ec0b187630e061efc1b0835d08f20dc42cc8d8106ea351c929c021069d494619781370dde1bb43ae87b902c20d841ae817508f20dc45a385a11b01493e2b885690c0e13ea5a3c6ef0dda16242c58b46a4970ccc925524d8b12162c5ef524b88f249261b0843924331ee4900c85d0fcd2ce642187d08def04dc37586e924321a442fd86010c0e182437b8b391a7234ec6988d290666113c9008580a48f00b4922c343244f1eac37986f18de2002a900c3331016204437986ff0f561fac21b8435248211bc23c83a91a560eb4013833d06e20db259cc5710aee11b418e8289026e0ca459c83332402489c2c088110dfe1e140ff91e9041633fc8fd801f021a490e0da8156a44f0ccc9015201826e36bc11e9242967304dc6a38d89065a4802494c01702891bde1448b39062a0564191825d026e1bbc37492271a62362411e91f30f021e1437b86ff0eba20442c08929125e16dc0b15227866604dc9139244a3e704dc8f9524585122ce492281370af615a4923823d19be49246bd83ab0042003c0138402a4930ccc01a84d7086e11140108353075a4742923c3330dda1ba469d9247248210e431a863717dd491e199813707560f642c0880d0dee1ee441192470c6e170c0de8c96a48f0ccc21a844500420d440078371004e0d64695524586660a2459c813723ca160440686f70eba482464b52438666479469c52419a5e135c663523fa3ca34ea905c57b0ad2100259cc159062a0c8c12e81371a6e36146d38da9047a08043c087870dee1c0c42087ed1672482c6c283331b521bbc37686eb0aee15a431e84350caa18446c78b410b320e0424f520b8ad20ca418a846f08f23584013920a967336141998da70dda1ba42bb857108da353c2278435167218c459d47598e0e1d6291ec333089e48a291dc01d078a0d4a91cc333086d48de8e487e4a46b10e43f586ff246720441998580a38f002c8e38144966716ec2db8b32a41304dc904523188f2483a917c3330c2618440ff920d086d48b63fd87eca44f489c2c0522b8666185c914c581086e489e408922590521faa911c01f02ad48663479218a4431bbc37686e9169a2d1c2da8b34a43f0e042cc521d82ba486e2c0875d10ba203290cc159242f0c9c18a9215839e068a909c021001d484637f91f0a41f0ccc21c8201241b1fb43fd8786a41704840615209837a058a903c85d0f0148160bc8160a40704dc900c23d23cb16048f28200a3ff007400751fd8eba1bdc3c08200a3f7007c05351f9803e003a8fbc16323eb46c43c051f3847a08028f8c8110b0147be3bf91ed90b21d3a8f5d1e923ca16028f4c21503fd1c4e42c8712a3a30cc48e851e7a3661f428f2c81123c720a43c251e180320c9c18e91df803e06e28eec00b0fa2210c37c51db8c6e2bfa8ecc6351795475e8dd83a0a3ab1fec3ea4cf199e205e46b751d399d605e46a551d1a3760e7a8e7ccfd02f236428ddd1bb0fa147368df87cea3971f348e4c8590f552be6198858095ef0cc437786e915ee2be42da83a0a38f1d3c42c86f0a38b04dc2c051c38b020d848e0c80d237f21743dc51bd99b235cc26b8d84a3771bec8dcc80f0b0146de5e085b7177546d62d385a917d146ce421880ea36321743ae51af8dde1ba40e585cea35b00d41f083a0a35704dc0b141fb827207ea8d4c13903f910ce1998432a34f10540ef85890bd1) (ReplayFast.packedGroup 6 0xc9c1918391032e0d4c2358d9d0bb246bc6d347e58052065a3d5c0610dd21bbc5d486eb175e2aec2d28d9d029708cc91140618dd21bb45d686ef17521bcc2c38a970f5626c43758baf0c2618445848b9d028e052c55d806113fd1eae2bd8329064e022a379c6ed0dd22eb43758baf0dde2ea43798b090fd61f940a387ab1576284c2d28d9d013a18445ce47e58fca202e37686ef0b351fae37486f304662c223d5c6e90de62c243758baf0dde2ea42bd8329064e051c0a58abb011601844d841878dde1bb40c3859a8de71f9437686e9175a1bac5d786ef06460c5430986f31b3a17fc69a85f90b3636840c386ff965a3472379c6ed0dd21f944a789510dde2ea42bd8329064e0c8c18a8b050bfe17e42fe859b0b32061c045825d1362044c09581e10b020dc410586eb0dda18b422286e90dde2ea45d785a515760aec4a88bad0aee15a440588110de61bfc3d587eb067a2acc0fc8b5d03362b9496c8b9f086a127c1c08d469567111469d8ab31a612cb612e8b2b847a044a582c6ed0dd22eb43759311175d1f9637486eb175e36344a789510dda2eb43f28d910c261a543088d970c0e18243008d811a66364c90887850fd607f4559c63508692a0640585808fcb183c37486eb175e363463c813b12a21bb45d685fb0bfa365c119869d161218b4235844504da360436f8d4b002a0d0c10c87ab0f161bcc38487e5109610d4253865e947716048f3839c93ff027450949c58e1a20d2030c0f9034a169401e806118f926ae6128c2106ea30ba3e3c8370f8d213600d800e9067008c0cc476f864e0c8c0cb41138dd21bbc5a49309165610543768b4d0b0a1bac5a7876f1566169436f81db0bd620cc385872f022627141398129096203123b7c6e90ede2cb437486ef16921bac9838b4e8edf1ba43768b4d02262714139812926122cac25886ef16921dbc02789ab03c24c2c982476f8dd21bb45a686eb169e21343098b050226271413986ef16924c245958585096210542bd8571064e0c741eb81b9066a04ec0a3837b15021f2c0ef81810e221dba426c6e90dda2d3408989c504e64bfc3778b4926122cac2c284b1082a1bac5a786df0af615c46ce865f0b462144596870d0f8e0dec426833507ad044e51d86e90dde2d243768b4d26122cac2c284b10dd62d3c36f8327063a4c7c98d809701222c144ff82bb04da197c089884b03721c2409d92cea63728ec37486ed169a1bac98d8b4ea63f4bfc51d86e90dde2d243768b4d0dd62d3c55985a51b3a4c6e309931ea5ff1bbc37693090b324c6a426c0370dd21bbc5a486ed169a4c2459585850962105436f82730cbe2134385811302521c8c4ff804b135607840414113806e1ba43778b490dda2d349848b2b0b0a12c43758b4f0dbe4bfc08985a31356013c596531b8c1e28ec37486ef16921bb45a693091656161425886eb169e15ec2b88d8d0b4a168c5598b2d26360f5c01b804f00ae26ac4ff811304e609b44e2931f812e2c1298dc46b14774c2451d8b3b80420d4251dc6e916764c2498e85710af61ba43758b4f0dde2d249848b2b26362cb41eb80370dda2d342c28327064636342d28ab3009e015c4d589ff147609c41368a81257e2c1298ec6ef0dda166298dc5a3066e353298cc02106a54c5e00c9315804e003a989c019001d044e37586e9169e0b0428a86ef169210640f0812b0dda2d3436f8329022528ee37586e9169e0b0428a86ef169210640f0812b0dda2d3436f83290c2212b4089c65f10962134384870b0e821c8c40080ff00fe1584069811325ae28ea984c6e90dda2d343778b490dd62d3c2bd8577064e0c8c98485830b0e2a0461b8391033216942d18ab3165a051c1a28b050c5a4c463098c40a61f020c985c7230e161cbc06453098dd21bbc5a486eb169e15ec2b88c370b4a168c5598b2d261e4c2c98483d7006e013c02b89ab13fe04ac0f0851505824c1439087090e820402987c6e90dde2d243758b4f0b4a2acc3768b4d064609c4139826d1502271458292db01264c36012800ea6171ba43768b4d167612b43758b4f0c221bbc5a48c370b462cb42d28ab30dbe0c9c18e865f109a1c2c3918c2f150e31044d581e10c5a4c140dc81470b354c1601b804f135604ac98247b7a3921eda984c6e90dde2d243758b4f068a2cb4983c5a3186d4c1620c8082a607136c6b6530183c210642f552ff8582145432f86a710964bf64348866a5f71d5c97cc7fb0f651cd63888734a5ef051c0c852f58a2a0402979cd5119fa4bc600b833f25df16043d592ed90b2202a975d1f903714ba618e83150dee0aaa973c33100660e72972cd6707c236aa971c43900161fac41486fca5c3486c0b152df892a0dba96ec02706dd4b6e0f58147031d4b6625386e504ce0b8431a830b0cba4ad43d052c988464b2295dc5690dd24aea96bc3150ad2048296ac2d103414ab62b092ad08a54b462b092d10d894b4e2b0927925a321c43fe52cf8f160862966d2c109f54b261a2838ca57b10742a192c9257a15fc1d184bf06a517de37784290bed318e6318c6506554b2e37785f6a593145c28c8352a58f0e8c1ff52c58f3e0c2a961c5d90b814af620e92bd0afd4b06221860709fd4a9e953830aa57f051c0cc52bd86fe0ffa95dc5cf08054ae60f2819ca56f1c4440452b58e162132959c5610e8221a43ff52b190d2)) (q (ReplayFast.packedGroup 6 0x145404b43bb830e1ba4377857b064e0ca4026808b136e01f438487d90e821bac5fa82c10a2a049c2b885690e5a0cd41a2804b007e104c07f8c5d0776034c37b8393191213fc4d5472d8dd21bbc2bd83270652013404589b700fa1c243a086eb17ea0b0428a8571012e00fc080c3d70e41025e093810080fb1ba437781270dda2fcc396807d139a12d413980c480fb013437486ef0af60ca4193807d0127022c4db407d8dd21bb43778bf3012e2f8425387ff0e8e1bac5fa8515024e013436f80930606099c08980ab14d614e42b0811700fa3012049c84b0dd21bbc4a78b1d0dda2fcc04b8be1094e1b7c59680930cb618d408980af815e003a04bc6e90dde253c58e884b0f3e1bac5fa82c1024e01343768bf30dbe15ec1948327015a02cc535811304ce0b8c1858b2d012e022c5ea89b7095a07740ec865f155a2b2c2c18ae4929f1e7c3a3872d0dd61ba43778bf50582049c02686ed17e61b7c2bd8329064e09b44a789cd173a15542538be1015a02cc535811305c60c2c04389b717321bbc374830500f6045c0568a6a973b1ba437686ef17e609b43758bf50c261b7c425865f173a2e625d4c46b07ad2e762c186e90dda1bbc5f9820b01f201342bd8329064e0c8c04589b7007e1c845ce8a13032e06645cfc02523f12e762bd8577072200841a280a697330134602494f84da049c4a74b9399aa195466f476b906e1daa5c1c019036a054a5aec6eb0dd21bbc5fa85150a1e288c04e8bd48e5f213c3974b498f420c2a026c019009a003a385c6ef0dd2173a2adc5cd039d013637486ed0dde2fcc5a489cd04e612d401b86eb17ea1c2c2ad85150a26288c0258057009a2b2c4db81d9169f04a498747238e5e213c3914b4d97aa027458e49ab89b62faa385c6e90dda1bbc5f98b49139a09cc25a8129006e1bac5fa86df0af615dc2b48329004e0314396872f0e121c2c3a087d910021ca4511810325ae29ac5a685610a6614f45f58bc707fe0e8c1c9804b07760cd41c68b930b3226aa5a6c6e90dde15ec1938329011226dc2bb8569081a105c2098bc71726012c1ff83c507192d2637486ef0dda2fcc98980af0162044c3288be10c6a3112596c6eb0dd21bbc5fa86ed17e618443098bd5012e2c723cbc7110f2d1e3e439878e96134acc07f4733900e1cca582c3751aa611e46a34a939ab635bc1f08d8e8e530b04080470f8e1e04a43944a138dde1ba4549858514252a4e37786e915262e4a572c32706464afa567c7450ff91c96397884f10011c36386872495770f845e5474590e61d12420c85d108127fe14991e4936304d409c8ce68dfb1bf400547038ee61c0a3c6cd5f1b0611e46d047039362012c37786ed06460c544ff859b0b3205d41b885ff15761c0c2fc8d530f1a061c12e8b2b1a111e363c68d4c8e0726c40258703046630dc3c6d313064e0c740dc878d13911ece00c81b88e0705d44d886ed0dd618b42228c37065a04e402586ef0dd61ba41dc8ae5002e0d043d987030eae2b3c0a04ae5a62647e462a4abb8bfe26c40258d351a520ee455d8c61109a339a55dc1351362012c37786eb0dd20cb400b8abb088a0d043d987030eae05042ff8d35159f169c2d48bf495771bb4375862d045234d41dc931318c11bfe69a8da106460c5437f49ff936227fc0254ab38126003a509c58b155927fe193832313fe47e40cc49ff8af615dc1c886ed0dd61ba43d58c370b462fdc3f5c7eb173126c6025857b0aee0c9c191877313fe284c1c889b10052065c98387aa93631dcc50989ff00960c9c19189b1004a065a54bcd53076235ea4d8c57b0aee0e4437487ab1362168c4d58d8d1527161c5494a578dda1bac048808f0c59284e3b9857b0aee4c74013838c93ff009c37586e90af615dc1c6931d13562e624e4c6eb0dd21bbc5fa857b06520c9c18e808b037226e456780410b4e31f23c6c6ef0dd21e324d8c6ef0dda15dc2bd838d0b421ba44d58b969063166c1c847eb8b0a30ba3d5c6ef0dda16843748bf3155a2e4c2c58c2e8f1b168c2d48aca8f171bbc376857b0aee0e342cc477388d64c623a1c2ab03451ca639980c480c3096c328404b80c2012c1918729064e4c340c7406190160182390c04b0dde1ba45d486eb175e0c7419387208e53012c37486eb175e1bbc5d48327063a0064390c1b91576169461b42198e221ca2030c6ed0dd22eb43778ba900c22a5c2c38c2e80c3012c19383230331012e030801b009608640a9435986b21bce8e08580843306d403041ad83b6169415f81ad0bd620c43b9404b80c2006c37486ed175a1bac5d7804b0c2618445848b9d028e027402f404b80c2006c01b813b0dda1ba45d686eb175e08644d8804b1426017c28a82c1028e2c2413682bb824e4a4a025c06100361ba43758baf0dde2ea40258abb0b4a49ac6ce42198dd21bac5d786ef175208640a38abb0b4a08cc6ce42198dde1ba45d4841903c204ac030803702761bb45d686eb175e1b7c58482bb04da1bcc4e482190f161e34384870b0e421e7c3a1807f06161eac97a8a128f571bb437586e90652040c04892d70c5a295c0888cdc8de71bb43748bad096a09b43758baf057604ac09d82190f161c2439680c480c31bb43748bad0dde2ea43798587152e01843d581490dda1ba45d686ef1752161c54b85850fd62e0a4a7c4b501911fae2c1857b0aee) (ReplayFast.packedGroup 6 0x21743dc8b8d865e0d72546caa1171a161c546525d828a1d3e2c092ed0e9d486e35a8d211a6e36146b98137047a486a92accab0bb232ba669d2552606334a92ac4d909aa33425a2cb7919812b4e5698acf168948c637686e90d6a18d45f74b458dd6044c56986771689486e08986ed0dd613545a28b430cee18c490752118dde1bac0268be90cee2dca5e2c6ef0dd6013433a8bc48f7747043dd51e78046054a8edc6950b021a04938880ea38b17646af415b942629ec2db815b154a345426c8cc497630cbc92e91aa96e31bac3748bb7177219d45d84b6f865e49548d54b2d8dd61ba45968acf16e219d45b751c1908620928dbc4d7176135be01083d695d31bbc3748da91af636241f084d515d1342668492e51afd352e68a9267198934266da8d8b19c235fc673c4d7249503f62bd857101f9332e1ec91c299130d843dc8c6190ba20348e24ae9a36e2ba2596c6eb0dd22cb45b449ff9a5635641998d6713fe333262ecd590666359c66684d92469315609c91e4985f48d46c24c21851247925fac137065e470a5c7c3d907552a9637786ed171e2f9c2c58aa494ef1bbc3768a7697e70cbc5ea4beb85263352380c00b0e021d8a5aac58716a92f8609c89fe96830c54191825d0dd636ac6908da91a6e361409b823d08f2044c5a0867717b719d49074bd5826e4b82595c315064609746b08d671aca343c5958d2a979b1604005870110252f1e11e8baf85261f425d6cb650ca12ea6197813724692e663778b98973b2f2c5768ae78b6e2f0a568c6ef0dd22b445734b998fa22ccc0894b978cee2d2a5c8c1bb0fa12cbe597863317692cf637786ed17be18cc59e4aa18dde2a825c5c25101852d4e319920e960334cc6ad8d9300fa48c46c04ab194261bbc3768aab0cee2a0c5bd858b16a52aae37786ed0dd62c020adc6ef0dd6056c2db8aab0cea2a92550caa1249a2e2a509c6ed0dd201345098ab10b122e5a56fc68324e610e256ec5870b122b7a53bcafb14ee162c56e4b79862a0c8c12e8cb3192632f464b8b2b8d6a2caa5b2c23723c92c763dc8b1c96c7003c0088b29865e0d8400587b910ba1bd2593c479246929ee37786ed14f62d1c593858716512a76622823d183929f668b807d0fa234ca53dc6ef0dda29f453f858514f52a6e90d816095172a6c54e858515152ac637686e914262ac257ac6b50b85253e37686e9129d2b6e37786ed15da2bac2c28ada95a32ee42db8bb2929f253c57a86330c622b4257ac6e90dda253c089863515e9208e42e882296bb0c8c18a825d00fa044a5adc58515452d5e11e8d30969b36bc2fe8d88965b2f6c33b8bdc964b20542c04b1d88de0d82580cbf11556162c5c84af98af615dc1c74af39a3a368411e8d3495a71bac0898b210cea2c92567c67b0cf212b2565ca6b178219dc5df4aad9b320f846af4a6b8dd61ba45b08b650cea2d8a533c6eb00962d6c33a8b5694af0ec46654a4f956a19dc5634a238b7616e40264a1f901e2be2507c13724d127ae034806b146127364b18580939308948fd49b997462e842d28ab6936f16048e0835c8193049c13780c88bd71b9c0ef85890bd526ae0f68086929f2b4c8ed8af290cf10b40fa808890970b5435747f188364b1a3f5c4230a3215fa2f4c6e70bd11eae37582810c5219b2352c2c10d491e7e2b1856707a51d3625c8549083a15fa3a3c337081e0ef23a0c561159e045a062c4a901891cb600f81548e4f015c1e947258ac21c9406247218dde1bb490f4711a626321a2adc271030112b62ad84ad0042007c2bd86eb0dd215c41eb89c9175d1c261e2805a895b12b4989455b801e12b62ad84ad2639156e37486eb009a1bb45fb87eb095b1bbc2bd84ad07b20d9495d816783761bbc376857b0aee0e3c2cd8167184a495c60b44ad8dd21bac30889b90dde0c9c18a8bcd095a00942ad86eb0dd22f343778b010ba601ac6594703900e1c9a308c3290af60c9c04444ad8dd61ba40268327062a16cc2dc8b01004a073a229c1e1083201fa080c703242604021ddc495017904062bd857107ad03f61a483d68133176468e408b8116287c50780dd13d5022e0458a4f01ae2de2049c7110e99022e06d80d514cd01f668b8d93047a34ca026c0fd012601342b886eb0dda15ec03e8ba90c5901f637486ef00fa288c04c93150dde1ba4026857100fa288c04e8bd516ba02643768bf314ae273413984b50126022c36f857b0aee0f5c19a845306a21fc41c787090b06212c32f40998dda1bac04c809b0c5903f60458c408127022c3818c4081171ba4377807d14461bac5fa86ed17e618443098b4c80fb01f438487410e5a1ba4377804d063a0c9c04581b9159615ec194803d0125022e03e87090e821bac37486ef17ea1454093804d0dda2fcc2bd8329064e022c4db80fd0c262c74394803d1596051c3d5804d0dd21bbc2bd83270652022c4db86eb17ea1454093807d0e121d04394803f0e4204045ea857707764a2a07ec6ef0dd201f4384810117aa219c3a086eb17ea0b0428a86df0d4619cc37486ef0af60c9c194804d011626dc3758bf50582145409385710ad21ca407e803f01a61c841eb846b08ba13f46c384d917d5040637486ef0af60c9c194804d011626dc3f887410dd62fd428a81270dda2fcc2b88611095a1ca4229803f066a0402396c6e90dde1bac5fa82c1012f))) (q (q (ReplayFast.packedGroup 6 0x2c7240acc2502c61ba437785cd07b2173c0dd91d918c21d9637686e90f721d741b093072355059e154869082c746bc60b81670af61ba437785cd0ad2173c1ff81bb07b246bc1918315026e26dc12e89ff0eca495c0b147658af61ba437785cd0ad2173c1ff816713fe46bc18a8323136e097409b81bb1392058e6b28d671a5608f40b187650f36205451284f315a60a243e84a25826e4b824e4c57b0dd21bbc2e685690b9e0ffc0b389ff139213cc2fe91af062a0c8c4db825d03760f645128d3d1b6a365c6d8823d0caa2dbc5a38a38944b46bc5ea8c45062a0c8c12e86ed0dd628940898631168619d45a54a398dda0c9c191819714fd2896579823d0c6e4b6469c49ff8dd61ba41548bb70d2127f623c8b5693931bbc2bb8569093e1ba42e685cf065e46bc18a8323136e097409b81bb07b22f545478581101a21743dc875d06ba057c1b8817514f631124dbc6e90dde173c09b81bb0dda26dc2cd81750c16476493449b78dd21bbc2e78167054a068409b81bb235e182c8ec89b714a6356c6b285770ad2127c193832304122be497b8a7a936f1ba437785cf0376182c8ec813714a61ba437785cd02ce0a940d083d90c16082457c89fd23b204dc4e48a8f160a26da4fec56924ca0d441a787f1013a03d24e4c6e90dde17341ec860b23b232220b3c6e90dde17342b485cf03760f648d786ed0dd615c418e8315139227f40b386030bf228946828cc51a2a348c09c86010556349c27e89fe944b1bb437585710ad204dc37b92e909fa495c6b38d2b199a358c6ac89ff852613645ba922f16ed059e4fe89c90dd21bbc2e785cd07b246bc37689ff1926343c6828cc5065e04e4018859906e20d743dc885d0dea002c0088167001d27fe4fe89c90dd21bbc2e781bb0b9a0f6492b86f7144927f64e491af13fa27fc30086031a0a04e468a8cc50dda1bac2b88569063a0c541558d2709fa0a4c26c8b7516ee48bc2fc8d2293ff27244fe86030dda1ba409b86f71472317498389fe94731bdc37486ef0b9e04dc4e489fd0c0647642bd85cd0ad20ffc0dd83d90dda17e451c846f0ca208dc0b18b6f0ec61d743fd885d0fda1d445378d971a662ebc66a4a6f86e24ba40d081a50ad215c437b84fd075204dc1ba8a6f25fe33ac6948d5123a629f610a813e94df49941a88445185a303c62684d9086d28e637486ef0b9a0f644fe860323b20d843dc885d0fce1bdc6168c0f238a31324fec9c90dd21bbc2e685690b9e0f648d786ed0dd615dc191831504ba27f46878d251a2e28e430385fb093e34545508d23249619542658bdf167e2f8c348819b158616945794a39998a341437686eb0dd20c7418a82ab1a4e0a4c9338d150bfa348c32a8b8116462dfc31b867516da11045ba49fd93921ba437785cf03761bdc4fe8a259aca359c6958bc7199927f662291af0dd21bbc2e781bb13921bdc53e857b0b9a15a41ff92e903420c54191825d06524b5c2bb8571064e0c745ea846f13fa04340da8d4b0322332a4fed2e90dee1bb43758a25022618c45918a39169627f433b80d519c1289697486ed0dd208f431b8635198e28945c080d514dd352e2b88569078a48ec1d4843f09f9332e1c58a7a94fb365c53e8d3297ab0cbc09b86e90dde332c2e649c98c16272238fc79b0e3d1c763fd871c939318142bd86e90dde17342b483ff0ae2182427e83a9235e2f5437786ed065215ec2bb8571064e0c8c18e931d071a4b241e2859b021a27240c74bd5a35e1ba437785cd07b2173c3048c450aee15a424f92b317aa352c6874bd5846e47640dd8bd4a5c347642c052b38af615dc1938323032e0e3c9598a7b94f6284a6a5cd4b1a4d476619783331ab1471626c843897d734940de8da894b7296c03389b2970f1bb43748b8723b2044a5c3c6310c6e2cd256ec46f01852a468e28d60935f2ac450986ed0dd626bc56e85870cee2a4253ecbeb14f92e169818bb0951b195431e4a53846e4b824d7ca5300d226ba545c6ef15162a342c5858717092a3637786ed178616245c34a7b94f62a32983c46f046e1942982c4f307554c0e3188b34a5ff15ec2b88aed836a0f5a575c32f06c218f43de884590522112494c135125121864148860812b003c04a80bc94f718dc53d4a758dde1bb453a8aed0b0e2baa967c6ed0dd22bc43188aec976f13dc37b4b5f8dde1bb437586e916be2ecc5dc8bb5176e2a642c386771b2d2cbe5978bb8a58f2d6c6d44bdb8af615dc1a3838a92ab1bb437586e9177225545da8bb715a236a469b8d851b5618cc5ed4bbb8ad215c427e8577093e1bbc37686e903764afc55e8cd3177a2eec5e086310b6e36a295fcad125fe36aa539c6ed14e52a2e37786ed15152d5618a8327039e15a42bd84030aee127c5958b4107d22b4256ec6ed16aa2a0a55ecd67258e36d2550caa11a492a9637786eb17662edc2d28abc951f356c6c984791b0129e63768a8e94ef4b3c95f8d6094e729dc56e8a790b0a29ca547caa5154e161454752ff8dd61ba42b8856917722edc5b8867709fa0a945af4aa19a1e11e468a4a8d8dda2a8454652f58b0e3632976c6b525b31a5425652cf87ca0fa46ab52c788f2362a926c5690af6100c6d58d611ae62d6c1f18b7096b7358423c8d8495431bb4550924d16b54afe1f18d72a567356c6cb8cd524ce3602949c02501854a2e09c8200a4d7) (ReplayFast.packedGroup 6 0xff452d8a1314ea00940078a871b261ad45584ad38d0649fc3ea4ab18dd21bb45e584ad06460c742fe801f046a36443098b10950f0cbc54386b51a7635ec65e813900662ab41d08bc50bb23682543c6ed0dd215ec2bb804d179616141c78b8894b71bb43748d171a4a344c35a83e1179619542fe8d22935f1dbc0ad81630af615a46908d8f1426296c20183ab0882056c0b18d210ede363c5098a5b0ce60c7418a8a250556068c0d085690af6100c1d38a87065204846598d3719b20a4c01280c3001e05945ed8a8315622a2c2c489ae944b058c2bd85691449296e0b1857b0ad20ff46598a771b52296c9864aad865e46ea52dcd370dda0c8c18e85fd1b4e007c32a8cfb046a08545864a138c161dbe3b78aad02c615ec2b48ad315ca2be4547802514b6068c20183a7001e2f6c62286b508f2284c653816507d22e1a52dcaad0ede2b9457c8025151e2b4c2bb8569093e19cc0b1857b063a0c541558403001e0eac1d3861117b603b40618c450dd21ad423c8a13194e05941f48a5b259d2be63b78ad30aee15a424f832f02c615ec57c8b2d0996100c58286e9009a2ee41f4925495f315dc2b4849f065e058c2bd828908060eac2658af9160b1ad46c48cbd16030fa49244af9865e1ba45dc83e915be329a572c15b1a4a1ad44a74ad38ede15dc2b4849f0ce615c427c8acb151e311435a8479009a17646c14acb8af6058c2b483fd14ea2dc2561c5710ad219cc27c8577093e2a8468983e116e11dbe55685770ad2127c339832f02b6058c6908d851a6e36a4963813915861dbc59684cb185d1dbe0b18d37027215ec2b4831d062a0a241558acb046e483c265876e9597058c2bd856908060eac0769292958704e46c286730dda1ba42b8856909f235cc59684d505122f645a98bdc957706e402a800e955b2ab4046867315760684012825102e22b941044abb82c615ec2b88569054a13f43b7408d8aee15a424f8673065215c427c802504a2030c06092d7054a03d4046800e955b15dc2b4849f02b6345c6928aa1155a19542ff8d22955b19cc37686eb0dd215c42b48be317ca19dc33a8b6d17b22a7615284fc9527044c6d586ef0dda15ec2b483fd1afe2ccc9728b8495230aa40d14a7f8dee342253ed1b1235529ee35a8c44936f058c65947658022003a0adc15902b618043b28d9714d6058c6d58d670af615dc1938315039e33040de83e9071e2b6a3b2c15b136e17e430191d9026e058c3b28d5b1ac616044078843103e29ac1d383ad1abe2a4434a85aa94e705e440a4a53a3f233b23b2c15902c60c9c18a921502b626dc529860323b204dc37686e9051229bc53583ab09961d941f48ca7192e47949838ba894df058c61d4a6b82c615ec2b48402936f29ac0ad89b70c02359a4dbc16302b2485c535815b14a6180c8ec813702c61bb4374828925d20aa46bf8d3d25ca26da535ca6b1aae056c3018d5909aa356c0b185710ad219cc27c8a6f15224842537ca6b1aae056c3018d5909aa476409b82891abe476c2fc8d6294d7294c0ad860314de29cc2b885690ce613e42bd816307fa29d44feca6b159e27f2539c60302c647645398a7594ee0f846514a7385121d9609b86ed0dd21604406885d0f721d941b081bd08de2eb464b4a6f82b6294c30181631b0a35cc26a85710ad219cc27c857b07fa29bc53989fc94df180c0b18d851ae6135469b85710ad219cc27c857b07fa04dc1448a6f14e729dc6594a6f8dda1bac5df8bbd245e17e46d34a538c0a056a51cc6951b2127f637586e91595253e0268b5d0bb21bfa0adc15b129e058c2bd856913fa2896201930493fb056418a832302b6182c12e85fd0c0e058c376857b0ad20ff44fe8d7f1a7a36d46cb8db125ca08f432a8b3493fb15ec0b1856907fa05640ad86070c162cac18a832304ba17f437686eb144a363c6d48da712aa27f432a8b97022528966228159062a0c8c12e86ed0dd21ad45ae8113047a34e46978655157527f60b181590c0e182c595832f1a6e480c6d4494f929e4ba40ac81630dee2cac0d181bb065e04dc2c0880d10ba1d7454e91aa92ab34dc11e8da8929f182c0ad478d9ac235946ad8d6715221ad4026415b82b2058c18a8327242a05640b18327062a056c0e7815902c64ba415485770ad2127c5958b41051204dc3c6894f0756132c580895507d22d124aac159165615dc2b4849f1682253c1918327168a06f40cb8a74929f1bbc2bd92ba8f1b05642bb8569093e2cac5a08315064609742bd83fd0f1a34f46da823d17311e362b8856909f205645a0831506460974574921b129e044c51189fd12a9056e0b186ed0dd215c42b48609054a17fc27e815b1ac235946ad8d67199a35646b186b50caa13645f7415b8ad215c430482a509fa058c2bd815b0edf100c1d5415b82b618241528205040e17fc14491d902c6056409b8d091472334c0dd876f02a21604406880f10ba210c3ae885f02be1a0467891cf0d2a1e345568bf482b715a42b88609054a13f410385ff23b2058c0ac819b144a21743dc8a3907560f641ae83610ede0dc49638a8f157a056c5394a398ad215c427e8577093e058c376857b07fa34246698ae9129e2eec5498a2316b6369c32a8bd8944b20345124815827229f21a3c3470719058e0b18603102a46bc60b49c9a37e1e024dbd1e50b0208dc406865110ba)) (q (ReplayFast.packedGroup 6 0x202c37786ed0aee0c9c1918599031e4b248fd416980c2058c0b48dab1a4e330453a885e82d3058c18a8327039e15c42b484f90af60ff4046860523b2018437786ed0dd215dc1918169034629d414485f9033e16642cd8371031e0e340da8149144a0f4c1a9844506ba1ee442e87810fce0804328846f086a345442f8ca6840304e411b820082d334846c28d73026e13540b4843788de48d20b4c1370dde1bb43748651046e166c0ba8a9a811b058c2bd8569080610dc046816908e70e9c03086ef0dda0d1e012834682d301840c389b10ad215ec0b184030aee127c3f68a7508e636d455e8d7f19821dbc568803302d22d8a239c1630fda29d42b8856909f201840c389b10af6100c2bb849f23b2160c56589fd0f1a0a24012800f0c2226dc11b923f0dd21b7c2bd85710d6a11e423d8473095a01345e089b317fe133420c8561100620dc41a93010b4a168c55f804b24ca0f324dbc76f188902360308437030e15a42bd8163080615c4193831d011a0e9c1d584fd054a2aec0d0408d8ad215ec0b184030aee127c3f6808d14ea36d4128876e8fdb15c42b484f90aee127c3f68da8886f15a40b18577093e018421b8b41168a2d541f48aa110bf06f492b443782c60c5419381cf0ad215ec2018571086e203e1d58a9d034510de0b18315064e073c2b4857b080615dc24f84371b562af453a8ad0886f15c42b484f902c60c5419381cf0af6100c2bb849f086e2ba43f6d24d136d0d1e00785990af615dc1a347d59a4e34f46da823d152510de2b4857b02c60ff48ec8ac3026e10dc2c0478d9af611e46b64437a42e203c421885f10261fec3ea8289054a334c34186b51af646b466f406180c2181c03086030f1907f6144815b834a0682030c1fd0c0207f40308c9f0ad215ec0b184031ab22a94695813923b2056c68785771aca127c1c583ab0996160440987fb0fda10dc01285fb1ac6113c9098d3e94a704e49318200871704e437586e91aae29dc019876f0b0208dc40991e50ff60a243ea869109960e820fec061193e15a42bd8163080635645528d2b027247640ad8d0f0dda1ba46b38581102620443fd88290faa1fb43c2878d15160eac265843908de19441c585f9046e0a246b181fd034608540b48a529517355c53b84d515151e3603081630f192a9603081630c1218143c640999ace356437485710ad2355c27c8a7709aa2f02030c0610c060262545c03307412a1e15281a280c30264300806094d704e4907406181321814535806108de17e41978a871a7a330409c83e923852a1e2b4857b02c6100c1978a870756132c54581390b022034409885d0ff61ee43f6836107d210e46534a8b865e34c45808c96950f15a42bd816308060cbc2b884f914ea2a1c512c6eb1a6234e46978d3509aa1a545df4061944a018404c4a6b944a15a42bd8163080602643028dab1a6e3614659806108de29ac54584cb07552a2e09c832f185d29ae1978a771ae6296e26a924880c31bb43748060944b15a42bd816308060264302832f02b60c9c18a8d211a4e341468a81cf19260fa40d18289071611bc92484cb09aa0eac689438b82721bb43748bac813329ac3038a6b154a296c04c815b02c615ec2bb8569064e0c8c18e83151b6a36ac6cb8d271a7a289409c8ce1055606842018cc107560e9c1f4803115f20e2c6aa92ff155a34042378017165129ae52d816314d60eac2658c3b1516364c6c08cab151f0fa49254a8b82c6296c5528a6b0756132c61d832f15160fa464b8ca7197a04e45934a8b82c6296c53583a7075602645588a8f09ee15a418a8329024215dc24f80250d1e068c949816515162f6c0074a8f951e36aa558ca5b14d60eac2658aa5065e056c6828aa11a2a04e491a4aa58c16056c04c86091a4e058c6d5857b0ad2100c547ccc107d22c3252dc09902c615ec2b483fd14b62a3c53a860715492ab63b786ef0dda2a2c558816515a22b6c3188ae6954b36d46cb86ef0dda17f46d88da50caa17645e14a998c0e0aaa547cb0514b6056c04c89af0af6058c2b483fd065e1bac3748577093e29d45868aa505521a440d184cb151e1dbc69d8d7b197a04e40198aac951f15dc2b4849f0af6059454c8a8f071e2a2a54cc32f0dde1bb45da8bb31532161c9248d80954b058c52d8b0514ea0cbc5528d3b1b1235ec65e8cdf027200cc26b8aad955a0e82552c0990af6058c2b483fd02b626bc52d8b0514ea2c3437486eb0ae213ec34882890aee127c197876f046e2a9423c8c551a612a9637786ed176a2b445d9816503362a6455292f4961b15dc2b4849f0dde1bb46da8d97157a1dbc5da8ad11766161c0b28a98960b182c04c86091b6a296c0ad89af0af6058c2b483fd0aee127c53a8abd257e2c143b78165054a2d7a582c5690ae213ec2bb849f1afe362c55e91b719c1296e04c81631b56181c509c1631b520cbc37586e916b636146598a772492132c0b391bc935f15ec0b1856907fa15dc19183151a4234946898d2707c2182412e876f0c0e127a3b7cb870dda1ba4597409982c615ec2b48327063a0c54339876f135e296c04c8a13144a0aac0d0840307560e9c57c92ff1577009455d4af98af615dc932838f087e0d42572c02517152ac637686e9009a2f2c2c28b888133056c68b8d250d6a02640264a878272470a52dc163135e056c3b7857b0ad2) (q (ReplayFast.packedGroup 6 0x8c1a9484d804e2132427c3d90739212e91684349087008c0ab483f873a20f61b883ad069d20de940839e906b0ed41ce482987620cfa412c4d70871207e8ea83a0902f0f8c1b0481385ca4aa2408c13524b9203e1998ade85770ae415d4807827248ba0d6c6e30359032625780c8818b04a406247478a1a1d1a352c6e30d491ca609387288ff709f494647e38dda4a5a19ec32d06790d0e19683428cbf1b9432f465d8dca197207fc12701fd1b1637086c48d8f1b8436346c38dc21b0a1a0c32d06810cfe196833e8cb71b9432d4141826a05021adc32f06b50d7e197835e828b04d40a24143826a050a09fc135027d020e095808280ff04ac03f40c78252031a351c6e30d451a9e37186a6873b0cc41ce439f86620e7a1cdc33107350e66198839887430cc41d045e78dce179a3e4c8070fc51e6e40387c88e97201c3a5400b8f36002a3c4c79b0f111cfe3cd873e8e2f1e6c38b473d8ff61cf23f0c8370fc11f6e41b87da8ef720dc3bd47f5909e1fd23e2c84f0f891e4e42787928ff321a43fc47d990d21f623ccc8690f311fde43987f6901b20a441f473b90521cea404c843103d1c5642187149007217440b480190b220f22c0c8130b01158640485608fff200c2b047fd900215823d2c7ff0ac11e8e3fe856086171e9418547058f460c2a005c70500151bd637a800a90171bbc37485cc886b0ccc21a4439866610e208ac1250229020609580808fe304e48f441ff827207fa0b0c13702c1057609b815c82bf04dc0af4361865e0d8208bc125022d17ae20a85ea8fdb150c3f847d58dd6212a3dcc13313551c2600e87088f53008c1a844538256114a3d3c02725bd1e8613e92da8f3b006c936478d8dd64a223c5c27d25211e1600f9286810b04cc042408982660222043c133010d0436097810c8beb1bbc2fa45f38dde17ca2f8c6ef0be11dd637391a68d631bac35846718dda19c236ec6e90db919be376866e8cdb1bb4336466b8dda19aa334c6ed0cd1048609681208db71ba436d46d98dd21b6236bc6e90dad1b5637486d48d5f1bac35746ad8dd61ab2355c6eb0d551aa637586a88edf04cc433476985a24aba0bfc17f0ebb0c2c3d08751909e1da23a1c30b0ac24adc3d34611820603d2266c79d061511ee18587a90f4d11ce2eb85ce87fb04dc902438d865e11e452d408d8b0246cc4124061811a180c046860700c10e2e01a83298762474204cc03323f9018604c8025001e0184010878a82c700649864099811a058c04c860b1655026604681630af615a4193831d062a0ca404c8403039e4c143a143478376068a194c57b02c615a41fe808d00c20c9c18a81cf01322d1453b8329068e11040b1857b0ad20ff418a8323013209745a28a77071601821a3c3150646097419786eb0dd20d1c1ae838b08de0d843dc885d0f9e20341c68d7b17d600cc5788af70cea2bba1c6c6e90d6a27321c5c76f1a4a2fac92b435d92aa34821a3c6eb02262cdc33a8b3086530c54191825d0fa905a643987748133182c046c08d0c02023430491d900c2058c194857b0aee15a418a849f0132061c4d881691a560d1c20183ab09ee04842c0881110521e140128a5305120e340614347811a05a40b18d650c1234ac2bb8569093e47642bd83fd0716327a0b4c08d0c12018404c8187136247640b1857b0ad205a453784030756132c1a383e9194e2c9c65e434782d202342b4857b02c6100c1d584cb00c202643048187136247641a3823706ba30841c6c6ef0dda068c0b2859a86bb34ec9258d30868f15a418a832902d202342bd816308060eac27b8121013215dc24f929282d3018404c81870aee15a424f808d0c1247640b186ef0dda15ec2b883fd02d229d41a384fb055217ec0d181a1034a16642cd837102ea05943b78d3b1b5e33fc40a835d237e1d421a3c16301320234304816914ea15ec2b483fd00c2061c4d88577093e476437786ed0dd61ba419483150d220a2415481210b360094061823702ca2b441a391e51a610d1e4d88479247d05a6509808c813315dc2b4849f011a18240b1857b06460c5412e80991ac234ac6b28d0f047a1bdc08989ff07fa1dbc91085b50c622cf204cc08d0c120c54191825d0aee15a424f81630af6026420183ab176e34846928c9307d21dba04cc08d062a19cc0b18327135e29fc1549214811b01840b186ef0dd615ec2b48323063a02346b08d67013218146958169030e33b420185f91ac608d46af82150d2a12b458d85b5161d05a604680990c0a34ac09c81631ac247640308d0f0b02203442e875d193e06f40af8175101502660b1857b0ad205a404c840308e502660468d6702c635846b286b50af615a41fe8099193d05a604681630af615c42b48327062a2cac0b48403039e203a0b4c08d1a1e04dc0b18d671ac2359435a85770ad2127c6ac91d90dd215ec2b883fd1aae13e426a8bdd178248c4511816902ea48720b4c80b00c1023603081630dde1bb42bd856902d2100c0468347074d08060dc819e811b313437680610dde0234374816904b616641b881870ca211bc2fc85710ad213e42bd8163080618144d891d9040229d41ac4201863a0c8c11a8d371b0a35cc6598da719f613541f18215161505a6046860500c205a42fc81630af615c42b4832706460c5420181cf074e0eac0d1819f09fa03ac405929100c2) (ReplayFast.packedGroup 6 0xbac08a4a218b160eb43ee80930c4a013433a867706e2160c3778a832422336454b863108822daa4e5c3371aa1201e42986730ae215a4317865b04e609b455786ef1396023c58940938fba189402686730dde1bb437586df0ae215a44c58bf1131212c440384f917d22b3c2988cd315022df4069881d0b5616b4207850716f62884073809314d12dee09382bd00862c22049c12505d604540498560900f1bac37686ef0c4a2fc44c4898b06e22aac3ee85830c0617f4540881d0b560eb466c8a970caa35dc1d88d508fbb18941b886ef0dd635c41988807155605d45bd8be909aa360c5e4804d0d6a1f746cc4b7b8dd61bb43778625100e2fc433985710ad213e45bd8da10caa31925bdc5710ad22abe30184f8900f35c41988625009a19dc33a8aaf0b161f746cc86b51b42180c6c188070c0a34d2566c46f0871201e33a88070bf23672557c061009a19cc37786ed0ae215a4191831517ce2dec27c84ff01da180c1528da10d6a36648d78027092a0974061462598520dc42c485850c4a2abc34a85a300c22b349058b7f804e0daa58bc40106d52b36198870b235e06ec40583d917ee17fc5bf8c931a0a00cc6124aaf80c20cc42bd85690fba3664511c401144518e635a863894472c5c51147dd8e1646bc0dd8a0f1a39189661483310b0a162433983710b061bb4375857b0ae215a4193832313222abc56681a50fba17642d38bab079a303c419844519aa13e45f684d523e2361440686191b0e46bc0c8862502ad335622286eb0dda264419885fd1502200430c8da70e1646bc0dd8bf7941e348a3eec585185233743ee8bc98c0636823eec58306e216146148aaf179200dc66e8acd03b61bb437589910dd22fdc19884150af615c435a91f10bce203441c87dd17560f3460785fd088a18646ce47dd8fba1d1c30c8c658bfa36725e4c6ed0dd615ec2b883d318fa2eac1d98cd91a992b3637686eb0dd22fdc2c18327063a2b346328bc9175633743018da10d6a366466a81b918fa2f541d98d4c99bb19cc37686eb0ae215a46c184f909aa2fb25e4c6eb0dda2b343748bf70af615c42b483d319aa36642da84011791319637686eb13220cc42c185d918ca2cbe59785b098cb0eb41d883b518ca3366419834e98cb1bac3768acd1a9e319466ac327064606d48d7819090670c9c1918832999b08f45d84ccb9a461bdc6d84cc7802e0d0a58cc17902bd2abe1b886ed0dd62aac2c48585155d2c5e64b836a8e9f1d3c5ff4b158dda1bac3748b15162e201c58c4aff95fe07fa40dc707103532f63c487f096db05d45b64cb386660cc46b68cab8bfa35da5c9cb9319b9328e09c91b898c304d400b8c6094ff29fc1b04ab195620eaa64fc6550c71326e97d8144993311041d54c878dde1ba41fb85cc97d7321c5f58cfe992f0c9c18a8029039d322664086b5190d31d60de815e98e3113c2194c61a5de0d0262ed2fd0f492e7609c85809447288c37786ed0dd22e72617c4d50871309609c8a1e984304dc8dc4c17821a027a607c32706461ea40cc4beb802a2fac4394bff802e05025facd970d6a364a4aacd21046e1bb4374895517df12743284affa41a48e2403c677100d0e761ce8afba4d61f3a387c70f0615288e51186ef0dda1ba457d85b515fd2fae97d833e8f6f00541ba833f0f6e2e325f2cd910bf6365a5efc5cb0db92f7613d866e861304ac3ff87fd0e1a1cbc0408309018d2f6e08682cd01492f6628b84fe97ab008c1a74bcb83d217ca5e3c2fb02412f162ec8b2f0b5d2f0e64c8c9b0afd2f061b8859c977f007c0a94bbda45a10e25ddc47906c12ee64e491a8976f1a8c97e92c4976b08dc0b84bb3847a05825d7c55102412eb61ec8360975346c40af4b998596078c1954b3f86622cfa5cbcc7518e20caa5c5c6550b1d2e2611e815c970f08f48d44b858caa186a5c0c42525952dfe1988a0e96e30ed41d88ee896df07bc2f94b6d8416055258dc23d02c205d458d815496c711e41af4b5f883e0daa5aed2a70d8d2d6e01185f703e607bc0a94b57888a132c91c4b55884e1ee25a9c46f08692d1621a8b4386e211bc1b64b4187620d0a59fc6f9165a2ce44274b3d84f619b241fc3e3107e2e3259bc381069d213e1b8884e966b11741a84b33850a19b2598c1791b912cbe40e8a80965b489c19f4b2b87c62c9e3df8360964706241248170963b00a49894b1b841646a250fc39d1672287a588c41f0be52c3e2229318961b0e84585d28124712c163df835e96032ac4348458d8bb216324dbc4d7136d2be60148aca95ef0dbc1b683d906e20e74578d1cb067d2bbe1be836a95d30e041b54ae78d661a4256fc02106991bce3798adb87c20d82568d1cd07411f863f087fe95970e041b64ac38de60d7a55fc3ad157b11141a94a3b86620ec451d4abb897619b2558c4cb08712ab68e5839c954b005c7124aa1842a46a254ec371152711141a8463d8c7a162c0b0484b90961602545c35f14ff486421a4a778f0e46a253ac427011129be26480a494b708bc0ab4a2590021dfa509c41f1425213e427836a942707cc96544738d6611ca4ffc175027d27f623783d906dd273626b836b06da0f6423789b787424a0441249b385a61ac24d8c435241a46a24d7c37107b20daa4d5d1ef028921ce009814090d3210431e4867889e10d242fc80510f52176081805e90b3))))) (q (q (q (ReplayFast.packedGroup 6 0x1bb4377859b064e0c8c0d6818f235e30ea312c13525dd0ebe09b8a9a835b1adc8fc4093827630a46c184d50ae219cc2b484f900c201f43908d4d0af60f3437785830dd615dc6ce846d089e2e6c5e88bcf07660ebc58b81ad036a2b0203ecc3700fa202c2fe8c4080fb1a54256880b0c0601f461486b706621bbc375870b0126176435a8989237220242d583b5152e47fc6444093901601f4049842f18520cc437686eb0c4a19544c88afd23e2200c406858f170a05d453e860b1a6d29f610582150e5a33ea385c09300c2180c37786e906460c548d785cd0c16097462284ad0dda1bac32a8b4b172a18dc1b18be280fb202c3018c29066236346c98b0f1b221a5425686b51b1e46bc3858d17037604dc3058afd00fa29f2587c5fd10152b3e19891b9167247c49128b890731202e4058a678d6e4c4a405c5710ce615a427c8c290dd215ec1e9880b159e299c63e802f175636645878139130634d435a86051b412c3e6148c7d005e15ec2b883d323a22f245878b1697570cc437786e9235e34742e6813724c1299e2bd857107a630a41988bab14ce31e25d5c57b0ae20f4c61486ef0dd62eac58b8b0f179225fc2d1897697930cc49144bab8dde26e44a18b4d1742066c8e885d90e1600bc6404acf86620c9c191831d062a360c5cb8a67805e0ed41cf89432375202e2bd857107a619cc2b484f918521bbc375832706460c7418a84d5159e334c6c08d83172e299c01783b5054a012c698867502722e9c2ec8a1f1b0a0f644054a67985215ec2b8832706460c7418a83d3172e0ed45334ba59b060ec46a34ba38c0631125c4c3d9159a0dba5bec49d04b92dee37686e917dd2dae5bb80d514392d6698a806096132c245d24b4d8dd6012c5d1867714cd26e637786eb13712d1e0bc8a0e962f0c9c191831d062a2c5c1da8c6307622c5e6a683b318f92c4e12880ba96131bb43758bab0b4a2ae257dc4d724712b268dd8398955f005c19f4aaba56a1ff2046c08d15e92a562278340950700a40b84a79a3e229c68f191a894d30eb452bc1a107520a24265868094ab0f649614a398376067a511c0190206029a026c04d0b4612b2510c20b088a18b2508c04d095a176451c49cd804a05ba4e5c1390c1234d24a3c2a501ed238635a880e900f47b449440fda62603f23f2c71d00f11f7627983a88def0f5c08180f08d730f141d346b7804e018234ec3d7075118966d486031b0912c6350874286b30f8c57d92e681ff18c41ac409380c2024c07f8c4c887f00a41b640ff81fe181c1b88327063a46bc013843f05524c4c97581a0887f1bdc6628d151a2600d44e640ff86e20c8c18a843f066203fc30486011a6e36a409c8afd236212c4690835d04ba1bdc5a38a9103762e22258c57b0ad200a458b40ff81fe0dc42bd8569144510fe07f83710af615a45118d7281ff12c407f84cb0b0a013437586e90c4a1a44304843f05524ba41988d128c4b024c626443f8dd61ba434886090bf6180414482a9087e1bdc69244b180c20dc4014836b0af615a48d78400887f19543198c551a7103fe04980ff1b4a17ec3008d9d0caa368207fc58506e2160c37786eb01fe2aac4c58989150220742d583ad19b210fa07fc58b0b0a0dc42c180ff075a16a4403843f812610fc6bf83b11aa910fe25883b10bf6180421f8d50896317ec3008d77087f195454b40ff8b0a024c61480ff0dde15ec2b88569087e474409b8139026a25144bb8d271a7a340c1e983cd09fe46bc15281b500c247fc64b819c887f00cc66040ff98520cc42c2858b06e2160c377857b0ae20c9c19180ff23a247c42c08033244a47541cc83d9087e0f340308a950fca0daa21fc6b9088a48e422e8ca681ff160c377857b0ae204e4003894511c20e7c1e68c0f0fa6111491292390c121174698409386e21bbc36f857b0ae215a43398625009a1f7404986770cea1a6c34e869501fe1adc258843f079a251c5d0894516b213e427f858101d603b406991d51422295429f8cab024e47441cc802f08122c2221fc6ef0d7210fc4bb89cb1aee47440198cb6939732cc377897723e2489422285fd139611bc2198d6d23a200cc65349cb809a1bbc5eb86310bf248e45a646b98af615c41a8834b003a0f4a21fc5710ce615a421f84f88d6f1bbc376857b0ae215a45f38ba509f20f4c1e6801d166903fe3ee80930d2a189402686750ce60dc437786ed075a16a407f8be715921adc932834e8d6f15c42b484f90dde1bb421f85fd13962f4a07fc0930fba16a41d686950c4a013433a867306e2160c37785710ad20c7418a858b100e03fc06984ff24222b14155819b0e1618142ff8a970d6a369a07fc58306e218941d680930fba16a42c588070d2a013407f86b7152e1ae42fc8d508d7328843ee40ff8fba160c1b88625075a024c2d4858b100e295c53484b1081e1a6c36f87a50d7249dc07f4a6997f60ec45fe4a5794ae3342403c6ef069e499466c8a7081ff19cc1b886250fba013404986750d361a742c580ff0d2a201c510c3b11851201e2b8856909f217f46a840ff875a160c3778a791432336407f83b9076a350235cc7dd01261a6c25886df081e1e8c3a288050b160eb434a8625009a19d433983710b061bbc2b88569100e288427c8a79242233640738a9714c21ae408a4a218126189402686750dde288407380eb14c2) (ReplayFast.packedGroup 6 0xb7c092874286bb01342fd815d0dda1ba48d482370c6e18d40b8878b163d0c760308a2b0346325c6a6831d26310c8e375804d0dd201541448691099648e4912813924650156026804b00c2015434783a9004e0c762bd8571001e00646b74055809a012c0308a2b0dd61ba40d18691192e132c18e805507460c8c5168afe86470184515821523f233ea02ac0611456012c0d18c9703420e9c02a800e863b1bac02686e90d22132c0308a2b0346325c09c8333063a10dc1b7431d8dd6013437486910996068c0dd83d902720ccc57e858118aa208c91685c30c6e10e20b3c04d00961bac37484f702cd0576304804c8293132c5c74113875a03f61ec83a6809b012c193831501fa018451581cf033e15c4026860b0ad22a1c27e85770751013607e8c4d00c228ac0268d991a6a347409c81130c06360c199871115fa46c49048cae8227368435a86fe809b03f40a4815d0226018418e8721064e1bbc37683230b36063c0ba8c1d02720ccc6268a2b062a2bf48d881cf16f2067c63a92ff1a4a1ad4026431d82260524217815d0c1a307409c833301fa313402586ed0dd6253c5fa86b50bb234946108b250b0220249388789245a0c7433b867503fe288491c4113829210bc0ae860d064603f418a825d183a04e41998c4d00c228ac37686eb1b520d74690811324062c942c086770f1248b45a58631101505760a48c1d066603f40308a2b0bf212b46d3895500c228ac07e8d210272315457e8b25051246c43c481a3235206ec53e817502b912b62fc8149183a04e41998c4d00c212b434a85ab142219dc62a8711846e2dea2d5c0fd1a461bbc376859b02ea283c0de8cb6895b0ccc37786ed0e22166c0ba85ab095a03f4626804b1a4630844049271141e16dc18e4711989a012c2d58d910bb22a048dc881d24e20c722d5c0fd189a0184515804b064e0c54540881d0b5606942d883ad0752132c8ed81cf0d3b0a240d145ab81fa01845158327062a073c0cf431d8b5a16ac0d28a68829301845158c4d029234dc69885fd0c0634e49768d3a829303f40308a2b00960c9c18e8315039e067c0d182ab02921f742bbc05526290526193831501fa018451581cf03460a2468a8d85194e06f43e88237047a2dec6c44101837a1f4207ec0610052003c07e831d00c200a40cf816f064e05243d940fd80c200a4193831d001e03f400c8101034206e40a4825102e1040603080290096003c07e860b003215ec2b88569040e0a940b884fd0e221a7207ec0610052003c00c80610052003c01080fd00c200a4025800f0dde1bb4374857b0aee15c41eb83a7020219441b6816510610406191801f00521bbc37683270c9a0d8c0b88599033103f603080290096003c18e83151572068415581010c1a13cc24a87dd01fa110a080c0610052003c00c8a2b020230ec53d8c4c957347840074ab796d6299254dc0d714192a5e015925e80ab49942bd857100aa0f5a533cad715b219d456a4a2d888a113c98c8d4e9457321c02549d187b22e324e5c17502a9202e37686eb086a28848d4407d834a067a025c07d0096313203ecb591016181c03e480b8af615c41e9801d079901f65ac801916b20c9c18e91df13a201f40268c29139628b40d381a105521a3c4058a671456330c26b8cf694cf1bbc3768b08945717ec30481a105524ba43008c291456135c6628187172528b603e804d0dda2ae45168a2b98520cc430481a11a6218041448a2b1b1128b603e86ed1572013461483310c120684300828905521a3c40584d72482337c515c63318a9272e1938323063a0c545cb807d18520684154868f1396314a4e8c07d18520ed460249cb89ae202a4dcc53f05d64b42419c3d90b99189631283428e231c84419458d95fa200c2c6470b90e21b1a27ac4f501e11ade4e88a2d01b628aa0d6c2a9034101f60258da500fa181c6c1407d809636944e58c2906621bac374807d0b0248b44128cd705522c0203ec04b1b4a17ec0d68cf900fa012c6d28323063a367435b86091a6a08d410a91af1b421bb4191831504ba2bcc37f863116051ade03086b708de482c1b740938c12097203ec04b0c023692025c0610d6e30a42bd857100fa1c841e6870b0e2226e402586b51b42180c0498d8319f2135409a8ace937330a4030807d0e42299c58b40938e22180c2fc80928e231c2c2bd857100c201f439083cd0dde1bb419383230b3619cc6148569009a1ad4388818f13722a5c58b860309f22e9426a81b5101526e6385857b0ae2018403e8721079a013435a86730ad22a6c4dc8ba309f12a6e388870b0af615c4030807d0e420f3402685b30dde1bac19383150cea2e9c2db81cf15c51c46385857b0ae2018403e8721079a013435a81870e22304a026c04d0095202e37786eb10162adc56385a315891c4654d807d030e1c2c2bd857100c21c841e68c2906460c7438889b907622a5c3018605174a34a42fc8d51046a085458a49b98dde012c4dc8b4d1742066c2db8ae08e232b0437786ed00fa16641b8859b02ea01843908673185215c42b484f90e22180c01b83b517d6354a560ca9b0af615c4030807d0e420f340d3871110152a6e61484d51536180c6164a9b826a018403e87210dde1bb42cc837118520cc454b92f11aa51c462b886730d6e15a427c86030e21202e0d286ef0dd646d44dc470b80fa)) (q (ReplayFast.packedGroup 6 0x2f9a27ac9ab03fd125e24b8133025a04bc265802f006a00cc6458c4f194a32c407787eb0512325462e8c8f17ce00bc0198c4f0afa15cc1d683cd23fe00a464e83e11591125e096812f09ea125c01780350066322c6278ca501de1fac1448c95163a3174647449789ea35ac650802b006231ac6678497163a344224bc12d025e1fac69680ef0512125a5f3c01900b513d62b5812d025e15f41ff8c631ad63284015803118d6333c27a8d7d01de1fac1448d2d17ce344424bc12d026200249018c55092e35e25f3c289026604bc3ce8cef0626132c0e585d50d662f9c34185f910ca32f46ba4c63826604b40978313099600bc01a80331916313c65284f50f3a32fc64680ef0fd60a2464a8c5d191e072c2ea86b317ce1a0c2fc8865197a32d262ec12d026200249018c551976125e11b8497017d0eee096813107752b2600380091591314e34a8b2e989b0b043514c45846e02ea620c375184530ee13c8170986f09f413a8170985b08943964a5b8366296a614c4d908712ca61f18b28984b0fa41ba8b8c983b078420c85e88e4709cc25a80c70e460202609c06705ce045a607c4d924712d7e25f84b706d92d2e2fb8b5f259512ee25d866884af009412b8172885710ac0444955820603ba443c42517951f963f2882a8f0b2d2c4aa88870fc61e145fb4c05836a06825fec78500a92fbe1c8836c928b00940b8490797de241c1f283e921d1241e87e83e321e1226617f85530241223628d86ae910f2d2c3f18887038a07240cd888d1132015245ec42325360f5a446c955169606144a2822b029d221e4aa8b4b0f0a2ff40cf487f910e230445e887e910f241c44380731119241e03388bd120d2ff65a587e312aa06cc0d7805505da2fee012817297ef06840d181b3035e2fd60e4805497df3e1c7be83e11efd2de60da8b7897d7107c5f54bed883e17c25f5c6ff10324b2a5bcc19f03420c8c5bc4bd38a4a2f4a4adc375067d1d36227874c923319dc33d897e922324645f589110b76256a5f5c5b70b6a241a5f4c56307ad2f9e2a2868d0db1263617e82f3034524664b1898d0b7224625f2c4c509821ea25f1c2f525292f7e17e8ae097af10dc3484b7b80462dea5e9c56913121aba5e8c54f179f0be436c4bc997460e9a5dbc5cd0baa2eae0f492ca974f150403084b9096e1ea25d2c1870a921ea425b80609747008c1a983a917aa12fc2a18517083a01825d0c3a707562e6e1b5836f14f7150453d4b998bb216ba5cbc54d178d22f6035806911792de600d81b517062d345bc8156961b13545864b9598ba1a8a5c9c00d16f706840cf815302ae2d641618b7a96f30b0c5bc4b89855203d25c2c1a1033e2dee1778b7983ca01525acc15704fa054a5a6c1b500362e0c13e8156969704e409b8e22913325540d9894514b52216442889d0b4a226258fc02906d52c5e21485f4962b1a54589c8fd116e00f444e4b0f803e053a584c51f00c12c0e014836e960306cc0d04a7580b229d402f4989859206824a2c01f12a90f5620d840087a30f542b783d091f323e44a288ed0b4a252a47cc8f90b4e168c47e48f991f216a44c44af38a9e1b6a571c79316912b862a78bde95b30a0c05d46ef8caa1bbc2c74ad783460b140cf4acf838a07bc0cf4ac78396067a562c29b158304140774ab9826a04dc137875d8eba05f253ec3ab00520e9c1b58a7b89720c52536c3e5074129a6940843894ab0aa407b4a2d853a0682515c3c306fe0182510c02902de09dc0d182ed129f253c0d1471987ca0e8438c80788ddb072c37682f1033e00940b9816f049222ca509c1c9033928460db81a092ab04d409c8e0c929f067c459c1eb058a0152445c27700a920c6459803d11f120660d7819e901704b40988b128fd704b409782a501dd1f8e3f587e28ff7007c097813125091d363a683428fd704c400f812f0272027c1128c1a8fc704d460847b3807a222a3a7c01901411d3691b92388e4300840504711825e04c405046ff883e17240f485f48ddf1efc40c46ed8396068a375c54900c11ba62e785d5142605ba36fc4db07411a3e19891d68b5746c48df835f0c6a05822bfc08703ce067a2bdc4bb0cdd157e2ac855d0abe19dc16f8bb68aef0a143f1426d84da184c32d45718a960be432786d88ad30b4c35744ad83ea021a23bc4b9098e0302224c6af086f17ec358435d8032027a1adc027093a0dba195c4c90ce10c9e27883a88647067c17781a0863b017c02d81ed0111012e0258b98862b012c3f5418780961d320b3c04b2579057602587fa80c3012c2bf405580960caa026c47906b5012e0268607185a01343008c450666059c02685fb00c228ac0ae86730dde1bb402a8d9d1b4e34e46658139062a1a3c0d081a3034a06ec0258be50b361c840c381751aa21d3c67e404b80962f1457e83ad104629541d34315809a012c2fd815d1a7204e40308a2b1b4e36741d583a907b20eb418a8d91178a2bf40d28823033e06ec9614315809a17ec0ae8d3902720184339816719961bbc37685990e42061c1b892f280ab01540ae8c1c80ab01845158c3b00aa0a241918445089e0c7422684490dd6013437486910996018451581a3192e06ec0d081390666059c37686df0ad20c9c18a91f115fa478c9128823087211bc23b8121039e0dbc1ae83d9055e083c91586150b82170c53685db0bba) (q (ReplayFast.packedGroup 6 0x2d4420b84b30e8503fe0978a070ae60c6c33986af16ee14540968a470a7e04c44e38133135a24dc37087e3024618c425a8b69100a197c20b840d0d2a2d4407f8b6106c63572643c12308f620ec09889c7026626b42bc8321083230743a18583096a19bc5ba4c85825a291c29f82eb0262271c09989ad0dc215e4190812304de0994139826b150a2c845ba8b070e1a2dcc20c8c850cde319c317864716ce49e45b484a310bd32162c185970bd22d4441c84b310091c362be83250b264b2a121c573063619cc357812d025e022c55b8ad30afa0c942d985f316e616dc1218a668d4f02043868704848715cc18d86730d5e2adc569857d064a16cc2f98b730b6a04cc4d681e10d6a04b4523812f140e2ddc28a82c105d604c44e386e102460c4c642860f039e05643538a8502ca2c8413284cd0f1e090a353c1e104de11ec0bf886f0bb21a9a642c573063619cc3578ab715a62d842be8b770ad6100c0968325062604c40e78c870d2a32146cf4c87825a04c46d68c85893a096c05f4ab7825a04bc33d8677156d2b4e096812f0cea2a6e54d8a4c8f6300d414984db0dbe1ad456947ad96be01820a4c7ad0f6246fc9128b8d029248e263fc1e3037131ee199832d1ca131e6199832d225d2fbe62c8bee95870cbc1ba8ac2877b004c00b83bc98ef14740864c6b8bf61b62633c2810c5619c2631c4c308d9317e018800a88cf1184233806098bb04dc00549b7806a26da62cc36d083a0dba628c3a9189f106c1d54c458a320f4a61cc45d26312f9e19883e523b9222e152801f044a082454381a102aa078c17a81b311151fa63c187e903fe493c91c4bc3854a06825d1c5530db12df628c87a908462e9a5a3c145151307f40ff4a6b87462e8a4d2c37f06a121ce22a83508c4b115c24384428a4348e4939868089f70cb4312449785a61484292835310b22a22037c30d054626345eb406da37247049614063866648a201dc3810b3900e601c85730ad6125c21784fb09f204bc09682a901dd00e624b8133025a04bc09884cb00720e8c031806d088a2f9c037802b10e600ec3f58c95013e082c077828915fd21ce01c84cb092e04bc09983a317ce0034439406f888a0f64037812d026211bc23c80bf190a08dc12d825518b2317c91c87e70fde46c44d0c789159921ce096812f026200ec3f580ef18f20a24535474f834e21ca036c039074604cc0978be700d901c60968131001a02f2037c361243210ca036c03900c60f6424b84cb025a04c40368237017e11bc92d406d807604bc09680ef05121fac63c8131000e483c23780bd00cb00340504063892e018c032803b0fd631e40388029025a04bc09884cb01de0a2403680a3088a48e43f78789188a4a2a036c03b025e04b407782890fd631e4098820b03fe1e1c9168bc30871019601c83a318b9018e03280390746317401d87eb00c5019601c83a318ba01c2031c321025a0c4c098802701762df405e403b807600ac0188c508077313c0168c8a80730e9c1d6806d026604bc0008039195200ac63b87091a9226943a7834280730e9c1d6806d092e04cc097857d064a001c00484cb00de1c249658063189e32b40168c8b0fd631e457e8b2523e246c43c49225087211bc0328c8f188232c42ec8bc5007600e44d0406580ca2b368d5928b135306ec34e4065825a04c463e406380da15f4192806f259604cc0978709092e04b409880070012132c015806318f646e457e91f1238246c49128065087231fc2378c4118b231f48d549a58f62489424b84cb24721d3e222812f02621d3a037c06f180e00ac601406f980e30cc031806d0afa0c949658007001226948dc91c118720196099812d0bb24b0c0378065135126960318133025e1e74036857d064a4b2c1d383ad092e132c6208b47000e00240008a8123e247249128acd13492d1e0048ce9168e341a620c1cb0ba1269619f837106ce3102036c06d092e10bc2bc856b025a04c45b2823700da26942b9856b092e10bc096812f0262001c2658c63004a09442fd80bd09fa11bc0778289241e306a631c321062617fc12e4bc388de02f25b2c0bb017e009c24f4a6b817602f411b846f14d5269603689a5092e10bc5e18c4f00622d946284bc3892e10bc016802b19162d9627b87eb0c1926961d383ad026604bc384879d134901b62fc806c934b125c21785790ae611b4190812f063604c45b28cb50062269466d4b658ae60c6c24b842f0af211b42b58321025e15f409884cb0e9a2f0c0188cc9134b1fac407406d8996125c30285730ad610bc30084fd00da10bc2bc8573026604bc384846d06360c84098879d101f08d4051474d80021d32036c35b00da04b4098802504b602ea036c06d00e3319c0158c9c80db01b462c802b191d01b6096812f18c6181463c8007001231ac0318b65101d018e099812d00da01c403189a4901f06ec300812d026232fc05f846f0c92496c2ea8cb10b76203a635c60518f204b40988c6b19031f4463ec237017d31e662f802b192931ae237864108721f9c8df91b106be057c632c37102ea167a631c28901dd1d6e097813118c5125e61584970eb600c4603475b89e6302a27ac75b0281125e099812d025e125c650802b006231ac667879d19de03bc3f582891a5a0064099812f026201640d284f518c7082c04f44f5800213d262ec133025e) (ReplayFast.packedGroup 6 0x4cc0968123025e24dc0e180d50566269c04985550aba156425784a9096612d452e8a5f14a2298c16e830301160c24267847b03ba0784514864f14c1133e2bc812d04de09ac5148a350c5615da184c579064204b443e886f0d8a18bc336860f0c4e1972181c5790ad60c84189864306110b76096812f05b20b7c51b80d90115024e09681c301aa04cc4d382b3126e048c09780931452077413783030116133c53086e708320b7416c8a3701b2298c2c38b4f04de0774096812f06360c9401b803d0d6e031c0dc873102761dac2ad42dd84de0b72267c133025a269c091857d064a17cc2e285c714b228c420689eb05b62fe43534303926e09bc099812d01aa269c15981230dc20b7c16e4093825a070c06a8133134e24dc07f8123025e0c6c2b984cf01260c0c132827304d628dc5318a350e1a298420c80d901161914317864714be14dc362887b100a270c32dc6290d611916096812f01aa03640458133134e106415985790642048c3d5866f167a270c53286910b06183c6d986a310d621b44e288050d7e307206cc5790ad60c4c3228c6b1679024e0e180d5025a036407f812f0cb60b6c16c82df146228dc04581650b8e298433c8a650d2e172c34c856b06420c4c04986d88d331f8c3658da30b460eac8e88d7c8d2f15ac189865e8cf30c6c2b984488cbf1b7430086da8b8f15f419285c70be5196e0e180d5099e04cc09689a701fe048c097831b0afa15cc192865b03aa07845188a610be6193c2d985c90b8e294452c808b17ae105c29d86af0d8e270c42f465d8d46299232dc1230386035426782b316921cbc06389368c9f15f419285952595133e09686e70dca29843868a6285bb077438741c38ae60c6c09781c308922872120c56b062617e463541c3825a04bc4f182dd0266267c49b857d0d260ad41208a1b04e612d426786910c9e160c0e181d903aa07844f789f51432171c5b741c38d261a4425a82730dc604bc099899f025a278c2b58123062611ec2668855107605a432e862f0dba16cc34d9275143217142e38a1513ea01a40e1464f84e61b8c0978133133e048c2be8325259628640f0830b0e6612d4269c273018d133e371812f0266267c09689e301fe15ac091857d064a0c4c6d184cf0db2022c29f84d30b064b2c50c81e10bb22d72269c12d025e278c29f86e30266267c09184d31432078420c847b0e86215434f865e89a704b409789e30a7e1b8c099899f024615f419285f30b661b1c43b887b10fa4ad423d865f03aa1a7c4fa88050b92103450a44cf8dc604bc099899f01fe04b4091857d0c5e133c2c1865d10922154438847b03b207540f089ef13ea28645b785c70b661b0c04544cf8c5e03fc6d186e3025e04cc4cf81230afa0c949658d95143207842c385a508f627b44f788550cb609b430789f90c0a1e2a120c6930482120634880ff189109062bc856b06420c4c12083098db217ec3364241825a04c418440ff8ad604b418981310ce603fc36c82410613191432180be84871ff43fa8480848303fc2b9831b0ce61abc096812f0482090c06e80db0cf227a2121c6730ad60c4c36c862f0db604cc09789bf04860c2432780d7133a10642068a090b8a2802184c307096a09cc2b9831b0ce61abc4de86e309a6133c0998123025e15f41928309100a160c42992cb0cb61a643a1869701ae26740f08a088d2f04cc09689a303c22922121c573063619cc35789bd060e15ac18986db0b661b643178697048526fe096812f1496035c50549bd825a04bc54d4697826604bc32780d705ce26744f984190b8e2822327c133025a268c20c840d149217145204307825a04bc09889bd01ae2702121c30506060c1c26984cf025a048c097857d064a12d418488050b06214c41c92cb0cb61a542f38a4901ae2822120c6730ad60c4c07f86db0b661b64317857306361abc099857d064a04c412092cb0d2e193c4d68b77138e2dd45b98273096a078420c824310a31cd4063464f826604b4091828d052224dc06a8a6314ca269c3278a608d2f04cc091812f0262281c50e8a1b133e26fc50c828d0522193e3718273096a078420c847b0487215441d865b0d2a179a120c6730ad60c4c07f86d90c5e1b6c2b9831b0d5e04b4097858304860a4c14682910d2e090450d80d514c5090649b862f0266048c09786e504e612d432e884910a221543c789c508f6293c1848a6701aa14f429c899f142a285c12081d50b96193c4f84a678b6604cc09689a7183a075453085c71461293e2d98133025a1a6c06a89a7183a103453085c514b11a6e2d98133025e267c60e840d1432171450a46978ae60c6c33986af025a04bc4e18a1d0d2e1a6c2fc8d9a9387035428a8a64926f04b40978131138603544df43098dca09cc25a8aab0cb9090e2d98133025a048c0978131148e26b45bb8a07138e2dd4371851504e612d432e885110a6271460e8b730b8a2d8429e840d100903fe2b9831b0ce61abc099812d025e15f4192813101161b8455b8ad3148e26b45bb8a07138e14fc28a824301fe07640f081dd03aa293c5b98a8514ce2dbc96585930b2a17245ba8b5116c212d420b8069061103fe0978a070ae60c6c33986af16ee1454160812d148e14fc1758131138e04cc4d686e1024615f41928c85061611ec43e885524f218bc6438b732596160c07f8b750b22)))) (q (q (ReplayFast.packedGroup 6 0xc942c181c30c5e1b2c3578da313d2142415a85a50f4a1ff440286b725fa4ad4351860f0ce2279c139858704da0c2c4e789d505b2051c3c589d704a606420e1c583025e04b409889bb0af20c8418d85730cde279c13981c301f7142428289e901f6277a0e1c181025e04cc096899b08321b9c09889bb02461c9206cc0c7025e020c04980dd026604b406d899b012e279420c81e10dce04c44dd80ff0af20c8418d857301b21ac44f48509056a1a5c04582df038612a425a89e113ce190433641c3825a04c409789bb0af2048c3d1874310e2099413986c513ae279c3178b3c830304bc0968131137612a425a89e10606279a06cc0c7025e020c04980dd026604b406d899b012e279420c81e10dce04c44dd80ff0246183c06c89e90a120ad4351886d100a12bc25484b513be27844f3862b06062754045826b0abd036618d85730bf61aba063c08301260374097812d01b615ac189852d0a6227840458181025e020c04980db01ba04b418d8573018e0ad415789e913aa188c35840c78126020c06e80db025a04bc298808b0a5e27742e589d305b604c44dd852d13c20c0c4f382730aaa04cc4cd809713ca078437381230e1d025e041809301b60374096812f0afa0c942f980970a6214bc04585c513b9025e041809301ba036c0638097025a04bc2be83250be619e44f482b50a121b8c07f85790642048c402856110da1cd4351860f01b2279c3368c490d961a4206cc12d026204bc26989ba818f04b4098812f137612cc25a89db018e279a04bc093025a020c06e80db025e15f419285f30cf227a415a86e30b6604cc4cd8131137603fc0918557081a105c4ee89db01b21724063808b13a6279c16f81d504e62d72049c08301fe04cc0968123025e0c6c2be8573064a0c1c04989d91346070c04b89bf04e609042ab8419081a292452085f301b2172422485b3011628bc4de82e903aa0b045ae424181060c1c04b89bf096a048c096812f0126276428581c30482022c29882dc8483070c0418307012e26fc25a812d025e024c4ec850b0246090416ec56104e62142120c083025a024c296852f148a290412085cb034509062b583130303192436e40d98afa0c942e285f2812f070c0968093010604bc06c8181012e14b42988a450606022a0e1c12d012604bc18d85730dc21b8c0458a4d04821ac20c0c12d0126020c18380ff09522914181831b0ae62f5c62440c78afa0c9406340d9825a04cc4d1857d064a106420b8a49147a031e2c892ca812f020c096812f012627642858307024620143d2856110da1db493b8735012e29243868a2704de031a04bc083025a04bc04989d90a1604cc4d1830701fe15e4190831b0ae6175c0f081c30c1e1ac433889bd0b061a942d185a5147e1adc0c08a4301b204b409789d905820b7401b809685bb0c6c2be8573064a06e41eb8147068a16720c0c12d025e276418d83250c2e1ca45198037037204ec0a38a2704de06020e1c12d025e276418d8573189a2934358862901b328cc13580c6812715cc18d844901261202064c31b0ae62f5a049c093026604bc04180d7133a14cc07f85790642048c2be8325019228242f985c70b8a19e44f98a01038626f40ea8067081a32b465f86e30d9617ec65d866d196a26fc32b865909610326041812d0262032416e80d9137d0b76099812f01ae26744f984190dce14cc1838123096a070c3d187451825032604980830ad60c4c064865e81b3036418180be819304cc09780d7133a10643738533060e048c2e58a0100d2070c06489bf060628142548740819312d406441c3825e0c6c2b985090a0a283450180fb8c421ac2064c133025e267420c81e10dce048c2b082190101024e099812f0106035c4ce8307025a0c14175811105ce0b8c04589f313f6171c06c8a09137e10643914083825a04bc0498a4701f62dcc04182eb05ce022c2e38ad4810704bc0498a07025a291c2be832501f62dcc2f9867916d60b0428a85b30262271c0418b75096a09cc0648133135a03fc09181c3011614fc363887b10fa201423d840d03aa2d842e48ad4838715f419285f3026626b40968a470246171c2e28ad516c2075429e840d0e8503ee0988093138e020c5ba84b504e603240978a07026626b409181e108320b740e180fb169d0b7609889c7026626b40968a4702221c8a0e1c1e10e1d020e06480930262271c0978a07026626b40968a4701fe15e41908123063615cc2ac808304de09941358a8516422c1c38680d916e6022c20c853f03861ac4336857716d618bc5a88515096626e20e1c131138e04bc503812d148e048c307862b0c522d9c5b58511095e2e52064c093025a291c07f812f063615cc3718c01086e2daa041c0930ab615640e18131138e04bc5038133135a04b452380ff0af20c84091831b0ae60c9418592c516921c0c399830925fa1d445a884cf150a03245b382dd0d6219c45b585830b221454352818116e604ec20c85a501062ad401b81b8899f024c2ad8559038603fc267455b825a291c09782eb05c6022c06c8b208ab304bc0498a07025a291c18d857305720b04583865b16d5133e09889c7025e281c0968a470af2048c18592c50e664bf41848b510aee0b745b384af018d0c2639984b3018d0b76307862716d6145435141c3826626b40ee81e1150a1c345b9409381fe) (ReplayFast.packedGroup 6 0x9ec2bd4697834a06ec27a466582f21a5a330c3850cca166206cc66101b2167c0f98b1093db00544f64a4d8896111c3a1471f80f21c7c3f74a4ba3e2211407d4a49806600bc7554a47836a052a522c175175127d600a89f48c8b04dc3224a43870617ca4e5c9cb02c1290661b804a90e72de40da887293bb04dc4ee484fa5f24754427833e947f0ec401a8af6947b0bf42e58af2901f04c42b9831b025e0c842bc846d101d271619683b9034e27124fac32d13e928e60da8a17180928ae00b8a2a946f0ec45184a35955a2aba519c2310c5928c697c91d5109e2aba1cbc00125f248b41cb8342945f0f943474a2b826a2872514c3fb06dd281e27b83a893b7281c4ed4a27805a3aca512c32d077200ac9224a21826e04d48244a1d865a2f324cdca1509da13944cd47e58fca4b0a50dc0311ef9286619692448717135c1c54a17833e0a245c84a15875621d41d4476d8eda0d0a506c7ef0f6a2822505d2f9245a28265a28340940f4be4916876d198d1f863f083ea8d271a4c3164a0587462c7c53d8b028e6700d43994a0387c62b4440b4a018546068a4fdc44f0ab920de01a84d7106e113c57d49df865e277a4d0c707134127e61dc81a7009127de0158f3889eb05e427a8b1893eb0ee492349f3805a002a4f8c13909b20a4c8ed49ef8ec61e1c56641ef83de4b2a4f6c02d24bd27ae0e582f293d3048405f49e7a3ea46a24f2c78703fd278e27883aa92b70dd43df92f9171a044c4ad46458c8a2c924edc21513b5278627b83aa93bf4bbc4ad49dd80622f3207ec3ad01fa2e324edc7570f0e2d1a4ebc479047a275c0b049d982f21d5c3b1869782821a5c58c49d78d361d8a4eac32f18bd274e3e087ef0d3127463ac8789168d273e2278658938f05bc0b98277033127162c091b915024be440491ed155e16bc2c48bfe8ea71d4c2d749c384b605c24e0d1bf13a126fe149853c90cb1e2443249bd854e06824ddc1791c551ca697c87289373072c0b949ad836206824d3c46f1605268e24a836c933f05e46f2499d820602824cdc0dd00c20fbc1d349378ade147c18e487b852e0b2c0d0487787560e9c2a0851909f921d61fa80dc90e704bc099805890e303e4071486f86ea37920c0c2cd0596060418c82cd0596022402c486da3da0a240ad814490d70e9c42fc54309f9217616582c30341215634a86808b6305142d8875390121d4a429d20d0869214664d8cc690971f041af48498032041c0db80588b8f15d41e0c3cd0639060602f842700b103761e085c681b7212406e89d501b628d206ec0dd030121264fb8b0701ae28ca41fc025019602cc0b8817303ca0662375c3ab18a21baa41dc02504922b640b8481987c21ec2409c131025e027a402c1e701110176162805c82db4a2c0ba823702d91d560a18a710ea91ff617e86da8feb17b421185a08fab1d643c487308f57072c269476d8afa48e239aca250c3d1cce26b839e8e63050c0ba8bb523511cbe362846c8e5315f41a14725839605ba391c32d026a2c9400b86be8e1f11e42ae470da3561bb60dd8a908dbf13941d446cb804e0e14245836c8d8f078c0e746c58a2e147c1d446c387620e6235fc03500151ade10a8b868d4f132c1d446a587ee0eac1d3802717351a8e1f883c1074d1a6e3df922d0d330d841ec8ab08d2f069451c457f826a15fa1cbc397247119e624e866f804e0db232fcb0b073d19761d884fa8cb700d479e462b802e0cb410a862a8cb308542d4c017026a0cb48f88b2509f620343ac861f0b52051232bc5031649193e0dd8b188c8f135403146458e0e3154321c9a9235518ae0a281a503420a2429e46278342188e19182aa8c43032c052414982920d022f4c1b71459171e1e380608b8b13f404145bf8fde303a2bfc06309f615f626583ad075115de0d881c7033d1586019883e8abf04e453c455d8666212a2adc32d1659156637088128aaf04e4971455580662ca229ec13523d514ce0958ab885b304944dc427385b209ca297c13918bd13ee00b84fa8a3729f4581437d86fa28aa281c32f18b914063dc857e89a7288494e44cf838a20620cac02108d60d420c9c195063e064a25ac38910e512ce00c885c896304b43764303806a1b7a179c025060509061798240895f130463343bb804e0eea17fc2ff174512b6262857686570a1c1954481885a12b223dc5250ad111260128b22886f14a43ea418382e205cc0c2818317e9021e210808686170fa40de8bb08613140c2b18500860f06f490485c3060b47043af430384b605ca16ec51b0d5909ce15782610e0909b620e83a684831a342a286da838717e436c4191a3ea05820c0c0d513f1048e348860115c103fe1ec868e81f71ad431f40d98cc21662064c8230b7d031e534839e812f2b248e84083825a04bc07980831815024e35a86951331022e23c8ccc810715e41908133025a048c097831b0ae604c407f80830126037406d89bb1336025c4f286e703c2106406380d90b6603ec04580c905be1abc36389e910ea21e44388509056a4bf44e287a30d4617a425a860f0b0619c44f340fb81b216cc063812f0106024c06e8133025a036c4cd809713ca10643738123063615cc0c08191183a20e407d88048323020c04980dd01b6060406c80c7025e04cc096899b012e279420c81e10dce04c44dd80ff0af20c84091831b0ae6)) (q (ReplayFast.packedGroup 6 0x7044658067037e1ddc3cc8169025600f40d587e3027224d403f88b1040610dc4bf86e3056a133412f80b300a9080e168819c816704e448781a90382232c09b8041112e019c0df87770f3224d403f88b10ef605a409581ab0166249c49a843712fe1b8c15a8273099a247c132808f114902ce49a890f0352010444b81c11196019c3c28947035604dc17c824d13063cec7bc80d5016624620e0c90f0352010444b81c1034507463c28139026e097c1238c00838306a401e87850fc604e409b82a5052e0a7c02a812104be091c2a8892712b208fc03587950ef606fa0d4c78505d20b6c1738983126a232c1528898808306a44878137008207020d4c03d035606a448741aba4f61e12020c90f007a1e1493d8041035316cc0d48977085a17ca0d4c5b30b6e16e44c18959131a2bca020c78524f605a4417803d033e0104044407f81aa0acc14a40418ade1014213842d128625dc2f385a30ad225fa01ec785026a04dc0e883190406243c01e889703ea07b40f88bfd11be01fc0d488cb17fe226408b855113060eac4ac85d305d242ec7b990511a3e07041f18041109a42ca0d4c78517fa23d44878135026e049417381c10eee01049588037035226f415f82bd12fe02ce21b88b080ff00f444b81f512ee080c48783110f0a16cc2db85b91306256493d8af2808325dc37388f5026a1ddc0b492b1008222c415e84cd035206ac13482710086169448f897b128625fc314878c808323d409a810d0a4e14a44bf88f9057e06aa01ec203121e0c640e88785026e02cc46f81eb03e623d45fe897700fe232c03382e7037e1df43818453006e00f402088b11286149c086416b84d21332059c1750406243c0e88785026a04dc08b816b1e9e06bc47a8bfd00fe232c64880b282d7080c487878500ce232c543807e822f0094128816a81670b9c059826f0a66229203fc203121e0c443c2860b113204844c1852b0aa21534206895912d201fc45840b3825604dc03382e7037e09bc3be8169114a1d2c266811704c614e449380b312d1080e1888785038e078c1f68203130626f436d42b1a0aa415c35a905084070c441f681e303ce079446f81e912ee1b9c3e4812111960bac44b812b11ea074409a813704de22942998203123e09a43ae420391ea074444b82eb04de229429982b10a7e0bac0958785026a00f40d4877125621d14962811504c603544938203126914ce15b82bd123e0ac604788b084df1e1409a8139026e09bc299817d056e0ac43b3891f126a1e3c1018c01847e249a3e4cbc30f090fb63c287c9128e15441f647c983ce225c0f281e3038a1e143e4801910f22c3e112814e90f304d409b8e0a8f93158c47a83190f0a04d409b810d116200f476b8553844a2c3a206c5630632154c08643ed875630044ac407f881a074409a813700d60ba42dd81c10efa1dec38187c910f201fc1f686c9007a11e447a81af1eb130063c287e311162a1c09a8137038a071c8258f4f07ca41422a9c54d12d21e143058553130615444ac83ab026a04dc6098c010c6e249c12880b5001e006c1b78beb2099304e3028784980306c409b819f038a071c7bb90d507ca42fa5ffc31103ce07b40908bfd854a06725fcc0890aee14025fac565026e154c258854d130625a471a87850c5e18c431b897b124e17fc59e4beb88f228825f3c05b08420c725e0c4b70dd52ed628b84b70a8201825d8c51708be13f25d4c02f07660e7a5d1c4d50cf92e6e53d83c3030e0eaa584c351069e12dc5844b9183762a1a380c13700561c025a8c1e316a12df61058afe96ef113c3b64b75846605525b9cc510a4e0f5a5b5c10314e928be0198a2e93e30ccc4f845598a6e15625b4c3311649280e0198a0296cf0cbc92f46bf86621afa2abc3330aad14ce0ee853285b31b8416c4b6196fa216252dc01f14b5202e012880a96a303dc5a7c2fb039d2d2e1c28314969309fc11a4b4787f20eaa5a2cbeb0b9d2cb60e38054965307cc5a546e98ae21ba2506c01f1c2121ce00d88728227044c19f49db889e276a001c4d700051f560148017089e08543ea8a0c8edb1fbc3da876c93b7005c4ed486590ca1a02591c3e11719272e11e89ca8de70cb43794a6794ce2bea590c7bf01f92c2e3de87c123c62c1e3838b1a90a711e44294afba37e46c45c68a7102bd2a2e2278a8a81bf037c21c49a188f208f44d089d2939726843e04397865a16041cb8bcc8007000c000806306764742429c853086a1f9c3f791b10f122e1c10581f91395214e23c885323e52bde37086e30cfd2b862a587fc95b3167c56ac1f30be52b4e23c843491c311e447049f3865a00544f94a5d89ae00d4196806314ba4742568c7070cc926de23c83e1136d2b361f0838c959313648ab4ab988f230a255bd01d00623e9255ad1b123da1992558c6b50cf92ab609b8135209d2aae09b81351f992a6e019802b1df92a1614d81a094fb07c40444a798a961b5250bca17034129c60ba8bc093db0cb44f646438c8647ca534c5df0bc21af435d874294cf175c2e047018e024822532ca5b17f9298e11e920894c30ecc77940ff8b0248b407f4a5d86762f3207fc82509ae00d407f4a59806a00c47d44a51a04200cc7a44a09889e2822241c7f3090503fe23780ff06dd1716189857306360aac2e24a4f80662f9a3a9c4d7218115ee3a9814084f7) (q (ReplayFast.packedGroup 6 0x17e01e878501720a94153816902d607640d481b50036017c28e860b09f9081609b8e2e83bf23b43d988ac83b314641d184fe82d71e1405c803d054a0a9c0b4860b02d5074600d8b0e82a3089c0a841a9822e21e20c2c68310c2209a0b5c1d10611045e0b4878501720a7c15281210f0a02e414f82970fc6045c059c1c50165045e3c280b9053e0a5c3f18251004a02ec08b8283035105a60b4860b0f0905a601e85470a8a150c2b3878501720a9c152813706120e9c0b5817d03b20c7c10d8185031a077c0cd81b50f7221fc2ea92cb02d1077e0b587e3172647e20ecc0b90f0a05ac14f82970fc601540d78b850aa506a64598b84830b159c2b1815102aa008c576417d8f0a0a7c14b87e3099e01541228785053e0a5c3f18183001a08145c98155033606144a7416b8f0a00f42a3854115ca1e1405c82a7054a00f4184816b0f0a02e401e8543074e151c2a28567054e0a7c09a81371e9e05f443f819f009e1ee20bec135026e3d3c8288785039e07a40f3817d0352258c3028216835304d409b905107d201a4824889f06b6085a0bec8d1118216d4466416b826e04d4826878501720a9c152803d06121f8c3528a210f0a04dc09a80b9054e415c1528aab007a15042a385670c0a415423c9267118e04d409b8f4f17f201a444940b9807a1e143f18135026e068c0ec8221044605f40e381cd03be01540ea825520aa02e42a185410c1641340d082d325ba2fac0d440b9807a068c05c81d9044204dc09a822302fa1e140e681c70fc6077c02a81d504aa4154560816b047f182c826416b955619cc3c2842f061205ac1ec83f724ce28820d4c5450a8225bc4b98677126505f601e81a303b204d409b8221044619cc3c2817d039e0c3417e85ff0c0a414c16e82170352265a0bec17d0345088e0d181d9026a04dc11087850c12415a110c7850383068c0e481c0843f1e1410d8245010907663c2821f04120bd40d081af03b1087e1128784842f04d409b82b084072bb41d341d590f608220b5c60b0c1205ac0e8c4fd0a320e9a05cc1a305f61e143f18135026e07540e881c7034207640ef805500960b4c30582090c121814556904d017217fc82b82ff20aa414c34a896f132e18c423c8991209219ac3658b3c83bf1e140edc247043a08220ecc7850fc62c0402a821b048e08220e8c1a305f607440eac78503831f8c1288025038a082461b81c083a3068c17d81ab839e05f60f181a082d7182c304830882d324447b940d5a1561a54851407f855e05aa020c29f034500f63c2807f02d200f411080d4807b01fc3c2822502d2021401e87e30f0a0a7c02a807f0082066c10d922282d300f402082f50fc61e1403f81110273091c02a4111852e2c0206ac29704110216104878480ff1e1409a813700fe3d3c042825102f902160208135026e01fc7a781cb010a00f43c287e3128e232c12880d5052e02ce41d805480ff1e1408882510222021403f8041007a1e143f181350272249c0be88cb05c606ac14b819b00aa23d412f80b30f2a1e443b592a102d2247c15b821682d3097c09a813704fa05a20d5c11102fa232c3c289470082072c042803d01ab24d43c287e3026a082430286090dae260c0d58055059a0b3c458891901aa3f720bec085007a1e143f1817d041206ac0e0c22300a906ae10e878482fb1e1404289270082072c01e87e3026a0a9414b8b97178e226402a8025089225a42b38551130603042fa89590c6e0a1c4bb86510b6a4222088c085008200f43c287e3039e16cc08888cb02fa249c0d5805503820a945cb8bc7113225a42a8898312b20b9431b81d10d921e5c43e41c1924e1e1409a813704121814304828120aa0bfc4bd8633130506ae3c2829702fa06843c28297126a0c5c4938135026e3394671808500fe01043f1804b253e247a0bec085008200f40e787850fc606ac02a829725aa05f20d5c2470f0905f607a80410f0a2f1c12a8bf48223021401e87850fc604d409b810f128e2aac088817d048e015414b893501aa22c416a860912fe415c2ff905303531a54827417d8f0a043c4a38aab026a04dc6728ce3010a01fc020803d0fc6249c0be8297054e066c02a88f504be02cc3c784cd056e0afc15e891f12fe22c410f85290d5905f64938135026e339467187850fc604e449a82090c12035482b88b1051a0b3402a825f15c608fa042c0410f0a04d409b829f05f6072417e8935128e232c555898301aa22c430484371232415a03fc041007a04d409b8085112e07844bb817d00fe0bec0e481cd11963d3c0348b1112b101fe042889703ba237c02081d911ea066c0be807f007a1e143f18135026e057402a81b7041205947a7807b1dad01fe3c2827d00fd05f60208085112e076447a819b03ba237c3c2814700fe021444b81d911ea06cc020819b126a07844bb803d0f0a1f8c09b805517ee0bec0e682fd11962f2c58889830c1215bc4ac86af00d224647bc4085807a1dbc4bb81db03be23d446f817d036a02120bec04103361e143f1817d02ca07240ae820882fb01040cd803d0f0a063c3d0807f84ee0822020c90f0082075c0ea89770ede225a020c90f035200f43c287e3026a04dc02088970382232c03381bf0ef21d443c9807f052e0a7c02a825f0166249c13b816982fa237a059c25f027204dc11f407f921e04dc0d48041112e) (ReplayFast.packedGroup 6 0x4b4097855d01de03c414484cb0bcd15760fb86010ab915a62c881f70b1a00842b4458d8e221114409820b0b19179e38884450eb62bfa2e2c3e1073916462c8835503ee15e42b5812d026217e42e245c983ee16441aa85790ad604b409885c596ca15e42b58321025a0c4c098849f04ba009405e45918b2230ac0fb812d025e04c46118027017602f411b846f0b92111421a87ef0f124a2c14480ef0b8917260fb812d025e04c4051820b23521e1c9168439099603c42e2c5fb0ab9164661581f7025e04c42b480210142204c222820b0b1a009c611458d825a04c405d80bd046e11bc4d8458187020d422b7c00b0fdd15a62bc857308da04bc09880a1003e203a2aec56b0b89156e005884a8aab0ed40fa4553967209322a6ca8d0a7f21141134533825a04bc0784529971a002c3e0451787c62e3227fc0bd09bf10ec0504007800e2a5a09cc00702710ca60038328899b001c38744c3800e1bca240c00713f50e5e003839688cb001c4f94453800e292a21bc00713d910b60038656881b001c50e40ff800e03fa1fbc0070c8d0fb60038a5c8717001c1c543d1800e27d217cc00716d10bde003923c85d7001c51742e9800e2892173c00713890b960038c5e85bb001c4ef42db800e471a15fc00713a90af60038b668573001c35f42b7800e2b0a15ac00718a50ace0038b2e8563001c5e642af800e1552153c007149d018e003806280db001c0364295800e1a3a146c0070b1909ce003855c811b001c0464271800e2f12137c007167d09960038a1e84c7001c51d425f800e1bd212ac0070de1093600386f8848f001c37e423f800e2c92113c00723e1088e0038a808443001c8dc421f800e160210dc00715f90816003925e8017001c0054099800e02620fac00723a107a6003855a83bf001c50c41d9819a119405041d788c611a40304097800e025a068c01f01a202920e8c1eb032d07062608a6e837f130c05f41a982e207940b941858b2217da0bec2f7018105ae0b59015159245320b5c16922c2136c80b416989ae135480f41518f4a1fe426f40e189ae038209cc33324bd04de42091b1237e11e411e863d16c504d657a86b50309045e12d89448087027c0528523021901060e68b2c807f00fc02084d709b244b2020d13909b6448a01fd013200e135480240078f0a18243c28135000e00fc02080430c160352088cacf0b9d03560598fdd1faa13547e940b3a546136c26c9074810b0a5c0ea4043810a1e14021805f000e132c1d58041175e2b92043c7ad080502163c28043010a081c5fd800709960eac2a480410f0a010c02f808502420a5c3f180b2810b1e140e0804280bf0a7c94c4043808200fc0038785026a04dc555905709b208fa020c00709961e143f189470082017c02182f7010a012c5e14085950e1e1202fc785043a01063c282a5000e132c07a89470fc6082417b8a870342078c1688138807f1e143f1888b010e00fc04280410f0a001c26587e3026e182c02f83a916f631445bc83d6810f00fc04287850436021c05c80410506008c18b81b5182d021e01f808500821e1400384cb026e021c0da8aed189e0f4205cc02302a902160be821e80831e1401f821b000e132c05c83a90d8a149c8fd403f8f0a1f8c01f808500820a5c14f8055099e1abc00384cb0f0a04dc29280878752021a020c03f00822c0435540858f0a1f8c445403f8f0a1f8c445803e80871e1400384cb128e0a943f18209150e068417d804a807f00fc020c5ff0f0900fe3c287e3007e06bc0d98055053e010417a8225010901060208784807f1e14088803f0f0a1f8c2678055053e284a01fc0070f0a04dc01f8043010d02e63c28007026e021e305805f80be43347f284db216d017e02f84d909aa3f8a02fc7531fdd010e00384cb0f0a1f8c09b83a918a206845bd8b85033e0a7c02a81e703d207441eb85270d8a182c021805f21a63be485588851626113c41885a511e5017e09b84d91fd22c547614043826e43148668b151ddd00fe0038785026e43647f584d90c16432201ec6c51781001e3c287e3026e00f405c82a5052e0a7c1538169035205ac0ec805f18ee045c0038043007e01540d780d5010e3bd486790a7077223e40fa81de810f06a43c280b9053e0a5c3f1803f00aa06bc04340d583521e1405c829f052e1f8c01f8055035e0a9c01e82dd010f2e140a8403f8f0a06a401e80b9054a0a9c0b4829700be31dc01f404383b229ac5ec8858807f1e1410d860b09fa145c8fd40078f0a02e41538297007a183c16e82a500be31dc0b4816b03b2001c102803f11f2010c34a80870902077a043c03d0f0a02e415282a702d205ac0ec81a90fc604dc1da83b921822f248554043916e252c02188fc807f00f43c280b9054a0a9c01f860b061100fe3c281a901720a7c14b87e3035e01540038205007a0a94153816902d6076430782dd00be31dc5e48087007e10843dc40878f0a086c09b80d5077224743098949003e0a1c04f403f916e252c01f889c800f06a401e878501720a94153816b052e183c16e805f18ee0a7c14487e3000e04dc62b8c5b1d863be477988550d2a218c42b88b70e7a20740728221034a066c0d785ad122a015417381d704be086c49082b90e0a1dec0df8067010e2272110c03d0f0a02e415282a702d205ac0ec88f9033e085e20f85c91795)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x481a395c7f30e551ffe29b86e125a51f8e1fc8bb68fb71b845ae4747881e14343f1470b8a1a12ac3ff87db0e8d01fe37082df0e1601fa343c68711190c5618a84ed0f3d262601781f493070efc030497f8666088a4bdc1bd00d925de22e8442918f00844634973865e087a2b9c3ef0ae509be019826e86bb040c1ae496f891e116622c806085d300541744969843e0fa459349638996018a3a5c36d06d61d2c3144959805223424a7c44508850386093812501c1252e1df81d68e37215c1d340758256049403a871b06c10fce1fd83f29293147c030494587c61c824a1c02723f110862108804926b148c236493388f22bac1b08a7f0c2a2ee2493c0250ec9248626d8328923f0b0c17d80ee86270dd418941c1838219a248ec0551233072412b4915876221ea488c37516c50cee19d8062861708f418547bb8f760d823b5c3e300661dac1a9490f80661efc8ea82bd0022158247ec03314d91d4e0878adc843b08743a948f9835e263402a48f5898a19b2479c59f1486166a387c1e5063e0c4432346298a921c3a2b7c2ed02ae055413b8628886b15bc21a48ed876628d246fc22710c22152099c445026523465658ae90702152444e48cd801a231e22e83a9118e0d42465c5512609231e1a286fd088523061f283b325cd1d7613a875d034522de13a825d061a08d214fc4db03e9093e127829f041122ce00f8a5b02aa055c0f580549163007c5ba48ad89360182452c283032d227e5ac8041033d1a5e0d6869715212276010834f06a2106c0eb4897819a218a449c0270cde02f41c8c0cd0721222e23b8bee8a6705d4299483f9bf20dd46ff42cd804a20fc05280a1186e0b3411a45b18772069c2d848798342067c150829b10f1221618c831f046921fe1d882dc82271efc97c8113171921f627b8b8890af003442b487b87c6099243cc1c500a921d61e484b28c3b1874400822290c72f6c05046e983961ba44dc44bd897a028242bc10317cd212e9418f908fdb00343f6835282bb08240ae81a0906b094494e483186620ed415a482f83ce10aa0c7c283031d119e013838115d22b2c365854907de119c03083c306951b5e2d981bd0d6a240c49782fd0dad1ee62a184008d571ee4355481385fa1b62407c45926310a162c0921f007600341428abb1595202e2a284f88ff731fc54847f9858a0a8c02a47eb83e6165458b47e389560cdc95647c987120d423dcc2d313111ece218852d04851eb62a480c28f57147c211806080bb0b1c02e428789920a1c336408188320202029c52700a60432161c2c305de01523d0c4d503e91e668f1922510c207fc91c87978c2e1a023cac45500c11e4e4f08a9109ee0aa40914791874e059c1d44083865e020c5b1478f801a1e1622a84c706a11df601689f68ef700546dd477998a2125401386a507ea110c36280868eef131420e80608ee3388c71982151c151dbe71c83751c750e56198821b237e10b41ca8b8c8ed70eb413243f387e601820bec17d02411d9e00b8b4083c343841d990fa81030784040475d83420bd4025475b804e268a3a9c2a50346012c5e1475184b61274581843f005205cc541875117de165c3008a3d0ca11d462b284c50c0219442e587fc81931764064821a8e9b3a3470b82151c811d2e20d8387069d1d1618b827d00851c8626a82948e231a8c2728060807300e4520404180720102387c0391611075e01c81d6807b00e401e46eb80721baa381c03917691a9601c86a48dfb00e45cd40878072021a37cc03916951bd601c8a648de700e43d546f180722812364c03913351afe01c8a1481bb00e406e46ad807221d2233c03908cd060e01c81828d1f00e4445466b807229aa32fc03914f5195e01c8b608c8f00e44a7463d80722e12314c0391165184e01c8ba68bef00e45c945f580722e9228dc0390a35179e01c8b7a86fb00e41be45c980722e82269c03909a516a601c8bc8809700e4025431580720c520c3c039030d059e01c816682bb00e40ae40618072018202ac03900a916363a6844f0cbd15e6019800a8ad700e42b9856b24dd15ce1df83a68ad72ed41d540c789aa031a2b4c32d0abb0d0c2a9d1c904450c961f192e686370dd40f4422989aa154c1cf420180260b6a099c3710f5104c68d8821a825f0ec41374071805e20d201cc0390c0a01c2096c179027d01c60388609007101c601c87eb0ad615cc1008071189204b427e812f102504b6098812d007202f460380271846310c3f58c0b0266182c61584d924ce11e452f80691369080601c85790ad60804013860b093d04be1058039025e04c43fd80a10ad208a460884450aba307a100c46f04024c4c6014201825a04c405d8037046e16a401c831b064a16348d581bb0ff608022c6c0390fd61d8c9168c0b189230a42c645a98072202c60a4591806204e22c6c60b1855157661f85a9186500e601c8c1a87770ccc1dd455ba44a089a299c01702850eee2b78438807315741dd8039184513fe21d80be89bf0cbc2ad4313971a020e8df821a807315740418313025a04c400680bb00e210ec11b801100720cbc09780a304160c861028a768627020c2ae812d025e04c427f80830aba04b4097813109be00942ae81f706420c4c301825c89bf137c05f40838aba07dc18d8313010614cc54c4569825e04c422e87208abb30ac2b4800d0b92) (ReplayFast.packedGroup 6 0x6ec2e841f3927a062431c854903e60f0c0c3889c83e706240f986390a92107422c843b101e061a22cc4b708b110ee56f8188883b18e40c4841d08362b7c31c841b127a07cc21d83a88c7307cc64c893c8bbb26642da89608a3745ac8b785d922c5123e2da87c28917168c47d43a5890a123c4c183a5091e12144c183ef06c625bc1a543a58ae613841d243778b1616d42dc890115c223a20f9c1f315fd0b8e012819283e724f4352858b0312122c24e849b1306009c53c81f305c60dda24bc3331d010b8e19982e30d6a3a021bbc3331d090b8e1998e8684cf466435a919a83e70ccc35281f312a2263c1338e7e83e707cc3f58b1106d5099e2d385a3120226640f582d3092e1aba0c4c987092a062449e858b0666261c35286bf143a2aec54b832d093a44dc35a8333065a427c0ba8f91037a31d448d875f03ca073c8e0830d061e0bec57a863d11a60f6403483a7009e22820c4c93d0b160ccc4c386a50d7e28745738abb152e0cb4004832f08de146c26983d907de0d8c0dd81e502ca072456a84951a8a350c7c8848b093a018489b86c50d6a2bd44b3892f1282263c4158827095610542ec85dd0e3a21141bb912f00f218e43e3818905c6099c38282ad00a92b9e1968333092a44c255dc58b065a0ccc24a9138952f0cb41998495226529de49781f91245261e196893f865e393235fc5630ace15942a085490d7e2a5a3e1c5b9123511463e192ab08a11f86198832f0fc124f656e8331065e125472f48e586660cc48be91770b1645fc8bc8a790bb21ad44c748d7a5962eac0f9816e8b170ccc19882491cde125458745858b0a261c49f858911c916162c588d70b0a238a2c5c58b0b0e24f2456c281157509263038b0f049231ec2b988ad09162c3a4fdc029242526ae24c89fa8e9746648ce85d9232d13961c08a18860f06f484f4249961e0ccc35285fb065a15b427286070c02182458091331f2244dc86f8ae5075614941ec8183213e06f411e87d1060e0a24573418389ca0eac2b68ae50d923c4489a9131004e134c5ef81c9038a1d2c53b828900aa26ac124818320d12c3e3038afe90e321c40534b0986622c161978e5e96030f0c36f4aff865e0ccc7304afd8c0e398217ec2fd03452bce1c0819495d731fc0d1457b800a069c0bc857a93070f0c4c14ae5874e27541d44ae3944a427a56ec331066639ba136c26d06952b661978331065a117488a4ad184e62a740414a7b98b229ec1b64ac989ce0eaa561c3b914fd192e3258bce958300546db4aad8b2a2ca2270c4e909c12aae4f983aa90272edc40986d90ba20c445c04a99865a154c19f4a9780c20f5c2a083a4942b005450a4a8d9b82004c7074a81802e385253fc687067d29ee1c280608a2b049c28a8b948dcb1b9c37186e517e106fe25b81be902f11e440b4a778dbe139414e874a897f1b1425f806094df00c47554a6d806a00cc7534a6b8a9e1b62532c1c5052e015252fc3310066081252ec03307c614a2527c56d10c5292e23c8973245a30a2521c57117a20dba520c3e30719274e23c89d2947b008422e876a9477005c216439b88620e6a19ec01916d503f63df92f901fa0cf2161c3b1043e4be419e427d84fa0b0a027c04f16a9215e1698c7e809709fc025480b90ae4c4a29fc6550a7e18ea17fc2ff01de03dc28e880a93df08f44f74643847a190a146c17102e605d40dd828c946b004c6df49af850630ea2bcc57905f10a3603689af051908060168200945f04e4199821e832308f40c84a258376134a510c75915a103fe19980fe943f08f40bc819183222a82100c1a7040128764c686da8ab713542ad4a1995b2166218bc31f062e06e431344e189c2018250ac3b9005607a24f6c5430f5627b428c83a32581284e12d929292d3008459a491f8622247a3d9c4a30f6514a61978528922b0cbc4b4429f806a0a7a43dc03310f523e6019891491db00bc47645b1802a16c2463c1b311f11c66019871890a30cbc11340e1806a0382388c4ed0e21034611580d0899f007c267477b89e6231a02cc01900b11a1e00b877a8223071408842c985921a1a3d5c4bf0f551bd600b8850885b0cbc21644cf899e1bd2333c1890cce166a21ac333086908a619983b5005e08a20f3c1e70646073a504c5490a9617522adc55b087112f625b84bc940b106c20189fb891201823d9c5050f65120e29a848293ef0ccc09c8b9c890712941ab840909061e8a4fac54705e203b4090474189da0eaa36ec98d0db904a609485350e81127e2a0849e93e714642a0806093db14642a192a493bf383c72981791c4927562a184e507de01824d5c215034e1fc400989aa938b2c144b9461389d6018218dc015063517d62d483bf0786184c2fa83aa9387009c62c44e389c6116c2214299820a0a6407749bd89ae0a9a446c67906b61274013825b05e6270c061859705f619442e5888c8e6b085439a87f0936b10945b749b3a5f248b450449b1a632494c20e81d685bb0cb41ba82dd1642087a2c6c3b10b19268e26087c88fc7159c3f1499b854a08224cbc02f076609924c8c317036e21e20b7c02902dd01660818058911b0d6c24e860115e61942142c3810b32198433184c105091eee3dd8af48fe70fd41f7802103ae22741be83528e970684348852513650d0e1c0874a81f30cbc15840498e264724024834301f2)) (q (ReplayFast.packedGroup 6 0x14ac1df83330d4a49bc2f883c50756099c2a2854709da2f4c280826b06f2049431785f9018a3edc7df86951f7503163708349018a2244447889b1102143c251840b0b6a1072062c6e106660cbc09580c512ba254c20c850f094611f2092c333024a0dda1bcc33306f23a02092c349024a254c0628890824b0d2428784a3024903160958069118a233c28784a301890d2644a895700d22322092c12512ba223c0958348824b0df444d8881024a03121bec12b00d20d2446743779f723efc35a8fbc86930ccc3a580c512ae18dc318892517ba257a062c6e108160312135c3331332259c4ba8965131e234c45086e30946143c20c812500d21f847db85d91f69099e274821986fa0d9a0c1c08100a62bfc98283c3077e0f14010897708ba13843c2886281b3131c43140d7819a0282062c53b0b6a1f82029c05301020e8c062897715fd031606c85510a9e0fe4295805307460204196832f22360cb41978333222e180c88f80c50c0e1ad489040c5865a0cbc1999117088626144ba88d3018a22e407880d720050316199832f013a024449188a704d612a4062872b08fd0366029832d01b20cbc88c8333222e0e8c20d80810c0e180c2219121223e17f428f911d0d52018434a84c112e2264c31a8631125a192c4cc40d980a602041d1898301b22bfa029c3a30ef2014a049c6b5030625d431a892e80a70fd40408053087e0df463d405387ea014c4c18c7a80a731ec2b680530ce60fd4352841b07b202041be821917da0b1c3d48be508c21aa433c84970ce60ccc36a8e7d0b0a05d433983330692099c86590c9012643121a4c3331f763edc0498fbc84cf0ccc0de8c750ebe47042e192c304cd086656584e5001a268a029c3f50d4a0e8c040805306fa260c21f80d904321ea4163835105ab003456542c786662fb473e84970666064c73f83331c2a17644dd88e28433014c1fa894a830726544b686371255036622a844280a70e8c3bc805280cb451c7cd81bb037a134c855405381b20ccc19686a5226644e47c8806500a606f457140538ada014c359832d06663e44352913307b2020400485c310561c7403c810f0431014e1d180530552060a029c3a303060b1c029931483071a4416a8bd680cb03641a48183098201921a4c32d066644e443e808101b2226410cc66f004e07ce26380bc80cb020406c8183098a1324032836c83070ddc04083a3065a0ccc89c8601043244dc0f98183069107ce0f988a886ef02041d180d90ada0cb4199913907ea043c33787770c02086489b81f3069322bc45c8631116908664c2896b065a0ccc4be86010c6244da0f9c32d06663e44352913301b212841ec8081001207cc84f843f144a0e1463c87e5226107ce285832d066635146a18331001206f403c871d1056170c2e0853109ba1fdc3d185db2261060e06b8a55200d0366196833301020e8c1fa841b00c2147c2218f912272149406c832d06660fd40c181878c0244da0c1c6a50c5e1b7206cc32d06661a9489986910c1218042fd828921be44dc0c1909f037a47da040c18706922aec0c3841506920ccc19686a503e60ddc1fa83a3152e0d8c040843b0d6a125489b84891356086429283eb0cea1a544bc91350bb2036489743eb91fe262c4c085b70cf6245c0cd893a86ef07cc199832d06921a940c383eb06ee44ca1f5c3490102061c1f586b515750fae0f98349030e162c196833306ee44dc4d58ac910ed0dde2428aaa83e70d2435280810876061c2c584050836108c21281f308f6114455d41f383e60cc419788d511f623c447583770a760faa228c42508360d2435280810d6610ec228845906ee0de42da85b70cee24c40cd890887d70fac3ef877488b3061c1a486a5152d1146212841b06921a94040843b030e262c47d895d0cee24e40cd89130b762a5a1bbc8fb06ee23c21bcc5dd1315086621289b513e6018447b85250cea23fa040c58b0102152c4c686490db1070e4c681c28103105421d81870b160cb4199832f120211ec4cc8081131e26d435282188103162c21d890108f6266420a8187065a0ccc19780810433448488b86950bfa4472040c43b120207cc47386a508a20e8c32f86f112ca25042c4840b065a0cbc02788a106f21f2c3cd8219107202043ba8069091e234c0f18b4e88a3162c21d890108f626640f988e7065a0ccc1978985009e1424450841907560d8c4a0803d0b12259c1bc84ab08a11056196858b030e4514199832f22321a9489f91310926450c35a8a79087624044da898f03e6239c20a89410cbe0d8c1d54415865a0cbc2c485eb082a20e43cd83788877061c1a48ae706660cb41a486a5034a067c443858b030e1afc3fe8bd303e610ec22c913322721ad489b85f9226a1a544c585d90bba44bc1b1859c88b312541a4443b933216944c74349930e061e1df83c30692061c32f83aa87970d2425c838f092a0d2425c833106660f2c24c89831cdd0f2e1a483630cbe0eac1e5441d824a1f821e5c3cb06920d8c1d6858b06620ccc3cf9175083a204c472441d91ae2d6c20e43cb86920d8c25c833106660f141e5917500c2152c21d8bb70be110ee2e688e486932cec28f84b700c2126c59d833106660cbc1a483c515b245321a4cb3b0a3e0d24314870307560f4a20ec3310666001483a917722ea42dc791857b034e175c2ec84f522f2) (q (ReplayFast.packedGroup 6 0x16a2029c421074d00261f78aee800b0204199832d0d4a019c02791331a8635147c89139074e0ea41ec83ef07ea132c50e8005213e134c029823702ca021c86f8009022e44da004c065009e002435a8af5026a2544473882b105a209c147828b0e3a1e24422886100ee01e48d4863f0c762ac40ee841304d214e425385130e85021e0e281c9065a0ccc0339133009e094c122913714ca015435a81a105a625444cc913116de168c4c74053865a019c1998005213e020489c86a5009e0e9c1fa8a1d004e44cc0b8818906da014c86f8605226e17fc256809280a70cb40338333000a427c04091390d4a013c1d383f5143a009c1d484cb07b244cc0b8818900ca0cb41998751018244dc35a8135156629da002c067065a0ccc04091390d4a013c1d380270752132c1ec913300ca001486f8087051227d409a87d1226e08dc0294087865a019c199800521be056435280811f2244cc0d181a103c6073c5f18087065a0ccc89c80c5226d021e35281a302b206840f181cf17c60bec0138053893a030a002c15900ce0cb4199808122721a9402783a707ea009c1d484cb07b244cc032800f0c0a44dc0298af5026a208414491ed0342078c0e7824f034a0cb41998005029a082c0a2906880a70cb419991392266019489b86d500a5020602783a7004e020412486a500ce013c043885915960b1c21f837f15c9021e35283ef07ea092402786df14f617c45728081140e021c269843f178e07ca043c32d00ce0ccc30490df18f2128402783a90ce6019484f8087120a242c0d189130a1a0a2434689f508221f4448d88bf047a0b62043c04f140e2f1c04384c70992033c2c281e5032d021e12480bf046e2f8c3638a1681031a9402783a70d8a0fbc1fa8027010d019e02783a7009e0204274806707de13843ee826705ad0c1e18c81ce85af12143374267890a0d940bec4c702fa02f2033c5fd009e0ea41d382d7083e138410b819f03de019c1c4826706950b5e1ad86ab009e0c1c61c804f065a0cbc8909119223a1a5416b894d0b4e262a183c04f1872019a0c1c29303fd019e1ad86ab009e1f74032832d065e44848019119223a1a5448b819b12760a4c30590da80cb060c032804f00ce0084032418383062bfa16bc04f11fe122c47742c987ea0b220c1c065009e060c61c8adc83070194010804f06ce0fbc1fa81d703060d32164c02107de0d8c120c1d70699019e22e835280cb0904196832f00ca019c0dd8f8d037a0bcc84d424180ca019c0dd832d0666134c30182c880cb0b5c03385b30376013c196833306d2134c1bb82410d6a019419382c9860e3e42120c04f05ae0e9c1f781bb09a6019c2d983a9034609040cf832d12a20b245b78999131e168c85181bd1f250dde7cc81bd21510da616b81bb00ce16cc02783a90346090414484cb074e0f641968333065e445c88f835b22421ad4341885b104616f40278951065a0cbc16491190b46266216bc331065a393a033c32d00ce0cc416b912703760cb419883332246181c8968369065e445486e81a3033e0694379909d0512180c2fe912b225247cc3bf8783103a49c489286950cfe11cc2d64369865a0cc4199860b22450b5e03381bb065a0ccc16b9133010213c427981a315ae27d41b4860b21c50da6196833322660cbc88d81f705560bb49284367809e0e9a16bc32d0d4a24fa033c04f00ce0b5c98c846b06660cbc1b3835b1cc10d9e199832f06ce11748ae436788ba0d9c22281bb06660cbc8ac90eb22c21a540278333065e16a40d1907305121cd21b3c04f037611742348609074e0ea4543885e86b7013c19343498f220d3a1a2c3a707520fc427042d78662019c582418386ca003a033c06900cd020602783a880d31174027931880cf2b743528496809f013c19883331cde019c04080690306108c1c083cb059f01ac211834506fe184c221426b804a484a0c1c96900cd0206027832f01020cc472f412992ee117428c8543259902060408066818b08f436b40818f4e1254337834513da110a033c32d009e0cc4040841b0666448c033806b079e0cbc98b91148103013c19683310666448c19787a72229019e0278331065a0ccc033912280e7147c3ca406b8a32147c2214069809e2c22033c32f092a4452027c1830c16013a029c6b51235013e09480530102060c4f19305018a0cb4197826b03462b5c0cf82ab009e263417680671212243448d88bf1206222431b80691f320d6c7c640678102014c062812904d60cb40c1930513c6068c56b82ab05da067c027832f00d6223c46180670df63e32035c0530306278c98280c5025209ac19681a315ae0aac4c6819f009e0cbc0358f8d0d4a26d41678f9480d701cc0358880859f16ec2dc898e84d704a402981a313ea0eaa10cc427100904a6062832f065a393402980810252108c1b341298102014c1b3805301022c0c19686a503060eac2749305178e138425089e30a3206ec06287ab0df21314263882f0c1617c413582190512068457681e308f61da44ef8193039e1b9444188e31156236c46e88d91176228c16b84190a2201a4094426b865a38e210cc32d04d631f43e88f69214208642ec90a284d70cb464090a4830731ec062c0530102060c0628345004e0da2133c45509c108664ae88cf00d2226a092c47b0d5e0b3c42140c58306020402982190aca) (ReplayFast.packedGroup 6 0x37c46ff822323da05e4700874f08f50e562658098851f1d6411f4285a37e086a0d5c1ab034507060de811681ab0a1420a81c11bf6107430080d50bf20d8c280850907ee092422291e3244a30bc2518e05042a104c2268aa105160a3c11c8df908ea143c1d6834b06a60dc400883948a1f25fc8f684d50f42025c00083db028605dc6068c090e85142e1d08b39049914261b1901f0482243c7a645019fe6086c1208021237e47542b08f3c844f08144f240d5850a37ec0e084150c0210bc7ee80d5044e3f4404c8f38850b10540e08dfb0c06086c12091bf23aa0d8c142901688ab17e40e0441d8c0a070220acdf7062613c40e08dfb083a17e420a8dfb09aa115220ac017206e1054820441d885e37ec06a841d1fad13d60198944883b0ca4000841c89e337f430181c089bb472411142bd80660af2264c00b0f690c4e1898df688230e8c10d43fd84362ad4111431388220ff2002c00506251306002853e897700144bd428d800a0a32100c005040104c60028130897300142bc42c3800a0b0a25bc0050a9912b600289be8953001446f40c9800a0322190c0050641001e0028006894f001432244a1800a1c02229c00508a5126e00289dc85cb00141724499800a2f8216dc00505b5125e0028ca28917001429742b5800a0ad2159c005056501b6002806c811b00140464489800a3082138c00504e1097e002825e84ab001412a424d800a0932123c005048d08fe002823e844700141114221800a088210dc005043508160028204801700140054473800a204222cc00518a911460029202883b10542fc8fd8882b0014227855316810ff63038dfc85630014158415b800a085411f853d0eb20a240ad8928879718040e043a39046299a0e0c1c11be5089e0028381044e0fdc912844508b200342c041c18382381a10fc44500c5070624483cb1be2087c0e084151bf60e8c20e8dfe87472bcc2288e0883830014244821f085e0c246f88dfb074617fc0e08e09047e135410d87071082064c6fc8e0507fa37fc23c817908e6327a0e0cdf1074637ec1e58489043e10bc18480050bfe0084704823f09aa1d640c98e051bfe11ec32a81790026050c553820b03810f3e3d08abf07ed0e8e002821f09120f2c6fd83271c12135411392251bf200841c2c479138a2a74219421f9be20f2c10f83a3079e0e12094cc39092a04a43d343cf8c1637f21d1c3cb1be2087c2ff85fd0745087e002821f064e122c249902b079e3fd2249cdfb1bf228f46ea448b8bfa37f210fcdfb064e182c80b8005043e475410d91bf050b00842b08f42807700ec90f828516650e162458179070a06446fa448fa3c60922245d02f000a0f3c7fb4385a05e0e147fe44899c0e37c42fd860908290f2e1e58df688ff1ad41f08ab10b7a168c1cc447d800a087c8ea8227244a25fc8e484d507621b0c5578357185d1186002821f14be3d2a228cdf90837001422843cb8796106c6fd84611c11116622c836c88f74c5c6dc44738c6618dc55384bb153d118626a8e01065200cc6ea445988de30ba22ac2f71c09114623c855a8837381c20d8df288770dc43ad443587620c9220ec17905b208f46fa43fd87fa37fa20dcdfd1be2182c2fe841488334c4c7664415800a08fc10d91b11bea08f43c48e05235608540dd869d03f5104e002853c810f021c22281dc86370ecc017831a882337ec6f88e010bf619742278e048817113c1cb43cb9c0e0f2c6f9440590fe409a1e5c609000a086c8d88df5000a08f41e543eb800a0f3e10a823d0abd0f2e8d581bb0d3a480a1d7d3131d8d0e8e8128ff5070b08f41bfc17905b10df63038ff486f308f416c4199833226bc05dc0bb172e03021bbc47915a105be002816f150606ec11b808d08a60dbe1ec89a686d319dc2d64367800a0ad434a83ad157a187a1b1c3810cf10d6e3778b628267008c5858132866730b40c68331844a093c459432f804611ac05241338046214c0998b62865b009c1a14327804e2342164c65305910b6600283ae85af00141dc855c85ab00142af42c9a37e46c41af8c6502c10b1e1c0896884f7111426581dc84d3096c4dc426786ea2852129c3e504c509260028226848b0eb41b885c48483001410f420793fa0eea0f9c41b1291077624a84428313111421a416589aa26220a6c1ef0b9d04d66e58e55076639ca08bc005141d0316593897281873d2c1f19022810f0014630408184160122034d22510a1019e0028799044d013e002844f0c390016198832d000a013c7274065847a279c8d5404f80d20cc419980051cdd002616a8b36800b019c19783331cc2013c1d3804f000a15cc1fa8009001a0d94120400980ca00240028acb010e02040d480c3033226bc06040c3809e00142b983f503ae2162043c00915060206043800500ca2b2c3528067058d019602782c900090026040833300ce3a1c062800501021a9403380c300520024521806502ca04d45e5803b04f6045a09ac1650052290c21f8b0315f20dfc37f8bdd022f0ccc08b8e7d11ce263c2c3899480cb030c01480c50102290c19986a500ce019409a40c3818a1a9406182f5039e0c7c0f1825d040e0682061c0c3018a020419986a500ce01942b881359236045e74086b51d09031612d864d0187021c98a80050d4a019c0068acb058e0dba049ce7d02f23852043c005009e)))) (q (q (ReplayFast.packedGroup 6 0x182410084651ef63abc009802d04de3e642fc8f9703a63e4a232c20102de2a3420ec03101f10f461f484ba86d72b4c54e8b62840305bc304836b04020db63038de28403005c3038e3f1b8e10ec74285f904010dae29e8ddb1b6e276c23289d3050f37ac0f4c5f91bd9079e22783d08103020416d416f82de4c5c20e41df83ce067a0d4c1ff1c8d05be29f841d08322b944c1816f0c1217ec6e08e391cb2074c72a416f802e14fc20e841915ca260c30481a90a7a22f433c816e835318240d485fb03be07a40168ead13b63aea0f4c01700162ddc6f541df883a17ec00b853f08322b941d686a50062077c0f48027088a0dc41b5836d0cf20fbc030852714320a1c45680a28a7f152c20e86a50a7e00440098a8d1b6e373423181bd0b022cc408b453f8d96106c29f802d07fa3ada0b7c54d02de3e0c1378fc08a971074365853d0a9615360168db68a97005c29fc16f1bc914f60188a2a8a770d34265821e8a7316043f9856a883b107400b80131b863934299c3c50d720ea427689b08a570ff4731441d835214ac30485330a6210744ed8a1b0a5d14ce2fd841b1f4514c600e834f878a1ae41d48167069d14be0058b768a57180430485fb0a560ac40168f1f07d63c82295cefb0a3300b415844938026370a21dc03104dd10767c6841b80620ac220cc3f50e810ebe11e84a684df08144f741df8062077a0d4c6070352398413786cb0d9109be2fd826e859b201c111426f8c1238fc6e382019d0639fc0e9c215040106a60d486071bc6180430485fb037a074c0bc811683ab004c6e341d3a32e44048ca823d14c647d455041a995fa181c3528e80833300c40b7c20513b101361b8804c822306f457a40c388f205ba043c1d3010e27ac061841b1bf606646ea40c38c06021e04381a90836074c6fd841902224074821902d1e96030c1374111822237e421d81999c1237f42878e02822300940e58919138e2b3c0888a6b1881021e0d480870bfa37ec0e9819903ee375401982cc8353066420d808703a637ec0d481d50a32381c2248025083a0ebc6fc843b073b00cc1f1839c88773d347a38acd1e8507560d48493010d06a6043895903a506666fa81d503a60094128817302e206a40cc41d583a6021c20d843b1bf607548008fff1fe63cf45208a3d1fe907560e98025089209440ea81728a333f747ed8fd11e7229047ea443b887637d220dcdf103a6106c2fd83ae89e307f416d43af804a0eba230c7bf23aa158220dc6091be910660e989fb010d0ebe7029313042a36e4009828c873b11ac0ca931906e20eb41ce42cd8042117498c82cd075a13c44bb432586e225a2189cbbd12e509a65958972825f0044158408783a6021c20c812f0626404c3a890031bf60094134900d1e7e0f84137c0330e4105a600982b0825f1064043812f0c0a37ec00b840d00663cf47a289cf0bf22942097c12f06aa0ebc6fd412f810e37ec097826f203205a47a08033065109be0e98751083104be6f8808703a637ec304812f064a3d02097cdfb005209bc00b87d50bf604ba137c0171ff209bc79e4419810e10646f8841b202237ec12087bf102e3cfa20dcdfb08c2381c00b847908360abc7a64461802e37ec230847904821efc40b84810bf63d22289c479098510666f88df9083237da1b7c50b06de0eea287c4d505d509be1d8826e88ab1354153443b80521124128883503ab06a40e48a6503aa015220cc1d31bf600a420c8033005e115220cc029048228c451b8418825f37ec8198a51025d021e043900708763f52284c215051910ee6fd83251e85021e3018086882b1fc4202c2050f0d0ebe7eb8fd111f23ce20b7c28515b5021e0e98dfb02de021c8038fd5204a005c1d78405202d0ebe0148414810f05bc6fd8607010e40441d7901d206a23e47a543af9bf640440e990350a1240ec7a582538066094a146c249047e478c3ac8730810f181c0b781d31bf6021c805828d200600941d7900d09621c9448c81cb1076191a146d0092026402c0e980290a12403414686b5046e13042fe900e810f37ec0b78df1010e090497c883f08760ec4557441987661062043c16f1be2021c0e9450980521ba439289b9039610fc55685019486173a278c4cb03e911569898ea6810f00a424a808718b212c4449443b9e8a0c960198a2a82df05bc0e98dfb064a400c805802508920ebc20e900c875f00944b991d507c201c41d7432582de37ec6fc897323aa38041d883251ba910760e58725067f2464323416f9be2074c6fd8029083a074c01484551be205bc8089043206a182c7ff85fd207e1a5410a85b126263b4a0b7cdf703a600a422a8df10bfa182c0b7833f0de640e481e8ffb0d2a08542d884f0867f1bcc818416f9bf617f43058017048208fc97c875902de0ec421d833e82df40dc8198ff902de085429944f1a6263b3a043c4950f4e1d6c4e187b906e2021a23dc869043511566fd84550c0e401c80b902708f60f8c7a1447b9e8600cc13144559be2074c6fd80290c0e10768038415a04e3d0c01983cb946e0902170c3e10e41074e6f980d589e203546fd841d08aa0f2c20a81d31be10a2e009800683a737fc1249225044647b410d91b102f237e40b0815f05c237d4704823907ee30bc2518475181a302470282150826205422681430516074c3a1850f0002101c390441581aa) (ReplayFast.packedGroup 6 0x21c31a811581be0fac04385bd05b60a1c08a815106f7181c2ed4151847a054452f863c82a308f4386823d0ec61d8400391e3154246a410586071e4617c48bd41158b060cd40a885cb00660f8c52e8a5f055e097c3b1847108ea49643768077a35601e403b823b022a105c1bd43e7837a0fa420841518ce611e415783970f7e48b40038b6317760dac569843908120f9c00e84ab0a0a31b463481508c7b1d8c38645c594be0e5e3b18396850f0a1c2de803301be0fac0438a5f0ec60e5c23285c48c73180473546358d2e39c22f8c46b14450a1e06f83eb010e16f416d82b100560a1c3039213004e4532143c0df050e17c43008f29004e47fa143c3970ec61d8491691e3170e1adc8f9820b05120e6c143440b8d2e45d21cbc23d0e190b6e1cb82db08160b6c6ee440b86da102c31a46378bf63aea31ac5fb1bd50e5e16d80df1bc10b6e06f83eb010e0e5c16d8e4f0552181c31a80330032184426593151096142a31ac1ad15220aa4019800b0fde012a16dc63501be0fac04381ad034a181c1cb82a90066002c16d87b5041618dc5118445168239fa31bc03305b6082c00587ef073518d61cb85bd01be0fac043863505522a442f489ad0c0e45dc00c895505f60154065835d133a08b4222865922f518d606f83eb010e0e5c1548a91035a17a44d68635041625541ae82fb0196015231ac1a501be0fac04389290eae48b4025c0190c2225541cd84cb05f648e4025844513390e6e5118b570c210e5e2de80df0c6a18dc6e2433787c600cc1cb800b14ba0abc3eb8337073518de01984650bf6373a31ac5bd0056119400387630f0e190c2e246338bf639622e2c6010bf63a822dec6091bb6037c1f580870b8a18243198011000216f451a86351c820aa454889550376043c58c8763262a1c7471d83e300f118d630386011c7e392419386291c7518ce00b8e388b8b171430484b91bb518c61548a9116a206b2314c285102d187626b803507c20a52309c3e525cd17c63009154832337ac0c88dec8bd737b46ed899f17650fae30383ea8b0f1c1c3c4864287d70fac2c38de28bbb18047de458787d6161c06f85dd1bc217ac6ef816f08f204f441245eb80264c5c6db45dd87d618246ed43df83ea0a5410d8063080e0f7c8df850d0e8e0d7c23892ac87d7161c009801701be0fac7378e511b8e4c4c01385d11cc10de604983790bb7180474245d1921e09022b5c769014114fe144841287d70fac29f84d7013114fe06f858707d614fc2e285cb03ee04f431780110bf60dac4e4856a8b97180473c45c581be16f63048e3c8a7f005c2dd83e309ae492c29f45bb802e393a1f5c5870aa618241f545b98082280402a45b7888a0d4c1d681f487d717ec3008e3b1cd20fac735413d8fde1e243f391b1176604f45c345b5802e39322bdc23d0af5169e71e8e711cf2287c73b45a5a3aa0902230c4610481168e207870a8b170fa40de83a28b0f037c2c38a590c1217ec71f84651d05161e2c380df1bc200d4158458984160c822c3c031145d15ae71e8e770d6e39e212ac8c124fa31d20bbc8c116721222040c08104a901fe11e8a63176647cc5c3863f02ee01fa1bec0350062289a143c5fb1e4d037e30380de84df005415840df850e3854303828701be09bc0ac85871bf909be2af80df050e0df43038ecb1e86004c015846504de40ac2fc902c86fb037c143860906f90a1e2b5828702b2161e50383c709ee27842f482a9152201bc4d68bd70b96073a2b8ca0710fa015c0d64287850e37c42b58531050e15ac2b893171bf11616329865086f70dec3e287488ad7157c143856b1be115ee16a813d05b115e611e89328ae30a1c3048df71bea26844ed8e070bf238122b5c55f050e36e42af828700260ac40158dd48ac3009c909455f89ee0aa454881ad01ee215c08c87928abb00ac00544f19342387a143c28709e2268406f855b8c02387a2a5c3d11c3112863438a8c850f128429880df01a6152c0088e110ae61064143856d03ae225a143c419050d154e00893148943128406f93171c21128627880df0aa6419476d8a8d01be3d4c352906d094208f4300906e8aa71a1c2a5454d805a00c4754454b81be152c20d8ea88a97037c069877d056114e64b98529a45a1efc23c869889e3037c3048e0c850f260c5724199804214e206fc6070a52037c0cc8287002e14c472842879bc600c421d8465062905be3008dec81bf05bc0cc8529050e14c406f84f10a7f180472d40df833214c40b78529050e037c6ee80310a67119472d85f91cb10a1e00b80df13b614f41434529833214a429986091c7114a6304852889e3274c4eb823d0f1213c2294c53d1bb513c609e91a886431114218887081bf09bc4e98479047a27bc3c4928b245a037a18ace850bf23a0a100c23d0641074e78485f91e0d06660b7860903a60c54100819909e237240bc89d70a0718046e84199862a08047808ead146a066218ac02d02d108061008db704020c54278c6071b8d0c5601882010c0213c418a80111ba227bc3df922d06d50c56300826f08ca0c5479a44f19e12274c51a82be840300b400986010402181c71f826f08ca0c548cf4201805a004c28189d30402119400986011d420c56010846b0ee606543e48371062a2e3c2944465840a1e1c10a84f10fe1080601680130a06274c3008e4883a7)) (q (ReplayFast.packedGroup 6 0x100405e84e314f502f601386030bfa12544e1866f07222fbc05e80c116be22dc0ee840981d2028a200c6f30129080604a86a50012021c018840104020a4c20485fd0c0616ec20a918e8b7738a425bc40523e5102604a82010ce61a9430184950cde102425b4201880202543528087006200242e586a50c0e16ec86082150c0608048c945cb801200a44dc8725046e05d43aa82150c0e16ee35285fd2321100604a86a5001216ea176c2150d2a16c204ad315001a0bb424a89c30f4e10043dc80948b8b134c2e285c885db003424a817d93861d6c3d383f505da13cc0be84e08b8b06ec1ec808c812b07742a880948b7b274411f444388de110a2dbcf6d00ea3d5a280c5011c71169682380131dd1154e11e853785b22db416a4525890a3892004c5530011145671c80171c1914165528e0a8a072b046ee4115822a375a03fc07f1bad140600a8dbe89cb397400a8dd289bb37dc00a8db88983396c00a8dd0890b00544938dbc84f706d40ef879c80e700a455240098c16180c03984b904f600bc0048027001e006c75e83af1d5909ee1c980db0482475425c80090f4e09ec43983d91f2601c475741d182aa07440ab437989ba0d0213cc1a505690976115872c8013181c3058008807700bc75440098bfa180c0048073072612e43ad837101b6090497c803b1eba20a47a9403b843646c42f540098c0600240398159072600ea0c7c1bd011900ee24a80270d96270c3d384010aa2494405e8b3d04f20974188818f11e50026301803b1bb600cc24a800904f638e201dc60300e600ec11e80d5897237b201dc4b9072601cc0ac8485004e3d9401d8499092a1e9c1bc80d4890b09248f18aa11bd500ee2b68565090a29ea004c03b0bda002225dc55112320482039c4ab00e60e4c25bc7a7092a270c37984010aa2036c20b427b84824be43ad87a706e20f641a0827b052912ae25c8dd880e7250c303807285830b0428a44179386224a208c01513f1024e09d809285af005416b440b803e02921fdc03715850f062a48a0487370c3c48f431f85061d12176c7790f4d09b61df826c859f072453241258a4a0492163c00d17cd09f61e1880e84a700bc536412983ca09f203ac13b00e9012600a804881e70854111886d0825036e24a866f059e04a204dc03b09ca2c4418f866c80e70b1c04d4009959649bc004800d07f601cc2c0409b8c16026c1c98495004e4b744e185fd0c060f641cd80f30f72100404381dd0aa2494405e80cb116e024412e82ed01b60f041298f6687830f0482b821521b10e6e24a866f06e24b741ec80270c16026c1cd8f691e9e23b49898eaa8737125496e83d9004e182c04d83930816021c1cd90ab147e434a1cdc0330735102e24a86cb06f24b721f5c465214d094e847909504a6424a04dc95900520e4c04d8087092a4b74337888d07b20dc420483eb2626102c7a88f651ec61ec47af440b87823e6c4768ebe881300a40e587251372165428043eb892a19bc1b892dd07b2270c01483930f7207749898445078239741a087af0f6a2ce4245911311823c2a1e0c5a506050e6e26d850a81370e4c014800f0de6125496e89c308021ee408d80f101360772167c495059e30e2079c603092a270c3d380270f7210040ee811b24a202f413c809104ba0bb4079439789b60a521bcc4e307e50b7e2b383c0841f0de4770417b847a0b5422c84b709820b64109820f05be14dc0bd87da872b01d470a437b87ca12ea1bcc02f05610db640e8b98868704c48d543138b6e018a16dc035010d0b2623c8312850f182471d418787c210420b7c1e11e0505462fc8e78827b00741a1406988f201a44124081834e0ee40404077806600ac7874075827a037c1f5808700ea267c03b413d80ea181c6f185bd00ea05440b74115802e377203fc0131b6d01de376811680eb16f414380750c0e0de203ac5bd050e01dc00080df07d6021c08a807500fe01d41548a91035a06ec7388b192402012a03ac013000219cc6e280750a0504562de811500ee037c1f58087030e47fc1548a91035a012c013813d0c71061e0099213004e370a08ac11500ee005c2de86070af6061a08ac11500ee005c00080df07d6021c1648e4f00ff0f8c1548a91035a06ec4aa804b021e1c7a03ac3e308f2205c92580750f7a1f0426891e3108a1c1c03f42c980ee005c546428780ee16f406f83eb010e0a1c16482db0ba2181c73742db85b617442e542db802204f41b587bf072d0b261438077002e037c1f58087151a393c15483950c210a1e0b7811500ee00441968afc82df045403b801102de0cb431c416f8b7a01dc009801101be0fac043813d065a370c1548a91009606b208ac077002e154c726407781be0fac0438077022a05ba12fc6071f6905be34b8de4822b045403b85bd01be0fac043815102de181c2ee416f847a08fc383870c82a305bc23c823d04360b2423d4115822a037c1f580870d2e01dc6f2411580ee0db406f85bd05b601dc6f083eb010e04540a88381152218042fd803b042e2dfa0a8c6011f490456158802f0dda08f48d587d10ec61d84144922d23c61adc5c3820b073618da03bc5bd01be0fac043811500ee05442e2837a82a3181c2054077850e0b6c19a85bd01be0fac043815100660f8c52e8a5f055e12943b1847504be49645488697037601da0a8c0df07d6) (q (ReplayFast.packedGroup 6 0x9400780110bd6112443c8257038a066c0d5899105a203d42658619a4963d8c06d8ee484af112412b864713990e561ca904c8b0b0f844b991d50d850dee4e5881680ff386c707807f06f6182403f8e0c8a9f021c2658630893b0a94308437b9c2a0dec1e0c6051c190dee1e0837b093a41e484684d501323d8a1e0c37b07821814831905b05e613547a881bb14061c64237810f14250f06012800f0022007431b437b87260d5431c826b05ba1814822821b0b163d42114ca8718fe2f0a01cc05f04a22a1c5e180250072266a0d5c449123905f61f083c0818b05f4059cc7f0372068c18882aa80ff383c06280b30c023854157807f003a003c01281ab1c4208a41bd83c189aa025c55f806286f70f9c7ab4229a0963d3c0198b0d088a1daa03fc26b0356382c10d858b00fe08a20d5ce0b1bae384c70c837b1c2d031605986011c2a02cc707826b061a07dc2fc80c502fa06940d584cb07820c6632491fe861b0c3418c81cf15ad06ae1d483ad1c3a388415a8e18818b17e406284cb03562b1414c83c19c3a388470c85b70952092434a83ad051221845758a56818b17ac1aa83a9075631441d683c30782100c2a78e1d018a38847058e190b6e092434a8431094e203430c82370b0906ae08c80ed035517ae1f48dd68b6f12a40fe82b48617161430d42af87c20fa47ab40b381660c2c83485eb20de16dc83383e119ce3f3c54881bb199a411c0128f530eca0aba2dbc53920dd0c2e059864b04d616dc0438e150616187483c430b88f226dc7ab830b209516de32585b72102413483a823d07c218c47ac9209099600cc40f87628b6f387c31884cb151e492c1f085b68c97037c13590550a7241322eec02d0015083e2b8855e816702cc838906f20d22b3429c90668167083c32680b30cb2484c012864b0bba00d483c45dd951e177232cd0832102206483a464d8c723852324c3c50d720ea41638543021213f2322c4d905262382107c20f00020044324800f004a1914325c49d211a0b8483c449d88f21774061907b093a412a324c20f0022003c3248fd51fb600944d08fcc8c9300440078025053201fc70f863921060c1482646398a72387a107c639041e1924322d0830c8a4202324c649211a41e426a82a71ec5192615885dd006641ec182904a841f192483a802523fe083a324c02523fe18de158863708f219242eec5dd1ead1926157864380563b7a114cf5d1eae3d941148ea88c7318e484090830c86191682683051eb1190e01291ff1dc20ac40158f588c730ac431c863d8a723f6a31cc26b053218d44d086379ec600ac77246359e9e00ac76b4625874e0eac2778982860b298c18281108c4713cc081862501e2232c06e87dc8be311e424e45eba0d211e483745dd959a3d922a5c1a50a950916010845d06a609141a845cb846e1d4a033c29309b2019a07dc47901f513860108969096a0e1c13e806109c212444bb4499847a126224ec3e9037a1eea088c3e90221110e1f48bba86d711e448a4299878a202c35c421d8fde0daa05aca871786073463f821d053202d44cd4433846e266a16ece11093a384c70682dd0866181470f8e1704821efc4888e0e886709043df922d004210cc3028e1e886711e40418bbb06e20f641d584cb152610ca16ec5cb208a4174221905920be037c00283d9074e0eac16e84e9002a3b6430186a31025110e12087bf0886176e22e80212426233413e87ed09d21ae41d388630f1e260a221c4f3260a0f6422e844306c1172e3058e14893b385c70d8e11093a382a2ddc2410f7e16ec6128e0e8b773d4c08a895a8a970eb415a449d8a96375a204c3c51871063e1f4818e80e700a49098073006610240148dd8881301cc017803307974c4c6db4073879601cc158425b8cf2127412d888a879712ac15840d5804e484c01383cb08120ebc00b80d48a174c4c6e944098796102428582b1005e138a204c3cb08123772285c001080b101472d4401889e1002103c033040e142a271d3131e2912ae98984a0892f00d409c43cb8796141425543e594be37621e5c3e500524c4c1e58033005e36da1e5c24100520e4c1e5813514610f966ee8b1d1b82125c59c86f31cae0f940388e548977158424a80091eb2002424a9069150212e225bc0171ca112560048de300660ac400993171b8d11de74081c11bc5114e0178a2a882f00cc0178eac882b298c93e8612881300cc202c57b056110061d980150ad10fce11e8452874b0ed43d041dd874a0292063c4d5076607745a180c687df00cc0178eb4874b24d404f4391877209c21c1c241002a0ecc427433b89ae00d40fa833b09350c1e3c48b06825f04bc00742ef802e005476b420196e229820eec01503b9006e00d924283bb0ecc5788ba882fb067c0d082ef060e188a06dc02b056103061158054817b00546e240099286002405e80db001102f61d2802702f902561f78383163d00263058009012a02f43528e3c817b02540608009012a1a9405e8087080216dc7b68fb30526180c2288fb0817b025405e81dd01831bcc06041dd80121a94013860320f2181c83d808700620a4c0ee904b0eca12da0eec6a50012181c83d8087052600c43d389270976494411b84052515030624a80271452180c2fe866f0f4e138c1f98a7b08ee2d7c2638625082e22dc20440bd812a12540138a290402) (ReplayFast.packedGroup 6 0x38f204ac6a50052390c72083631c8901ce14e8e4b008b0a74022809500e6378204ac09502fd01ee912807a812b026c09c8029001202547df85c5111a3ef204ac02903561714446802926263af43ea8fcb0b920fd426981c50392025410b8fc50cce198402a806110ba042c36280a3015a1d5c3c3874f02ea2a0c11b80ab25162b141498f4a815b4be491683fb06e210fc23780ad18522b147a541ab8052172426993131d7e005c10b8fc7048208fc1dc81a725f21d6453f8a71028104e6014800909a617240dd83d902723ed40368fb6827300a42e483d909a606ec19a81390b8a1d4400b8fc11972084209cc0290b920f6426981bb0271026e04d817f8d4a37a209ccfc300da3f1a04dc6a5005204e404d8ddc827300a426985c903760f646f2806d1bcd01ee14984d9185201ec945405d806613541b74045808a27ec09c805c80e7056403941398052005c0ac807326260904072c0071b8901760ac80731c9d0116004829d0d4a096c0228e810052002474385c5111a3a12022c25b13f60a74022805d0d4a2c742b98dcc80bb1a9472b4045808a017203dc5cb01c901163ea8017012a00a426985c9039207141fa80450b8a15cc44693131e6a01ec5e38ed300620a4c26c81390aae1e1c2378a52808b00a42e483f509a607140e487d5012a01149898f370a7a3b5403dc2170cce198443c805500c2066c16884e701e901164468ea509a606ec01485c907b2312c62381c50b0606ac1568e990056005c01481590772069c1118221051a1c4c8f691c1041a01143a785c300f61b040bf405d8a66017401485c907b2134c0dd808d111a138a02ec0290b92134c21081c51e2e1b2c0d586ad036e01740d045338052004c0158e5d0b8a14ca12dc9fb053a096a108c029048208841468a0b23820834108844b088e17042e186e714d1147e015816884b7096c004851f1cfd096e352825b0bae3a4c74c80290b920f6426981bb0b7e0904110828d2382083410885c10b861b9c2f085df0d761af42dd45d7802e39522dfc0291ca63a444ed85c51d1a17e474745bb9caa30c45268a0a84b71a94014825b0b764c4c6e645bb9d160b9c72b425b805217241ec84d3037601b474885c504b63a3a28fc6a50052002473e8e8106c7134c2e481bb06c50f3628f83cc883313dc5038b7301e90a7614e8e3b053a27ec0048e3f0bf614547238029083238e2258c02b00623b2214ec29d09620094506800e896327ec0048e150052003c0088e0f0bf6387420cc9b304810b4e0188464853b00949098607053a0b4c20c84b100524c4c75784a104b60354787820f1d8e17ec01884651e2512c63ea802926261284258820f0bf63aec7688509891608fa258c02904b603546e2441980524c4c25085090bf63cb2169c1631b850a7630384b10b760a7400985090c650a762df841909a6083c5e380130a1217ec26981c5039200a42e4883b00aa0a7451682d302463a544ea82e70d963a32284c0290a1116fe2df85fb1ced16fe3ea8e6e8b7739346ef8573805628aa258c4b10ea2035212dc88d04b512c62298e4c867f072c4e684b110760cfa29dc0091cbd0bae73382eb1bbd0206009808080930ecc02444db89b62152266c5d70b3911ee0098dc488cf11e426682d50c2a11ea189c03506250e262ba866307122862224c0051cf90d9617285be86c70f64036433786ca14ea157c4d5040d026e2b98ae908ce0d8c365809a822b0bbc823407f80fe182c70d82af066e249c2248005066a18dc08a4449866a0fa408a4337866e12e46eb4337866e383220ec30d01890cde709807f06aa041411f8dd7091637c2157c07f0c0e0abc03f83370022003c7a9860320e241648378305004a411a19bc2af00fe0cdc0008244866f0cdc1578011083a41ec82d90791eae0c14986904a883b01fc1aa810508390abe157860700fd0abe03f8603055e112415880331ea23d8c1d78f4e88930ac40b1803b806600ea20ec3550bb50abe03f8603055d0cde301807e855f0abc833905b20f641e47ab8305209600948ff82f388923d5a157c07f06aa04141578fcf083a3d4a157c35500fe041420482f30561041627993050fba3144201856311961dec37b407f9c363854157810500fe0cdc3028609066a16ec2f5861900620ac470f85050be2388230ccfdd1f9a17c47ed45eb804a003c00882b1006218f22ddcbc3150e17fc0f18039039e0bec30c8946866f041403f83370c0a3d8a19bc479090217fc7b041059c2a04142dd82af80fe0abc19b8dd68b77180431c4105820a383212bc1bb04ad041608282af00fe16ec19bc337000209043df8b8d067209947094337866e384a2ddcf571eca13542c28f5c8893190c158410580fe112408283350bd604542dd86378c8a385a2f5c5eb000a385c2fc86370c8b086c2c58e0a8c6f3d8430ec241089e1ca417b454d889e0b5a082c449020a0094007801105624c4c179c54d0efa3b02082c07f004a17ac9898005004a003c00881051eb6036c771410585e607140d585f90536041407a861989960bdc70e45eb87b20fa41d584cb05ee17e47b04449889217ac30e83e900fe0cd4012800f00224c4c30c461d9eca3ce43228f62889311242f5c5eb06d6387a30cc3550c32132c30dc3a9075631445f484028bd73d3c4d08f62889301fc2f584490482001429490848893))))) (q (q (q (ReplayFast.packedGroup 6 0xb0616083271cda39ec16483e71d3d0b260ae8a5b008216a42f3828d118e0fe42ea42c1864e0a5601084611cd90496235819511621dcc1198597024a18b213cc02f0aa909a601783a484030cd4100425d8dc60b02121ca351c1907560ea8e14841f11ec709418d85de169206ac13b01a905ce119832e82e300644ce4045827601120aec18d04b904561d68963075100a60148dd681fb158c16f40c58d4a00843b9846b134a17fc012830d0fe60f1431280c4811703f4302807b088a11a429082890c22083c4aa4089803a0f3a01cc01d23fe0f1435c8337075100a601c80291c22090401393130942001c6dd40398ac23844014c0390052385203fc2850a2d00a6014807f0112057408a808b0c5217fc830408b80660f8c1ce82950726135c0438a910376022c8378263210d05760ae85f902e629042ff906282bb17e41bd8172811301fc2fd807f022a0224278907b20f211e411e85870fde211c21c863f0cf6116208ac5f900fd03f614d8a10811317fc82d853920c101fe03f8039004a0e540128e0b00fe037c70986290ab501fe01c8e1502ba01fc1218171022a1a8c2bb808901fa387430e907104d24c4a07ece1d26263884134844f1c3227c41208df101fa016419c827884d341ac4f88fcf0e36152c02c411582e2090c0128269208e414c08a86350a5d09a60b88268858f113c1744269894236ec015842c82e3090c01c817100fe0f141d486b907f247fc163851d0e3613f20b8c0251c16057412182691c3a05c403f8e191c4236ec4f8802b1be210b40088349051a0ab62b283f90c4905c60b8802b1b7505c64d0807f1c3e38647108241085a1efc008829102e22e341b8829d8692252c1a842918da21f8a134c0391c29090e709824307c600cc3908e20848700e40ae82910c5e33d4679907507c600cc132826904820a54283852d0f7e145c20784a504850a460fb860c82bb0f040ae41c9848248b434a84d9181e12a42db867d089a0a441db87fe82bb057401c864c82e30f641d583a709960eb42db415d82e200e412091d502ba41bc83c8435210d057612091d5039248b40ae84790c52219c83341c9a0d2072483a428d80420efc1e1825183ae1f24030417389ea42320aec15d20ed05c603f8039004a05c48229057209a4154520904b0a62292c90980b51f9905c670f8039004a0d540b8839305ba00841a483ad0a7241fc841907d056a16dc10d81a50996067c1d581bb07b2085c57d41718072384c1f1803302e24204390908c82e318a470a415da0fe290484540bb8ef6176a02fc29323e500e630180290c16387c11f85871c1900a67058025805200e4128802502e605c405d89af00be0572135c3d90b91096e0168f3e84af13541c2424d878a1a9a10ecde91bde2b346f042119bbe399c72f850f1cd9083e2a384f8841b12c4158415d859e05720e5c3e30009072621a907c805300a4022833f00fd071638883a907560fe406e400b80161f041ba8c2509be440c23c9110835746fc221416d806200ac763407187c601c20b1c3b905690506018814082a318944e0821a81f70ed443d409b892e0902022c26b008a058c250408d882e0a52022c08d1bb609ac014808d008a38e447c8e42808b0cfc02285fd008a023401485f901350116135808d008a00a407d8355020a38f207dce391c8e38fc721844f05ae058c6df40ad8f82087204dce3f1c8a0dac724408d813602340b68045005209ac2fe80ad1bc637746f784d5059237b407d89eb1bd103ee6f784d50b0a379a056cddd1522072c6f483e1132e058c6db409b82da17f404d808d047e1d643c480ad1bd1026e04d816d0bf2023402280291bc209244228de30b660d546f78ded01f60094164823709960eac628840302361eb204dc08d008a083c6f0408d82da17f425c802902da06ac046833f1cde39d448a847902a102360b68029067e0ac4015860f06aa07147408e871b8e0fa404d8e5108920c5412b808c838b090429485f902c637420d5c5fb02d906260d2847282ff069c15a416d82da03cc6f5416d81e609ac0b18dcf0ae63962037c55f140e0f1c4f084f70bd22a44154806f0d62048a0a0c02b1d8904f62648a9482730afc5bb4045804a0112085c2150305031e2568e76808b011490984aa808b01141588dd500564c4c6dc4045808a00b401883ca808b03e4014403b87c60c0a014c04500523d54012931324263b7425080da80532c74379810b008a00a409c84bb0076135490984a1040e3aa40638f528273042c0228029242612841798e1b1c3200a42e483d909a606ec036808d1c2e223470f410b808a0a74710407b803226745a48a2280bb1cec8f1807a808b011402e8dde815b072c56381a3034a0a240b68140815700c4126873909b20d9419083ba80bb058c02e40a390ca1fc204dc3c5012a1f742ed4095878a1ae4405831880bb011402e4073898e0e3a02ec49301b6370a022c05d008a376a02ec045001238fc04d80730052017498980451536028a02ec073013602540228029015604f486e851500b902ae039809b012a011451a80ab00ba4372055c045146a2a6c014838115f22ba4379846f0a920f540c4834a813701cc04a80450d4a00a472285c5111a392204ac045001238fc0228073012a2c7404d40a3805238f40638dbe813728d404d80290de60abc87e409b8a1e) (ReplayFast.packedGroup 6 0x28a03ec021065a01a403e833281072ce447e407d89aa0baa034c07d00d2022c0ca8773084611ac01081fd06aa0e3c2b684c703b20294116823100821c9c0cf407d80d239bc014806900fa020c056817907fa39cc1078e3d1cee27c42bb823f1bf60cf43ac81a5102903960728de0815b0bcc041802900fa022c034802102b2064c05683091bf613640bc86ab05162aa2056c605015a39e2179c06903f90a2e73986951ced07f62b08e5e8107022c0348e7080fb39ec034c08b005200840fe806908d606542fc837100fa1dac7da81790436200c2c785ab1f7901f60ca807d0ee6108c1aa838f0ada131c18983d280fb17e40ca837101063a92034c08b005201a4049807d022e06ec0d18e830a7e38fa03ec029011601a403e8093022e06ec543824910c2068c73f8e831bfa0a2426d407d9d0e01a60fe808b005201a4044807c84d31c1c58c81bb144204b416e42619b920a2c6f240898492218411f870712fe47b426a833501122c6451081bb0002068c1fb8289025a2bdc61e83de81130924430823f0f1225fc40084d51c821d347468e89066e09848d4407d9d2205e411f81170eb206ec03e82f280d307f4045802900d20224302823f0e0e0cdc17f82530e420f8c6f382691b6d0226302897f047e47b438380890cca0cde7478a411bc901a6045802900d207f2056c0ad05fd01a63028e91047e1c1c17f8ea500d238220fec08b03fa17fc2fc8561066e43ac1d7915e866f06543b98423075a0e3c2638e6d062605946e143138ee60eb42358171053e021a0fec1fd1cc24c5c0ea830387de0ac2096c19f03460694144879702590bfe3278a868113000404441fd811600a417f830303fa13541898e631cd238ec50f8e6a862703547218279262e36fa181c02901160bfc0fe824910c2203426a85611cc639a471d83031cc907f674c8e6d1d2205e40fe823e85ff022c014860500420cdc26a83f7088a09048ea835106260d4c04383ad08462a1c152839917560bfc41943379cda3a6474882f902f207f63ac874f004e142a045c1fd1cde07f4045846b0042160473080210ed6378a0fec08b03fa17e4235819506e200842c08e5f010639e20fec08b032a0dc423580210bf207f43b580831bd907f60458773075a11ac01085811cda13540fa80331bbd022e0458e6f004207f4045825788c2378a0fec08b00420cb4730408b8052022c12b80211cf6092471e8e771ce6203410a841303fa0d9a045c02904ae1834045802104ae028c26a84610492379c6ed8deb23c6203443082611541028e2308dee811700a412b833309aa0084196860d1c76377c7348e6500661a540518293010e022c2498464865f004c6e942dd8026373a12bc2dd0c0a0cbc12087bf0042095c73d8dc51ce639e473b81a716c620f415a42578492489412b432f84924894010832f1cf239ec1c28a4b09961274043432f8042095e2308ded04ae37ba16ec021065a0cbc1998e5f09aa0c4c04382a5034239940d282dc866700841968e6c865f09244308e651cd2377c72f8e6d0d2a00cc39084d517461a041ec86b3051217540ed8a1100810c9e8ad83591f710c2e73a84611bd102b638380ac860709841bf42f39c963a8c5398e9085bb370c73488311cd909460108250859f00bc1e74295851a2f5442c838703ad027607780f7013a023c32b80be82e700840b940e381c60a5401442c982ea045a160c0210d1e08940b9c17301710a560ac82bb052a179c0d285a9075a056415d8def056a37aa15dc125023d0a566f182131bde37840108ddb079e00bc14a84d50042092411f8537101a218418382611bd90a564398eba84e73e8c7be89f11e81098611b8241245a1a5425484390cfa07e423786b30615093e13c8eb08427296c010822502ae06bc34780b900360c7c127805483a30fe402085d2820308fc72383071d41038e08080e3005205640e8811f0c190746010868f044a02e400d8173863e074208fc14b116205cc0f588a48203038c014856104c204042fc811f0042084c2d485e7075a069415a8e9b04e23a32109ce77066e39d208fc5f90c0a047c1118801044249c440485b314b6008471e8e71184e39bc73b89f10d2a14dc6fd82ef113e08ac06581a5014a0d9c2d6844503f2084c2f282730ab219fa130c10104c20a542d485e7075a06947488221101216bc28d83d11d3d0a568ab918707a24632130ce7b023f296c01085a90bce0a441df829d130612fc0f784c7081608ac02088c70b9d040614a8021059d038e014812501c60ccc30640e38052049401082c105ba0c9c17980e30202047c2d485e7075a069415a8e82823f45e419b917a82030b2473740e380520494197802914b60574010830310e639dc2d485e7051a06bc02a8e9b1cd2162c39b87810fce038c015811f067e38141498183181e162461440e3823e0cfc76884d900620a4c0c180e3181e0404130851105750cfe27782a101ed0c0e19b83031ce90cbe52d815d004221cc02082c905de37ec26c8293113e06bc02a86d30baa173c20f83ff0f3e2f5498c8595088a2df40aa42f38c0a008419f82f3065d0cfe723833784920704406817502aa054c10581a506cd0cbe87e910f060716a42a585e685e718141648e3c85bb0b7416042ef8082227c174c1a3035e0b7e150805485bb008419382cf88c200847308033079d)) (q (ReplayFast.packedGroup 6 0x28c01e80750052008412b813308c2028475e8fc5018b135c13c40a38172056401e80750052019c08f8673014616cc73c813322ea35a40bd917a8147019c0518de08173180401e40a39ce639d41e88e7081433d2c0998f4280e711bc05f4067807a01d4014815d0042296c03385fb01420e1c039885908d2075c03a802901120154367860111ea0e1c1518bd702ce151c04885f30b3605d4098808480e700f42fd838700e5028601e8075005205742fd860100ce1ea45ea846308d219b41e984250b31024602085d4810b05840af823703760c02039ca5b02ba022402a82a3188a1e3417e869080cf296c0ae85a90786179c04281af118e13b43fc8bd6807b019c439803d08ba019c3d48c39084601cc010809101420f4a039c45d004209f43bd886309c201ca048c9691872108c61c8c4512ed01ce004807312d1019e01e860b0052028c01e800900ce02442fe8021017238ec2308dda8173002412080b908c2297c2bd8e6a8173267c0c840a380ce00f42fe80090176169c048c6030079019e033803d08ba002405d931912d20e1c01084b50122124403080a18a4e028405892128123117498c83ad12d20e1c035897704a2132c27582db03e9019e01e8009017639ec71e8969001202ec1b8821b237e019c237835f1cbd019e0148009017625a41c3845d263217f4035897704a213ac0638086807b056401e82bb007a04ec071802100ce02448bb8fb708c215848ac409d94121942048c067007a04ec071802110e602447d68fc7059e3ae2048c03d00ce04ec07180211ce600cc1e78e98811306bc0c58bbe80cf00f409d80e31cfe00f409d80e300ce15847324067807a019c2d485e7012206bc1df85f514b600841aa808901460a74201898303ae131c1d580d10816028402a80eb01d22f8c04e40a394b601a4277811b00aa03dc11580cb0ade02fa044c03d004216a41e2806702b2179c16081af078617d452d810d02e608ac463805517c6022423180d681230244049c5a9077e296c01082ad05de260c0eb80d0812300842d483c5077e0f0c048829d1306075c06c40918d4a16a41df85e703de296c2b283f9071e0eac3d484cb0a8a11140e885d3247208ac0dd87e7148a02e2033c03d0bce06bc52d813b01c60574109829500aa39fc74c806700d3047419f40679d2a390c0338e00807b01a4051877317a611ac136923b032a00f401480c503aa0244049838f098a18b4105828f02850246034803d014611ac91d81950bfe031473083710042056404287c90122054420e40a3807a01a401480210a620d241d68e831d0e39fc0bf8dc6807b01a4014803d0ee62f4c0ca86fd08d609b491d85ff0042056406280a3071e159426384c5038618b442e822d016a107420183ab014203ac074875d017d02d6020814d033d028e062819506e211ac91d85ff0042056404287c90122107431283d9014602b6249812d1b85028e1428b8c81231dcc5e9846b247617fc0ca83f9055a0eac18b85450baa17340e38041030a28ca044c6710ca2183201ec03d00d200a40108095015a4c540ac841d01220224042811b09de03dc1448493025a3bec2098f1e8123056420e824101461a6c042846f0aca046c277862501e20f640108241047e1efc3838b8d06e20d4404880bf046e129c8d58ddb037a3912056c069012a00f401486a5015a01a401e8095005202d4042860d0ac61b441fc83ab10ee173426585ef043e00841a881850ca202bc431412d856200ac6ef40b58d4a0ab404280ad8112028e11f87070146004c12182dd1b92104c4d48b18814708fc510842d1bca00ac6e44089892614aa042c021051a0d22041c013005a10b201ec069010600f4010802902b20c341a78229010a02241d680a309b2090411f822100c61d64938826904c102260108348810b08fc74880891ba5020e01e802100d200a40cc860502b20c342988349075a020c1148085014613645258e970b6e3a82051ce051c0205fc6dc40859c120cbc24d8dee810739b47348e6502fe370a01ec0690052020c042803d0c0a028c05684d9047e088429c80630eb21c1c9388e8f1d42193c09640ad8a72381a051c021001e0a6405a403d805201a404180850042003c1718ea31d2205e401e86051d4a0d6c1b88350807b3a4475186a508c618143348ea50caa11e4551849f0079022e1fc81f2810b1a9473680851cd2398c0bc823f0442045c3ac8a2124e206ec249824d025902167318241047e48b43838c0f05fe37e2041c021001e14c41a480b507860a341fc83ab099615142ea8063088a218c06580af010a0102034c069010502260098a2080fb37841828e7880d300a403e806901121dcc1d6819506e2022c24a848904362ce48df861316463e7a045c773075a06541b88495064d02263b983ad0112022c2b084d509121e8459c803307320f846ef408b81121dcc1d6819506e21584244821b167246fc3098b231f4d02263b983ad1d3e1e840198de880fb01f4041c0690052008473a8de10382086c0bc8e71065a162c72f407d80d201f40108029010605e423b40839cfa378c19684611cc101f6034802900fa160c04580830ac20224108408b80fa00a403480830ac2084427a821d0c0a37b2041c1791d3e07046f7407d80d201f474884d51d163794041848880fb0084034807d011605f4185408b8042) (q (ReplayFast.packedGroup 6 0x52e0a585b3008202440d183d90512086c11f8249237e1e244308b8d06c207fc1b98e471b7e390c60c81c91be9052e10d823f0b161e2472281831c0501a65f1806902320a8407b80ef09ce023c05f848d0c8201842cf84290b3504f600a8dc282730ecc0b2413789aa1632068c02f0705028e75882d71f4100163038004801700247ce40058c12002c0028e3e8017182400540a18a020ac2005c943003e028c01e815910e604e405080050296007c0518873001e17dc0d28139035e296c0ac803d026e16e406886010015034677d90ef21da0e44878400b807a034409e8f851e0644140a08015001504f609e8ead1e020f44782413790e6007c115813702a904f61dc803d01a204f47c182711f0d04f60a0813d07a215348844139803e052c051800f0bee06bc52d8873000a00f40ae86010b7203442fd81391df643bc87981e71fe504e60a6910d1f0a3c0c09c8ff8829b05347568f0506d63c220a6c14d0a9a3e220a6c21b0a9a162c88740a382960014051411d920e38f420b82631f0a442c12a8f02814721cc01e80a3029a047487791051f0a3c0c0f083e30f6d047620b814f023a3df20a7c07f04de3bea0a6c87321d23dfc87c90fb04ce3bf2051ca5b10e6057404480550c02028c483821b237e053420b826302de09920a6d0e9177643fa0a5c005007a38e203fc3e30562099419c807e823b04747c1413da20e443c7828375002a04f20a4c0151b8d04ae00a8dcc808f05b412d8eae800b250c02380051cc1011e002812b008e05240da81ad1cca0e2c6fc4149808e17ec096c12d22ce100478d412d9b86090400a854d14be3e8a095c0050bf621cc023812b22ce3c6c8a7844f002a1db42ae8fa08257370c095854d1f4504ae00a80da814304dc4584047807a3932002c5fb003e00140da8c05033e0a24023814b029d011e0dd82c8800b04b402380a10292001418d8f2a800b0be42c38375076221fc1618005056e000400a83db03ea31bc63987b2808f007c023812b036a30140a782890297082c24781fe825704b40a48375014239fc6e38a151bc5011e09681490142011c00f887302ea0dd401e8159026e180409541378e1e065c09b831e825745f4095917a829302840238e7c825b00f472880a1808e04b4050413785521062096c8b10296291c0d78175003e056408b81bb1522049e18f819681431804023801f014204b409b8127063604744398f32823b0dd443f82b70002047209bc12d026e3f042c382f8826f0f8c0198263234615e48d0412d807a04b40998137043504ce01e8e5a825b44f489d823d08cd02860238601003e053405081271bda007c050812706ea00f4099812d036a0c8c51c8571046e3a5c75083d115163a7423781c50aca03344f4412d86ea3a5c2608a15025a3cd2099c149147208f473c40a1803e04cc05089a11f8104ce0998a39047a3a3a099c1331342468c8d282c71e610536300803d1c9e268472d41499b8a099c73941439d663eb42a68fae8273005409c4133a302460c79282c71f5504c601e8e4e825b113c1ba81488143460c050918482572ecc40d8b8a824f2c2c488411d858610c4194410d9f82468c21a91848203454c8a7854d1e31011e0ae8047029606bc3fc88b102ea03661a38116808f296c439815d003e00f404480550546180402381a30376040406c80fa8203154c88f40fba2e23c848b4854d22bd035e7c691152232447c88d8f0d076a1052023c15d14b6022402a8601054621cc01e8047034616e40dd80d101ae03ec4d0823d23561d8c6fe84371b8d03ee439803d01c7130411f8ded057e381a06bc0d701b308f41a140d790e600f47cc90110982126a023c15d14b6022402a86010546007c01e80a30aa621cc06c84c104422ce4023919d1f7a45f44608f2e808f086c4fb81a30376011c01981871f91011e06b804707d20e8a06cc5531f32130489b807713ed035e8c480a12315034627b8a0713c2314420185510ac61bda023cfa91f623ebc02388528143113c42940479f52113c7c7403d807a181c023803d00ea00a2023c5610142011c143803c818f132c13c40a18ac2028205cc23d1cd5028602380b90042028411f40a385461b340e685cf012217b41ff85630a862f5a050c3071cd5011e01e8075005221cc023406782322552023c03d0c1200840338601008e3e041bb8f8a808f0564010803d00ea00a402380a100ce18242308e3c80cf011c01e80750052056430080a100ce031a050c4f7012618c2033c03d00ea00a430080a300ce39fc07d8dc680cf04cc74b80fb1ba1011e01e8075005221cc01e80750052011c033860902b204046ed8e411c8a0f44721404781720284033803d00ea00a40ac85a90bce0eb40d28101008e036407182711f8a26847db404782b200f403a802900ce028408080b9021a011c06b83d101a104062f381af14b60402023c03d00ea00a403380a1017204340108159023e18240188046820316e41158172808f011c1d78e84808f179c0d285a9075a04cc74b82210482129c08082b30e2a202434d823b04721b8c34f86a10b5e11d423885e30bca1d0c0958127008e320a086ce8f134239f2071cfc902663ee206cc0750052097c0998fc081af40d4099902681a340ec0999028818f378c0998dec814739e40998e6e8143028401e86091c7a17446ed40a18172) (ReplayFast.packedGroup 6 0x296c177809d01ce0154150811900be03dc7c98eaf018e3e3a02fc03d01c6000c00f8a5b05de027403b800500120a84301811901ae03dc07784cb09d61b5402f83e314060e8423787cf236202140ba8155011e02fc17a80bc80bf44b489383052255002e0448073000a000c02f803d000600240718503001600fc22280a310de0de2005ca5b0016039c02a407380e601f4050cb4d01f501f6039800314b6001401e88730c4e06bc02a8603047e02840e6807c80e7000c004801f00e60294115815502ea180c05c82d8814b01cc0018a5b01ce015430180a480e7000c00f808900e608ac01f815508ae05d4045860304820b648ea823d021a072c73c408ba60a1f74045809c80e7000c52d80e700aa180c03940e7803e003c0d785f6813b0024082408994b605740448055013a002c002800300bf180c11f87891baa37bc02f8dec8017000c00480e30542046407b84cb09e6039c005824f1f41039e00f8a5b05de001400186030542046407b84f309960884938824123aa086c4118de11bde37b46f3847f1bd102760ae8a5b000617f4044805500d20274052800514b6000c004823f10e6189c09e81a50916406c80c901f02c63b22052ca5b0006002400f80e305de0a8411f81190e0e03dc26584f3014a298c78e916504f24542052d15522da05dc790409d82ba01cc00f803d047e1c1c3c4887316360272050c7890e0e007c01e81a30512027411e8bb316da07ea03ec70710e601f4531809d8982122c703407d9c0604ac21d8e9c80e7296c0018005003e0bbc150811901ee132c27980991cea01f473d40698c06000a021c4511f31000e00d8002807f007c1158620800721cc01e80031ca2250c01e800300d2011c050803d000601a40028043007e00f40238005003e00f411f8241056214dc03980630e7e48b426e820b03f20c8421c4043800a01a452d8627007a000c0238043041601ce11f82b10f1213940c184dc80d301a401e80031ca101a64a18005007a000c039806921ba439c7bd84f521b501a6120922d047e1e2400f80050a6e08dc052815502ea01a408b88b30376032c04e40a594b6007c105822b028e07fc02a8289029501ce01e8e39003e003c2fb8241245a296c01e8537046e01cc0aa8175022e06ec05e81a30196029404f852301d6039c07486eb017d01ce00f800f0bee06bc52d822b05de015405e861b023201cc1cd400390e6000a038c0711bf5000e0018149048204066f180071b8d03a62918575037e2bb407483a88037089400d810081b3036402c411d808202f2001c9430006089400d800302031a3c19880fb803e08ac18f815481c706d402c84b301b308640cf406583662a12027cdd1005637b2001ca5b000a007c01e8065009e006c0ab8043000604045174043803e010c06680d918ee038c39791fa81b303641d483ab0ed20fe40f991fa81c731dc8fd86c51762159c2a18202809f01940278005041608cc07180fb02d608fc17b878922e22e1c87940fb846621cc0a140e3809e08cc032887301c604f407d83af1fe6106c7be40e3809e00f407185010239038e01e89a101c5047611f8df5057e376a032c01f00ca05540ba8241022e0b64034922d037608dc4598283013b029404f84450346039c5a980be80cb296c027820b046608ac04e8873017a03ec0dd806521e63bec2a690ee813b013c04e801f14b608ac177821b1c8a39240d58dda813b007c52d822b05de082c0278005013a007c52d822b05de08cc01e800f134217dc06c84cb05ee3a8204ec23f0a6e1e2411b809d028e0152080c37d04a637ea06cc3ab075231445768563080502f6174819e809f013c05e801f02aa05d400d815702b217e416c823703d6049c18f88b314b6010c007898d01b202c42c9865081b3006c00f8155063e22cc4c68175022e06ec2e7801f02ae069400d800501b2379c6db8def02c637aa06cc1bb03460a2400d801f000a06f40958e0301563a7a05ec04f0bf2007c0aa8175007a02f41418277014a027c0ee8117037e06ec07381a2817b007c0aa8175116601a615080d8800702f400184dc809f013c034822f045608cc002801f02b204740a68311032e2e0c0a1812d0201050e0a18241029e02f4072414f84a601fa0a6c2ab00aa052e0d792b902a50476034822f0456082c002801f05de08fc3c4809d00aa09640a3409d803e06bc0a9817503e2079402c819d051207fc08e404f845608bc119808900aa01a40028259028e013c0b582f71f46406c19d9152809f082c0448055009e21cc0a5404f847e1e2402086d30b9e02442f683ff0aa2027418086530512013c0d4414b8296050e5608ddb0286094c4fb414b8436162c701833b1ce9051e08c82a101ee03bc28e808f09f2150405f4113846e0d0a034c22b045e007c00785f7035e01545f188c710e608cc0028069048248b4089813d028e0814258814c828f046415080f701de01ce265808f00e610e2089c241245a086c8df8be30226051c328832b0ce212bc527414788de2eb443b411382320a8407b80ef0996023c05f846f056e31c47464069845608bc00f800f0bee06bc02a8147118e21cc119820b0c5e001401e806902962b0411f87891bb607fc14481a303760734089814d9f4e09cc7d041138482086c089869b1bd20d5c1d1414b829604f4106414b8296139412080071ba5)))) (q (q (ReplayFast.packedGroup 6 0x455284050a29031e22b845b00c202f400c800f01920d74105845d0052069406340d189fe03c2064c0cb0152255416281b105bd031e11f87591252277c09f40c38032009403d845708b6117408180fd00c206d405ec059084e12ca03dc0bb10e617f403d40bb854a25545e181a3036206dc17d81db00a902e65118c6306b902d6081801900b607b425940af815e082203dc01900f6060451140ab8bf60492037c293006201bc05540b1842a0b32052c0db1bb1028e0dd8bf280ff00cc03f40a1909a00a204bc5fd1bd502462fc8dea811f3b9c0158f66810309fc141815480d315d42b389830b5101162f381b3035e16e418780450bf616a43c683bf176e02043358069024502368d5808b841610ca044c1b3118e02d2042c2051bba00ac6e04081968a1752022c68b0d121a14022407780e217ec71940718006037a037c20b044d01b67f58fe9056a3fba034c19b23ce04a4421404b802e3842022c1a307561a444c68122807321ac1d44005808a388c71880050c0204ec025803900da38a46ec850f1c6d00e60258069001238ac6ec80390a3e36f2034c04b000a01a409d806d154a01bc84e8077215601c47b44077a13a11547b4406f8c0201ba038c2a7137a153a037c13b00da2a9403790d3217211547b8406f827601b45528e29262e01bc524800d01023be422a8eaa80df04ec036806f0bf2034477c81371de901be8608eed05da17e485e406d801212ec85b4069800a012c004813b0bf201b40378aa500e201a47b48fdf00620faa038cf6f21920b4c7f2406d809601b40348f69154a0fac01593171dd101b600490cd213e431486482150d2a16c498b8eee80d3276c719404d801238aa025ce31000a1804713804d000a01dc0258e29000a17e41c4823f04821d643c487bf00d218941ec808503fe0a240d181a1171a085c0d2837113fe1672034c005047e1e242fc808500d238da025c6031c52088c40e8241245a08fc3c4808900e2004c2fc808503fe0a240d181a11c5e012c14481a1034a068c0dd806d01160f6435c8ef8811717641b480c88097430c0258ef08113088c40e823f0f1217e404281ff051206840d280891fd23f9c7f78feb0bb21a542d64089847e1e240c18e36810b04ec3b84077800a389400b8071827617e43b885bc809b0014300804d21ae42cc0028603218e13d47b9404d800a013403890b11a36346486983e109aa0fdc170821b012e00bc8df8adb171a11d42d14071809a18bc12091d500e201dc85a84d511fa3daa03bce3707c2086c8df84d507ee025c22283ad171a0dc456f4071848248b48ea80711a1a342c85a909b09aa30bc1fb80170762112c54c84830d8501c603890ab0cba161421884c280e311f427a8f68809b180c7154005800a04ec0128e22800b001409d8025009a0354714404d8276009471a8005027600940388e270042013485d84611ee5013612087bf009a3db41f48443171a0c9485b404d87c2013400080c3048a38aa026c2410f7e0af40798f750bfa06540268f6e80e3001403882410276009403b909d1ed2141452f4077848204ec01280170b7a08541f290b70bfa42f2038c13b004a38c409d80250482475497c823f0e2e001403890ad2162426c3b383b10716005c4e78447088a021c2de820b14463bac0178ba9132e069c0b2841109a20f7412e82b280e338a42898e24800b04ec0128e23000a1584038800480e73ddc0158ef680e304ec0128e2f0446207412092f9047e1d6498b8e251b7a0b9c1dc81a70e9e0fec0388e2c800b04ec01280051c6a01cc05d8e2a80e714e471340058276009471a813b004a0014712823f0eb218ac09d80251c5617f471940058a7242c484d80170b7a082c0398005088a28ac5118fe100623daa039d09b0446207412092f9047e1d6409d8eeb05ce0ee40d3874f07f642bc038c5af02ea0dc42664069830637ca032cee900563da202fceeb00563daa016c02d1e7600ac761402d805a29ba024c03d096d010e2fc8dd0807f13a45a3401f8066196a002c1150ad1000e001860b0009002e0328103023a09ea002c03f0142002c6ed801f000a000c01f800b001200f443981410086436c87390dd1fe20f8c1cb4043801600fc002800310e600f400481410086397c7f990f7124243ba021c04307c638f2021ce3d04ca098c09a401f94b6001401f8627035e0154463800b007a21cc0018009003e17f430180850c36086c11084cb104649c402190f321e243dc87790f50d2a2ac2021ce4b1c920444722403f8016000c004801f01c6010c0ae822b16b200fc0d2844508ae022c02484171c79012601e85010482088c71e92f91c720d04024876f1e01010e00f800901c6296c177809d01ce241c02a82a1023203dc265808d1c79002e02f80a100d2017c0058005007a3e6c79f8293000600f4301804280d3017c039800b007a000c0048e4d10e601a400f803d047e0904383878923aa01dc80580711d8d01ce52d800500be189c0058a5b035e015446380030012007c01e8603010a01cc726408597c6003c020809103460fc41fc82f100fa110421e80b10ad60ea203ec0bf019a0d14035806080e721cc002801f007a08fc383878900e601de2458b1b098101ce809900d031e404202fc00b0006007c01e805f045605540ba82d9047a180c72d405f807a002c001801f01c6) (ReplayFast.packedGroup 6 0x436c879800f00163bea017c00b001217f40028071004b39947268e6d1b860bb47344021804a00840174025804a00be002800300520024056402d801238ea012c03f004a068c5e381bb000a01140db8041090e033c08980be804b0014001803f00e20b1415580b317c60bc402286a3090e01f2011c00b010d007e2fc8e6a8027001442e829715ae082411b80a2801f005c11191ed034e0ee416b81450c2e0aca002c00f173e0012007c0250009003600f8dfb00623dfa002c013001a003c0028e291bb20f8c0118e35071a17ec71b40238bf20032009c02d1c5500360168e2b002600a40068e33004621cc01b8fdf1d860054017403790e600147148037040220da01bc87321463ba400280c51c5100be0338fde80473764011800f000a1184714400d801e00147148059001a0014714802f006e016a009c0510026003409d800f000a38a404384d7009901466ec8005097238a2026c0991bb1003e7138027000a38a402a800f010e013407f8e26801f003c02a805d1c6e06b4154805f099603d402882d10ff5017e0028e291c4e01346ec800f0022081a02ec0051c52389c0268dd9001e0044157404d809a389a02ace2700aa04ec05040558ac2389a029c20b031100b60048e27005a00147148dd90ba23892016cdd9000a01fc714400d801636f2002c00d000a00b40528dd900a613cc02a8525047e388c2458df280ab182c00240538752001401680a518a20f5c035846f001a0eac1ec800904821efc1b08e26808b00fc06e8344805b0034002840910e600a401081a50a0a08fc3ac81450bfa182c3b840218016181c0cf80211092182c31340218432014a002c005001a38aa00dc2cd039e082c5f1899a800b0014006cb9f0049001600d80290042005c006802d000a1a94848861d1c6614e42fc9096805b00842ff8e33089e006c2bf8028804300b471286091c6e006c014842f0bfe38cc022802105120a947f485311d86069c254857d00d9008601086090342068c0f18055012a06e202ac2cb05a202bc04f40458c1238dc26c85ff1c66006c014842f008a0a240698e37063208fc25480b71de501163048e3709b2034c010801b085e06840d181e3063206e403182cb05a2481a016c00d211e006c014800d01763b9c04781688037006c711800d801a04ec022802d03320282016c055005a389a022c055005a003402e85e7034a389c352804480bb0154016800d027602847134055801a21cc1d685a91c4a04ec05083a909960e9c1ec805d249637642428dbd00560ee4297805521a1017677583b9216100b6006805d1c4a07dc217802d015638cc006805d1c4a179c0d28e2f0a720ad471a86011c6d00b608f802c80bb017402f84850bf2018202fc8730019017629c8e34805b179c0d285a9075a00b4022c2231c5e38c41b68e2c805b179c03485f500460224022830f010218341258291017e024c090400d8052003401681f7000a1a9402e800b00ca017c4ed85391c6617e4039405d80520034016807b056100b66ec851f0171003600680bd005a01740b480b880bb003405e8dd9031a106c7ef400d83ee00146ec86a5001a14f47f0400d93b638cc29c800d0bf23fb2006cdd9002e276c018824700ee38dc037800d00b902f601b80b91c4902ee09d8025006e388c05cc42f027600940fb8005017202ec0088dbd0aee0f141d485390996087c1a680bd0c0238d205ec3c5075210ac384851d001600e205dc0b90276009429880bb0bf214e477b40bb827600940798e32817307dc00286a50276009471340a58042484c13e88cd08ba1dec27488630f1e260c61c401d803a1182030c0611c65028671280a1090a02946de40b78026177205ac003010d02a611e82d480f7002c0c64067805a1032030c44f0ad1016e29282b080b317446ec40558bf238ca005c07b0206002c02c805508d2016c4aa80f1055213e42b3806100b2015423580bb00f6016c4aa82a9020603c42658289088a006401e800b004a00a47148dd91c6600cc03383ad073e1f343e98b391002218405482150fd2187c8628695219902a684988552131019e081805b01e2002c02c805508d201ec4aa82a909f2159c00c831c80b7016402a811b03ae21d41e480190206016c0d8842b24a501863ce8a7d1705015602c91ff02e202a40b88a2304fe255414d82a100aa02d40d880d880b301840338059099e0092033c061001601ec081801902e20d7403381b1036e015411689370b8e11b2033c171001612cc05e83cc80b301840658067053601540d8857703be0162033c0cb00c228444d6805480c30a84033400b80f602ec08180192626002c30880f107520eac628828905360eb41e283c70aa201840ec80cd262a02e40b88403041611142bb8a750182069401486f5047e1d640a2851508263962005d31300f6132c00580ed034230140d28029019205c41ae8299088a082c11f82490eb248940a29239096d002e27784e7262601ec05d810300322b14986871b053203740ec84bd019a02e405f8275001608d203dc62300f6115c22d845d0032040c07e8061017a06d405b40c181520464060835c816f01ec22b845b0032117408180c301fa018405e81a5001e181c22f80bb01920d741058885251e09d418780d1016e0a04063878b01aa1fd42f6805b0856168206ac0290db619441478929028a)) (q (ReplayFast.packedGroup 6 0x4a00ac5f9000a00f400a80188017002c002803d000e38e200cc007001638e200ac005075e001c020400b801600543528037000e006400dce4f0066377200cc00b004e04ba00ac009006e005400bc0071ca100560059317000e00dc002800d002a011c5174015800a003400180291786014c00d400b801200543048007006e002c1c982410e3a475400b913910963e4401d80330132003c2658947021e2e4403c4017800e005401b800b1bba182400384f50c5218148a54013800e3962005c00b000e00ba005c0090016005400280030052001c01b80490a72181472d400b8012004c003803704823774728800b0b2237da009c015000e00dc009804701f200340024013802a004c00280030451003e05a8004801b000c01e84a0800f001c004800d000a000c11f8a8100aa37f41728de2801b003c00580050482003400780190c12000c014801701ca000c01480170061006e002815913362f8c5e186c7150d00661528005000600a40ac8bc30d4a068c0d281e30035003e302800d000a000c01482212382090491680170c12003c24d8def181e113c2ff8dea801f00140018dd51c0e38240138087000a1a9470181bd04d62bd2006c005000600a4120922d047e005c30480150c0a00340078e07002a11e424085ff1c09003e0028bc3150e06940dd82cd01162fca006c2bf1bde2ae46f640078012001400680451c7e001c71e81391b7e002c1f68df4800f00641208017001e36fc0038dda803300140018e0c801b00140018029000a003403a800f047e09048ea80170006002c00c801f0042000c3998086803f00240438e87053e39ba00cc00d0016001403a800f04821cf411f8017000600640438021076200d40708e99186a007a00cc0091cfe0ec4737400f8012088c8f6800500ea002c00c800f0046029c22286c509f60eb401c4023800a01d4105885d12520694313400f8012002c08381090c4e015c01c400d801200340118e81001200146e3823f0e0e378c5318315001e39fa011c00d004600ac00b80050482001c10d8841044249c403a802d13b616f42bf8de91bde009410584450bf237b411e86b507e618ec21886530d262ac2016c017000e3782015c023001a37144ed8dcf000a373411f87071b6e298c0214023802e00141208a5f00ea00b2006c005007e01d400b800d00460904015803194be00b66db81391bdd00ae0068023001200fc00b83028047003401f8017047e0e4c002800300160ae4043400d801a00fc011802b1bc215cc6e2402b801200fc12080170202005c002823f048228ac2c389db009e17e4012cdeb000e373a011c00d007e08fc00b80210d4a002c00b815b00120054011848b1bc637ac29c81e88047001470285870bf2381a010cde109160082006c005000638346ed802d005600c40128023002a005c00685390c3a074c0058df4801b00340058a9a805b00140118a3b0029009600480171f0200942b98efe804b0024158803100163fd2011c0170d4a376c25c8e3c803f092491283f70f421c84617850d0a6a101c25187a50fb20ef41584015800a00f40048e61003e0054002800300463934002801f00b21c8c72f401f8482393400280030096005400f8ddf0b2200940028003005208fc726804b002a007c6ef82410b2201c44ed8a2b000a002c7f985870059007e00280031c9a012c02a80051bf2126c6ef40159c9a370c00f80151c76015601f800517862a1c0d281bb047e0b34383808c802b005428c8df8803f016c02a80170c5e16f410a801f1cd1016e00280598006384202ac0050006012c6ef8005047e090400385871e4101160018e0d00ea392a016c00b005a17e455b402d801600648b9901b00de37aa012c00b1fe500860058dfa803b002c25040098c1617f401b801d004a4504002800300420024012804507c600b401b8055072608fc2458087132e002c6e74055804a00fc00b8e58808b00747c28005008a0ebc6f64045804a024200ec01d004a025a00ec0250012008401983e3008a099413185fd076a439400e8f06808b002401f802107c600cc012800504c617f430182b10af617448a4402d804a17f47234025807e182c002800300420e4c0168087004a002403a8e4b0482475401d8dda805b182c005803f005a009401084531b7d00b60128005007a182c71c40258c0600fc10a802d004a01060998004805b02a4002402582b600fa004c005007a00240168005007e01d42fe80410492478c0108393000639b4085808700160092020c0090bfa39a2016c60b005900fe00280030051008600280030052001401e80410c1638e401f80410c1600140108017008a37d424d8dda808317f4002803d008200fc0028051800601342508085048101360028071047e1e2472e8e590016042c6fb4041807e008400b80410bfa0114026815b1c090136002823f0eb2020c3158dce808b086c8df93050fba13cc1ec83ad06c215a4237894e808317f411f87890082085454480b08083002c01f800500e2180c0028ea11d461264702403f807e00bc2fe8041000a01d400180451cee39ec2568022808b39cc73b8e7b05da3712020c60b1c7900fe00280031c2500de01e8004805f04c400240218c1614ec0108005000600a4016809d000a00f400485b51bbe14246fc4021800a000c004802900421dec2fe802f21de) (q (ReplayFast.packedGroup 2 0x1c01b800d1c9e003c004809b000a00f40088001000a01d4004800b001e001c72e84d9052608fc12080630e7e1e2491681ff0b1210e2004c005007a002400b400f800a00fc0038037001600540288005000e00dc001800f003a006c158400d8016004c10a8015000a001c01b85bd009a0032009c015006e) (ReplayFast.packedGroup 0 0x280030052)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35331 : (runProg 6 (evenMask 217) (s35331,get4 s35331 0) p35331).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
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
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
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
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 44] [16] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 44] [16] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4221 := (m.poolC true [14, 38] [16] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 44] [16] 0 0 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4283 := (m.poolC true [19, 38] [32] 0 0 (by decide))
  have Z4287 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4293 := (m.poolC true [19, 44] [16] 0 0 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 44] [16] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 44] [32] 0 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 44] [16] 0 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4433 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4493 := (m.poolC true [26, 44] [16] 0 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4523 := (m.poolC true [28, 38] [32] 0 0 (by decide))
  have Z4529 := (m.poolC true [28, 42] [16] 0 0 (by decide))
  have Z4533 := (m.poolC true [28, 44] [16] 0 0 (by decide))
  have Z4535 := (m.poolC true [28, 44] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4609 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4629 := (m.poolC true [38, 44] [16] 0 0 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4645 := (m.poolC true [38, 62] [16] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4673 := (m.poolC true [42, 44] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 44] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4695 := (m.poolC true [44, 55] [32] 0 0 (by decide))
  have Z4697 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4699 := (m.poolC true [44, 59] [32] 0 0 (by decide))
  have Z4701 := (m.poolC true [44, 61] [16] 0 0 (by decide))
  have Z4703 := (m.poolC true [44, 61] [32] 0 0 (by decide))
  have Z4705 := (m.poolC true [44, 62] [16] 0 0 (by decide))
  have Z4707 := (m.poolC true [44, 62] [32] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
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
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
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
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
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
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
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
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5914 := (m.poolC false [33] [15, 63] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5926 := (m.poolC false [40] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5969 := (m.poolC false [3, 12] [15] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 12] [63] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 12] [63] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 24] [15] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 24] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 36] [15] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 53] [15] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 53] [63] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 57] [15] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 60] [15] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 60] [63] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6049 := (m.poolC false [5, 18] [15] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [63] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6069 := (m.poolC false [5, 36] [15] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [63] 0 0 (by decide))
  have Z6073 := (m.poolC false [5, 40] [15] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 40] [63] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 58] [15] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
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
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6161 := (m.poolC false [6, 58] [15] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6375 := (m.poolC false [17, 40] [63] 0 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6429 := (m.poolC false [18, 53] [15] 0 0 (by decide))
  have Z6431 := (m.poolC false [18, 53] [63] 0 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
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
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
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
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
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
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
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
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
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
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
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
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  intro h3 h4 h9 h50 h51 h53 h57 h68 h69 h71 h74 h75 h85 h117 h118 h121
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := posOk (f:=f) (i:=121) ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mpr h121)
  have u1 := Z1
  have u65 := Z2
  have u73 := (R u75 (R u74 (R u65 Z434 65) 74) 75)
  have u10 := (R u74 Z459 74)
  have u11 := (R u75 Z512 75)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u114 := (R u121 (R u113 Z2508 113) 121)
  have u115 := (R u121 (R u113 Z2512 113) 121)
  have u97 := (R u121 (R u113 Z2518 113) 121)
  have u81 := (R u121 (R u113 Z2519 113) 121)
  have good : Claims4 f s35331 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3760,Z7443,(R u1 Z4 1)⟩,⟨(R (R Z1280 u9 9) u57 57),Z5140,(R (R Z1280 u9 9) u57 57),(R (R Z1280 u9 9) u57 57)⟩,⟨(R Z2027 u71 71),Z5951,(R Z2027 u71 71),(R Z2027 u71 71)⟩,⟨(R u121 (R u113 Z2930 113) 121),(R (R (R Z6788 u4 4) u68 68) u118 118),(R u121 (R u113 Z2930 113) 121),(R u121 (R u113 Z2930 113) 121)⟩⟩,⟨⟨(R Z378 u4 4),Z3983,Z7550,(R Z378 u4 4)⟩,⟨(R u96 Z1452 96),Z5362,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R Z2212 u11 11),Z6088,(R Z2212 u11 11),(R Z2212 u11 11)⟩,⟨(R (R Z3130 u53 53) u57 57),(R (R Z6865 u4 4) u68 68),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨(R Z697 u10 10),Z4367,Z7712,(R Z697 u10 10)⟩,⟨Z1624,Z5586,Z1624,Z1624⟩,⟨Z2346,Z6398,Z2346,Z2346⟩,⟨Z3325,Z6986,Z3325,Z3325⟩⟩,⟨⟨(R Z1015 u4 4),Z4703,(R Z7803 u118 118),(R Z1015 u4 4)⟩,⟨Z1847,Z5751,Z1847,Z1847⟩,⟨(R (R (R (R (R u49 Z2505 49) u50 50) u51 51) u53 53) u57 57),Z6632,(R (R (R (R (R u49 Z2505 49) u50 50) u51 51) u53 53) u57 57),(R (R (R (R (R u49 Z2505 49) u50 50) u51 51) u53 53) u57 57)⟩,⟨Z3555,(R Z7121 u71 71),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3818,Z7465,(R u74 (R u65 Z70 65) 74)⟩,⟨Z1338,Z5188,Z1338,Z1338⟩,⟨(R u112 Z2065 112),(R (R Z5992 u4 4) u68 68),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u121 Z2978 121),(R (R Z6805 u4 4) u68 68),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u74 (R Z507 u73 73) 74),Z4047,Z7591,(R u74 (R Z507 u73 73) 74)⟩,⟨(R u85 Z1506 85),Z5404,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨Z2242,(R Z6138 u71 71),Z2242,Z2242⟩,⟨Z3176,(R (R Z6881 u4 4) u68 68),Z3176,Z3176⟩⟩,⟨⟨(R Z774 u71 71),Z4461,Z7740,(R Z774 u71 71)⟩,⟨(R u96 Z1653 96),Z5658,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2386 112),Z6436,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3393,Z7007,Z3393,Z3393⟩⟩,⟨⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z4764,(R Z7834 u118 118),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨(R Z1897 u53 53),Z5807,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R Z2680 u114 114),(R Z6684 u118 118),(R Z2680 u114 114),(R Z2680 u114 114)⟩,⟨Z3616,(R (R Z7140 u71 71) u118 118),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z263,Z3852,Z7487,Z263⟩,⟨(R Z1383 u11 11),Z5260,(R Z1383 u11 11),(R Z1383 u11 11)⟩,⟨(R u121 Z2121 121),(R (R Z6020 u4 4) u68 68),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z3028 121),(R (R Z6833 u4 4) u68 68),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u75 (R Z562 u73 73) 75),Z4221,Z7611,(R u75 (R Z562 u73 73) 75)⟩,⟨(R u32 Z1535 32),Z5489,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2280 112),(R Z6168 u71 71),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3229,Z6932,Z3229,Z3229⟩⟩,⟨⟨(R Z906 u50 50),Z4587,(R Z7760 u118 118),(R Z906 u50 50)⟩,⟨(R Z1736 u50 50),Z5696,(R Z1736 u50 50),(R Z1736 u50 50)⟩,⟨(R u112 Z2428 112),Z6540,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3452,(R Z7073 u71 71),Z3452,Z3452⟩⟩,⟨⟨(R Z1170 u21 21),Z4926,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨Z1954,Z5831,Z1954,Z1954⟩,⟨(R (R Z2810 u51 51) u53 53),(R (R Z6721 u4 4) u68 68),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩,⟨Z3651,(R Z7161 u71 71),Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z299,Z3870,Z7520,Z299⟩,⟨(R u32 Z1414 32),Z5303,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2176,Z6060,Z2176,Z2176⟩,⟨Z3080,(R (R Z6849 u4 4) u68 68),Z3080,Z3080⟩⟩,⟨⟨(R Z640 u9 9),Z4297,(R Z7692 u118 118),(R Z640 u9 9)⟩,⟨(R u32 Z1577 32),Z5554,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2326,Z6348,Z2326,Z2326⟩,⟨(R u48 (R u32 Z3274 32) 48),Z6952,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z4643,Z7781,(R (R Z960 u3 3) u51 51)⟩,⟨(R (R Z1791 u3 3) u51 51),Z5727,(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨(R u48 Z2471 48),Z6588,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3503,(R Z7092 u71 71),Z3503,Z3503⟩⟩,⟨⟨(R u32 Z1221 32),Z5067,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z1989,Z5859,Z1989,Z1989⟩,⟨Z2847,(R (R (R Z6740 u4 4) u68 68) u71 71),Z2847,Z2847⟩,⟨Z3684,Z7414,Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3764,Z7447,(R u1 Z14 1)⟩,⟨(R (R Z1301 u73 73) u81 81),Z5144,(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨(R u48 Z2035 48),(R (R Z5969 u4 4) u68 68),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u121 (R u113 Z2937 113) 121),(R (R Z6792 u4 4) u68 68),(R u121 (R u113 Z2937 113) 121),(R u121 (R u113 Z2937 113) 121)⟩⟩,⟨⟨(R (R Z404 u68 68) u71 71),Z3995,Z7562,(R (R Z404 u68 68) u71 71)⟩,⟨Z1466,Z5370,Z1466,Z1466⟩,⟨Z2223,Z6100,Z2223,Z2223⟩,⟨(R u121 Z3143 121),(R (R (R Z6869 u4 4) u68 68) u118 118),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u74 Z715 74),Z4391,Z7720,(R u74 Z715 74)⟩,⟨(R u32 Z1636 32),Z5624,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2351 48),Z6412,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3331,Z6990,Z3331,Z3331⟩⟩,⟨⟨Z1024,Z4713,Z7812,Z1024⟩,⟨Z1858,Z5767,Z1858,Z1858⟩,⟨Z2647,Z6648,Z2647,Z2647⟩,⟨Z3561,(R Z7125 u71 71),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3823,Z7470,(R u65 Z130 65)⟩,⟨(R u74 Z1343 74),Z5203,(R u74 Z1343 74),(R u74 Z1343 74)⟩,⟨(R u112 Z2073 112),(R (R Z6000 u4 4) u68 68),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2985,(R (R Z6810 u4 4) u68 68),Z2985,Z2985⟩⟩,⟨⟨(R u75 Z543 75),Z4123,Z7595,(R u75 Z543 75)⟩,⟨(R u85 Z1512 85),Z5410,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨(R u48 Z2249 48),(R Z6146 u71 71),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R Z3205 u118 118),(R Z6887 u71 71),(R Z3205 u118 118),(R Z3205 u118 118)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4499,Z7745,(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1657 96),Z5669,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2390 112),Z6496,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3399,Z7014,Z3399,Z3399⟩⟩,⟨⟨(R Z1116 u21 21),Z4780,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨(R (R (R Z1922 u69 69) u97 97) u117 117),Z5813,(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R (R Z1922 u69 69) u97 97) u117 117)⟩,⟨Z2754,Z6696,Z2754,Z2754⟩,⟨Z3620,(R Z7145 u71 71),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z272,Z3858,Z7492,Z272⟩,⟨(R u75 Z1394 75),Z5264,(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨Z2139,(R (R Z6026 u4 4) u68 68),Z2139,Z2139⟩,⟨(R u121 Z3037 121),(R (R Z6837 u4 4) u68 68),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R (R Z591 u4 4) u10 10),Z4231,Z7615,(R (R Z591 u4 4) u10 10)⟩,⟨(R u96 Z1549 96),Z5503,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2287 112),Z6310,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3236,Z6937,Z3236,Z3236⟩⟩,⟨⟨Z921,Z4609,Z7766,Z921⟩,⟨Z1756,Z5704,Z1756,Z1756⟩,⟨(R u112 Z2432 112),Z6546,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3463,(R Z7079 u71 71),Z3463,Z3463⟩⟩,⟨⟨(R u85 Z1185 85),Z5028,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨Z1963,Z5835,Z1963,Z1963⟩,⟨Z2823,(R (R Z6725 u4 4) u68 68),Z2823,Z2823⟩,⟨Z3658,(R Z7168 u71 71),Z3658,Z3658⟩⟩⟩,⟨⟨⟨Z309,Z3875,Z7524,Z309⟩,⟨(R u32 Z1424 32),Z5308,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u74 Z2180 74),Z6069,(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨Z3099,(R (R Z6853 u4 4) u68 68),Z3099,Z3099⟩⟩,⟨⟨Z648,Z4315,Z7697,Z648⟩,⟨(R u32 Z1581 32),Z5561,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2332,Z6362,Z2332,Z2332⟩,⟨(R u112 (R u96 Z3300 96) 112),Z6961,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z979,Z4673,(R Z7789 u118 118),Z979⟩,⟨(R Z1813 u97 97),Z5738,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R u112 Z2475 112),Z6601,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3510,(R Z7097 u71 71),Z3510,Z3510⟩⟩,⟨⟨(R u96 Z1236 96),Z5071,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z1996,Z5864,Z1996,Z1996⟩,⟨Z2865,(R (R (R Z6744 u4 4) u68 68) u71 71),Z2865,Z2865⟩,⟨Z3701,(R Z7418 u118 118),Z3701,Z3701⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3771,Z7451,Z35⟩,⟨Z1312,Z5161,Z1312,Z1312⟩,⟨(R u48 Z2044 48),(R (R Z5974 u4 4) u68 68),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2958,(R (R Z6797 u4 4) u68 68),Z2958,Z2958⟩⟩,⟨⟨(R u74 Z498 74),Z4023,Z7579,(R u74 Z498 74)⟩,⟨Z1482,Z5380,Z1482,Z1482⟩,⟨(R u75 Z2228 75),(R Z6119 u71 71),(R u75 Z2228 75),(R u75 Z2228 75)⟩,⟨(R Z3155 u117 117),(R (R Z6873 u4 4) u68 68),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨Z738,Z4405,Z7728,Z738⟩,⟨(R u96 Z1645 96),Z5631,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2361 48),Z6418,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3339,Z6994,Z3339,Z3339⟩⟩,⟨⟨Z1037,Z4721,Z7816,Z1037⟩,⟨(R Z1870 u68 68),Z5784,(R Z1870 u68 68),(R Z1870 u68 68)⟩,⟨Z2671,Z6664,Z2671,Z2671⟩,⟨Z3574,(R Z7130 u71 71),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3827,(R Z7479 u118 118),(R u1 Z205 1)⟩,⟨(R u74 Z1352 74),Z5230,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨Z2084,(R (R (R Z6009 u4 4) u68 68) u118 118),Z2084,Z2084⟩,⟨Z3005,(R (R Z6814 u4 4) u68 68),Z3005,Z3005⟩⟩,⟨⟨(R u75 Z547 75),Z4169,(R Z7600 u118 118),(R u75 Z547 75)⟩,⟨(R u32 Z1521 32),Z5416,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2259 48),(R Z6154 u71 71),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R Z3210 u118 118),(R Z6892 u71 71),(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4523,(R Z7749 u118 118),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5682,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u48 Z2404 48),Z6508,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3436,Z7025,Z3436,Z3436⟩⟩,⟨⟨(R u85 Z1124 85),Z4875,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z1930,Z5823,Z1930,Z1930⟩,⟨(R (R Z2759 u50 50) u53 53),Z6708,(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,⟨Z3637,(R Z7150 u71 71),Z3637,Z3637⟩⟩⟩,⟨⟨⟨Z290,Z3862,Z7497,Z290⟩,⟨(R u75 Z1400 75),Z5272,(R u75 Z1400 75),(R u75 Z1400 75)⟩,⟨(R Z2158 u10 10),Z6042,(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨(R Z3050 u115 115),(R (R Z6841 u4 4) u68 68),(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨(R u74 Z607 74),Z4249,(R Z7625 u118 118),(R u74 Z607 74)⟩,⟨(R u96 Z1559 96),Z5526,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2306,Z6320,Z2306,Z2306⟩,⟨Z3254,Z6943,Z3254,Z3254⟩⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z4619,Z7772,(R (R Z931 u81 81) u114 114)⟩,⟨(R (R Z1762 u97 97) u114 114),Z5712,(R (R Z1762 u97 97) u114 114),(R (R Z1762 u97 97) u114 114)⟩,⟨(R u112 Z2436 112),Z6560,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3489,(R Z7084 u71 71),Z3489,Z3489⟩⟩,⟨⟨Z1201,Z5058,Z1201,Z1201⟩,⟨(R Z1973 u118 118),Z5845,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R (R Z2836 u115 115) u117 117),(R (R Z6729 u4 4) u68 68),(R (R Z2836 u115 115) u117 117),(R (R Z2836 u115 115) u117 117)⟩,⟨Z3665,Z7402,Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z316,Z3880,Z7530,Z316⟩,⟨(R u32 Z1431 32),Z5323,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2191,Z6074,Z2191,Z2191⟩,⟨Z3104,(R (R Z6857 u4 4) u68 68),Z3104,Z3104⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z4339,Z7701,(R (R Z666 u69 69) u73 73)⟩,⟨(R u96 Z1601 96),Z5565,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2338,Z6372,Z2338,Z2338⟩,⟨Z3317,Z6965,Z3317,Z3317⟩⟩,⟨⟨(R (R Z986 u81 81) u115 115),Z4687,Z7794,(R (R Z986 u81 81) u115 115)⟩,⟨Z1818,Z5742,Z1818,Z1818⟩,⟨(R u112 Z2479 112),(R Z6612 u118 118),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3527,(R (R Z7102 u71 71) u118 118),Z3527,Z3527⟩⟩,⟨⟨(R u96 Z1244 96),Z5103,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2006,Z5869,Z2006,Z2006⟩,⟨(R Z2887 u118 118),(R (R Z6779 u4 4) u68 68),(R Z2887 u118 118),(R Z2887 u118 118)⟩,⟨Z3708,Z7434,Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3799,(R Z7456 u118 118),(R u74 (R u65 Z66 65) 74)⟩,⟨(R Z1333 u10 10),Z5183,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R u48 Z2050 48),(R (R Z5985 u4 4) u68 68),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R (R Z2967 u50 50) u57 57),(R (R (R Z6801 u4 4) u68 68) u118 118),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨(R u74 Z502 74),Z4033,Z7587,(R u74 Z502 74)⟩,⟨Z1498,Z5391,Z1498,Z1498⟩,⟨Z2232,(R Z6130 u71 71),Z2232,Z2232⟩,⟨Z3165,(R (R (R Z6877 u4 4) u68 68) u118 118),Z3165,Z3165⟩⟩,⟨⟨(R u75 Z762 75),Z4417,(R Z7736 u118 118),(R u75 Z762 75)⟩,⟨(R u96 Z1649 96),Z5646,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2376 112),(R Z6429 u118 118),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3384,Z7001,Z3384,Z3384⟩⟩,⟨⟨(R Z1041 u68 68),Z4731,(R Z7825 u118 118),(R Z1041 u68 68)⟩,⟨(R Z1892 u53 53),Z5788,(R Z1892 u53 53),(R Z1892 u53 53)⟩,⟨(R (R Z2675 u114 114) u115 115),(R Z6676 u118 118),(R (R Z2675 u114 114) u115 115),(R (R Z2675 u114 114) u115 115)⟩,⟨Z3591,(R Z7135 u71 71),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z250,Z3831,Z7483,Z250⟩,⟨Z1362,Z5255,Z1362,Z1362⟩,⟨(R (R Z2109 u9 9) u57 57),(R (R Z6014 u4 4) u68 68),(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨(R (R Z3020 u51 51) u57 57),(R (R Z6829 u4 4) u68 68),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨(R u75 Z557 75),Z4187,(R Z7607 u118 118),(R u75 Z557 75)⟩,⟨(R u32 Z1531 32),Z5478,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2273 112),(R Z6161 u71 71),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3224,(R (R Z6896 u71 71) u118 118),Z3224,Z3224⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4539,Z7753,(R u49 (R u1 Z850 1) 49)⟩,⟨Z1725,Z5690,Z1725,Z1725⟩,⟨(R u48 Z2408 48),Z6524,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3445,(R Z7068 u71 71),Z3445,Z3445⟩⟩,⟨⟨(R Z1147 u118 118),Z4903,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨Z1943,Z5827,Z1943,Z1943⟩,⟨Z2797,(R (R Z6716 u4 4) u68 68),Z2797,Z2797⟩,⟨Z3644,(R Z7154 u71 71),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R Z294 u69 69),Z3866,Z7512,(R Z294 u69 69)⟩,⟨(R u75 Z1405 75),Z5287,(R u75 Z1405 75),(R u75 Z1405 75)⟩,⟨Z2167,Z6050,Z2167,Z2167⟩,⟨Z3056,(R (R Z6845 u4 4) u68 68),Z3056,Z3056⟩⟩,⟨⟨Z626,Z4283,Z7631,Z626⟩,⟨(R u32 Z1573 32),Z5541,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2314,Z6336,Z2314,Z2314⟩,⟨Z3260,Z6948,Z3260,Z3260⟩⟩,⟨⟨Z936,Z4629,(R Z7777 u118 118),Z936⟩,⟨(R Z1786 u51 51),Z5721,(R Z1786 u51 51),(R Z1786 u51 51)⟩,⟨(R u48 Z2461 48),Z6576,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3496,(R Z7088 u71 71),Z3496,Z3496⟩⟩,⟨⟨(R u32 Z1215 32),Z5062,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1977,Z5854,Z1977,Z1977⟩,⟨Z2841,(R (R (R Z6735 u4 4) u68 68) u71 71),Z2841,Z2841⟩,⟨Z3672,Z7408,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R Z326 u3 3),Z3884,Z7544,(R Z326 u3 3)⟩,⟨(R u96 Z1445 96),Z5337,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2203,Z6080,Z2203,Z2203⟩,⟨Z3115,(R (R Z6861 u4 4) u68 68),Z3115,Z3115⟩⟩,⟨⟨Z671,Z4353,Z7706,Z671⟩,⟨(R u96 Z1605 96),Z5580,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2342,(R Z6384 u118 118),Z2342,Z2342⟩,⟨Z3321,Z6970,Z3321,Z3321⟩⟩,⟨⟨Z993,Z4695,Z7799,Z993⟩,⟨(R Z1841 u4 4),Z5746,(R Z1841 u4 4),(R Z1841 u4 4)⟩,⟨(R u112 Z2483 112),Z6622,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3539,(R Z7106 u71 71),Z3539,Z3539⟩⟩,⟨⟨Z1255,Z5122,Z1255,Z1255⟩,⟨Z2017,(R Z5883 u71 71),Z2017,Z2017⟩,⟨(R u121 (R u113 Z2921 113) 121),(R (R Z6784 u4 4) u68 68),(R u121 (R u113 Z2921 113) 121),(R u121 (R u113 Z2921 113) 121)⟩,⟨Z3735,(R Z7439 u118 118),Z3735,Z3735⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3761,Z7444,(R u1 Z6 1)⟩,⟨Z1281,Z5141,Z1281,Z1281⟩,⟨(R Z2028 u71 71),(R (R Z5954 u4 4) u68 68),(R Z2028 u71 71),(R Z2028 u71 71)⟩,⟨(R u121 (R u113 Z2933 113) 121),(R (R Z6789 u4 4) u68 68),(R u121 (R u113 Z2933 113) 121),(R u121 (R u113 Z2933 113) 121)⟩⟩,⟨⟨(R Z379 u4 4),Z3987,Z7551,(R Z379 u4 4)⟩,⟨(R u96 Z1456 96),Z5363,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R Z2214 u11 11),Z6093,(R Z2214 u11 11),(R Z2214 u11 11)⟩,⟨(R (R Z3131 u53 53) u57 57),(R (R Z6866 u4 4) u68 68),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨(R u74 Z702 74),Z4375,Z7714,(R u74 Z702 74)⟩,⟨(R u32 Z1628 32),Z5595,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2347,Z6400,Z2347,Z2347⟩,⟨Z3326,(R Z6987 u118 118),Z3326,Z3326⟩⟩,⟨⟨Z1016,Z4705,Z7805,Z1016⟩,⟨Z1850,Z5760,Z1850,Z1850⟩,⟨Z2628,(R Z6636 u118 118),Z2628,Z2628⟩,⟨Z3557,(R Z7122 u71 71),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3820,Z7466,(R u65 Z71 65)⟩,⟨(R u74 Z1339 74),Z5189,(R u74 Z1339 74),(R u74 Z1339 74)⟩,⟨(R u112 Z2067 112),(R (R Z5994 u4 4) u68 68),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u121 Z2979 121),(R (R Z6807 u4 4) u68 68),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u74 (R Z508 u73 73) 74),Z4059,(R Z7592 u118 118),(R u74 (R Z508 u73 73) 74)⟩,⟨(R u85 Z1507 85),Z5405,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨(R u48 Z2243 48),(R Z6140 u71 71),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3181,(R (R Z6882 u4 4) u68 68),Z3181,Z3181⟩⟩,⟨⟨Z777,Z4467,Z7741,Z777⟩,⟨(R u96 Z1654 96),Z5660,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2387 112),Z6440,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3394,Z7009,Z3394,Z3394⟩⟩,⟨⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z4773,(R Z7835 u118 118),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨Z1899,Z5809,Z1899,Z1899⟩,⟨Z2748,(R Z6686 u118 118),Z2748,Z2748⟩,⟨Z3617,(R Z7142 u71 71),Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z267,Z3854,Z7488,Z267⟩,⟨(R Z1385 u11 11),Z5261,(R Z1385 u11 11),(R Z1385 u11 11)⟩,⟨(R (R Z2131 u73 73) u97 97),(R (R Z6022 u4 4) u68 68),(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨Z3031,(R (R (R Z6834 u4 4) u68 68) u118 118),Z3031,Z3031⟩⟩,⟨⟨(R u75 (R Z564 u73 73) 75),Z4223,Z7612,(R u75 (R Z564 u73 73) 75)⟩,⟨(R u96 Z1546 96),Z5496,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2281 112),Z6296,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3233,Z6933,Z3233,Z3233⟩⟩,⟨⟨(R Z907 u50 50),Z4601,(R Z7761 u118 118),(R Z907 u50 50)⟩,⟨(R Z1737 u50 50),Z5699,(R Z1737 u50 50),(R Z1737 u50 50)⟩,⟨(R u112 Z2429 112),Z6541,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3454,(R Z7075 u71 71),Z3454,Z3454⟩⟩,⟨⟨(R Z1172 u21 21),Z4932,(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨Z1955,Z5832,Z1955,Z1955⟩,⟨(R (R Z2813 u51 51) u53 53),(R (R Z6722 u4 4) u68 68),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩,⟨Z3653,(R Z7162 u71 71),Z3653,Z3653⟩⟩⟩,⟨⟨⟨Z303,Z3871,Z7521,Z303⟩,⟨(R u32 Z1418 32),Z5304,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u74 Z2177 74),Z6062,(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨Z3086,(R (R Z6850 u4 4) u68 68),Z3086,Z3086⟩⟩,⟨⟨(R Z643 u9 9),Z4299,Z7693,(R Z643 u9 9)⟩,⟨(R u32 Z1578 32),Z5557,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2328,Z6349,Z2328,Z2328⟩,⟨(R u48 (R u32 Z3280 32) 48),Z6953,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z4645,Z7786,(R (R Z962 u3 3) u51 51)⟩,⟨Z1796,Z5730,Z1796,Z1796⟩,⟨(R u112 Z2472 112),Z6592,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3505,(R Z7093 u71 71),Z3505,Z3505⟩⟩,⟨⟨(R u96 Z1229 96),Z5068,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z1990,Z5860,Z1990,Z1990⟩,⟨Z2852,(R (R (R Z6741 u4 4) u68 68) u71 71),Z2852,Z2852⟩,⟨Z3686,Z7415,Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u9 9),Z3765,(R Z7448 u118 118),(R (R (R u1 Z18 1) u3 3) u9 9)⟩,⟨Z1307,Z5145,Z1307,Z1307⟩,⟨(R u48 Z2038 48),(R (R Z5970 u4 4) u68 68),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u121 (R u113 Z2939 113) 121),(R (R Z6793 u4 4) u68 68),(R u121 (R u113 Z2939 113) 121),(R u121 (R u113 Z2939 113) 121)⟩⟩,⟨⟨(R Z405 u68 68),Z4013,Z7565,(R Z405 u68 68)⟩,⟨Z1473,Z5374,Z1473,Z1473⟩,⟨(R u75 Z2224 75),(R Z6110 u71 71),(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨(R u121 Z3144 121),(R (R Z6870 u4 4) u68 68),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u74 Z716 74),Z4395,(R Z7723 u118 118),(R u74 Z716 74)⟩,⟨(R u32 Z1642 32),Z5627,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2352 48),Z6413,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3333,Z6991,Z3333,Z3333⟩⟩,⟨⟨Z1028,Z4715,Z7813,Z1028⟩,⟨Z1865,Z5775,Z1865,Z1865⟩,⟨Z2648,Z6652,Z2648,Z2648⟩,⟨Z3564,(R Z7126 u71 71),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3824,Z7471,(R u1 Z195 1)⟩,⟨(R u74 Z1347 74),Z5211,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u112 Z2074 112),(R (R Z6002 u4 4) u68 68),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2988,(R (R Z6811 u4 4) u68 68),Z2988,Z2988⟩⟩,⟨⟨(R u75 Z544 75),Z4127,Z7596,(R u75 Z544 75)⟩,⟨Z1515,Z5413,Z1515,Z1515⟩,⟨(R u48 Z2253 48),(R Z6148 u71 71),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R Z3206 u118 118),(R Z6888 u71 71),(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4503,Z7746,(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1658 96),Z5671,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2401,Z6500,Z2401,Z2401⟩,⟨Z3432,(R Z7017 u118 118),Z3432,Z3432⟩⟩,⟨⟨(R Z1117 u21 21),Z4848,(R Z1117 u21 21),(R Z1117 u21 21)⟩,⟨(R (R (R Z1923 u69 69) u97 97) u117 117),Z5814,(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R (R Z1923 u69 69) u97 97) u117 117)⟩,⟨(R (R Z2755 u50 50) u53 53),Z6700,(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩,⟨Z3632,(R Z7146 u71 71),Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z287,Z3859,Z7493,Z287⟩,⟨(R u75 Z1396 75),Z5265,(R u75 Z1396 75),(R u75 Z1396 75)⟩,⟨Z2141,(R (R Z6027 u4 4) u68 68),Z2141,Z2141⟩,⟨(R u121 Z3038 121),(R (R Z6838 u4 4) u68 68),(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u75 (R u74 Z594 74) 75),Z4233,Z7616,(R u75 (R u74 Z594 74) 75)⟩,⟨(R u96 Z1556 96),Z5505,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2295,Z6312,Z2295,Z2295⟩,⟨Z3248,Z6939,Z3248,Z3248⟩⟩,⟨⟨Z923,Z4613,Z7768,Z923⟩,⟨(R (R Z1759 u97 97) u114 114),Z5705,(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,⟨(R u112 Z2433 112),Z6548,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3465,(R Z7080 u71 71),Z3465,Z3465⟩⟩,⟨⟨(R u85 Z1187 85),Z5047,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨Z1968,Z5836,Z1968,Z1968⟩,⟨Z2833,(R (R (R Z6726 u4 4) u68 68) u118 118),Z2833,Z2833⟩,⟨Z3660,(R Z7170 u71 71),Z3660,Z3660⟩⟩⟩,⟨⟨⟨Z310,Z3877,(R Z7526 u118 118),Z310⟩,⟨(R u32 Z1425 32),Z5309,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u74 Z2182 74),Z6070,(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨Z3100,(R (R Z6854 u4 4) u68 68),Z3100,Z3100⟩⟩,⟨⟨Z654,Z4331,Z7698,Z654⟩,⟨(R u32 Z1582 32),Z5562,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2334,Z6364,Z2334,Z2334⟩,⟨(R u112 (R u96 Z3306 96) 112),Z6962,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R Z983 u81 81),Z4675,(R Z7790 u118 118),(R Z983 u81 81)⟩,⟨(R (R Z1814 u97 97) u115 115),Z5739,(R (R Z1814 u97 97) u115 115),(R (R Z1814 u97 97) u115 115)⟩,⟨(R u112 Z2476 112),Z6602,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3512,(R Z7098 u71 71),Z3512,Z3512⟩⟩,⟨⟨(R u96 Z1238 96),Z5072,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z1998,Z5865,Z1998,Z1998⟩,⟨Z2866,(R (R (R Z6745 u4 4) u68 68) u71 71),Z2866,Z2866⟩,⟨Z3703,Z7420,Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3773,Z7452,(R u1 Z41 1)⟩,⟨Z1314,Z5164,Z1314,Z1314⟩,⟨(R u48 Z2045 48),(R (R Z5976 u4 4) u68 68),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2959,(R (R Z6798 u4 4) u68 68),Z2959,Z2959⟩⟩,⟨⟨(R u74 Z499 74),Z4025,(R Z7583 u118 118),(R u74 Z499 74)⟩,⟨Z1485,Z5381,Z1485,Z1485⟩,⟨Z2229,(R Z6120 u71 71),Z2229,Z2229⟩,⟨Z3158,(R (R (R Z6874 u4 4) u68 68) u118 118),Z3158,Z3158⟩⟩,⟨⟨Z739,Z4407,Z7729,Z739⟩,⟨(R u96 Z1646 96),Z5643,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2362 48),Z6420,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3372,Z6998,Z3372,Z3372⟩⟩,⟨⟨(R Z1038 u68 68),Z4723,Z7817,(R Z1038 u68 68)⟩,⟨Z1871,Z5785,Z1871,Z1871⟩,⟨Z2672,Z6668,Z2672,Z2672⟩,⟨Z3575,(R (R Z7132 u71 71) u118 118),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3828,(R Z7480 u118 118),(R u1 Z207 1)⟩,⟨(R u74 Z1353 74),Z5236,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R Z2105 u9 9),(R (R (R Z6010 u4 4) u68 68) u118 118),(R Z2105 u9 9),(R Z2105 u9 9)⟩,⟨Z3006,(R (R Z6815 u4 4) u68 68),Z3006,Z3006⟩⟩,⟨⟨(R u75 Z548 75),Z4173,Z7601,(R u75 Z548 75)⟩,⟨(R u32 Z1522 32),Z5453,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2260 48),(R Z6156 u71 71),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3211,(R Z6893 u71 71),Z3211,Z3211⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4529,Z7750,(R u112 (R u96 Z823 96) 112)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5683,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u48 Z2405 48),Z6512,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3437,(R Z7029 u118 118),Z3437,Z3437⟩⟩,⟨⟨(R u85 Z1126 85),Z4882,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z1931,Z5824,Z1931,Z1931⟩,⟨Z2787,Z6710,Z2787,Z2787⟩,⟨Z3639,(R Z7151 u71 71),Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z291,Z3863,Z7498,Z291⟩,⟨Z1401,Z5274,Z1401,Z1401⟩,⟨(R Z2162 u10 10),Z6044,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z3052,(R (R Z6842 u4 4) u68 68),Z3052,Z3052⟩⟩,⟨⟨Z618,Z4251,(R Z7626 u118 118),Z618⟩,⟨(R u96 Z1560 96),Z5529,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2311,Z6324,Z2311,Z2311⟩,⟨Z3255,Z6944,Z3255,Z3255⟩⟩,⟨⟨(R (R Z932 u81 81) u114 114),Z4623,Z7773,(R (R Z932 u81 81) u114 114)⟩,⟨(R (R Z1763 u97 97) u114 114),Z5713,(R (R Z1763 u97 97) u114 114),(R (R Z1763 u97 97) u114 114)⟩,⟨(R u112 Z2437 112),Z6564,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3491,(R Z7085 u71 71),Z3491,Z3491⟩⟩,⟨⟨(R u32 Z1203 32),Z5059,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R Z1974 u118 118),Z5847,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R Z2837 u117 117),(R (R Z6730 u4 4) u68 68),(R Z2837 u117 117),(R Z2837 u117 117)⟩,⟨Z3666,Z7403,Z3666,Z3666⟩⟩⟩,⟨⟨⟨Z320,Z3881,Z7532,Z320⟩,⟨(R u32 Z1432 32),Z5330,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2197,Z6075,Z2197,Z2197⟩,⟨Z3105,(R (R (R Z6858 u4 4) u68 68) u118 118),Z3105,Z3105⟩⟩,⟨⟨(R Z668 u69 69),Z4341,Z7702,(R Z668 u69 69)⟩,⟨(R u96 Z1602 96),Z5574,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2339,Z6373,Z2339,Z2339⟩,⟨Z3318,(R Z6966 u118 118),Z3318,Z3318⟩⟩,⟨⟨(R (R Z988 u81 81) u115 115),Z4689,Z7795,(R (R Z988 u81 81) u115 115)⟩,⟨Z1820,Z5743,Z1820,Z1820⟩,⟨(R u112 Z2480 112),Z6616,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3528,(R Z7103 u71 71),Z3528,Z3528⟩⟩,⟨⟨(R u96 Z1245 96),Z5104,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2009,Z5870,Z2009,Z2009⟩,⟨(R Z2890 u118 118),(R (R Z6780 u4 4) u68 68),(R Z2890 u118 118),(R Z2890 u118 118)⟩,⟨Z3716,Z7435,Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3800,Z7458,(R u65 Z67 65)⟩,⟨Z1335,Z5184,Z1335,Z1335⟩,⟨(R u112 Z2058 112),(R (R Z5986 u4 4) u68 68),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R (R Z2968 u50 50) u57 57),(R (R Z6802 u4 4) u68 68),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨(R u74 Z503 74),Z4035,Z7588,(R u74 Z503 74)⟩,⟨(R u85 Z1500 85),Z5393,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨(R u75 Z2233 75),(R Z6132 u71 71),(R u75 Z2233 75),(R u75 Z2233 75)⟩,⟨Z3166,(R (R Z6878 u4 4) u68 68),Z3166,Z3166⟩⟩,⟨⟨(R u75 Z763 75),Z4419,Z7737,(R u75 Z763 75)⟩,⟨(R u96 Z1650 96),Z5648,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2377 112),(R Z6431 u118 118),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3385,(R Z7004 u118 118),Z3385,Z3385⟩⟩,⟨⟨(R u85 Z1070 85),Z4751,(R Z7826 u118 118),(R u85 Z1070 85)⟩,⟨Z1893,Z5797,Z1893,Z1893⟩,⟨(R (R Z2676 u114 114) u115 115),(R Z6678 u118 118),(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩,⟨Z3613,(R Z7136 u71 71),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z255,Z3832,Z7484,Z255⟩,⟨Z1371,Z5257,Z1371,Z1371⟩,⟨Z2110,(R (R Z6016 u4 4) u68 68),Z2110,Z2110⟩,⟨(R (R Z3021 u51 51) u57 57),(R (R Z6830 u4 4) u68 68),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨(R u75 (R Z559 u73 73) 75),Z4191,Z7608,(R u75 (R Z559 u73 73) 75)⟩,⟨(R u32 Z1532 32),Z5480,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2274 112),(R Z6162 u71 71),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3225,(R Z6898 u71 71),Z3225,Z3225⟩⟩,⟨⟨Z883,Z4547,Z7756,Z883⟩,⟨Z1730,Z5692,Z1730,Z1730⟩,⟨(R u48 Z2409 48),Z6528,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3446,(R Z7069 u71 71),Z3446,Z3446⟩⟩,⟨⟨Z1148,Z4904,Z1148,Z1148⟩,⟨Z1946,Z5828,Z1946,Z1946⟩,⟨Z2807,(R (R Z6717 u4 4) u68 68),Z2807,Z2807⟩,⟨Z3645,(R Z7155 u71 71),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3867,Z7514,(R Z295 u69 69)⟩,⟨(R u75 Z1406 75),Z5291,(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨(R u74 Z2169 74),Z6051,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z3075,(R (R Z6846 u4 4) u68 68),Z3075,Z3075⟩⟩,⟨⟨Z628,Z4287,Z7688,Z628⟩,⟨(R u32 Z1574 32),Z5543,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2315,Z6338,Z2315,Z2315⟩,⟨Z3261,Z6949,Z3261,Z3261⟩⟩,⟨⟨Z941,Z4633,Z7778,Z941⟩,⟨(R Z1787 u3 3),Z5723,(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨(R u48 Z2462 48),Z6580,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3498,(R Z7089 u71 71),Z3498,Z3498⟩⟩,⟨⟨(R u32 Z1216 32),Z5063,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z1978,Z5855,Z1978,Z1978⟩,⟨Z2843,(R (R (R Z6737 u4 4) u68 68) u71 71),Z2843,Z2843⟩,⟨Z3675,Z7409,Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z356,Z3885,Z7545,Z356⟩,⟨(R u96 Z1446 96),Z5353,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2206,(R Z6082 u118 118),Z2206,Z2206⟩,⟨Z3121,(R (R Z6862 u4 4) u68 68),Z3121,Z3121⟩⟩,⟨⟨Z679,Z4355,(R Z7707 u118 118),Z679⟩,⟨(R u96 Z1606 96),Z5581,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2343,Z6388,Z2343,Z2343⟩,⟨Z3322,Z6983,Z3322,Z3322⟩⟩,⟨⟨Z996,Z4697,Z7800,Z996⟩,⟨(R Z1844 u4 4),Z5747,(R Z1844 u4 4),(R Z1844 u4 4)⟩,⟨(R u112 Z2484 112),Z6624,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3540,(R Z7118 u71 71),Z3540,Z3540⟩⟩,⟨⟨(R Z1275 u9 9),Z5127,(R Z1275 u9 9),(R Z1275 u9 9)⟩,⟨Z2020,Z5914,Z2020,Z2020⟩,⟨(R u121 (R u113 Z2924 113) 121),(R (R Z6785 u4 4) u68 68),(R u121 (R u113 Z2924 113) 121),(R u121 (R u113 Z2924 113) 121)⟩,⟨Z3756,Z7440,Z3756,Z3756⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3762,Z7445,(R u1 Z7 1)⟩,⟨(R u121 Z1287 121),Z5142,(R u121 Z1287 121),(R u121 Z1287 121)⟩,⟨Z2030,(R (R Z5956 u4 4) u68 68),Z2030,Z2030⟩,⟨(R u121 (R u113 Z2934 113) 121),(R (R Z6790 u4 4) u68 68),(R u121 (R u113 Z2934 113) 121),(R u121 (R u113 Z2934 113) 121)⟩⟩,⟨⟨(R (R Z400 u68 68) u71 71),Z3989,Z7555,(R (R Z400 u68 68) u71 71)⟩,⟨(R u96 Z1457 96),Z5368,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2217,Z6094,Z2217,Z2217⟩,⟨(R u121 Z3132 121),(R (R Z6867 u4 4) u68 68),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u74 Z703 74),Z4387,(R Z7718 u118 118),(R u74 Z703 74)⟩,⟨(R u32 Z1629 32),Z5597,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2349 48),Z6408,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3327,Z6988,Z3327,Z3327⟩⟩,⟨⟨Z1017,Z4707,Z7806,Z1017⟩,⟨Z1852,Z5764,Z1852,Z1852⟩,⟨Z2645,Z6640,Z2645,Z2645⟩,⟨Z3559,(R (R Z7123 u71 71) u118 118),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z3821,Z7468,(R u75 (R u65 Z128 65) 75)⟩,⟨(R u74 Z1341 74),Z5191,(R u74 Z1341 74),(R u74 Z1341 74)⟩,⟨(R u112 Z2070 112),(R (R Z5996 u4 4) u68 68),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u121 Z2982 121),(R (R Z6808 u4 4) u68 68),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u74 (R Z509 u73 73) 74),Z4101,Z7593,(R u74 (R Z509 u73 73) 74)⟩,⟨(R u85 Z1509 85),Z5408,(R u85 Z1509 85),(R u85 Z1509 85)⟩,⟨(R u48 Z2247 48),(R Z6142 u71 71),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3182,(R (R Z6883 u4 4) u68 68),Z3182,Z3182⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4483,(R Z7743 u118 118),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1655 96),Z5661,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2388 112),Z6444,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3395,Z7010,Z3395,Z3395⟩⟩,⟨⟨Z1095,Z4776,Z7840,Z1095⟩,⟨(R (R Z1919 u69 69) u97 97),Z5811,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨Z2749,(R Z6688 u118 118),Z2749,Z2749⟩,⟨Z3618,(R Z7143 u71 71),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z270,Z3855,Z7490,Z270⟩,⟨Z1388,Z5262,Z1388,Z1388⟩,⟨Z2136,(R (R Z6024 u4 4) u68 68),Z2136,Z2136⟩,⟨Z3032,(R (R Z6835 u4 4) u68 68),Z3032,Z3032⟩⟩,⟨⟨(R (R Z588 u10 10) u11 11),Z4227,(R Z7613 u118 118),(R (R Z588 u10 10) u11 11)⟩,⟨(R u96 Z1547 96),Z5499,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2285 112),Z6300,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3234,Z6935,Z3234,Z3234⟩⟩,⟨⟨(R Z908 u50 50),Z4605,(R Z7762 u118 118),(R Z908 u50 50)⟩,⟨Z1749,Z5700,Z1749,Z1749⟩,⟨(R u112 Z2430 112),Z6543,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3460,(R (R Z7077 u71 71) u118 118),Z3460,Z3460⟩⟩,⟨⟨(R u85 Z1175 85),Z5001,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z1957,Z5833,Z1957,Z1957⟩,⟨Z2821,(R (R Z6723 u4 4) u68 68),Z2821,Z2821⟩,⟨Z3654,(R (R Z7165 u71 71) u118 118),Z3654,Z3654⟩⟩⟩,⟨⟨⟨Z304,Z3872,Z7522,Z304⟩,⟨(R u32 Z1419 32),Z5305,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u74 Z2178 74),Z6064,(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨Z3092,(R (R (R Z6851 u4 4) u68 68) u118 118),Z3092,Z3092⟩⟩,⟨⟨(R Z644 u9 9),Z4303,Z7694,(R Z644 u9 9)⟩,⟨(R u32 Z1579 32),Z5558,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2329,Z6351,Z2329,Z2329⟩,⟨(R u48 (R u32 Z3283 32) 48),Z6957,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z967,Z4647,(R Z7787 u118 118),Z967⟩,⟨Z1798,Z5731,Z1798,Z1798⟩,⟨(R u112 Z2473 112),Z6596,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3506,(R Z7094 u71 71),Z3506,Z3506⟩⟩,⟨⟨(R u96 Z1232 96),Z5069,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z1993,Z5861,Z1993,Z1993⟩,⟨Z2853,(R (R (R Z6742 u4 4) u68 68) u71 71),Z2853,Z2853⟩,⟨Z3697,Z7416,Z3697,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3767,Z7449,(R u65 Z19 65)⟩,⟨Z1309,Z5146,Z1309,Z1309⟩,⟨(R u48 Z2039 48),(R (R Z5971 u4 4) u68 68),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u121 Z2942 121),(R (R Z6795 u4 4) u68 68),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u74 Z496 74),Z4017,Z7566,(R u74 Z496 74)⟩,⟨Z1476,Z5376,Z1476,Z1476⟩,⟨(R u75 Z2225 75),(R Z6114 u71 71),(R u75 Z2225 75),(R u75 Z2225 75)⟩,⟨Z3147,(R (R Z6871 u4 4) u68 68),Z3147,Z3147⟩⟩,⟨⟨Z721,Z4399,(R Z7724 u118 118),Z721⟩,⟨(R u96 Z1643 96),Z5629,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2359 48),Z6415,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3335,Z6992,Z3335,Z3335⟩⟩,⟨⟨Z1030,Z4717,Z7814,Z1030⟩,⟨(R Z1866 u68 68),Z5776,(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z6656 u118 118),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3566,(R Z7128 u71 71),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3825,Z7472,(R u1 Z199 1)⟩,⟨(R u74 Z1349 74),Z5217,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R u112 Z2076 112),(R (R Z6004 u4 4) u68 68),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R Z2998 u114 114),(R (R Z6812 u4 4) u68 68),(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨(R u75 Z545 75),Z4153,Z7597,(R u75 Z545 75)⟩,⟨Z1519,Z5414,Z1519,Z1519⟩,⟨(R u48 Z2254 48),(R (R Z6150 u71 71) u118 118),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3207,(R Z6890 u71 71),Z3207,Z3207⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4507,Z7747,(R u112 (R u96 Z813 96) 112)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5679,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u48 Z2402 48),Z6502,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3433,Z7019,Z3433,Z3433⟩⟩,⟨⟨Z1121,Z4854,Z1121,Z1121⟩,⟨Z1924,Z5815,Z1924,Z1924⟩,⟨(R (R Z2756 u50 50) u53 53),Z6702,(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩,⟨Z3633,(R (R Z7147 u71 71) u118 118),Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z288,Z3860,Z7494,Z288⟩,⟨Z1397,Z5266,Z1397,Z1397⟩,⟨Z2142,(R (R Z6028 u4 4) u68 68),Z2142,Z2142⟩,⟨(R u121 Z3041 121),(R (R Z6839 u4 4) u68 68),(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u75 (R u74 Z595 74) 75),Z4237,Z7617,(R u75 (R u74 Z595 74) 75)⟩,⟨(R u96 Z1557 96),Z5506,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2303,Z6316,Z2303,Z2303⟩,⟨Z3252,(R Z6941 u118 118),Z3252,Z3252⟩⟩,⟨⟨Z926,Z4615,Z7769,Z926⟩,⟨(R Z1760 u97 97),Z5706,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u112 Z2434 112),(R Z6552 u118 118),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3467,(R Z7081 u71 71),Z3467,Z3467⟩⟩,⟨⟨(R u85 Z1189 85),Z5053,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R Z1971 u118 118),Z5837,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R (R Z2834 u115 115) u117 117),(R (R Z6727 u4 4) u68 68),(R (R Z2834 u115 115) u117 117),(R (R Z2834 u115 115) u117 117)⟩,⟨Z3661,Z7398,Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z314,Z3878,Z7527,Z314⟩,⟨(R u32 Z1426 32),Z5310,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2183,Z6071,Z2183,Z2183⟩,⟨Z3101,(R (R Z6855 u4 4) u68 68),Z3101,Z3101⟩⟩,⟨⟨Z660,Z4333,Z7699,Z660⟩,⟨(R u96 Z1599 96),Z5563,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2335,Z6368,Z2335,Z2335⟩,⟨(R u112 (R u96 Z3309 96) 112),Z6963,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z4683,Z7792,(R (R Z984 u81 81) u115 115)⟩,⟨(R (R Z1815 u97 97) u115 115),Z5740,(R (R Z1815 u97 97) u115 115),(R (R Z1815 u97 97) u115 115)⟩,⟨(R u112 Z2477 112),Z6604,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3514,(R Z7099 u71 71),Z3514,Z3514⟩⟩,⟨⟨(R u96 Z1241 96),Z5083,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2002,Z5866,Z2002,Z2002⟩,⟨Z2872,(R (R (R Z6746 u4 4) u68 68) u71 71),Z2872,Z2872⟩,⟨Z3704,Z7421,Z3704,Z3704⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3774,Z7453,(R u1 Z42 1)⟩,⟨Z1316,Z5167,Z1316,Z1316⟩,⟨(R u48 Z2047 48),(R (R Z5978 u4 4) u68 68),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2962,(R (R Z6799 u4 4) u68 68),Z2962,Z2962⟩⟩,⟨⟨(R u74 Z500 74),Z4027,Z7584,(R u74 Z500 74)⟩,⟨(R Z1487 u21 21),Z5386,(R Z1487 u21 21),(R Z1487 u21 21)⟩,⟨(R u75 Z2230 75),(R Z6126 u71 71),(R u75 Z2230 75),(R u75 Z2230 75)⟩,⟨Z3163,(R (R (R Z6875 u4 4) u68 68) u118 118),Z3163,Z3163⟩⟩,⟨⟨(R Z747 u11 11),Z4413,Z7733,(R Z747 u11 11)⟩,⟨(R u96 Z1647 96),Z5644,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2364 48),Z6424,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3375,Z6999,Z3375,Z3375⟩⟩,⟨⟨(R Z1039 u68 68),Z4727,Z7820,(R Z1039 u68 68)⟩,⟨Z1875,Z5786,Z1875,Z1875⟩,⟨Z2673,Z6670,Z2673,Z2673⟩,⟨Z3577,(R Z7133 u71 71),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3829,(R Z7481 u118 118),(R u1 Z212 1)⟩,⟨Z1355,Z5242,Z1355,Z1355⟩,⟨(R (R Z2107 u9 9) u57 57),(R (R (R Z6011 u4 4) u68 68) u118 118),(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨Z3009,(R (R Z6816 u4 4) u68 68),Z3009,Z3009⟩⟩,⟨⟨(R u75 Z555 75),Z4179,Z7604,(R u75 Z555 75)⟩,⟨(R u32 Z1523 32),Z5459,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2261 48),(R Z6158 u71 71),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3222,(R Z6894 u71 71),Z3222,Z3222⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4533,Z7751,(R u49 (R u1 Z840 1) 49)⟩,⟨Z1712,Z5684,Z1712,Z1712⟩,⟨(R u48 Z2406 48),(R Z6516 u118 118),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3439,Z7034,Z3439,Z3439⟩⟩,⟨⟨(R u85 Z1127 85),Z4889,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z1934,Z5825,Z1934,Z1934⟩,⟨Z2795,Z6712,Z2795,Z2795⟩,⟨Z3641,(R Z7152 u71 71),Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z292,Z3864,Z7499,Z292⟩,⟨(R u75 Z1402 75),Z5281,(R u75 Z1402 75),(R u75 Z1402 75)⟩,⟨Z2164,Z6048,Z2164,Z2164⟩,⟨Z3054,(R (R (R Z6843 u4 4) u68 68) u118 118),Z3054,Z3054⟩⟩,⟨⟨Z621,Z4255,Z7628,Z621⟩,⟨(R u96 Z1561 96),Z5537,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2312,Z6328,Z2312,Z2312⟩,⟨Z3258,Z6945,Z3258,Z3258⟩⟩,⟨⟨(R (R Z933 u81 81) u114 114),Z4625,Z7774,(R (R Z933 u81 81) u114 114)⟩,⟨Z1765,Z5714,Z1765,Z1765⟩,⟨(R u48 Z2457 48),Z6568,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3493,(R Z7086 u71 71),Z3493,Z3493⟩⟩,⟨⟨(R u32 Z1209 32),Z5060,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R Z1975 u118 118),Z5849,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R (R Z2839 u115 115) u117 117),(R (R (R Z6733 u4 4) u68 68) u71 71),(R (R Z2839 u115 115) u117 117),(R (R Z2839 u115 115) u117 117)⟩,⟨Z3668,Z7404,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R Z322 u3 3),Z3882,Z7539,(R Z322 u3 3)⟩,⟨(R u96 Z1440 96),Z5332,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2200,Z6076,Z2200,Z2200⟩,⟨Z3108,(R (R Z6859 u4 4) u68 68),Z3108,Z3108⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z4349,Z7703,(R (R Z669 u69 69) u73 73)⟩,⟨(R u96 Z1603 96),Z5576,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2340,Z6375,Z2340,Z2340⟩,⟨Z3319,Z6968,Z3319,Z3319⟩⟩,⟨⟨Z989,Z4691,Z7797,Z989⟩,⟨Z1821,Z5744,Z1821,Z1821⟩,⟨(R u112 Z2481 112),Z6618,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3536,(R Z7104 u71 71),Z3536,Z3536⟩⟩,⟨⟨(R u96 Z1247 96),Z5110,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2014,Z5871,Z2014,Z2014⟩,⟨Z2891,(R (R Z6782 u4 4) u68 68),Z2891,Z2891⟩,⟨Z3719,Z7437,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3810,Z7459,(R u65 Z68 65)⟩,⟨(R u74 Z1336 74),Z5185,(R u74 Z1336 74),(R u74 Z1336 74)⟩,⟨(R u112 Z2061 112),(R (R Z5988 u4 4) u68 68),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R (R Z2970 u50 50) u57 57),(R (R Z6803 u4 4) u68 68),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨(R u74 Z504 74),Z4041,Z7589,(R u74 Z504 74)⟩,⟨(R u85 Z1501 85),Z5394,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨(R u75 Z2235 75),(R Z6134 u71 71),(R u75 Z2235 75),(R u75 Z2235 75)⟩,⟨Z3167,(R (R Z6879 u4 4) u68 68),Z3167,Z3167⟩⟩,⟨⟨Z766,Z4433,Z7738,Z766⟩,⟨(R u96 Z1651 96),Z5649,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2378 112),(R Z6432 u118 118),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3388,Z7005,Z3388,Z3388⟩⟩,⟨⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z4757,Z7828,(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨(R Z1894 u53 53),Z5801,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R (R Z2677 u114 114) u115 115),(R Z6680 u118 118),(R (R Z2677 u114 114) u115 115),(R (R Z2677 u114 114) u115 115)⟩,⟨Z3614,(R Z7137 u71 71),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z261,Z3842,Z7485,Z261⟩,⟨Z1375,Z5258,Z1375,Z1375⟩,⟨(R u121 Z2112 121),(R (R Z6017 u4 4) u68 68),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R Z3023 u51 51) u57 57),(R (R Z6831 u4 4) u68 68),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨(R u75 (R Z560 u73 73) 75),Z4197,Z7609,(R u75 (R Z560 u73 73) 75)⟩,⟨(R u32 Z1533 32),Z5482,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2275 112),(R Z6164 u71 71),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3226,(R Z6899 u71 71),Z3226,Z3226⟩⟩,⟨⟨Z897,Z4575,Z7757,Z897⟩,⟨(R Z1733 u50 50),Z5694,(R Z1733 u50 50),(R Z1733 u50 50)⟩,⟨(R u48 Z2410 48),Z6532,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3447,(R Z7071 u71 71),Z3447,Z3447⟩⟩,⟨⟨Z1167,Z4910,Z1167,Z1167⟩,⟨Z1950,Z5829,Z1950,Z1950⟩,⟨(R (R Z2808 u51 51) u53 53),(R (R Z6718 u4 4) u68 68),(R (R Z2808 u51 51) u53 53),(R (R Z2808 u51 51) u53 53)⟩,⟨Z3647,(R Z7156 u71 71),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R Z297 u69 69),Z3868,Z7515,(R Z297 u69 69)⟩,⟨Z1408,Z5293,Z1408,Z1408⟩,⟨(R u74 Z2171 74),Z6052,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨Z3077,(R (R Z6847 u4 4) u68 68),Z3077,Z3077⟩⟩,⟨⟨Z634,Z4291,Z7689,Z634⟩,⟨(R u32 Z1575 32),Z5547,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2316,Z6340,Z2316,Z2316⟩,⟨Z3262,Z6950,Z3262,Z3262⟩⟩,⟨⟨(R Z958 u51 51),Z4635,Z7779,(R Z958 u51 51)⟩,⟨(R (R Z1788 u3 3) u51 51),Z5724,(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨(R u48 Z2466 48),(R Z6582 u118 118),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3500,(R (R Z7090 u71 71) u118 118),Z3500,Z3500⟩⟩,⟨⟨(R u32 Z1218 32),Z5065,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z1980,Z5856,Z1980,Z1980⟩,⟨Z2844,(R (R (R Z6738 u4 4) u68 68) u71 71),Z2844,Z2844⟩,⟨Z3677,Z7410,Z3677,Z3677⟩⟩⟩,⟨⟨⟨Z357,Z3886,(R Z7547 u118 118),Z357⟩,⟨(R u96 Z1450 96),Z5359,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2210,(R Z6084 u118 118),Z2210,Z2210⟩,⟨(R (R Z3126 u53 53) u57 57),(R (R Z6863 u4 4) u68 68),(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩⟩,⟨⟨(R Z694 u10 10),Z4361,Z7708,(R Z694 u10 10)⟩,⟨(R u96 Z1607 96),Z5583,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2344,Z6392,Z2344,Z2344⟩,⟨Z3323,Z6984,Z3323,Z3323⟩⟩,⟨⟨(R Z1010 u4 4),Z4699,Z7801,(R Z1010 u4 4)⟩,⟨Z1845,Z5748,Z1845,Z1845⟩,⟨(R u112 Z2485 112),Z6626,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3542,(R Z7119 u71 71),Z3542,Z3542⟩⟩,⟨⟨(R (R Z1278 u9 9) u57 57),Z5135,(R (R Z1278 u9 9) u57 57),(R (R Z1278 u9 9) u57 57)⟩,⟨Z2024,Z5922,Z2024,Z2024⟩,⟨(R u121 (R u113 Z2927 113) 121),(R (R Z6786 u4 4) u68 68),(R u121 (R u113 Z2927 113) 121),(R u121 (R u113 Z2927 113) 121)⟩,⟨Z3758,Z7441,Z3758,Z3758⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3763,Z7446,(R u1 Z13 1)⟩,⟨(R u121 Z1293 121),Z5143,(R u121 Z1293 121),(R u121 Z1293 121)⟩,⟨(R u48 Z2032 48),(R (R (R Z5958 u4 4) u68 68) u71 71),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u121 (R u113 Z2936 113) 121),(R (R Z6791 u4 4) u68 68),(R u121 (R u113 Z2936 113) 121),(R u121 (R u113 Z2936 113) 121)⟩⟩,⟨⟨(R Z403 u71 71),Z3993,(R Z7559 u118 118),(R Z403 u71 71)⟩,⟨(R u96 Z1458 96),Z5369,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u75 Z2219 75),Z6096,(R u75 Z2219 75),(R u75 Z2219 75)⟩,⟨Z3141,(R (R Z6868 u4 4) u68 68),Z3141,Z3141⟩⟩,⟨⟨(R u74 Z714 74),Z4389,Z7719,(R u74 Z714 74)⟩,⟨(R u32 Z1631 32),Z5603,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u48 Z2350 48),Z6410,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3328,Z6989,Z3328,Z3328⟩⟩,⟨⟨Z1019,Z4711,Z7807,Z1019⟩,⟨Z1856,Z5765,Z1856,Z1856⟩,⟨Z2646,Z6644,Z2646,Z2646⟩,⟨Z3560,(R Z7124 u71 71),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z3822,(R Z7469 u118 118),(R u75 (R u65 Z129 65) 75)⟩,⟨Z1342,Z5197,Z1342,Z1342⟩,⟨(R u112 Z2071 112),(R (R Z5997 u4 4) u68 68),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2984,(R (R Z6809 u4 4) u68 68),Z2984,Z2984⟩⟩,⟨⟨(R u74 (R Z510 u73 73) 74),Z4119,Z7594,(R u74 (R Z510 u73 73) 74)⟩,⟨(R u85 Z1510 85),Z5409,(R u85 Z1510 85),(R u85 Z1510 85)⟩,⟨(R u48 Z2248 48),(R Z6144 u71 71),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3184,(R Z6886 u71 71),Z3184,Z3184⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4493,Z7744,(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1656 96),Z5668,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2389 112),Z6448,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3397,Z7013,Z3397,Z3397⟩⟩,⟨⟨Z1114,Z4779,Z1114,Z1114⟩,⟨(R (R (R Z1920 u69 69) u97 97) u117 117),Z5812,(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R (R Z1920 u69 69) u97 97) u117 117)⟩,⟨Z2750,Z6692,Z2750,Z2750⟩,⟨Z3619,(R Z7144 u71 71),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z271,Z3857,Z7491,Z271⟩,⟨(R u75 Z1389 75),Z5263,(R u75 Z1389 75),(R u75 Z1389 75)⟩,⟨Z2138,(R (R Z6025 u4 4) u68 68),Z2138,Z2138⟩,⟨Z3035,(R (R Z6836 u4 4) u68 68),Z3035,Z3035⟩⟩,⟨⟨(R (R Z590 u4 4) u11 11),Z4229,Z7614,(R (R Z590 u4 4) u11 11)⟩,⟨(R u96 Z1548 96),Z5501,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2286 112),Z6308,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3235,Z6936,Z3235,Z3235⟩⟩,⟨⟨Z920,Z4607,Z7765,Z920⟩,⟨Z1751,Z5702,Z1751,Z1751⟩,⟨(R u112 Z2431 112),Z6544,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3462,(R Z7078 u71 71),Z3462,Z3462⟩⟩,⟨⟨(R u85 Z1178 85),Z5007,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨Z1959,Z5834,Z1959,Z1959⟩,⟨Z2822,(R (R Z6724 u4 4) u68 68),Z2822,Z2822⟩,⟨Z3656,(R (R Z7166 u71 71) u118 118),Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z308,Z3874,Z7523,Z308⟩,⟨(R u32 Z1420 32),Z5306,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2179,Z6066,Z2179,Z2179⟩,⟨Z3093,(R (R Z6852 u4 4) u68 68),Z3093,Z3093⟩⟩,⟨⟨Z647,Z4311,Z7696,Z647⟩,⟨(R u32 Z1580 32),Z5560,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2330,Z6360,Z2330,Z2330⟩,⟨(R u48 (R u32 Z3284 32) 48),Z6960,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z968,Z4671,(R Z7788 u118 118),Z968⟩,⟨(R (R Z1812 u97 97) u115 115),Z5733,(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨(R u112 Z2474 112),Z6600,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3508,(R Z7096 u71 71),Z3508,Z3508⟩⟩,⟨⟨(R u96 Z1235 96),Z5070,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z1995,Z5863,Z1995,Z1995⟩,⟨Z2864,(R (R (R (R Z6743 u4 4) u68 68) u71 71) u118 118),Z2864,Z2864⟩,⟨Z3699,Z7417,Z3699,Z3699⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81) u97 97),Z3769,Z7450,(R (R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81) u97 97)⟩,⟨Z1311,Z5147,Z1311,Z1311⟩,⟨(R u48 Z2041 48),(R (R Z5972 u4 4) u68 68),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2946,(R (R Z6796 u4 4) u68 68),Z2946,Z2946⟩⟩,⟨⟨(R u74 Z497 74),Z4019,Z7578,(R u74 Z497 74)⟩,⟨Z1479,Z5377,Z1479,Z1479⟩,⟨Z2226,(R Z6118 u71 71),Z2226,Z2226⟩,⟨(R u121 Z3150 121),(R (R Z6872 u4 4) u68 68),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z724,Z4401,Z7727,Z724⟩,⟨(R u96 Z1644 96),Z5630,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2360 48),Z6416,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3337,Z6993,Z3337,Z3337⟩⟩,⟨⟨(R Z1036 u68 68),Z4719,Z7815,(R Z1036 u68 68)⟩,⟨(R Z1869 u68 68),Z5779,(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨(R (R Z2652 u50 50) u51 51),Z6660,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3572,(R Z7129 u71 71),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3826,Z7476,(R u1 Z201 1)⟩,⟨(R u74 Z1350 74),Z5224,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨Z2083,(R (R Z6008 u4 4) u68 68),Z2083,Z2083⟩,⟨Z2999,(R (R (R Z6813 u4 4) u68 68) u118 118),Z2999,Z2999⟩⟩,⟨⟨(R u75 Z546 75),Z4167,Z7599,(R u75 Z546 75)⟩,⟨(R u32 Z1520 32),Z5415,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2255 48),(R (R Z6152 u71 71) u118 118),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R Z3208 u118 118),(R Z6891 u71 71),(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4511,Z7748,(R u112 (R u96 Z819 96) 112)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5681,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u48 Z2403 48),Z6504,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3434,Z7020,Z3434,Z3434⟩⟩,⟨⟨(R u85 Z1122 85),Z4865,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z1925,Z5816,Z1925,Z1925⟩,⟨(R (R Z2757 u50 50) u53 53),Z6704,(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,⟨Z3635,(R Z7149 u71 71),Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z289,Z3861,(R Z7496 u118 118),Z289⟩,⟨(R u75 Z1398 75),Z5267,(R u75 Z1398 75),(R u75 Z1398 75)⟩,⟨Z2144,(R Z6030 u71 71),Z2144,Z2144⟩,⟨Z3044,(R (R Z6840 u4 4) u68 68),Z3044,Z3044⟩⟩,⟨⟨(R u75 Z601 75),Z4239,(R Z7624 u118 118),(R u75 Z601 75)⟩,⟨(R u96 Z1558 96),Z5508,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2305,Z6318,Z2305,Z2305⟩,⟨Z3253,Z6942,Z3253,Z3253⟩⟩,⟨⟨(R Z930 u81 81),Z4617,(R Z7771 u118 118),(R Z930 u81 81)⟩,⟨(R (R Z1761 u97 97) u114 114),Z5707,(R (R Z1761 u97 97) u114 114),(R (R Z1761 u97 97) u114 114)⟩,⟨(R u112 Z2435 112),Z6556,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3488,(R Z7082 u71 71),Z3488,Z3488⟩⟩,⟨⟨(R Z1199 u71 71),Z5057,(R Z1199 u71 71),(R Z1199 u71 71)⟩,⟨Z1972,Z5843,Z1972,Z1972⟩,⟨(R (R Z2835 u115 115) u117 117),(R (R Z6728 u4 4) u68 68),(R (R Z2835 u115 115) u117 117),(R (R Z2835 u115 115) u117 117)⟩,⟨Z3663,Z7401,Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z315,Z3879,Z7529,Z315⟩,⟨(R u32 Z1430 32),Z5311,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2189,Z6073,Z2189,Z2189⟩,⟨Z3103,(R (R Z6856 u4 4) u68 68),Z3103,Z3103⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z4335,(R Z7700 u118 118),(R (R Z665 u69 69) u73 73)⟩,⟨(R u96 Z1600 96),Z5564,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2336,Z6370,Z2336,Z2336⟩,⟨(R u112 (R u96 Z3310 96) 112),Z6964,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R (R Z985 u81 81) u115 115),Z4685,Z7793,(R (R Z985 u81 81) u115 115)⟩,⟨(R (R Z1817 u97 97) u115 115),Z5741,(R (R Z1817 u97 97) u115 115),(R (R Z1817 u97 97) u115 115)⟩,⟨(R u112 Z2478 112),Z6608,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3515,(R Z7100 u71 71),Z3515,Z3515⟩⟩,⟨⟨(R u96 Z1242 96),Z5097,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2004,Z5867,Z2004,Z2004⟩,⟨Z2873,(R (R (R Z6747 u4 4) u68 68) u71 71),Z2873,Z2873⟩,⟨Z3706,Z7422,Z3706,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3794,Z7454,(R u1 Z45 1)⟩,⟨(R Z1328 u10 10),Z5178,(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨(R u48 Z2048 48),(R (R Z5980 u4 4) u68 68),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2965,(R (R Z6800 u4 4) u68 68),Z2965,Z2965⟩⟩,⟨⟨(R u74 Z501 74),Z4029,Z7586,(R u74 Z501 74)⟩,⟨(R u85 Z1497 85),Z5389,(R u85 Z1497 85),(R u85 Z1497 85)⟩,⟨(R u75 Z2231 75),(R Z6128 u71 71),(R u75 Z2231 75),(R u75 Z2231 75)⟩,⟨Z3164,(R (R (R Z6876 u4 4) u68 68) u118 118),Z3164,Z3164⟩⟩,⟨⟨(R Z749 u11 11),Z4415,Z7734,(R Z749 u11 11)⟩,⟨(R u96 Z1648 96),Z5645,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2375 112),Z6428,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3380,Z7000,Z3380,Z3380⟩⟩,⟨⟨(R Z1040 u68 68),Z4729,Z7821,(R Z1040 u68 68)⟩,⟨Z1880,Z5787,Z1880,Z1880⟩,⟨Z2674,Z6672,Z2674,Z2674⟩,⟨Z3579,(R Z7134 u71 71),Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z247,Z3830,(R Z7482 u118 118),Z247⟩,⟨Z1360,Z5253,Z1360,Z1360⟩,⟨(R (R Z2108 u9 9) u57 57),(R (R (R Z6012 u4 4) u68 68) u118 118),(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨Z3018,(R (R Z6817 u4 4) u68 68),Z3018,Z3018⟩⟩,⟨⟨(R u75 Z556 75),Z4181,Z7605,(R u75 Z556 75)⟩,⟨(R u32 Z1530 32),Z5476,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2269 112),(R Z6160 u71 71),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3223,(R Z6895 u71 71),Z3223,Z3223⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4535,Z7752,(R u49 (R u1 Z846 1) 49)⟩,⟨Z1723,Z5685,Z1723,Z1723⟩,⟨(R u48 Z2407 48),Z6520,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3443,Z7035,Z3443,Z3443⟩⟩,⟨⟨(R u85 Z1129 85),Z4900,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z1940,Z5826,Z1940,Z1940⟩,⟨Z2796,(R (R (R Z6713 u4 4) u68 68) u71 71),Z2796,Z2796⟩,⟨Z3642,(R (R Z7153 u71 71) u118 118),Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z293,Z3865,Z7500,Z293⟩,⟨(R u75 Z1403 75),Z5284,(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨(R u74 Z2166 74),Z6049,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z3055,(R (R Z6844 u4 4) u68 68),Z3055,Z3055⟩⟩,⟨⟨Z622,Z4275,Z7629,Z622⟩,⟨Z1572,Z5540,Z1572,Z1572⟩,⟨Z2313,(R Z6332 u118 118),Z2313,Z2313⟩,⟨Z3259,Z6946,Z3259,Z3259⟩⟩,⟨⟨(R (R Z934 u81 81) u114 114),Z4627,Z7775,(R (R Z934 u81 81) u114 114)⟩,⟨Z1770,Z5720,Z1770,Z1770⟩,⟨(R u48 Z2458 48),Z6572,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3495,(R Z7087 u71 71),Z3495,Z3495⟩⟩,⟨⟨(R u32 Z1210 32),Z5061,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R Z1976 u118 118),Z5853,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z2840,(R (R (R Z6734 u4 4) u68 68) u71 71),Z2840,Z2840⟩,⟨Z3670,(R Z7406 u118 118),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R Z323 u3 3),Z3883,Z7543,(R Z323 u3 3)⟩,⟨(R u96 Z1444 96),Z5336,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2201,Z6078,Z2201,Z2201⟩,⟨Z3109,(R (R Z6860 u4 4) u68 68),Z3109,Z3109⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z4351,Z7704,(R (R Z670 u69 69) u73 73)⟩,⟨(R u96 Z1604 96),Z5577,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2341,Z6376,Z2341,Z2341⟩,⟨Z3320,Z6969,Z3320,Z3320⟩⟩,⟨⟨Z990,Z4693,(R Z7798 u118 118),Z990⟩,⟨Z1839,Z5745,Z1839,Z1839⟩,⟨(R u112 Z2482 112),Z6620,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3538,(R Z7105 u71 71),Z3538,Z3538⟩⟩,⟨⟨Z1254,Z5116,Z1254,Z1254⟩,⟨Z2015,Z5872,Z2015,Z2015⟩,⟨(R Z2892 u118 118),(R (R Z6783 u4 4) u68 68),(R Z2892 u118 118),(R Z2892 u118 118)⟩,⟨Z3733,Z7438,Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3813,Z7460,(R u74 (R u65 Z69 65) 74)⟩,⟨Z1337,Z5186,Z1337,Z1337⟩,⟨(R u112 Z2064 112),(R (R Z5990 u4 4) u68 68),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R Z6804 u4 4) u68 68),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨(R u74 (R Z506 u73 73) 74),Z4045,Z7590,(R u74 (R Z506 u73 73) 74)⟩,⟨(R u85 Z1503 85),Z5403,(R u85 Z1503 85),(R u85 Z1503 85)⟩,⟨Z2236,(R Z6136 u71 71),Z2236,Z2236⟩,⟨Z3175,(R (R Z6880 u4 4) u68 68),Z3175,Z3175⟩⟩,⟨⟨(R u75 Z769 75),Z4449,Z7739,(R u75 Z769 75)⟩,⟨(R u96 Z1652 96),Z5651,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2385 112),Z6433,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3390,Z7006,Z3390,Z3390⟩⟩,⟨⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z4763,Z7830,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨(R Z1896 u53 53),Z5806,(R Z1896 u53 53),(R Z1896 u53 53)⟩,⟨(R (R Z2678 u114 114) u115 115),(R Z6682 u118 118),(R (R Z2678 u114 114) u115 115),(R (R Z2678 u114 114) u115 115)⟩,⟨Z3615,(R Z7138 u71 71),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z262,Z3847,Z7486,Z262⟩,⟨(R Z1381 u11 11),Z5259,(R Z1381 u11 11),(R Z1381 u11 11)⟩,⟨(R u121 Z2115 121),(R (R Z6018 u4 4) u68 68),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R Z3025 u51 51) u57 57),(R (R Z6832 u4 4) u68 68),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨(R u75 (R Z561 u73 73) 75),Z4199,Z7610,(R u75 (R Z561 u73 73) 75)⟩,⟨(R u32 Z1534 32),Z5487,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2279 112),(R Z6166 u71 71),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3228,(R Z6900 u71 71),Z3228,Z3228⟩⟩,⟨⟨(R Z905 u50 50),Z4579,(R Z7759 u118 118),(R Z905 u50 50)⟩,⟨(R Z1735 u50 50),Z5695,(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨(R u48 Z2411 48),Z6536,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3449,(R Z7072 u71 71),Z3449,Z3449⟩⟩,⟨⟨(R Z1169 u21 21),Z4916,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨Z1951,Z5830,Z1951,Z1951⟩,⟨(R (R Z2809 u51 51) u53 53),(R (R Z6720 u4 4) u68 68),(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩,⟨Z3649,(R Z7157 u71 71),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3869,Z7516,(R Z298 u69 69)⟩,⟨Z1413,Z5298,Z1413,Z1413⟩,⟨(R u74 Z2172 74),Z6058,(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨Z3078,(R (R Z6848 u4 4) u68 68),Z3078,Z3078⟩⟩,⟨⟨Z638,Z4293,Z7690,Z638⟩,⟨(R u32 Z1576 32),Z5548,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2319,Z6344,Z2319,Z2319⟩,⟨Z3264,Z6951,Z3264,Z3264⟩⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z4639,Z7780,(R (R Z959 u3 3) u51 51)⟩,⟨(R (R Z1789 u3 3) u51 51),Z5726,(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨(R u48 Z2467 48),(R Z6584 u118 118),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3501,(R Z7091 u71 71),Z3501,Z3501⟩⟩,⟨⟨(R u32 Z1219 32),Z5066,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z1988,Z5857,Z1988,Z1988⟩,⟨Z2846,(R (R (R Z6739 u4 4) u68 68) u71 71),Z2846,Z2846⟩,⟨Z3680,Z7413,Z3680,Z3680⟩⟩⟩,⟨⟨⟨Z377,Z3981,Z7549,Z377⟩,⟨(R u96 Z1451 96),Z5360,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R Z2211 u11 11),Z6086,(R Z2211 u11 11),(R Z2211 u11 11)⟩,⟨(R (R Z3127 u53 53) u57 57),(R (R (R Z6864 u4 4) u68 68) u118 118),(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩,⟨⟨Z695,Z4363,Z7710,Z695⟩,⟨(R u96 Z1608 96),Z5585,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2345,Z6396,Z2345,Z2345⟩,⟨Z3324,Z6985,Z3324,Z3324⟩⟩,⟨⟨(R Z1014 u4 4),Z4701,Z7802,(R Z1014 u4 4)⟩,⟨Z1846,Z5750,Z1846,Z1846⟩,⟨(R u112 Z2487 112),Z6628,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3553,(R Z7120 u71 71),Z3553,Z3553⟩⟩,⟨⟨(R (R Z1279 u9 9) u57 57),Z5137,(R (R Z1279 u9 9) u57 57),(R (R Z1279 u9 9) u57 57)⟩,⟨(R Z2025 u71 71),Z5926,(R Z2025 u71 71),(R Z2025 u71 71)⟩,⟨(R u121 (R u113 Z2928 113) 121),(R (R Z6787 u4 4) u68 68),(R u121 (R u113 Z2928 113) 121),(R u121 (R u113 Z2928 113) 121)⟩,⟨Z3759,Z7442,Z3759,Z3759⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35331 ok35331)
