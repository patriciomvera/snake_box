import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1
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
private def s34698 : Store4 := (node (node (node (node (node (node (lf 1138823) (lf 3408207) (lf 9003056025554968707094) (lf 1138823)) (node (lf 1417387) (lf 7822347312344609701912) (lf 1417387) (lf 1417387)) (node (lf 12249052440094493458500) (lf 9298239994716249522262) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 62129722466349) (lf 1062927584632881160) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 96217938911367) (lf 3473789) (lf 9003074048749571244070) (lf 96217938911367)) (node (lf 65424767508503) (lf 8043744272225569259548) (lf 65424767508503) (lf 65424767508503)) (node (lf 133604958691475) (lf 1157559254183215118) (lf 133604958691475) (lf 133604958691475)) (node (lf 69827109511223) (lf 1044942872669356040) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 50029859676187) (lf 6641539514444890226704) (lf 8560235114981610897478) (lf 50029859676187)) (node (lf 8389107771) (lf 9298122870339612098590) (lf 8389107771) (lf 8389107771)) (node (lf 5973385241) (lf 909815645750247450) (lf 5973385241) (lf 5973385241)) (node (lf 1720445434923499614) (lf 9002956941965119864846) (lf 1720445434923499614) (lf 1720445434923499614))) (node (node (lf 270353) (lf 7379454317788934766616) (lf 270353) (lf 270353)) (node (lf 1663171) (lf 8043618185729653817398) (lf 1663171) (lf 1663171)) (node (lf 14967070935) (lf 127554154201138) (lf 14967070935) (lf 14967070935)) (node (lf 3227943) (lf 1107994367903711252) (lf 3227943) (lf 3227943)))) (node (node (node (lf 891803995751956615) (lf 3318163) (lf 1044919782925025306) (lf 891803995751956615)) (node (lf 105015105904807) (lf 6346391615862070296604) (lf 105015105904807) (lf 105015105904807)) (node (lf 44535523139599) (lf 141303753916449) (lf 44535523139599) (lf 44535523139599)) (node (lf 17114734767) (lf 747680004065902600) (lf 17114734767) (lf 17114734767))) (node (node (lf 10035389090458612408328) (lf 878300893584719896) (lf 7748542331546732412970) (lf 10035389090458612408328)) (node (lf 855785096552431766) (lf 9371720695450234617886) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 64327135043605) (lf 108862456250388) (lf 64327135043605) (lf 64327135043605)) (node (lf 1144050661371822294) (lf 1098993765584617480) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 102815008776331) (lf 7895990169053459496976) (lf 102815008776331) (lf 102815008776331)) (node (lf 1564735) (lf 7527172394363048755240) (lf 1564735) (lf 1564735)) (node (lf 52232909905995) (lf 1157518573862993958) (lf 52232909905995) (lf 52232909905995)) (node (lf 2105593) (lf 84665750994964) (lf 2105593) (lf 2105593))) (node (node (lf 100617059377319) (lf 6715398552731947221016) (lf 100617059377319) (lf 100617059377319)) (node (lf 179226167328839) (lf 9298276005921082507318) (lf 179226167328839) (lf 179226167328839)) (node (lf 1056857) (lf 1157552660737228868) (lf 1056857) (lf 1056857)) (node (lf 3391789) (lf 6125012669280108625942) (lf 3391789) (lf 3391789)))) (node (node (node (lf 13624270987) (lf 3260777) (lf 9002956948562189631514) (lf 13624270987)) (node (lf 3288670225) (lf 7379454319987958022172) (lf 3288670225) (lf 3288670225)) (node (lf 14966972615) (lf 141300398063624) (lf 14966972615) (lf 14966972615)) (node (lf 16175177937) (lf 1062934181702746120) (lf 16175177937) (lf 16175177937))) (node (node (lf 30238650343447) (lf 963877534855512118) (lf 909835981346619442) (lf 30238650343447)) (node (lf 12416639157) (lf 7600878300367170224158) (lf 12416639157) (lf 12416639157)) (node (lf 65426915254295) (lf 1157516373765963798) (lf 65426915254295) (lf 65426915254295)) (node (lf 136905775456473) (lf 6272568603073497448462) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 10478164998020239958036) (lf 5829873772398985314328) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 12819292319) (lf 9372080988917983051816) (lf 12819292319) (lf 12819292319)) (node (lf 8191345281055680184474) (lf 1062940778772611105) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3375377) (lf 1062940778772611092) (lf 3375377) (lf 3375377))) (node (node (lf 15637749927) (lf 8043591147639215128600) (lf 15637749927) (lf 15637749927)) (node (lf 99135754527527676485877768) (lf 9150503904843137646664) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1712289) (lf 1107994370789785670) (lf 1712289) (lf 1712289)) (node (lf 3440955) (lf 7453250300183650320406) (lf 3440955) (lf 3440955)))) (node (node (node (lf 112161730035850) (lf 3252619) (lf 7305793449980110340134) (lf 112161730035850)) (node (lf 168229171806259) (lf 7527109337371195686940) (lf 168229171806259) (lf 168229171806259)) (node (lf 16174948559) (lf 725164211931660302) (lf 16174948559) (lf 16174948559)) (node (lf 1675405039931916340) (lf 909820588183601160) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 7896026205551489900690) (lf 7600743184681767469072) (lf 9002902928456405270596) (lf 7896026205551489900690)) (node (lf 34638576050203) (lf 9371783745845017919518) (lf 34638576050203) (lf 34638576050203)) (node (lf 118211661586583) (lf 1157559254720086038) (lf 118211661586583) (lf 118211661586583)) (node (lf 138554707230906) (lf 8707610878401625505806) (lf 138554707230906) (lf 138554707230906))) (node (node (lf 86441664234464075638292494) (lf 6862900447727854010392) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 1564849) (lf 9371864819434403758126) (lf 1564849) (lf 1564849)) (node (lf 14832804045) (lf 1044928582843695146) (lf 14832804045) (lf 14832804045)) (node (lf 3522841) (lf 127550328553492) (lf 3522841) (lf 3522841))) (node (node (lf 96218878664843) (lf 8043618169236979400728) (lf 96218878664843) (lf 96218878664843)) (node (lf 58829979639883) (lf 9298122895628379537484) (lf 58829979639883) (lf 58829979639883)) (node (lf 132506789159081) (lf 1157554862176436328) (lf 132506789159081) (lf 132506789159081)) (node (lf 3293511) (lf 9002893895968383074326) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1597579) (lf 3227987) (lf 747682203894595610) (lf 1597579)) (node (lf 15906250925) (lf 9298086838244058185752) (lf 15906250925) (lf 15906250925)) (node (lf 121509793849541) (lf 9372026973210245202010) (lf 121509793849541) (lf 121509793849541)) (node (lf 13429734148749316948012) (lf 84664140333064) (lf 13429734148749316948012) (lf 13429734148749316948012))) (node (node (lf 6420178585566483398790) (lf 3383707) (lf 909820588183666730) (lf 6420178585566483398790)) (node (lf 30239992635415) (lf 9371927859933582409756) (lf 30239992635415) (lf 30239992635415)) (node (lf 8043744303020015894674) (lf 88521021014036) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1684415537923153974) (lf 909835981346619400) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 1270064576834273307) (lf 7895918111459421437968) (lf 9076861042636729712710) (lf 1270064576834273307)) (node (lf 4094009373) (lf 9371927861033094037534) (lf 4094009373) (lf 4094009373)) (node (lf 14564384981) (lf 1044919782924886042) (lf 14564384981) (lf 14564384981)) (node (lf 14093889002893308837950) (lf 747680004065902612) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 1319057) (lf 7895963151853741735960) (lf 1319057) (lf 1319057)) (node (lf 5704884293) (lf 9150485880549023481910) (lf 5704884293) (lf 5704884293)) (node (lf 17114587351) (lf 135250735710258) (lf 17114587351) (lf 17114587351)) (node (lf 3408169) (lf 1098989367538040852) (lf 3408169) (lf 3408169)))) (node (node (node (lf 2751668233) (lf 3473761) (lf 7748515301152875118618) (lf 2751668233)) (node (lf 105015105872015) (lf 6862900449926877265948) (lf 105015105872015) (lf 105015105872015)) (node (lf 52232104534031) (lf 17247141896) (lf 52232104534031) (lf 52232104534031)) (node (lf 17047617710) (lf 891795194289242120) (lf 17047617710) (lf 17047617710))) (node (node (lf 14161240211) (lf 963877532842246168) (lf 8560235099588448108586) (lf 14161240211)) (node (lf 9076653869361651826838) (lf 8043564129339985739806) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 121510330785989) (lf 141301337702420) (lf 121510330785989) (lf 121510330785989)) (node (lf 1144050111280234678) (lf 1099008059235991560) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 8043618172539944263826) (lf 8043618164838932889616) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 8523341883) (lf 9150485872852442087464) (lf 8523341883) (lf 8523341883)) (node (lf 12765570287955625001034) (lf 882796790993436705) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3252619) (lf 945840589646282772) (lf 3252619) (lf 3252619))) (node (node (lf 100067236446375) (lf 7600842268271616311320) (lf 100067236446375) (lf 100067236446375)) (node (lf 118211393151111) (lf 8043699252721969889338) (lf 118211393151111) (lf 118211393151111)) (node (lf 1827033) (lf 1157560357318737988) (lf 1827033) (lf 1827033)) (node (lf 3522861) (lf 6272640665065582018582) (lf 3522861) (lf 3522861)))) (node (node (node (lf 11611021451) (lf 3309933) (lf 7231889380094826070054) (lf 11611021451)) (node (lf 11879702697) (lf 9297933718055750565916) (lf 11879702697) (lf 11879702697)) (node (lf 5436465229) (lf 141300800765960) (lf 5436465229) (lf 5436465229)) (node (lf 2007283) (lf 91262820859912) (lf 2007283) (lf 2007283))) (node (node (lf 1252030385236410391) (lf 954873085252239432) (lf 945866977925742642) (lf 1252030385236410391)) (node (lf 12416622761) (lf 9150404802561591132190) (lf 12416622761) (lf 12416622761)) (node (lf 47834326425623) (lf 141297310908438) (lf 47834326425623) (lf 47834326425623)) (node (lf 9445854496202495295672) (lf 7748308128972945932302) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 14832607389) (lf 6715317487938654404632) (lf 14832607389) (lf 14832607389)) (node (lf 17114325151) (lf 7527172396562072010796) (lf 17114325151) (lf 17114325151)) (node (lf 8389369947) (lf 1107976778603741222) (lf 8389369947) (lf 8389369947)) (node (lf 3490065) (lf 882798990016725012) (lf 3490065) (lf 3490065))) (node (node (lf 15637881001) (lf 7527091320773662916632) (lf 15637881001) (lf 15637881001)) (node (lf 128106595147973) (lf 9150512912042392404040) (lf 128106595147973) (lf 128106595147973)) (node (lf 1982658) (lf 1044946175029739594) (lf 1982658) (lf 1982658)) (node (lf 3408193) (lf 9002776802378071228438) (lf 3408193) (lf 3408193)))) (node (node (node (lf 43432789811215) (lf 3408249) (lf 9076680881059448520742) (lf 43432789811215)) (node (lf 11363464596172608782356) (lf 8043618171436002656284) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 16174948553) (lf 765700456868823054) (lf 16174948553) (lf 16174948553)) (node (lf 134706483601589) (lf 1098971775351734280) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 13745439023113) (lf 5829873768000938803216) (lf 9002920942854914785348) (lf 13745439023113)) (node (lf 11584834534455803985946) (lf 9371846796239801221150) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 135804116066455) (lf 747686059164614682) (lf 135804116066455) (lf 135804116066455)) (node (lf 68727329366077) (lf 882783596854001678) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 87421577519247) (lf 7822131139562495524888) (lf 87421577519247) (lf 87421577519247)) (node (lf 1548465) (lf 9150404814656219037748) (lf 1548465) (lf 1548465)) (node (lf 14832738461) (lf 1098971778372239402) (lf 14832738461) (lf 14832738461)) (node (lf 3326235) (lf 891820483057057812) (lf 3326235) (lf 3326235))) (node (node (lf 95669055742090) (lf 7527172385566955733016) (lf 95669055742090) (lf 95669055742090)) (node (lf 1486246157188956235) (lf 9372081008709192351820) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 131957033337000) (lf 1157559260491448428) (lf 131957033337000) (lf 131957033337000)) (node (lf 3539273) (lf 8707754997987748134934) (lf 3539273) (lf 3539273))))) (node (node (node (node (lf 565257) (lf 3391829) (lf 8560036932408750424090) (lf 565257)) (node (lf 1433647) (lf 9150548914451132366872) (lf 1433647) (lf 1433647)) (node (lf 14027432133) (lf 9372063014101892137072) (lf 14027432133) (lf 14027432133)) (node (lf 132507057627309) (lf 107756703088648) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 7600842271574581174406) (lf 3506559) (lf 8560172049193664806954) (lf 7600842271574581174406)) (node (lf 65425170161703) (lf 6641584558137745408030) (lf 65425170161703) (lf 65425170161703)) (node (lf 1744981) (lf 141298384551956) (lf 1744981) (lf 1744981)) (node (lf 140204444672243) (lf 1098987168514752520) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 102815008792731) (lf 9371657637358869921808) (lf 9003056058540317540434) (lf 102815008792731)) (node (lf 12685107373) (lf 9298275992726942973982) (lf 12685107373) (lf 12685107373)) (node (lf 14564368585) (lf 1062938033081122842) (lf 14564368585) (lf 14564368585)) (node (lf 17114783935) (lf 891795194289242132) (lf 17114783935) (lf 17114783935))) (node (node (lf 1474728) (lf 9297915701458217795608) (lf 1474728) (lf 1474728)) (node (lf 112163609419970) (lf 7896134305132256542774) (lf 112163609419970) (lf 112163609419970)) (node (lf 17114587295) (lf 891820487016497220) (lf 17114587295) (lf 17114587295)) (node (lf 3522857) (lf 1098993765584617492) (lf 3522857) (lf 3522857)))) (node (node (node (lf 40133852274697) (lf 3162467) (lf 7748524308352129875994) (lf 40133852274697)) (node (lf 7010555477762724118670) (lf 7822131141761518780444) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 114912858300559) (lf 88521021014024) (lf 114912858300559) (lf 114912858300559)) (node (lf 1974385) (lf 747682203089190920) (lf 1974385) (lf 1974385))) (node (node (lf 46731190542357) (lf 981891931620196380) (lf 9076843012845057409066) (lf 46731190542357)) (node (lf 3825655833) (lf 7527082316872943042590) (lf 3825655833) (lf 3825655833)) (node (lf 990910679573217476) (lf 141303619682324) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 66528440393785) (lf 78068681179150) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 1286173) (lf 9371864802941729341456) (lf 1286173) (lf 1286173)) (node (lf 4228243487) (lf 7896134297435675148328) (lf 4228243487) (lf 4228243487)) (node (lf 14832853195) (lf 891803994342080550) (lf 14832853195) (lf 14832853195)) (node (lf 3416479) (lf 1107970178647539732) (lf 3416479) (lf 3416479))) (node (node (lf 1384489) (lf 9150368770466037219352) (lf 1384489) (lf 1384489)) (node (lf 963883583311200390) (lf 9150548933142830039098) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1810649) (lf 1157540566243360838) (lf 1810649) (lf 1810649)) (node (lf 3195187) (lf 7748380190965030502422) (lf 3195187) (lf 3195187)))) (node (node (node (lf 13758734475) (lf 3441009) (lf 9076563787469136674854) (lf 13758734475)) (node (lf 11879686289) (lf 6862999529118679597084) (lf 11879686289) (lf 11879686289)) (node (lf 5436448841) (lf 141303082745864) (lf 5436448841) (lf 5436448841)) (node (lf 1990867) (lf 945847186716147720) (lf 1990867) (lf 1990867))) (node (node (lf 100615985488019) (lf 1144026468625399884) (lf 1044950569250865202) (lf 100615985488019)) (node (lf 16711622825) (lf 7527109338470707314718) (lf 16711622825) (lf 16711622825)) (node (lf 103367511432038939215151174) (lf 1157533965952270358) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 17114751195) (lf 8559982882616152113166) (lf 17114751195) (lf 17114751195))) (node (node (lf 34636696870935) (lf 7895909108658213191704) (lf 34636696870935) (lf 34636696870935)) (node (lf 516145) (lf 7896161321232462676012) (lf 516145) (lf 516145)) (node (lf 6241820701) (lf 141298653085738) (lf 6241820701) (lf 6241820701)) (node (lf 3277079) (lf 1044928579017981972) (lf 3277079) (lf 3277079))) (node (node (lf 58827831877675) (lf 8043600154838469885976) (lf 58827831877675) (lf 58827831877675)) (node (lf 128107668906181) (lf 9298140907827865796680) (lf 128107668906181) (lf 128107668906181)) (node (lf 62129453998121) (lf 1157559258209747018) (lf 62129453998121) (lf 62129453998121)) (node (lf 3522881) (lf 909809593067388950) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1216014783430656015) (lf 3506553) (lf 9002902911963730853926) (lf 1216014783430656015)) (node (lf 16443187381) (lf 9371783744745506291740) (lf 16443187381) (lf 16443187381)) (node (lf 50033618231379) (lf 909815644944941070) (lf 50033618231379) (lf 50033618231379)) (node (lf 139104664330421) (lf 111055640870920) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 84628054252200188107194376) (lf 6862891436130552741904) (lf 9002956971651933814852) (lf 84628054252200188107194376)) (node (lf 12819325099) (lf 7896134291938117009438) (lf 12819325099) (lf 12819325099)) (node (lf 9076770979996205891734) (lf 1157518573057687578) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 114852675792886373586534460) (lf 7305793436785970806798) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 8191075032088930599054) (lf 9150296712871999160344) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1515681) (lf 7527172400960118521908) (lf 1515681) (lf 1515681)) (node (lf 6376087631) (lf 107762944606258) (lf 6376087631) (lf 6376087631)) (node (lf 3473693) (lf 1062957271447273492) (lf 3473693) (lf 3473693))) (node (node (lf 59926672416811) (lf 8043681219631762702360) (lf 59926672416811) (lf 59926672416811)) (node (lf 981897982156300482) (lf 8855401042256591503444) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 7315742763) (lf 78066667864072) (lf 7315742763) (lf 7315742763)) (node (lf 3260747) (lf 8560199059796312801302) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 13355835527) (lf 3359067) (lf 7305676349792728727578) (lf 13355835527)) (node (lf 34637770711055) (lf 9372026936926361485336) (lf 34637770711055) (lf 34637770711055)) (node (lf 15906480325) (lf 88521021857818) (lf 15906480325) (lf 15906480325)) (node (lf 131957301805228) (lf 127550328307720) (lf 131957301805228) (lf 131957301805228))) (node (node (lf 44531361898505) (lf 981891930814890000) (lf 7748524317148222898218) (lf 44531361898505)) (node (lf 135802102669479) (lf 7895963155152276619294) (lf 135802102669479) (lf 135802102669479)) (node (lf 64327672045651) (lf 8657453076) (lf 64327672045651) (lf 64327672045651)) (node (lf 136905775308983) (lf 1062960569982205960) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 102814874558603) (lf 8043555114444149587984) (lf 102814874558603) (lf 102814874558603)) (node (lf 16980091061) (lf 8855256902879259574312) (lf 16980091061) (lf 16980091061)) (node (lf 14564270233) (lf 1157559254988521498) (lf 14564270233) (lf 14564270233)) (node (lf 1056889) (lf 1098960780235292692) (lf 1056889) (lf 1056889))) (node (node (lf 1324087980348211239) (lf 7600833261072361553944) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 47834058006599) (lf 9298122883533751631926) (lf 47834058006599) (lf 47834058006599)) (node (lf 778321) (lf 945863684692525124) (lf 778321) (lf 778321)) (node (lf 3260715) (lf 1108013059601661972) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1269899) (lf 3309923) (lf 9076689881661633511450) (lf 1269899)) (node (lf 7583703087) (lf 9150296715071022415900) (lf 7583703087) (lf 7583703087)) (node (lf 13893198023) (lf 141298653020168) (lf 13893198023) (lf 13893198023)) (node (lf 13577380161132188794928) (lf 891797393312530440) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 5704491029) (lf 918841536971112478) (lf 945863679390810162) (lf 5704491029)) (node (lf 8120639541) (lf 8855247890182446678046) (lf 8120639541) (lf 8120639541)) (node (lf 65426915254355) (lf 1157509776696098838) (lf 65426915254355) (lf 65426915254355)) (node (lf 113643749955258445950812216) (lf 945833992576466958) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 10478020867438799962132) (lf 8043744265628499492880) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 12819325103) (lf 9150548923247225389096) (lf 12819325103) (lf 12819325103)) (node (lf 14967070875) (lf 1157540564095877158) (lf 14967070875) (lf 14967070875)) (node (lf 3547567) (lf 891803990382395412) (lf 3547567) (lf 3547567))) (node (node (lf 89464347826477860678582280) (lf 7379508360984463310872) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 40136939708425) (lf 9371927876426256826426) (lf 40136939708425) (lf 40136939708425)) (node (lf 1777873) (lf 1157552660871446598) (lf 1777873) (lf 1777873)) (node (lf 3326259) (lf 9076545764274534137878) (lf 3326259) (lf 3326259)))) (node (node (node (lf 13758734493) (lf 3539313) (lf 1044926379994791974) (lf 13758734493)) (node (lf 16174686353) (lf 7896026204447548293148) (lf 16174686353) (lf 16174686353)) (node (lf 5436416017) (lf 88520215658510) (lf 5436416017) (lf 5436416017)) (node (lf 66528305913909) (lf 1107976775717404680) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 118209782210711) (lf 6346364587667236257808) (lf 1108019656671526962) (lf 118209782210711)) (node (lf 33539064487963) (lf 8043618172535514284062) (lf 33539064487963) (lf 33539064487963)) (node (lf 135804250415303) (lf 1157540563022135318) (lf 135804250415303) (lf 135804250415303)) (node (lf 139654890143962) (lf 7231871352502177021966) (lf 139654890143962) (lf 139654890143962))) (node (node (lf 52231030431771) (lf 6346391613663047041048) (lf 52231030431771) (lf 52231030431771)) (node (lf 1056825) (lf 9372026947921477763116) (lf 1056825) (lf 1056825)) (node (lf 14832853205) (lf 909820594022334506) (lf 14832853205) (lf 14832853205)) (node (lf 3408153) (lf 107756703334420) (lf 3408153) (lf 3408153))) (node (node (lf 1342130966160048171) (lf 7379535382582227583000) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 1044953874766045382) (lf 9372081006510169096264) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 1621357445551554600) (lf 1157554860700041298) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3162439) (lf 7305793441184017317910) (lf 3162439) (lf 3162439)))) (node (node (node (lf 113809185431687) (lf 3375485) (lf 9002956955159259398182) (lf 113809185431687)) (node (lf 31339772796951) (lf 9371864809538799108124) (lf 31339772796951) (lf 31339772796951)) (node (lf 185823505596499) (lf 1157552657113350158) (lf 185823505596499) (lf 185823505596499)) (node (lf 1135041812513849524) (lf 135247849472008) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 972878685320454294) (lf 7895909104260166680592) (lf 8560199086184591867974) (lf 972878685320454294)) (node (lf 1548349) (lf 8043735266125826129950) (lf 1548349) (lf 1548349)) (node (lf 5973401685) (lf 891797393312587802) (lf 5973401685) (lf 5973401685)) (node (lf 16980484317) (lf 9076680867865308987406) (lf 16980484317) (lf 16980484317))) (node (node (lf 1318945) (lf 6420223625954293252120) (lf 1318945) (lf 1318945)) (node (lf 2105505) (lf 9150566944242804670516) (lf 2105505) (lf 2105505)) (node (lf 8523604055) (lf 111061479538738) (lf 8523604055) (lf 8523604055)) (node (lf 3490079) (lf 945864778902454292) (lf 3490079) (lf 3490079))) (node (node (lf 1351139265865949226) (lf 9371846792941266337816) (lf 1351139265865949226) (lf 1351139265865949226)) (node (lf 1679437) (lf 9372026969911710318676) (lf 1679437) (lf 1679437)) (node (lf 62129722712109) (lf 882783596853706760) (lf 62129722712109) (lf 62129722712109)) (node (lf 3391821) (lf 8707809041183276679190) (lf 3391821) (lf 3391821)))))) (node (node (node (node (node (lf 1204359) (lf 3457359) (lf 9003074039953478221846) (lf 1204359)) (node (lf 15906218155) (lf 7896134288639582126104) (lf 15906218155) (lf 15906218155)) (node (lf 12249124504285802504266) (lf 9372026971011221946454) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 68726792233005) (lf 1098956382188716040) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 113810124955783) (lf 3506557) (lf 9076861025044543668262) (lf 113810124955783)) (node (lf 34638307680295) (lf 8855419025868775440412) (lf 34638307680295) (lf 34638307680295)) (node (lf 133605361377491) (lf 1107974028549603342) (lf 133605361377491) (lf 133605361377491)) (node (lf 66528440148023) (lf 1062957271447273480) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 50031738724379) (lf 6862900443329807499280) (lf 9002956972751445442630) (lf 50031738724379)) (node (lf 4094074925) (lf 8855419026968287068190) (lf 4094074925) (lf 4094074925)) (node (lf 8120901705) (lf 1157536165243994138) (lf 8120901705) (lf 8120901705)) (node (lf 1720445434923499582) (lf 9076743918260092289038) (lf 1720445434923499582) (lf 1720445434923499582))) (node (node (lf 1319071) (lf 7527028270378879615000) (lf 1319071) (lf 1319071)) (node (lf 1728707) (lf 9150422830154240180278) (lf 1728707) (lf 1728707)) (node (lf 14967070927) (lf 141302814277682) (lf 14967070927) (lf 14967070927)) (node (lf 3260711) (lf 945866977925742612) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1677860873) (lf 3375457) (lf 1098962979258777626) (lf 1677860873)) (node (lf 96218744414351) (lf 6420178592157042720796) (lf 96218744414351) (lf 96218744414351)) (node (lf 44535523106831) (lf 88520215609352) (lf 44535523106831) (lf 44535523106831)) (node (lf 16174932143) (lf 765694402843820040) (lf 16174932143) (lf 16174932143))) (node (node (lf 936845490254913678) (lf 878301993096364056) (lf 8560199070791429079082) (lf 936845490254913678)) (node (lf 1107989974287311014) (lf 6641611579735509680158) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 102762089264516544363790356) (lf 141300532297748) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1144050661371822262) (lf 1108000964973576200) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 120409073868947) (lf 7896026197850478526480) (lf 120409073868947) (lf 120409073868947)) (node (lf 4228341815) (lf 7600959370658021179432) (lf 4228341815) (lf 4228341815)) (node (lf 52232909905947) (lf 91262820859937) (lf 52232909905947) (lf 52232909905947)) (node (lf 2105585) (lf 882790193923571732) (lf 2105585) (lf 2105585))) (node (node (lf 96218610196615) (lf 6862972505321892069400) (lf 96218610196615) (lf 96218610196615)) (node (lf 118211393167559) (lf 9372062982216054931510) (lf 118211393167559) (lf 118211393167559)) (node (lf 1056849) (lf 1157554859760517188) (lf 1056849) (lf 1056849)) (node (lf 3440941) (lf 7231817313704694988822) (lf 3440941) (lf 3440941)))) (node (node (node (lf 11476885643) (lf 3309929) (lf 9076743924857162055706) (lf 11476885643)) (node (lf 7583703081) (lf 8043537106642709839900) (lf 7583703081) (lf 7583703081)) (node (lf 122609439662223) (lf 108862456250376) (lf 122609439662223) (lf 122609439662223)) (node (lf 16174948529) (lf 1098962979258581000) (lf 16174948529) (lf 16174948529))) (node (node (lf 47830836387863) (lf 1144021519950659638) (lf 945864778902454322) (lf 47830836387863)) (node (lf 12416639145) (lf 7896026205547059920926) (lf 12416639145) (lf 12416639145)) (node (lf 65427317907539) (lf 765700457405693974) (lf 65427317907539) (lf 65427317907539)) (node (lf 9445854497302812360888) (lf 675618012786769934) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 12684861595) (lf 6198808653873847435288) (lf 12684861595) (lf 12684861595)) (node (lf 17114325175) (lf 9150404810258172526636) (lf 17114325175) (lf 17114325175)) (node (lf 1810525) (lf 1062940780182470694) (lf 1810525) (lf 1810525)) (node (lf 3408145) (lf 1098969576328445972) (lf 3408145) (lf 3408145))) (node (node (lf 128104984289447) (lf 9150395792063801491480) (lf 128104984289447) (lf 128104984289447)) (node (lf 99135754527527676485861384) (lf 9298077857433082495048) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 9445732885817342951584) (lf 1157560357452955718) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3506491) (lf 7748398205363540017174) (lf 3506491) (lf 3506491)))) (node (node (node (lf 112161730035856) (lf 3277175) (lf 7748515307749944885286) (lf 112161730035856)) (node (lf 1482805) (lf 7600896313666168111132) (lf 1482805) (lf 1482805)) (node (lf 14027432137) (lf 747675606019481614) (lf 14027432137) (lf 14027432137)) (node (lf 136905641320629) (lf 945849385739436040) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 7896026202252887867526) (lf 7895891089861657165840) (lf 9076689904751377694788) (lf 7896026202252887867526)) (node (lf 32439015923739) (lf 7600959365160463040542) (lf 32439015923739) (lf 32439015923739)) (node (lf 135804116164759) (lf 1107974029086474262) (lf 135804116164759) (lf 135804116164759)) (node (lf 139654218858682) (lf 9002758783581515202574) (lf 139654218858682) (lf 139654218858682))) (node (node (lf 86441664369572614550798358) (lf 7379409281792660979736) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1564833) (lf 9372026949020989390894) (lf 1564833) (lf 1564833)) (node (lf 16980353237) (lf 1157552658992398378) (lf 16980353237) (lf 16980353237)) (node (lf 3195163) (lf 129749620244500) (lf 3195163) (lf 3195163))) (node (node (lf 102816082649227) (lf 9150422813661565763608) (lf 102816082649227) (lf 102816082649227)) (node (lf 12175328519692063703115) (lf 9371927886321861476428) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 136904835670185) (lf 1157559260223012968) (lf 136904835670185) (lf 136904835670185)) (node (lf 3342663) (lf 9076680872263355498518) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1597587) (lf 3277139) (lf 7231871359099246788634) (lf 1597587)) (node (lf 1548461) (lf 9371873814539030609944) (lf 1548461) (lf 1548461)) (node (lf 130305886871749) (lf 9298276025712291807322) (lf 130305886871749) (lf 130305886871749)) (node (lf 13429788191944845393964) (lf 91262015406088) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 7600770206283894702214) (lf 3408255) (lf 1044928579018047530) (lf 7600770206283894702214)) (node (lf 65424633258023) (lf 9372026939125384740892) (lf 65424633258023) (lf 65424633258023)) (node (lf 8929188018558074372242) (lf 84671052595220) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 13798732086666477617206) (lf 945864778902454280) (lf 13798732086666477617206) (lf 13798732086666477617206))) (node (node (lf 1270064576834289691) (lf 8043492064049366286352) (lf 8560235117180634153034) (lf 1270064576834289691)) (node (lf 8389107757) (lf 9150666011339979096094) (lf 8389107757) (lf 8389107757)) (node (lf 14564384969) (lf 1044923634571608090) (lf 14564384969) (lf 14564384969)) (node (lf 2089207) (lf 765694402843820052) (lf 2089207) (lf 2089207))) (node (node (lf 12148121769) (lf 8043537104443686584344) (lf 12148121769) (lf 12148121769)) (node (lf 1459212463857270853) (lf 9371846809433940754486) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 14967038111) (lf 141303753916466) (lf 14967038111) (lf 14967038111)) (node (lf 3424553) (lf 1107996566926999572) (lf 3424553) (lf 3424553)))) (node (node (node (lf 4899151881) (lf 3490145) (lf 8560172040397571784730) (lf 4899151881)) (node (lf 12819226791) (lf 7379409283991684235292) (lf 12819226791) (lf 12819226791)) (node (lf 52232104501263) (lf 88520752545800) (lf 52232104501263) (lf 52232104501263)) (node (lf 16107815086) (lf 909809593067159560) (lf 16107815086) (lf 16107815086))) (node (node (lf 115459056910483) (lf 878288799225069596) (lf 8707809052178392956970) (lf 115459056910483)) (node (lf 1107989974220062870) (lf 9150368773764572102686) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 134704470319301) (lf 141302814277652) (lf 134704470319301) (lf 134704470319301)) (node (lf 2039929) (lf 675618010907705358) (lf 2039929) (lf 2039929))) (node (node (lf 8043618172539944263818) (lf 7600959357463881646096) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 4228309039) (lf 9298059825442386935848) (lf 4228309039) (lf 4228309039)) (node (lf 12765570287955625000986) (lf 882796795087323174) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3285391) (lf 1044919782924828692) (lf 3285391) (lf 3285391))) (node (node (lf 95668787273862) (lf 7822203197156533583896) (lf 95668787273862) (lf 95668787273862)) (node (lf 963883583378350274) (lf 9371864826031473524794) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 1827025) (lf 909835987185123398) (lf 1827025) (lf 1827025)) (node (lf 3359023) (lf 747680004871340054) (lf 3359023) (lf 3359023)))) (node (node (node (lf 13758505099) (lf 3342701) (lf 7305676356389798494246) (lf 13758505099)) (node (lf 11879702673) (lf 9371720694350722990108) (lf 11879702673) (lf 11879702673)) (node (lf 5436465225) (lf 141301337702408) (lf 5436465225) (lf 5436465225)) (node (lf 16443662547) (lf 882796790993436680) (lf 16443662547) (lf 16443662547))) (node (node (lf 1252047977422454807) (lf 963880284506996808) (lf 1044946171204288562) (lf 1252047977422454807)) (node (lf 12416622745) (lf 9297978755151535980574) (lf 12416622745) (lf 12416622745)) (node (lf 65426781003799) (lf 882787994900373526) (lf 65426781003799) (lf 65426781003799)) (node (lf 17114833139) (lf 9076473702282449567758) (lf 17114833139) (lf 17114833139))) (node (node (lf 990895282853224602) (lf 6862891440528599253016) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 9371806279240076607646) (lf 9371846803936382615596) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 6241869853) (lf 1157560355305472038) (lf 6241869853) (lf 6241869853)) (node (lf 3522833) (lf 891806189405683732) (lf 3522833) (lf 3522833))) (node (node (lf 1044936280432255142) (lf 7600878297068635340824) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 128107132035271) (lf 8855401035659521736776) (lf 128107132035271) (lf 128107132035271)) (node (lf 1908841) (lf 1157552661139882058) (lf 1908841) (lf 1908841)) (node (lf 3440961) (lf 9076563778673043652630) (lf 3440961) (lf 3440961)))) (node (node (node (lf 43433863553039) (lf 3424633) (lf 7748524314949199642662) (lf 43433863553039)) (node (lf 11363716799950966136882) (lf 8855274910680699322396) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 14027399313) (lf 88520215904270) (lf 14027399313) (lf 14027399313)) (node (lf 139104933028053) (lf 1107978974740693000) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 48929945346057) (lf 6346382602065745772560) (lf 9076707919149887209540) (lf 48929945346057)) (node (lf 12685107371) (lf 8043699237328807100446) (lf 12685107371) (lf 12685107371)) (node (lf 9076798002144061571270) (lf 747682209196195866) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 14020102025498824900668) (lf 891790796242960398) (lf 14020102025498824900668) (lf 14020102025498824900668))) (node (node (lf 105014032031887) (lf 7895918115857467949080) (lf 105014032031887) (lf 105014032031887)) (node (lf 1548449) (lf 9371765743541136310324) (lf 1548449) (lf 1548449)) (node (lf 16980353181) (lf 1157559256062263338) (lf 16980353181) (lf 16980353181)) (node (lf 3375389) (lf 909834881834975252) (lf 3375389) (lf 3375389))) (node (node (lf 102266125508746) (lf 7600959361861928157208) (lf 102266125508746) (lf 102266125508746)) (node (lf 1486246157188972619) (lf 9150666037728258162766) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 136355079848104) (lf 1108015261510713452) (lf 136355079848104) (lf 136355079848104)) (node (lf 3162443) (lf 9002902903167637831702) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 565269) (lf 3424597) (lf 8707610884998695272474) (lf 565269)) (node (lf 26941189349415) (lf 9298122867041077215256) (lf 26941189349415) (lf 26941189349415)) (node (lf 15906513101) (lf 9372081028500401651824) (lf 15906513101) (lf 15906513101)) (node (lf 139104127393965) (lf 108856348934152) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 7600842271574514024582) (lf 3539327) (lf 9002893906963499352106) (lf 7600842271574514024582)) (node (lf 65425170161687) (lf 6715371534432717832222) (lf 65425170161687) (lf 65425170161687)) (node (lf 48933972369477) (lf 93469293232148) (lf 48933972369477) (lf 48933972369477)) (node (lf 136905775538359) (lf 1107994367903711240) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 120407194837147) (lf 7895963147455695224848) (lf 9076897078030818508882) (lf 120407194837147)) (node (lf 12685107357) (lf 9372080983420424912926) (lf 12685107357) (lf 12685107357)) (node (lf 16711885013) (lf 1157554856941944858) (lf 16711885013) (lf 16711885013)) (node (lf 2105473) (lf 909809593067159572) (lf 2105473) (lf 2105473))) (node (node (lf 1474732) (lf 9371702677753190219800) (lf 1474732) (lf 1474732)) (node (lf 116561655931074) (lf 9371873831031705026614) (lf 116561655931074) (lf 116561655931074)) (node (lf 9371950412022486253726) (lf 1157533969039278148) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3162411) (lf 1108000964973576212) (lf 3162411) (lf 3162411)))) (node (node (node (lf 40134926016521) (lf 3195235) (lf 8560181047596826542106) (lf 40134926016521)) (node (lf 3288719405) (lf 7895918118056491204636) (lf 3288719405) (lf 3288719405)) (node (lf 14027448519) (lf 91270269943816) (lf 14027448519) (lf 14027448519)) (node (lf 62129722695761) (lf 765696601867108360) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 3556974613) (lf 878297595452440606) (lf 9076861027243566923818) (lf 3556974613)) (node (lf 8120639543) (lf 7600869293167915466782) (lf 8120639543) (lf 8120639543)) (node (lf 1098999269854716114) (lf 135250735710228) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 66528440295513) (lf 882783596853755918) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 33537051025429) (lf 7896134284241535614992) (lf 33537051025429) (lf 33537051025429)) (node (lf 8523341871) (lf 8855364989270316662824) (lf 8523341871) (lf 8523341871)) (node (lf 14832853147) (lf 1157533967026012198) (lf 14832853147) (lf 14832853147)) (node (lf 3449251) (lf 765703198936973332) (lf 3449251) (lf 3449251))) (node (node (lf 57727112241161) (lf 9297942723055982067736) (lf 57727112241161) (lf 57727112241161)) (node (lf 1646665) (lf 8855419042361449857082) (lf 1646665) (lf 1646665)) (node (lf 1810641) (lf 1044943972181000225) (lf 1810641) (lf 1810641)) (node (lf 3227955) (lf 8560036930209727168534) (lf 3227955) (lf 3227955)))) (node (node (node (lf 11611119761) (lf 3457393) (lf 882796790993535014) (lf 11611119761)) (node (lf 16174686381) (lf 8043591149838238384156) (lf 16174686381) (lf 16174686381)) (node (lf 7583965261) (lf 134151224066056) (lf 7583965261) (lf 7583965261)) (node (lf 2007157) (lf 1044926379994693640) (lf 2007157) (lf 2007157))) (node (node (lf 118208171532435) (lf 1144046259834699888) (lf 1098993765584617522) (lf 118208171532435)) (node (lf 16711622809) (lf 7600896314765679738910) (lf 16711622809) (lf 16711622809)) (node (lf 103366625961301253300994070) (lf 909815645481811990) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 17114751163) (lf 9002704740385986658318) (lf 17114751163) (lf 17114751163))) (node (node (lf 52228882915351) (lf 8043483061248158040088) (lf 52228882915351) (lf 52228882915351)) (node (lf 499769) (lf 9371900847131911159852) (lf 499769) (lf 499769)) (node (lf 8389369933) (lf 1157532867782803498) (lf 8389369933) (lf 8389369933)) (node (lf 3293463) (lf 1062942977795899412) (lf 3293463) (lf 3293463))) (node (node (lf 58827831894059) (lf 9150404799263056248856) (lf 58827831894059) (lf 58827831894059)) (node (lf 8560262142083443769540) (lf 9298239987019668127816) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 66527500509225) (lf 1107996569813041226) (lf 66527500509225) (lf 66527500509225)) (node (lf 3547567) (lf 1044917583901769750) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1216014783430770703) (lf 3539321) (lf 9076689888258703278118) (lf 1216014783430770703)) (node (lf 16443220149) (lf 8043681221830785957916) (lf 16443220149) (lf 16443220149)) (node (lf 1522266157846528083) (lf 945833992576573454) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 1135043461982863572) (lf 115454224252936) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 101165808427158) (lf 7526974222785304559632) (lf 9076743947946906239044) (lf 101165808427158)) (node (lf 12819325083) (lf 8043708244528061857822) (lf 12819325083) (lf 12819325083)) (node (lf 9076798002144061472918) (lf 88521021210650) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16980549869) (lf 7748515294555805351950) (lf 16980549869) (lf 16980549869))) (node (node (lf 8191210140627843104918) (lf 9297870665461944008728) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 2105529) (lf 9371864822732938641460) (lf 2105529) (lf 2105529)) (node (lf 8523604059) (lf 141300398063666) (lf 8523604059) (lf 8523604059)) (node (lf 3490077) (lf 1098986069003108372) (lf 3490077) (lf 3490077))) (node (node (lf 59927477723179) (lf 8855337958876459368472) (lf 59927477723179) (lf 59927477723179)) (node (lf 927853687049044106) (lf 9150566961834990714964) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 7181262891) (lf 747675606019325960) (lf 7181262891) (lf 7181262891)) (node (lf 3293515) (lf 9002920917566147346454) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 11208417415) (lf 3391835) (lf 8560054946807259938842) (lf 11208417415)) (node (lf 11142112670088899641358) (lf 9372062965723380514840) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 8707854109071898132676) (lf 141301337702433) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 138554371571884) (lf 129749619998728) (lf 138554371571884) (lf 138554371571884))) (node (node (lf 10035244966473436872712) (lf 878288798956634136) (lf 8707755008982864412714) (lf 10035244966473436872712)) (node (lf 105015642742935) (lf 8043537107742221467678) (lf 105015642742935) (lf 105015642742935)) (node (lf 64327135158341) (lf 17247387668) (lf 64327135158341) (lf 64327135158341)) (node (lf 140204310421719) (lf 1098989367538040840) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 120407060603019) (lf 9371720687753653223440) (lf 120407060603019) (lf 120407060603019)) (node (lf 12684992669) (lf 9150404808059149271080) (lf 12684992669) (lf 12684992669)) (node (lf 16711884953) (lf 1107974029354909722) (lf 16711884953) (lf 16711884953)) (node (lf 1056881) (lf 1107967979624251412) (lf 1056881) (lf 1056881))) (node (node (lf 161631296618535) (lf 7895981166252251250712) (lf 161631296618535) (lf 161631296618535)) (node (lf 1468220762757857351) (lf 9371909859828724056118) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 761945) (lf 945863682545041476) (lf 761945) (lf 761945)) (node (lf 3309867) (lf 1099008059235991572) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1400971) (lf 3342691) (lf 7748542322750639390746) (lf 1400971)) (node (lf 3288703017) (lf 9297870667660967264284) (lf 3288703017) (lf 3288703017)) (node (lf 113813078204559) (lf 10804936712) (lf 113813078204559) (lf 113813078204559)) (node (lf 13577380161131920359472) (lf 909811792090447880) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 46732801187861) (lf 927848736225869854) (lf 1044942872669356082) (lf 46732801187861)) (node (lf 3825541145) (lf 9150395795362336374814) (lf 3825541145) (lf 3825541145)) (node (lf 48934106587159) (lf 747680004065992726) (lf 48934106587159) (lf 48934106587159)) (node (lf 113643749955258445145505848) (lf 1062927584632930318) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 10478164982626875818004) (lf 9371909838938003128336) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 12819325087) (lf 9298239969427482083368) (lf 12819325087) (lf 12819325087)) (node (lf 14698569931) (lf 1044926379994693665) (lf 14698569931) (lf 14698569931)) (node (lf 3383707) (lf 909818389160312852) (lf 3383707) (lf 3383707))) (node (node (lf 10920940896786848227336) (lf 7527082313574408159256) (lf 10920940896786848227336) (lf 10920940896786848227336)) (node (lf 57729259986953) (lf 9372026955618059157562) (lf 57729259986953) (lf 57729259986953)) (node (lf 2105561) (lf 1157554859894734918) (lf 2105561) (lf 2105561)) (node (lf 3391797) (lf 765694403380854806) (lf 3391797) (lf 3391797)))) (node (node (node (lf 94568470151306) (lf 3178869) (lf 1062940778772709414) (lf 94568470151306)) (node (lf 32439284441139) (lf 8043600157037493141532) (lf 32439284441139) (lf 32439284441139)) (node (lf 7583965201) (lf 141296773791758) (lf 7583965201) (lf 7583965201)) (node (lf 68727329169461) (lf 93461844148232) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 118209782145159) (lf 6420151563962208682000) (lf 7748524331441874059332) (lf 118209782145159)) (node (lf 33539064422427) (lf 8855274911780210950174) (lf 33539064422427) (lf 33539064422427)) (node (lf 119311441649815) (lf 1044923634303172630) (lf 119311441649815) (lf 119311441649815)) (node (lf 139654890143930) (lf 7305658328797149446158) (lf 139654890143930) (lf 139654890143930))) (node (node (lf 34636696838159) (lf 6420178589958019465240) (lf 34636696838159) (lf 34636696838159)) (node (lf 96718788214909369626001440) (lf 9372080991117006307372) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14832853197) (lf 1157536166317735978) (lf 14832853197) (lf 14832853197)) (node (lf 3424537) (lf 108856349179924) (lf 3424537) (lf 3424537))) (node (node (lf 1342130966965354539) (lf 7527109335172172431384) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 1044953874766045380) (lf 9371900864724097204300) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 1621361843598065704) (lf 1157559258746617938) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3211591) (lf 7453367393773962166294) (lf 3211591) (lf 3211591)))) (node (node (node (lf 96217938927759) (lf 3391869) (lf 9076743931454231822374) (lf 96217938927759)) (node (lf 65424767508531) (lf 8043708243428550230044) (lf 65424767508531) (lf 65424767508531)) (node (lf 120410953392339) (lf 1062938032275816462) (lf 120410953392339) (lf 120410953392339)) (node (lf 1135043461982617780) (lf 891820483057057800) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 118759605141657) (lf 8043483056850111528976) (lf 8707773038774536716358) (lf 118759605141657)) (node (lf 4094124085) (lf 9371900839435329765406) (lf 4094124085) (lf 4094124085)) (node (lf 8120901719) (lf 891801247240732698) (lf 8120901719) (lf 8120901719)) (node (lf 16980484285) (lf 9002902898769591320590) (lf 16980484285) (lf 16980484285))) (node (node (lf 270367) (lf 6641584554839210524696) (lf 270367) (lf 270367)) (node (lf 9445588753034933305504) (lf 9372026952319524274228) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 8523604047) (lf 141300800766002) (lf 8523604047) (lf 8523604047)) (node (lf 3522847) (lf 1044943972181000212) (lf 3522847) (lf 3522847))) (node (node (lf 1351139265865973805) (lf 7600977376260437671960) (lf 1351139265865973805) (lf 1351139265865973805)) (node (lf 59928820162635) (lf 9298276022413756923988) (lf 59928820162635) (lf 59928820162635)) (node (lf 68726792478765) (lf 891790796242665480) (lf 68726792478765) (lf 68726792478765)) (node (lf 3457357) (lf 9002956946363166375958) (lf 3457357) (lf 3457357)))))) (node (node (node (node (node (lf 1597575) (lf 3162451) (lf 9076861016248450646038) (lf 1597575)) (node (lf 15906218155) (lf 8043708241229526974488) (lf 15906218155) (lf 15906218155)) (node (lf 12249124504285802504260) (lf 9298276023513268551766) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 13429788193594314408012) (lf 1107963581577674760) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 113811198697607) (lf 3539325) (lf 882798990016790570) (lf 113811198697607)) (node (lf 34638307680279) (lf 9150566931048665137180) (lf 34638307680279) (lf 34638307680279)) (node (lf 133605361344659) (lf 88520752545812) (lf 133605361344659) (lf 133605361344659)) (node (lf 69826975031351) (lf 1098986069003108360) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 50031738740763) (lf 7379409277394614468624) (lf 9003056051943247773766) (lf 50031738740763)) (node (lf 4094074909) (lf 9150566932148176764958) (lf 4094074909) (lf 4094074909)) (node (lf 5973286937) (lf 945844442769276954) (lf 5973286937) (lf 5973286937)) (node (lf 14093889002893308837950) (lf 9003056021156922195982) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 1319069) (lf 7600815246673852039192) (lf 1319069) (lf 1319069)) (node (lf 1613893) (lf 7896107283534492270646) (lf 1613893) (lf 1613893)) (node (lf 14967070879) (lf 141303082745906) (lf 14967070879) (lf 14967070879)) (node (lf 3309863) (lf 1044946171204288532) (lf 3309863) (lf 3309863)))) (node (node (node (lf 2751602697) (lf 3408225) (lf 1107970178647736346) (lf 2751602697)) (node (lf 11745452199) (lf 6641539521041959993372) (lf 11745452199) (lf 11745452199)) (node (lf 52232104534087) (lf 141296773742600) (lf 52232104534087) (lf 52232104534087)) (node (lf 17114456239) (lf 82466727706632) (lf 17114456239) (lf 17114456239))) (node (node (lf 10403111059) (lf 900827138058944536) (lf 9002920928561263624234) (lf 10403111059)) (node (lf 1107989974287310998) (lf 6862972508620426952734) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 102762974726246480931749908) (lf 111061479538708) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1117028513516011702) (lf 1062977062656868360) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 6862900449933387776138) (lf 9371765723749927010320) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 4228341807) (lf 7822320299542938452008) (lf 4228341807) (lf 4228341807)) (node (lf 52232909840411) (lf 91270270042150) (lf 52232909840411) (lf 52232909840411)) (node (lf 3187075) (lf 891797393312530452) (lf 3187075) (lf 3187075))) (node (node (lf 100616656707719) (lf 7379481339386699038744) (lf 100616656707719) (lf 100616656707719)) (node (lf 113812943986823) (lf 9372080996614564446262) (lf 113812943986823) (lf 113812943986823)) (node (lf 106390194915959185433296928) (lf 1098986069003108385) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3457325) (lf 7305604289999667413014) (lf 3457325) (lf 3457325)))) (node (node (node (lf 13624369291) (lf 3178861) (lf 8707908122574102265882) (lf 13624369291)) (node (lf 7583703057) (lf 6862963500321660567580) (lf 7583703057) (lf 7583703057)) (node (lf 13893165199) (lf 141300532297736) (lf 13893165199) (lf 13893165199)) (node (lf 9445818463007429755056) (lf 1107970178647539720) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 47832447000599) (lf 981891933633462330) (lf 1044943972181000242) (lf 47832447000599)) (node (lf 12416639129) (lf 8043600158137004769310) (lf 12416639129) (lf 12416639129)) (node (lf 52232641470487) (lf 1157518572789252118) (lf 52232641470487) (lf 52232641470487)) (node (lf 9445854497302812229816) (lf 7231799294908138962958) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 14832345243) (lf 6420169582758764707864) (lf 14832345243) (lf 14832345243)) (node (lf 12819226783) (lf 9371765739143089799212) (lf 12819226783) (lf 12819226783)) (node (lf 6241869909) (lf 1157554857747251238) (lf 6241869909) (lf 6241869909)) (node (lf 3440913) (lf 1107976775717404692) (lf 3440913) (lf 3440913))) (node (node (lf 128105521160359) (lf 6863008534118911098904) (lf 128105521160359) (lf 128105521160359)) (node (lf 114912455614661) (lf 9371864833728054919240) (lf 114912455614661) (lf 114912455614661)) (node (lf 2900074) (lf 945866983227408458) (lf 2900074) (lf 2900074)) (node (lf 3350935) (lf 8560054944608236683286) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1171471) (lf 3309943) (lf 8707745999584586399782) (lf 1171471)) (node (lf 64325255864371) (lf 7822257242551085383708) (lf 64325255864371) (lf 64325255864371)) (node (lf 16174948557) (lf 747675612126429198) (lf 16174948557) (lf 16174948557)) (node (lf 139104664576213) (lf 1044928579017981960) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 7896026205551489900678) (lf 8043465042451602014224) (lf 7748542345840383574084) (lf 7896026205551489900678)) (node (lf 11584834534455804051498) (lf 8043681222930297585694) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 135804653068487) (lf 1157560354231730198) (lf 135804653068487) (lf 135804653068487)) (node (lf 2072701) (lf 765690005334343694) (lf 2072701) (lf 2072701))) (node (node (lf 86441664369572614550798350) (lf 7526983234382605828120) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 2105535) (lf 9372080992216517935150) (lf 2105535) (lf 2105535)) (node (lf 14832803997) (lf 1062942981353209898) (lf 14832803997) (lf 14832803997)) (node (lf 3244315) (lf 134148203626516) (lf 3244315) (lf 3244315))) (node (node (lf 837765199746654346) (lf 9297996766251510611992) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 1486237360290627659) (lf 9372026965513663807564) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 136355549880520) (lf 1108013062487457896) (lf 136355549880520) (lf 136355549880520)) (node (lf 3424585) (lf 7748524306153106620438) (lf 3424585) (lf 3424585))))) (node (node (node (node (lf 106662426919046) (lf 3293523) (lf 7305658335394219212826) (lf 106662426919046)) (node (lf 15906349229) (lf 7896161310237346398232) (lf 15906349229) (lf 15906349229)) (node (lf 13758980293) (lf 9372081016405773746266) (lf 13758980293) (lf 13758980293)) (node (lf 139104396091597) (lf 93461307097096) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 7600842263877932630150) (lf 3441023) (lf 1062942977795964970) (lf 7600842263877932630150)) (node (lf 65424633258007) (lf 9298275991627431346204) (lf 65424633258007) (lf 65424633258007)) (node (lf 8929206032956583854226) (lf 141297579147284) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 1684412239320891446) (lf 1044943972181000200) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 87421711769747) (lf 9150296708473952649232) (lf 8707809069770579001418) (lf 87421711769747)) (node (lf 8389107741) (lf 9298239963929923944478) (lf 8389107741) (lf 8389107741)) (node (lf 16711885015) (lf 1044919784603189274) (lf 16711885015) (lf 16711885015)) (node (lf 2089183) (lf 82466727706644) (lf 2089183) (lf 2089183))) (node (node (lf 12081004712) (lf 8855193843688383250456) (lf 12081004712) (lf 12081004712)) (node (lf 117111747322053) (lf 9150503894947532996662) (lf 117111747322053) (lf 117111747322053)) (node (lf 17114587343) (lf 891820483057057825) (lf 17114587343) (lf 17114587343)) (node (lf 3457321) (lf 1044950569250865172) (lf 3457321) (lf 3457321)))) (node (node (node (lf 4899282953) (lf 3514795) (lf 9002893898167406329882) (lf 4899282953)) (node (lf 11745419407) (lf 7526983236581629083676) (lf 11745419407) (lf 11745419407)) (node (lf 12322848423588720623686) (lf 141297310679048) (lf 12322848423588720623686) (lf 12322848423588720623686)) (node (lf 139654084542638) (lf 945838390622994440) (lf 139654084542638) (lf 139654084542638))) (node (node (lf 1946361877) (lf 878304192388087836) (lf 9002956957358282653738) (lf 1946361877)) (node (lf 1515577) (lf 9297942726354516951070) (lf 1515577) (lf 1515577)) (node (lf 134705007206597) (lf 129753177489428) (lf 134705007206597) (lf 134705007206597)) (node (lf 66528440393833) (lf 747675606019375118) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 8043618171440365453450) (lf 9150485859658302554128) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 4228309023) (lf 9371846801737359360040) (lf 4228309023) (lf 4228309023)) (node (lf 12765570287955624935450) (lf 891803990382395425) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3318163) (lf 1062934181702746132) (lf 3318163) (lf 3318163))) (node (node (lf 100066833784966) (lf 7895990173451506008088) (lf 100066833784966) (lf 100066833784966)) (node (lf 927851487757353094) (lf 8043708259921224646714) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 2105567) (lf 1157536168196784198) (lf 2105567) (lf 2105567)) (node (lf 3440943) (lf 7231871356900223533078) (lf 3440943) (lf 3440943)))) (node (node (node (lf 11611119755) (lf 3285391) (lf 8560054953404329705510) (lf 11611119755)) (node (lf 16174686383) (lf 6862972507520915324956) (lf 16174686383) (lf 16174686383)) (node (lf 7583965263) (lf 127554154201096) (lf 7583965263) (lf 7583965263)) (node (lf 2023667) (lf 891803990382395400) (lf 2023667) (lf 2023667))) (node (node (lf 1252047979033067543) (lf 1144024269602144328) (lf 1062960569982206002) (lf 1252047979033067543)) (node (lf 16711622837) (lf 9371765731446508404766) (lf 16711622837) (lf 16711622837)) (node (lf 65427317907479) (lf 1157532866440626198) (lf 65427317907479) (lf 65427317907479)) (node (lf 17114833115) (lf 7231817309306648477710) (lf 17114833115) (lf 17114833115))) (node (node (lf 1302559) (lf 7379400274593406222360) (lf 1302559) (lf 1302559)) (node (lf 516157) (lf 9371864818334892130348) (lf 516157) (lf 516157)) (node (lf 6241820749) (lf 93469293297706) (lf 6241820749) (lf 6241820749)) (node (lf 3211543) (lf 909820588183601172) (lf 3211543) (lf 3211543))) (node (node (lf 1400875) (lf 7822239225953552613400) (lf 1400875) (lf 1400875)) (node (lf 128107668906183) (lf 9150548940839411433544) (lf 128107668906183) (lf 128107668906183)) (node (lf 66528037642313) (lf 1157554860163170378) (lf 66528037642313) (lf 66528037642313)) (node (lf 3473729) (lf 882787994900512790) (lf 3473729) (lf 3473729)))) (node (node (node (lf 43433863667727) (lf 3449251) (lf 8560181054193896308774) (lf 43433863667727)) (node (lf 11363716799950764785684) (lf 9150422815860589019164) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 16174948497) (lf 882794047180668942) (lf 16174948497) (lf 16174948497)) (node (lf 139104933028021) (lf 107756703334408) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 84628054252200188107210772) (lf 6420169578360718196752) (lf 8560235113882099269700) (lf 84628054252200188107210772)) (node (lf 12685107355) (lf 9150503881753393463326) (lf 12685107355) (lf 12685107355)) (node (lf 8191327264458147414166) (lf 1157516374034399258) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 14020102025498824769596) (lf 945833992576712718) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 122608365592731) (lf 8043492068447412797464) (lf 122608365592731) (lf 122608365592731)) (node (lf 2105533) (lf 7822257255745224917044) (lf 2105533) (lf 2105533)) (node (lf 1826911) (lf 1107978977626996778) (lf 1826911) (lf 1826911)) (node (lf 3391773) (lf 945863679390810132) (lf 3391773) (lf 3391773))) (node (node (lf 102266259726474) (lf 7822320290746845429784) (lf 102266259726474) (lf 102266259726474)) (node (lf 120410416455883) (lf 9372026966613175435342) (lf 120410416455883) (lf 120410416455883)) (node (lf 1117024664621220008) (lf 1157560360003092588) (lf 1117024664621220008) (lf 1117024664621220008)) (node (lf 3195211) (lf 9076689879462610255894) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 10134610055) (lf 3359063) (lf 9002758790178584969242) (lf 10134610055)) (node (lf 34637770743847) (lf 9371909843336049639448) (lf 34637770743847) (lf 34637770743847)) (node (lf 130306960629957) (lf 9372081032898448162936) (lf 130306960629957) (lf 130306960629957)) (node (lf 138554573168844) (lf 111055640625160) (lf 138554573168844) (lf 138554573168844))) (node (node (lf 1187857) (lf 878288798419763216) (lf 9076680883258471776298) (lf 1187857)) (node (lf 65424633159703) (lf 6862945487022662680606) (lf 65424633159703) (lf 65424633159703)) (node (lf 64327403610195) (lf 141298653020180) (lf 64327403610195) (lf 64327403610195)) (node (lf 140204444672215) (lf 945866977925742600) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 102814874558611) (lf 6862963493724590800912) (lf 102814874558611) (lf 102814874558611)) (node (lf 12685058221) (lf 7379508369780556333096) (lf 12685058221) (lf 12685058221)) (node (lf 14564368537) (lf 1098962979258638362) (lf 14564368537) (lf 14564368537)) (node (lf 1056895) (lf 945838390622994452) (lf 1056895) (lf 1056895))) (node (node (lf 1368103) (lf 6420241640352802766872) (lf 1368103) (lf 1368103)) (node (lf 116561924366530) (lf 9371900852629469298742) (lf 116561924366530) (lf 116561924366530)) (node (lf 778333) (lf 1157536168062566468) (lf 778333) (lf 778333)) (node (lf 3195179) (lf 1062977062656868372) (lf 3195179) (lf 3195179)))) (node (node (node (lf 40134926082057) (lf 3228003) (lf 8707755000186771390490) (lf 40134926082057)) (node (lf 3288719401) (lf 8043492070646436053020) (lf 3288719401) (lf 3288719401)) (node (lf 114912858267791) (lf 141298384551944) (lf 114912858267791) (lf 114912858267791)) (node (lf 62129722695729) (lf 84665750994952) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 5704458261) (lf 878304192522305566) (lf 891820483057057842) (lf 5704458261)) (node (lf 3825639465) (lf 7822230222052832739358) (lf 3825639465) (lf 3825639465)) (node (lf 1098999269854716100) (lf 141303753916436) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 66528440295481) (lf 891790796242714638) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 51129237069845) (lf 8043708236831480463376) (lf 51129237069845) (lf 51129237069845)) (node (lf 8523341855) (lf 9150512894450206359592) (lf 8523341855) (lf 8523341855)) (node (lf 14967070931) (lf 1157536166049300518) (lf 14967070931) (lf 14967070931)) (node (lf 3482023) (lf 91262820859924) (lf 3482023) (lf 3482023))) (node (node (lf 57727649128457) (lf 9371729699350954491928) (lf 57727649128457) (lf 57727649128457)) (node (lf 48933166964805) (lf 9150566947541339553850) (lf 48933166964805) (lf 48933166964805)) (node (lf 2105565) (lf 1044943976006484038) (lf 2105565) (lf 2105565)) (node (lf 3277107) (lf 8707610882799672016918) (lf 3277107) (lf 3277107)))) (node (node (node (lf 13758603409) (lf 3482023) (lf 891803990382493734) (lf 13758603409)) (node (lf 11879653521) (lf 9371756723147742019612) (lf 11879653521) (lf 11879653521)) (node (lf 5436448785) (lf 141303619682312) (lf 5436448785) (lf 5436448785)) (node (lf 68727597867093) (lf 1062940778772611080) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 118209782145171) (lf 1144052856904466556) (lf 1108000964973576242) (lf 118209782145171)) (node (lf 1531963) (lf 7822257243650597011486) (lf 1531963) (lf 1531963)) (node (lf 119311441748167) (lf 1157536164975558678) (lf 119311441748167) (lf 119311441748167)) (node (lf 17114554555) (lf 9076491716680959082510) (lf 17114554555) (lf 17114554555))) (node (node (lf 34636696870927) (lf 9371648634557661675544) (lf 34636696870927) (lf 34636696870927)) (node (lf 499761) (lf 9150548925446248644652) (lf 499761) (lf 499761)) (node (lf 6241755165) (lf 891806195512819754) (lf 6241755165) (lf 6241755165)) (node (lf 3326231) (lf 1098971775351734292) (lf 3326231) (lf 3326231))) (node (node (lf 1342104577880981547) (lf 9297978751853001097240) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 972891882211819716) (lf 9372026963314640552008) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 1621361844068098120) (lf 1157560357721391178) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3178821) (lf 1062931982679687190) (lf 3178821) (lf 3178821)))) (node (node (node (lf 87420906365063) (lf 3187075) (lf 9076707902657212792870) (lf 87420906365063)) (node (lf 134153036562613) (lf 9371846795140289593372) (lf 134153036562613) (lf 134153036562613)) (node (lf 185823237144659) (lf 945833995731091470) (lf 185823237144659) (lf 185823237144659)) (node (lf 1135043461982863540) (lf 127550328553480) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 118757994471574) (lf 7600761199080276983824) (lf 9003056050843736145988) (lf 118757994471574)) (node (lf 12550758555) (lf 9150512888952648220702) (lf 12550758555) (lf 12550758555)) (node (lf 9076798001593970114710) (lf 141297579343898) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980549853) (lf 8560172033800502018062) (lf 16980549853) (lf 16980549853))) (node (node (lf 8191210140627843104910) (lf 9371657641756916432920) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1450145) (lf 9150539922645040398388) (lf 1450145) (lf 1450145)) (node (lf 6376087583) (lf 108862456250418) (lf 6376087583) (lf 6376087583)) (node (lf 3359007) (lf 1107993268392067092) (lf 3359007) (lf 3359007))) (node (node (lf 1351112876781576234) (lf 9150485864056349065240) (lf 1351112876781576234) (lf 1351112876781576234)) (node (lf 981896882577490058) (lf 9298140914424935563348) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 1941613) (lf 765690004797243400) (lf 1941613) (lf 1941613)) (node (lf 3342667) (lf 9076707893861119770646) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 13355901063) (lf 3490139) (lf 882790193923768346) (lf 13355901063)) (node (lf 11879702695) (lf 9372080980121890029592) (lf 11879702695) (lf 11879702695)) (node (lf 1695823) (lf 141303082745889) (lf 1695823) (lf 1695823)) (node (lf 1135039063399170220) (lf 134148203380744) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 10035389090458612408334) (lf 878294296514854936) (lf 9002902914162754109482) (lf 10035389090458612408334)) (node (lf 135802505322663) (lf 6862963501421172195358) (lf 135802505322663) (lf 135802505322663)) (node (lf 46734814781461) (lf 107762944606228) (lf 46734814781461) (lf 46734814781461)) (node (lf 135805995245751) (lf 1107996566926999560) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 102815008776339) (lf 7379481334988652527632) (lf 102815008776339) (lf 102815008776339)) (node (lf 16980091053) (lf 9371765736944066543656) (lf 16980091053) (lf 16980091053)) (node (lf 1794139) (lf 1157560354500165658) (lf 1794139) (lf 1794139)) (node (lf 2105599) (lf 747682203089190932) (lf 2105599) (lf 2105599))) (node (node (lf 161631833489447) (lf 9371720692151699734552) (lf 161631833489447) (lf 161631833489447)) (node (lf 179225630408775) (lf 9150666024534118629430) (lf 179225630408775) (lf 179225630408775)) (node (lf 761937) (lf 1157540566109143108) (lf 761937) (lf 761937)) (node (lf 3326251) (lf 1108015258624950292) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1663115) (lf 3178857) (lf 8560235090792355086362) (lf 1663115)) (node (lf 3288702993) (lf 9371657643955939688476) (lf 3288702993) (lf 3288702993)) (node (lf 122609439694991) (lf 17247387656) (lf 122609439694991) (lf 122609439694991)) (node (lf 111225898279994892218925104) (lf 945840589646282760) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 5704687637) (lf 981891931754414110) (lf 1062957271447273522) (lf 5704687637)) (node (lf 8120639529) (lf 9297969747952281223198) (lf 8120639529) (lf 8120639529)) (node (lf 65426915254343) (lf 747686058896179222) (lf 65426915254343) (lf 65426915254343)) (node (lf 113643749955257345633878072) (lf 1098956382188765198) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 85837127663781805736280084) (lf 9372026932528314974224) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 17114325179) (lf 9372026945722454507560) (lf 17114325179) (lf 17114325179)) (node (lf 14698569883) (lf 1044926381672955942) (lf 14698569883) (lf 14698569883)) (node (lf 3211535) (lf 945847186716147732) (lf 3211535) (lf 3211535))) (node (node (lf 11879653543) (lf 7600869289869380583448) (lf 11879653543) (lf 11879653543)) (node (lf 57729259970569) (lf 9372062984415078187066) (lf 57729259970569) (lf 57729259970569)) (node (lf 1777825) (lf 1098987171535028294) (lf 1777825) (lf 1777825)) (node (lf 3424565) (lf 7231889371298733047830) (lf 3424565) (lf 3424565)))) (node (node (node (lf 112160656195722) (lf 3277173) (lf 1098969576328544294) (lf 112160656195722)) (node (lf 168228903354419) (lf 9371765730346996776988) (lf 168228903354419) (lf 168228903354419)) (node (lf 14027448525) (lf 725162012908371982) (lf 14027448525) (lf 14027448525)) (node (lf 1675407239156768852) (lf 882798990016725000) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 6715326495144419672198) (lf 6862873421732043227152) (lf 8560181070686570725444) (lf 6715326495144419672198)) (node (lf 34638576115755) (lf 9150422816960100646942) (lf 34638576115755) (lf 34638576115755)) (node (lf 135804250415255) (lf 1157552657650221078) (lf 135804250415255) (lf 135804250415255)) (node (lf 1144052860059336890) (lf 7453232281387094294542) (lf 1144052860059336890) (lf 1144052860059336890))) (node (node (lf 52228882882575) (lf 6641539518842936737816) (lf 52228882882575) (lf 52228882882575)) (node (lf 1564861) (lf 8043618181331607306286) (lf 1564861) (lf 1564861)) (node (lf 16980353243) (lf 945849391041364010) (lf 16980353243) (lf 16980353243)) (node (lf 3473689) (lf 111055640870932) (lf 3473689) (lf 3473689))) (node (node (lf 1342130966965370923) (lf 7600896311467144855576) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 1663051) (lf 8855401037858544992332) (lf 1663051) (lf 1663051)) (node (lf 136905372803273) (lf 1108000967859552338) (lf 136905372803273) (lf 136905372803273)) (node (lf 3227975) (lf 7748515298953851863062) (lf 3227975) (lf 3227975)))) (node (node (node (lf 113810124972175) (lf 3416479) (lf 8707908129171172032550) (lf 113810124972175)) (node (lf 31339772698647) (lf 8043735265026314502172) (lf 31339772698647) (lf 31339772698647)) (node (lf 118211795902611) (lf 1157554856136638478) (lf 118211795902611) (lf 118211795902611)) (node (lf 2023543) (lf 909834881834975240) (lf 2023543) (lf 2023543))) (node (node (lf 1269787) (lf 9297861653864642740240) (lf 9002920943954426413126) (lf 1269787)) (node (lf 4094124077) (lf 8043744273325080887326) (lf 4094124077) (lf 4094124077)) (node (lf 5973401625) (lf 891797397272313882) (lf 5973401625) (lf 5973401625)) (node (lf 9445872510601273245884) (lf 9076689875064563744782) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 270365) (lf 6715371531134182948888) (lf 270365) (lf 270365)) (node (lf 1614019) (lf 9298276004821570879540) (lf 1614019) (lf 1614019)) (node (lf 6375989279) (lf 115454224252961) (lf 6375989279) (lf 6375989279)) (node (lf 3162407) (lf 1062958370958917652) (lf 3162407) (lf 3162407))) (node (node (lf 11879686315) (lf 9150503878454858579992) (lf 11879686315) (lf 11879686315)) (node (lf 59928551710789) (lf 9372081013107238862932) (lf 59928551710789) (lf 59928551710789)) (node (lf 68727060930637) (lf 909805195020582920) (lf 68727060930637) (lf 68727060930637)) (node (lf 3490125) (lf 9076743922658138800150) (lf 3490125) (lf 3490125)))))) (node (node (node (node (node (lf 1204363) (lf 3195219) (lf 6272640667264605274138) (lf 1204363)) (node (lf 1450157) (lf 9150512885654113337368) (lf 1450157) (lf 1450157)) (node (lf 114912724082885) (lf 9372081014206750490710) (lf 114912724082885) (lf 114912724082885)) (node (lf 13429788193594314407980) (lf 82464848642056) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 113811198828687) (lf 3359103) (lf 891806189405749290) (lf 113811198828687)) (node (lf 65425170161715) (lf 9298140883638609985564) (lf 65425170161715) (lf 65425170161715)) (node (lf 8929206034056162730178) (lf 141297310679060) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 1684415537923154006) (lf 1107993268392067080) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 1270046982769180699) (lf 7600770206279531741200) (lf 9003074066341757288518) (lf 1270046982769180699)) (node (lf 8389107765) (lf 9298140884738121613342) (lf 8389107765) (lf 8389107765)) (node (lf 8120901657) (lf 1157540563290570778) (lf 8120901657) (lf 8120901657)) (node (lf 1720445434923302974) (lf 693636807732150292) (lf 1720445434923302974) (lf 1720445434923302974))) (node (node (lf 1319065) (lf 7822176175558769311768) (lf 1319065) (lf 1319065)) (node (lf 5704851525) (lf 8855337975369133785142) (lf 5704851525) (lf 5704851525)) (node (lf 14967038159) (lf 141303619682354) (lf 14967038159) (lf 14967038159)) (node (lf 3326247) (lf 1062960569982205972) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4899086345) (lf 3440993) (lf 7305793443383040573466) (lf 4899086345)) (node (lf 11745452175) (lf 6715326497336932417564) (lf 11745452175) (lf 11745452175)) (node (lf 43435743043599) (lf 10804690952) (lf 43435743043599) (lf 43435743043599)) (node (lf 17047617742) (lf 882787994900283400) (lf 17047617742) (lf 17047617742))) (node (node (lf 14161207443) (lf 927848735823216664) (lf 9076707904856236048426) (lf 14161207443)) (node (lf 1107986675685179542) (lf 7379481342685233922078) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 102762974726248130400518164) (lf 141300800765972) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1144050661371592886) (lf 1108013059601661960) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 8043492070650799079562) (lf 7527109330774125920272) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 4228341791) (lf 7896107275837910876200) (lf 4228341791) (lf 4228341791)) (node (lf 50033349713947) (lf 141298384650278) (lf 50033349713947) (lf 50033349713947)) (node (lf 3219847) (lf 909811792090447892) (lf 3219847) (lf 3219847))) (node (node (lf 100617059360903) (lf 7527055291976643887128) (lf 100617059360903) (lf 100617059360903)) (node (lf 118210990497927) (lf 8043681238323460374586) (lf 118210990497927) (lf 118210990497927)) (node (lf 1827037) (lf 1157559257807093828) (lf 1827037) (lf 1827037)) (node (lf 3506477) (lf 9076491721079005593622) (lf 3506477) (lf 3506477)))) (node (node (node (lf 13624500363) (lf 3244397) (lf 9003056027753991962650) (lf 13624500363)) (node (lf 11879702701) (lf 8043555121041219354652) (lf 11879702701) (lf 11879702701)) (node (lf 8191291231262545068174) (lf 111061479538696) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16577896691) (lf 765703198936973320) (lf 16577896691) (lf 16577896691))) (node (node (lf 47832447049751) (lf 927851487487967304) (lf 1098987168514752562) (lf 47832447049751)) (node (lf 16711622839) (lf 8855256897381701435422) (lf 16711622839) (lf 16711622839)) (node (lf 65426781003847) (lf 88520752775190) (lf 65426781003847) (lf 65426781003847)) (node (lf 9445854497302006923448) (lf 7305586271203111387150) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 121508719730843) (lf 6641530511643681980440) (lf 121508719730843) (lf 121508719730843)) (node (lf 17114325167) (lf 8043618180232095678508) (lf 17114325167) (lf 17114325167)) (node (lf 6241869901) (lf 1157559255793827878) (lf 6241869901) (lf 6241869901)) (node (lf 3457297) (lf 93461844148244) (lf 3457297) (lf 3457297))) (node (node (lf 15637815465) (lf 7379517368183718068248) (lf 15637815465) (lf 15637815465)) (node (lf 119310502125765) (lf 8855365006862502707272) (lf 119310502125765) (lf 119310502125765)) (node (lf 1990851) (lf 1157540566511796298) (lf 1990851) (lf 1990851)) (node (lf 3375425) (lf 8707628897198181531670) (lf 3375425) (lf 3375425)))) (node (node (node (lf 25840603766799) (lf 3375481) (lf 9002893904764476096550) (lf 25840603766799)) (node (lf 64324987412501) (lf 7896044218846057807900) (lf 64324987412501) (lf 64324987412501)) (node (lf 14027432081) (lf 1157516373229092878) (lf 14027432081) (lf 14027432081)) (node (lf 139104664576181) (lf 1062942977795899400) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 7896026205551422750854) (lf 9371630615761105649680) (lf 8560199085085080240196) (lf 7896026205551422750854)) (node (lf 11584834534455804051482) (lf 9150485867354883948574) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 122609976533143) (lf 747682203089248282) (lf 122609976533143) (lf 122609976533143)) (node (lf 68727329366109) (lf 9076563774274997141518) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 86441664369572614550765582) (lf 7600770210677578252312) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1548473) (lf 7822239241346715402292) (lf 1548473) (lf 1548473)) (node (lf 16980353229) (lf 1157554858015686698) (lf 16980353229) (lf 16980353229)) (node (lf 3293467) (lf 135247849472020) (lf 3293467) (lf 3293467))) (node (node (lf 102266259734699) (lf 9371783742546483036184) (lf 102266259734699) (lf 102266259734699)) (node (lf 1486246156383649867) (lf 9372062994310682837068) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 136355549880488) (lf 1157560359734657128) (lf 136355549880488) (lf 136355549880488)) (node (lf 3457353) (lf 8560181045397803286550) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 172041) (lf 3342675) (lf 7748380193164053757978) (lf 172041)) (node (lf 1941677) (lf 8043744270026546003992) (lf 1941677) (lf 1941677)) (node (lf 15906480331) (lf 9298276037806919712880) (lf 15906480331) (lf 15906480331)) (node (lf 139104396091565) (lf 3355607048) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 7600842271574581174410) (lf 3473791) (lf 7305793452179133595690) (lf 7600842271574581174410)) (node (lf 34638307581975) (lf 9372080982320913285148) (lf 34638307581975) (lf 34638307581975)) (node (lf 8929206034056095482002) (lf 91270269943828) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1684415537855774774) (lf 1062958370958917640) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 87421711769739) (lf 9297870661063897497616) (lf 9076861044835752968266) (lf 87421711769739)) (node (lf 12685107381) (lf 9372026940224896368670) (lf 12685107381) (lf 12685107381)) (node (lf 14564384921) (lf 1157552657918656538) (lf 14564384921) (lf 14564384921)) (node (lf 2089151) (lf 882787994900283412) (lf 2089151) (lf 2089151))) (node (node (lf 1409192) (lf 9150341748868272947224) (lf 1409192) (lf 1409192)) (node (lf 954875284611965122) (lf 9371864823832450269238) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 14966972575) (lf 891820489163980868) (lf 14966972575) (lf 14966972575)) (node (lf 3506473) (lf 1062964968028782612) (lf 3506473) (lf 3506473)))) (node (node (node (lf 22541666230281) (lf 3539297) (lf 9076680874462378754074) (lf 22541666230281)) (node (lf 12819226767) (lf 7600770212876601507868) (lf 12819226767) (lf 12819226767)) (node (lf 12322848423588720590862) (lf 84664610144264) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 17047339182) (lf 1107967979624251400) (lf 17047339182) (lf 17047339182))) (node (node (lf 29139004497941) (lf 900827138327379996) (lf 8707908131370195288106) (lf 29139004497941)) (node (lf 3825655861) (lf 6862999530218191224862) (lf 3825655861) (lf 3825655861)) (node (lf 9003002018649834406084) (lf 141303082745876) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 66528440393817) (lf 765690004797292558) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 8043618172539877081226) (lf 8043699229632225706000) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 8523341879) (lf 9371864816135868874792) (lf 8523341879) (lf 8523341879)) (node (lf 14832853203) (lf 891803996489564198) (lf 14832853203) (lf 14832853203)) (node (lf 3350935) (lf 1098962979258581012) (lf 3350935) (lf 3350935))) (node (node (lf 100067236438150) (lf 8043564126041450856472) (lf 100067236438150) (lf 100067236438150)) (node (lf 963880284776317062) (lf 8043735281518988918842) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1826977) (lf 945864784204152902) (lf 1826977) (lf 1826977)) (node (lf 3162419) (lf 7305658333195195957270) (lf 3162419) (lf 3162419)))) (node (node (node (lf 13758603403) (lf 3408241) (lf 8707628905994274553894) (lf 13758603403)) (node (lf 11879686313) (lf 8043564128240474112028) (lf 11879686313) (lf 11879686313)) (node (lf 5436465169) (lf 141302814277640) (lf 5436465169) (lf 5436465169)) (node (lf 16577880275) (lf 909818389160312840) (lf 16577880275) (lf 16577880275))) (node (node (lf 1252047979033116695) (lf 954875284275494988) (lf 1107996566926999602) (lf 1252047979033116695)) (node (lf 12416524441) (lf 7379535385880762466334) (lf 12416524441) (lf 12416524441)) (node (lf 65426780905495) (lf 891801246972297238) (lf 65426780905495) (lf 65426780905495)) (node (lf 16980533435) (lf 7305604285601620901902) (lf 16980533435) (lf 16980533435))) (node (node (lf 17044242358287) (lf 7600761203478323494936) (lf 17044242358287) (lf 17044242358287)) (node (lf 516153) (lf 9371873825534146887724) (lf 516153) (lf 516153)) (node (lf 8389369941) (lf 93467145814058) (lf 8389369941) (lf 8389369941)) (node (lf 3227927) (lf 945849385739436052) (lf 3227927) (lf 3227927))) (node (node (lf 32438747504683) (lf 7896026202248525037592) (lf 32438747504683) (lf 32438747504683)) (node (lf 128107132035269) (lf 9298122893429356281928) (lf 128107132035269) (lf 128107132035269)) (node (lf 66528037642281) (lf 1098989370558283850) (lf 66528037642281) (lf 66528037642281)) (node (lf 3506497) (lf 891795194289471510) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1216014782356914191) (lf 3473785) (lf 8707755006783841157158) (lf 1216014782356914191)) (node (lf 11363716799950966136852) (lf 9297996768450533867548) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 1728595) (lf 891801246435426318) (lf 1728595) (lf 1728595)) (node (lf 136905641074869) (lf 108856349179912) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 84628054252200188107210760) (lf 6715317483540607893520) (lf 8707809066472044118084) (lf 84628054252200188107210760)) (node (lf 105015911211163) (lf 9371864810638310735902) (lf 105015911211163) (lf 105015911211163)) (node (lf 9076798002144061571222) (lf 765700457674129434) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 14020102025498287898684) (lf 1044913185855258638) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 7010483411371519295630) (lf 8855148807692109463576) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1515697) (lf 8043618184630142189620) (lf 1515697) (lf 1515697)) (node (lf 6376087639) (lf 1157560355573907498) (lf 6376087639) (lf 6376087639)) (node (lf 3440925) (lf 1044942872669356052) (lf 3440925) (lf 3440925))) (node (node (lf 1417261) (lf 7896107267041817853976) (lf 1417261) (lf 1417261)) (node (lf 120410416439435) (lf 9372081009808703979598) (lf 120410416439435) (lf 120410416439435)) (node (lf 7315742795) (lf 1157560360539963508) (lf 7315742795) (lf 7315742795)) (node (lf 3244363) (lf 7748542320551616135190) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 11208351879) (lf 3408215) (lf 9076545766473557393434) (lf 11208351879)) (node (lf 25841409253391) (lf 9371927857734559154200) (lf 25841409253391) (lf 25841409253391)) (node (lf 14832738501) (lf 88520216551438) (lf 14832738501) (lf 14832738501)) (node (lf 138554573168812) (lf 115454224007176) (lf 138554573168812) (lf 138554573168812))) (node (node (lf 26939175854089) (lf 900827137522073616) (lf 7453376411968333201450) (lf 26939175854089)) (node (lf 101717107859607) (lf 7379454321087469649950) (lf 101717107859607) (lf 101717107859607)) (node (lf 51132995625029) (lf 10804936724) (lf 51132995625029) (lf 51132995625029)) (node (lf 140204444672183) (lf 1044946171204288520) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 120407060603027) (lf 7895981161854204739600) (lf 120407060603027) (lf 120407060603027)) (node (lf 12685058205) (lf 7379517376979811090472) (lf 12685058205) (lf 12685058205)) (node (lf 16711885001) (lf 1098966830100152346) (lf 16711885001) (lf 16711885001)) (node (lf 1056893) (lf 1062931982679457812) (lf 1056893) (lf 1056893))) (node (node (lf 1324087980348211239) (lf 7379472332187444281368) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 1630279) (lf 9150548930943806783542) (lf 1630279) (lf 1630279)) (node (lf 778329) (lf 945863679390810145) (lf 778329) (lf 778329)) (node (lf 3244331) (lf 1099005860212703252) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1171595) (lf 3260771) (lf 9002902905366661087258) (lf 1171595)) (node (lf 3288719377) (lf 8855148809891132719132) (lf 3288719377) (lf 3288719377)) (node (lf 122609439695047) (lf 93469293232136) (lf 122609439695047) (lf 122609439695047)) (node (lf 62129722499121) (lf 882790193923571720) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 46732801155093) (lf 900827138461597726) (lf 909834881834975282) (lf 46732801155093)) (node (lf 3825639449) (lf 8043591150937750011934) (lf 3825639449) (lf 3825639449)) (node (lf 1761367) (lf 725164212468531222) (lf 1761367) (lf 1761367)) (node (lf 66528305946681) (lf 909805195020632078) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 51131384569883) (lf 9371900831738748370960) (lf 51131384569883) (lf 51131384569883)) (node (lf 12819325111) (lf 8855401018067335692328) (lf 12819325111) (lf 12819325111)) (node (lf 14967070923) (lf 945847192018108454) (lf 14967070923) (lf 14967070923)) (node (lf 3514795) (lf 882796790993436692) (lf 3514795) (lf 3514795))) (node (node (lf 10920724719606218145800) (lf 6715425574329711493144) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 57729259987013) (lf 9298140900131284402234) (lf 57729259987013) (lf 57729259987013)) (node (lf 1810593) (lf 1044943973859000390) (lf 1810593) (lf 1810593)) (node (lf 3309875) (lf 9002758787979561713686) (lf 3309875) (lf 3309875)))) (node (node (node (lf 13758734481) (lf 3506545) (lf 945847186716246054) (lf 13758734481)) (node (lf 16174686377) (lf 6863008536317934354460) (lf 16174686377) (lf 16174686377)) (node (lf 7583965257) (lf 135250735710216) (lf 7583965257) (lf 7583965257)) (node (lf 68727597867061) (lf 1098969576328445960) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 118208171532423) (lf 5756068777307456864272) (lf 1099005860212703282) (lf 118208171532423)) (node (lf 33539064487979) (lf 7896044219945569435678) (lf 33539064487979) (lf 33539064487979)) (node (lf 119311441748119) (lf 945844442500841494) (lf 119311441748119) (lf 119311441748119)) (node (lf 16309248187) (lf 747675606824828942) (lf 16309248187) (lf 16309248187))) (node (node (lf 52228882915343) (lf 6198817661073102192664) (lf 52228882915343) (lf 52228882915343)) (node (lf 1056829) (lf 9371909854331165917228) (lf 1056829) (lf 1056829)) (node (lf 8389369885) (lf 1157533967294447658) (lf 8389369885) (lf 8389369885)) (node (lf 3375385) (lf 1107978974740693012) (lf 3375385) (lf 3375385))) (node (node (lf 10994736881380318609451) (lf 9371765728147973521432) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 1044949476249747652) (lf 9372062992111659581512) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1621361844068098088) (lf 1157552661676752978) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3293509) (lf 1107967979624480790) (lf 3293509) (lf 3293509)))) (node (node (node (lf 96216999387271) (lf 3219847) (lf 8560235097389424853030) (lf 96216999387271)) (node (lf 1499191) (lf 8043699236229295472668) (lf 1499191) (lf 1499191)) (node (lf 185823505580115) (lf 1044923633766301710) (lf 185823505580115) (lf 185823505580115)) (node (lf 1117027414004367540) (lf 129749620244488) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 972878685320454294) (lf 7822122127965194256400) (lf 9076861041537218084932) (lf 972878685320454294)) (node (lf 855787295844155546) (lf 9298086841542593069086) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 1777753) (lf 882794047985975322) (lf 1777753) (lf 1777753)) (node (lf 16980549821) (lf 9002893891570336563214) (lf 16980549821) (lf 16980549821))) (node (node (lf 8191210140627843072142) (lf 6346436649659320827928) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 2105521) (lf 8855419039062914973748) (lf 2105521) (lf 2105521)) (node (lf 6376054863) (lf 141300532297778) (lf 6376054863) (lf 6376054863)) (node (lf 3473695) (lf 909835981346619412) (lf 3473695) (lf 3473695))) (node (node (lf 11068532865974057410602) (lf 9298059816646293913624) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 981897982089117834) (lf 9371927890719907987540) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 68727060930667) (lf 78068681129992) (lf 68727060930667) (lf 68727060930667)) (node (lf 3375437) (lf 8560235088593331830806) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 13356032135) (lf 3539291) (lf 891797393312727066) (lf 13356032135)) (node (lf 11879702671) (lf 6198817663272125448220) (lf 11879702671) (lf 11879702671)) (node (lf 44535523139655) (lf 134151224172660) (lf 44535523139655) (lf 44535523139655)) (node (lf 17114734799) (lf 135247849226248) (lf 17114734799) (lf 17114734799))) (node (node (lf 82209907429036952849072136) (lf 878297595049787416) (lf 9076689890457726533674) (lf 82209907429036952849072136)) (node (lf 135801968320663) (lf 8043555122140730982430) (lf 135801968320663) (lf 135801968320663)) (node (lf 64327135158293) (lf 141300398063636) (lf 64327135158293) (lf 64327135158293)) (node (lf 140204310192311) (lf 1044950569250865160) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 120407194820755) (lf 7600842263873569800208) (lf 120407194820755) (lf 120407194820755)) (node (lf 16980091037) (lf 8043618178033072422952) (lf 16980091037) (lf 16980091037)) (node (lf 51133398278219) (lf 765703206922960934) (lf 51133398278219) (lf 51133398278219)) (node (lf 2105597) (lf 765696601867108372) (lf 2105597) (lf 2105597))) (node (node (lf 161631833538599) (lf 6641611576436974796824) (lf 161631833538599) (lf 161631833538599)) (node (lf 179226167279687) (lf 9372026953419035902006) (lf 179226167279687) (lf 179226167279687)) (node (lf 1056861) (lf 1044942876494856260) (lf 1056861) (lf 1056861)) (node (lf 3375405) (lf 1108019656671526932) (lf 3375405) (lf 3375405)))) (node (node (node (lf 10403045515) (lf 3211625) (lf 8707809043382299934746) (lf 10403045515)) (node (lf 7583703085) (lf 6862945485923151052828) (lf 7583703085) (lf 7583703085)) (node (lf 13893197967) (lf 107762944606216) (lf 13893197967) (lf 13893197967)) (node (lf 16175177961) (lf 1044919782924828680) (lf 16175177961) (lf 16175177961))) (node (node (lf 1237015) (lf 1080971123556745246) (lf 1098986069003108402) (lf 1237015)) (node (lf 8120639513) (lf 6863008537417445982238) (lf 8120639513) (lf 8120639513)) (node (lf 48934106488855) (lf 747680010172940310) (lf 48934106488855) (lf 48934106488855)) (node (lf 136905775554793) (lf 1107963581577723918) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10478164998020239958042) (lf 9372080975723843518480) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 12819292335) (lf 9372062974519473537064) (lf 12819292335) (lf 12819292335)) (node (lf 14698504347) (lf 1157552658723962918) (lf 14698504347) (lf 14698504347)) (node (lf 3244303) (lf 1044926379994693652) (lf 3244303) (lf 3244303))) (node (node (lf 12416524455) (lf 7896017195049270280216) (lf 12416524455) (lf 12416524455)) (node (lf 57730333745161) (lf 8855355999663247949896) (lf 57730333745161) (lf 57730333745161)) (node (lf 2105553) (lf 1157559257941311558) (lf 2105553) (lf 2105553)) (node (lf 3359035) (lf 7305676347593705472022) (lf 3359035) (lf 3359035)))) (node (node (node (lf 112161729937546) (lf 3211639) (lf 1107976775717503014) (lf 112161729937546)) (node (lf 168229171789875) (lf 7379535384781250838556) (lf 168229171789875) (lf 168229171789875)) (node (lf 14027448521) (lf 1157507577135939598) (lf 14027448521) (lf 14027448521)) (node (lf 1675407239156768820) (lf 891806189405683720) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 7895918115861830975622) (lf 7526956208386795044880) (lf 8707755023276515573828) (lf 7895918115861830975622)) (node (lf 34638576115739) (lf 9297996769550045495326) (lf 34638576115739) (lf 34638576115739)) (node (lf 135804116164807) (lf 1157554856673509398) (lf 135804116164807) (lf 135804116164807)) (node (lf 139654889947322) (lf 8560036925811680657422) (lf 139654889947322) (lf 139654889947322))) (node (node (lf 52231030431767) (lf 6715326495137909162008) (lf 52231030431767) (lf 52231030431767)) (node (lf 1564857) (lf 7600959373956556062766) (lf 1564857) (lf 1564857)) (node (lf 14832853149) (lf 1157540564364312618) (lf 14832853149) (lf 14832853149)) (node (lf 3490073) (lf 115454224252948) (lf 3490073) (lf 3490073))) (node (node (lf 102816082665643) (lf 7896044216647034552344) (lf 102816082665643) (lf 102816082665643)) (node (lf 50033081294923) (lf 9150548943038434689100) (lf 50033081294923) (lf 50033081294923)) (node (lf 136905372803241) (lf 1157560358258262098) (lf 136905372803241) (lf 136905372803241)) (node (lf 3260743) (lf 8560172038198548529174) (lf 3260743) (lf 3260743)))) (node (node (node (lf 113811198713999) (lf 3441021) (lf 9003056034351061729318) (lf 113811198713999)) (node (lf 65424767508519) (lf 9371900838335818137628) (lf 65424767508519) (lf 65424767508519)) (node (lf 133605361361107) (lf 1098966829294845966) (lf 133605361361107) (lf 133605361361107)) (node (lf 69827109511255) (lf 945863679390810120) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 32437673631771) (lf 9371648630159615164432) (lf 9076707920249398837318) (lf 32437673631771)) (node (lf 4094124061) (lf 9150548917749667250206) (lf 4094124061) (lf 4094124061)) (node (lf 8120901717) (lf 1157533966220705818) (lf 8120901717) (lf 8120901717)) (node (lf 2089087) (lf 8560235084195285319694) (lf 2089087) (lf 2089087))) (node (node (lf 270361) (lf 6862945483724127797272) (lf 270361) (lf 270361)) (node (lf 1630403) (lf 9372080995515052818484) (lf 1630403) (lf 1630403)) (node (lf 8523603999) (lf 141301337702450) (lf 8523603999) (lf 8523603999)) (node (lf 3211559) (lf 1098987168514752532) (lf 3211559) (lf 3211559))) (node (node (lf 12684992683) (lf 9371864807339775852568) (lf 12684992683) (lf 12684992683)) (node (lf 59929625469003) (lf 9150666042126304673878) (lf 59929625469003) (lf 59929625469003)) (node (lf 68727060930605) (lf 945833992576417800) (lf 68727060930605) (lf 68727060930605)) (node (lf 3359055) (lf 8707908120375079010326) (lf 3359055) (lf 3359055)))))))
set_option maxRecDepth 524288 in
private def p34698 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x80484643e1804a008c8e28289033602546a7802301320604008877d0f021e0c39287290e56211439f875100e6032c2bb91d907c212fc21687ff10021cec39888231036169425d8528897f132425f852923b7169440c88891045476625b841d1a9e47748ec91db00b9477e1be83c9075547762bb8427097e169441287310ff21004305513f804a44fc3b151db87f2182a8ecc001001200ec1d890869a9f353c8e7c03b0402016a147c0250046053c8e2828f05120b6c04b8181001e09f43e387c90e761cc43df876d0282152c8e7819a89a31c9c394874d1012134406551cf8efe4506393876305ca042a2cfc1310046009404b8181012a003c0f7830900c6016c0fa83f9007600f43d087a50e621cd43e487710282167c2a5827d019247143a6806b0e4e1ec43f683e5211232668bd825c84fb09f4147835a85b7009410b91cf19320b6c8a051d7800200241d851d5911220528e9c8890ffd472643a8844993347248ea8103239e0094011814f042e4714147827d0512025c007818123a605043b687310f9232641ad51d38262025400885550aae474c8ec91d70be607648a483e8a3b300f402e840d081e42f28ebc20f219947568e78025042e45068a081d4a39304c404a91cf004a008c0a78217238a0a2489f800f0f2a07642f991c8a3a717c40ec879323a31c94422860aa39f0094011814f042e4714147827d0512025c0c0800f0612473c0a0876d0e621f241ad800f1931473e0a78023004a085c8e2827d051e0c240c080970b3e0d6c3e487310f4207ec2f891cda2ee066a8e5c8330b89134623b84d0a393016c01e8f5ca38f1eec3de87310e661f243b7835b0b3e05028e2c19701921e0c8e1c84d0ea1138e32784e28fc320843f051c1842e07728dfc41d2295469e3918721234d1cbe397879ca37b17cc8ddc3eb229207728dcd139073946de3978786a2db1e1c1d091698e5e1f8a0f1c1950e461c8438f871d0b6a16b40f1864d0db21b6c27186270d421a8c28e82d50a82107425b8277087245a413091750f6236c439387db074145a66bf8d731aed459643b873c83c71c8c38e81e30c4d2d462138b50901b45a40cf41e383c606541b2837305461c8c38f871d06da107440686df0db20b5417b85c70c921944314821103be185c8b691651bbe34746e18ded0872375429385ef07d61fbc39487b32363097c8bdc26303254596145916522bd45b66f7917b0516457c8b8916ca2f716ec2da8de723620e741d983b722f636a28d8c7e10e5a1e148d7d18f033537be39187210bca179c1d981b1073a066c3f088210f09203620e81e3032a0d941b982a30e461c8428e91af070214ec1f7843907da20348d88ddf1bde1c9c3ed839d076646d42f28de6a36b0ecc1db83911b5137be390871f100e11dc24883951b52126c6f791b38c9219ca8d8c7230e3e1c74145916d0e4e1ec4130825d05aa1b6c32486290422067c3c2872d0fc20e842638ddb04ce32a28b6c7230e421dfc3ed819d07420e740d884c7076646742f68dd6901b36c46e18cff0516203438f871d05aa0b8c36d8d570c9207b46df821122da067c3958782901b457c3d987b70e521cb43b2880d021211dc05c8ca2a35f16d42d691ada34a15028cec7230e4217442e98b9c83c71c7c38e85b50b5a362c0f186490db246848ce854123570e0c2e4519d883a147429d8439233a35fa8d4c80b0741469e2e885d317fd078e0f18d7f234b0e0c8d1c6510b91467e053800c83c7362c38f871d2342467c36c85c703c5467e23785b50b5a14748cf8540a3431c8c38e8626a33f107421c919d9aee466e2638d7387422fc623c880b8fb617e643b880683c71c8c38f871d06da0d9436f82f70c4e18a420e81df03c6185c6c285f9101633d46bd8b518bde452a41bc8610fdd202e20683f48bf3361c38e87230c4e11bc6c585bb0b6a16b42578d730936202c2e285ef1af610e46bb84eb098e2fc42fc8b50901720c441b87250e561f54405847708ea33d425b84c70996011c1fa8d7719920fe400e838b07660eba67acd7b0a4e33d28ccc4b31729465e2f891958936460a8c9c381081a0e528c8c37306da09d28bec7230e3e45f28c7c1b1031d463625b8478a31718cc2ea51898cae195412f9187a2e611da8c2c821101946068c085c4a307171423b9181906e45fe426880aa2fb080c30b517b89660e4a8bcc3c90bc945b6390871f0f6a202c12e916d08ed45de2e2877f10ee20ca8bac47904c245ce40688210f6d45c643b87b0a2df0a2c8aac5c522aa0982271c7210e3a0dcc1b286a10d46138c150516d8cb245ae32d8ba0a2d31dfc39387b104c1459e05b8cb0a2cb067c88b87b0a2c709743d887270efe06728b0c28919c9457e1458260a2bb20dc2e2515ba2aa17128acc5ef2285446e88d87eea2af099c2e2825f22ab20dc8a9c84d0f69023601b808ca2a317cc8a7c3f92285453601b913ca29744841f551498f36451e41087f2a28b0ff41f45143a2420fa28a0c795227f1c9c3bf819aa27b00640065121a2421fba89dc3a12273449c3f651378fd644d643a87d4a2671c8438e84df0d4144c60d88198a25f0054006512d806e0032895c5c5074244a6419912790ee1f6a892c5c5223a0772891c8610f2d4486394911f906a171288ec7972237218441a51198f2a445e43b877ea22b1c8c38e82250c51) (ReplayFast.packedGroup 6 0xd6c194832f020e03243b1922590ee1d32911c7130e3a1c7c390897512e625c41999221860e0ae48f6c65723d905be01180fd026e081405f8065030605bc0b8834506ba169c2c7814b240d487e4d2806b13d5487634086851421486e1be9213009e0e528e3c2fb055e096c1ad91c704d1486643e87baa42f26d40358a0aa42b268403589caa4270df4006877d2423072c00f83d88efb07041be83c90ef948264cf806b1379481e4a2806b129d47b6137835b238f1eec43e87c8899b1c6425388110e62209443485a5099a1ae2548c10b10121d9643087648e130ae417246cf88de02aa079c0bf01e511fe2f186c8840b02fc9054137826e04c40a780fd017e009c0118025012e060404a8065001e004423f800700b6017436782ad06be0d9c1b992051522255c16482c312ba257c1828a9323c20bdc0ef820512b60cac38491c712e609bc32991ec95270c1490946cf812a04c4003805d00b6060403286cf15260d8c079895712c60d941ae80fd015611bc0c5895d060a083c90389690aa205043b7873310261294329865b23da25ca903c4630a220e349038f36952708045495203871a12ba8fcc187100216ec1bd4a93a4162a4c4ab51f5828209bc3b791f390da1ef223fc131012a473c23f51f18c9a1722548c37113b70b3c8f546cf81fa01940c191f302dd11fe0a780fd017e008c012809703020194007847f055a0d7c1b3920505ee478417f8a9112ae0b24161895d2426257a23fc9db026e053c05f80270046009404b8181012a0194007801123e20d741b180f323e6255c4b1847f0326192413a447f8b8e062c4ae86cf12c2040c8fc896d23ea11fc1ca921088ff144423f85590c9212ca8fac5c700a200340d281a30da20d2a367c30506420cdc367895f12e60abc17251f381fa480c0819208a3e304c407e80bf240a482c4ab8a9323e6018a549c0fd23e2093c10591f495230bfc15682cb059e0b145488a932427096c191920fa38e09a2906c31523fb093c1bd51f1a40a47c418891fc93b704dc0a780fd017e009c0118025012e0264032800f0022276c906835f06ce481417b91e123f206fc0c682cb12ad4836098809500b60004031814f01fa02fc0c08065241647cc1ae836106ca483417f810323f248244ab89630382064c13a920f24233d641718f48a41f194c2318419071a19144b4896f0aa21c6c0a0876f0ee61ccc39b88131106129c37684ff12e619b44b8520d86c20c8405f920b029e03f40c0920312b2255c4b1896106120cdc19c895f035e02fc9058f35039609e42e585e104fa25ba8f9d20b01fa48148f982ff23f225644ab8963038206f423191f506da064c18c89730aae05043b887350f4a07ec2fa85ff0c8a25ba905c18701e547ce90291f306d603cc4b0830f032548261b1806502e20d142d485850b1e20044d7806b1409481e0e083daa40b060c0b7520386c601940b8833b068a16a42c788012403277403589a2a3e30bdc8f8816f23fb258440a8ace93b704dc0a780fd017e009c011802500ca003c10589db06be0dc417b816f23c247e40df895723d72a5c8f4c51901e9478654a82cf12c1276e103820b029e03f405f8023004a01944ed818b23d247ac079895702e20cec2c2897f0206262a4edc00f041e47848a081370262053c05f8027012a276c08191f923fa01748ffc0090b9147f60f783f900a20fa48ee87f30e5a1e6c3f687270fb647f417181d91eb601ac1ce51fd9e9647ee213839ca3f33cd41718f32a3eb44fc1718c9719360dea4edc20b01fa008c04b818100ca003c8f9832106c603cc8fa89db12c225944ae8337067a1554182895f12ea0504157871523ef1dcc1ad87370f9d276e1b18171067616142c789db13c20f7c4ee51f580ca008c07e820b23e607bc007801107f247d43f58f4917e21074115870f0c5d47d600780110fd63cda8f9c2f723e205bc0798960a3e3060c0c38960a3df323c648837aa3db159c37e4b2b9322205459551eba3d205bc1bd89570b7620028f4c183030e255a8f3cd511a9a0dea8f2c70f0c51348668f8d2106f547868f091e3870217228f0c011001e1fac7b551dd86fe007c00651d9954e20544ad45f98bf21d328e8c84d0f3145262f981d8a28317cc2f78f52a27f324c64a837a9a9f17cc0ed4bf18be60f9c422d14903b520560c3851901f120060c380f88fff01cc39ec3e70e7a21dc3f647eb86fa17223bec02100191d4641b88088e57167c3ee472589922fc41cf4709861a0b922cfc8610e7d0fde1c083f6898b131425d85a48aef22243df428f852a0a3a294c70b0d5113461ef8400897f0dfc1d5442d8e2a15ec38443e18e2a1c22172c7170aae0d6c0a087c905b721f43b6427d8e3618ec10cc35b10a621543e6413785b6053c0118025012e167c09b821900d609f4144828e84fb04c40138023004a060404a827d061a004404a842d05ca17bc00783e100ba0fe41f391d10fd50f8601d8f4685cb0b9402d805d04024214206908885cb00ec01e908884fb04c46a7827d051f03243a8872b0f06067213ec00f052a09f43e387c90e761cc43df88150eda05042ca859b0a961544147839d05ca042c3b184d10ec90a3e8a087da826f053c16d859f0262008c0128095002247141448d4f051e0bfc1868137227e042c1f0842d885a018c02d803b210a1064846442d841e)) (q (ReplayFast.packedGroup 6 0x191420583d682db0a3c384835d030607442d3816d02951ffe90d902e83a3008c3b18709068a003c0c08097067648041a092150692485c38a91c72412009c90f828f06ca060c0a680bf012a01940088171021e49ac28585170a224874353926707f201647ba89c303ca0f1c8c98f571f023e2c0e881cf084e1ffa935c0950f7e118c93352698d4e1a8c2e3864f001a0e9c27652678316017a3dfc1450b850a3e384834906820cec1908763026e008c01280970302003c1478943132625fc3df897c851f1c243b18183026e02fc011809700ca003c14792670b1e49740b8526786920d141a0833b0642060490b9201240e1c5417f813913ce1dcc17387370f8549964a689f913b2271c3dfc71505fe04e43b5876d0e761cc43df87c906b609e4173526389960a344e752618c8e1a8a92ec09524a7062c4f25247940e01ac4d8428f8e120d241a2834106760d941b08763030602fc0138023012e060404a8065001e2a4c926858f08be0a3c0b8850b074613b42e180a9248d493692989f8851f02fc0c18171029a025492685170d4e00e492e8003051e4906920805c851f0f1c0d7828ea4bf0f1c223525d88be0254096925b24aa111a92dc3ed00b949561bf83a50019493622f80950b86491c00184a524910a3e0118025001e004479b828f1ee9491e01c9246a49306bc0e55247825a156c02e4a938302485490092072412251e1578a928e131d8c0c180bf004e008c012809700ca003c90281770b5216ac2d6858b0b1e1644384810d021e04444a3831706f6491c4c2806b12f209343135247862e0dec12b82490c5947f600691f786fe0f624a3c181128e22744bd8993130a25fc006871500d6471c4bc897d034e0a824a3d1f70e2a27044a389f8a3ef06048fb921f24a2492a8fbc181128e47dc12492092402471c90a82a50542069435085c7001947de0a1837a928f178c23f83d90d8e191c4a34709817e01940c181770b22162c2c2856d0ec604dc0118025013206040078709098b250c4c9898b13121c542a584c502751c2604a8065017e48140c181770b5a1c2490689e4943713242138a0293cf060490b9207242a04e4197827923ed279601c805a8cc7178c23f86c70cc61aa24f1c64d0d41270e4ca806b1331251e1bf924f0d52007c1504709817e01940c181770b22162c2c2856d0ec604dc0138023004a025c04c8181001e49544e0870912f6250c4c7898b13120c1492d470980461d8c05f8065030605dc2c8800f0132025c0128027026e49544e0858b0b0a16b42b68181248e4924001800b128e1c224e0c7150e32286a4a3c0bf00ca060c0bb858f0b1616ac2d48763004e008c92882a1249a487a384c19323fa0be44a3831d1382471c4eb89d31292275419487089383252c4f189c513ce279415c832f05c9251e4e08947137e270c92dc54b027213ec91852598e7220ba924c065017e48140c181770b5a491c2c29248a4af08c4926c1c1249926ee4e089bd07be26ea92ac0bf00ca060c0bb85910b1616142b6818124aa25ec4a189931316262418281390e2a152c262c76b0eda1cec3988819104a1314295525580ca060c0bb85910b1e162c2c285ad0b5616a49028181248e4924001800b249e487c4fc925124a71c54925525183420a82927c5e3249b0ec41ec524b938e26e48e389d8a49300e409652478306064c127831106f51d8e0c180bf00ca1d8c1af81770b5203d28b8d1710e994916399886aa48704ec918c5a50eda21f44124763830603ca251c54509450d5e8fb813882df21f43d04137817e009c0118025012e02640c08065001e004407e814f026e05bc1af836706e248141ab894112ae0b2416182d112ba257c4b88719238e041c3b187270e9a032c0a585438a86157c2b2896d12d2128e2b784a2a44f0e3402f51c78646471a4edc1df034608c21abc371017e276a149c71904de1eec39887c910d20d6c14986b882df04dc0a780fd004e008c012809701320044102816f1282255c4b18185244e0d741b0836506ae052c2b285690ad625a44b2897303162564185854d247225bc23485e10c8a17d4918524188c6111c20683d7094b17843144357a44e0d740a780230022003c04c80fd026e08140b78941030a25740a585430abe15942b4856b12da25a44b2897306ae1c5c32d86ed10fe2204399873510261fec25285270801128e27c84710b4a128c91fc82510fa2042415c7371056169291dc339247625821abc54d244e0c840b781810132008c0a78137040a0d5c17d8961020e0cdc19e876312be25d4393874d019613e42bc8685247b1694411873b110e0f8291dc321067e0d1c4af897524671c548e35227829e008c0088099012e009407e8137040a05bc4a0818512ae489c18b814b0ad215ac0c5896512e625641859232a47315343009230a46f0e9401047a38e3e1c84391897312e225bc2a7830b0caa13fc2ff84a703f6204c43687a2a44f00440c08099012e009401180fd029e04dc102816f12ae25044ae9227246e0c6e18d8192a46f06140a5837b0ad215ac127896512e625641839232a46b13dc28585170a2225ac4b88969057219642a784cca467154c301923183f610143d387fd905a1ff2917c35b07c248b63e3922b9112221a914c3ed0a81489e00787130e3a1c7c390897512e625c41838657057209bc3dd87310f92) (ReplayFast.packedGroup 6 0x1df438a800d039606944f3419784d209b415c8653248e1c8428b847e82e308140878137004e008c04b8181012a003c1408007032e258c03389a502e209240c9836109130d1c19c833f2499065e1408007012a05c40cb434b92ce019c4d4419789120d941b18281000e000c102810f026e009c0118025012e0254032800f0022064c0f78f231916473c107805d1e3e3cb41fc8463081a105c2f88f270b26161420e89a108820f9c2d4858d07b21fb41a581c10e4e09dc78e877f042e065a2c9c023012e0604007821103b21e6c39687f307ce01a491d895c8b0b0c840c0920724121fbc18281390a2e1db49238731057213163e4835a8953171488e81d889130a04003809502e204dc007858486c3322464684c4850308140878137004e008c04b8181001e0a04190836112c6019c4d2834706720cfc932436185020d941b18137004e0254032800f00220d84791818b239e0df402d8063007a0fe420b838d08323c9c8a084a9083a26841f385830b0e1fb424487271e521f6c2c984411e49164e264839a895304dc007809506c2473c78f8281040a043c0138023004a025c2548211067e3c842c9822b1e39164e14491c500d2272a254c18b191602fc90389c30ec60c2419b833d13ce3c82252c37d0efa00340d181ca86c30a041b0836506c6081409b80bf012a019400780111e46473c1be81931e3e07bc107859308be12941ca9193082e01444d085a92425129609b800f1e5a17c40088f2306c2009c252821103b21e5439387db09520f24384c22b039512a620e839d1e491296032800f026e00447918511017e117c1b09213000200f43848f2706ca043c0138023069612942d384a9095a111c7948f2f08fe0e8c1e48f2b03960a7479884cb0d5a2842252c51108be0d941b180651342110425283d88697107400780111e460d841a5924905aa0f246a78f250f3a45a41ce470988be0d842c683470686111c1e492488b2704dc007820505020d840c980111e460df405f802300ca164c1ca919308c6014450d92128b27003c04b8023040a0a043848137012a473c78f8193041e3cb42f881ef1916004479180270a220e3402e8001007a3c9c3f7821106720cfc0ec87950f2e1e6c79087270e521cb43a687db10121fcc5538593078a47ec7924593826e003c645836506c6008c04b81810b86164c25b8581019603344dd8069238e27722c9c00f026e0044791837d021e008c92785930d4e147479883eb051a01a44af4aa7867e1244007813700223c8c0878023012e06042ac84a913763ca491d806908ea2a4e06389ca8fdf0d941b083210302481c904830502721db439887c906b60abc15c9215248e178c363829d03951c261a38343067a2a4a140c205021e04dc0138023012e0604032800f0e12258c4a6806702b6057403489a513d609243f783d704920c2409c876b0eda1dc439d87310e6a221c3e487a503ea073411881a10c4a271c4fc871507c20a041ad47ef991232341bd820b03251c26102810f026e009c0118025012a019400780110b0a1c2420e8c89191a3c8c90691cf00b6018c78f803d07f2105c20c8f2722820f9c3f687ef0e4e1ca43bf87b3134216a42c68587154e0dec0de8f1d15c7085c0cd4aa7991a098c1398f2108fe097413b828d0d4e3cc24d0c45f24be170a3fbc95f00ce2682384c0950b0a02fc0328c89191a3c8c90691cf06fa018c02d8f1f08c6105c1c6840d0832000450d870906f61fdc18787630462070432286268e1309240de8f1d042e1c223fbd20d00ca0dec3fb830f0ec5286e793837d0a160f1c0e88f2514363ca23fbc5c30b12495a3b1c9c32402073c384d1d900d226a22c2cc89191a064c12784c584160dea0e8c651091505c60c5805a82db05b40358069154d05b6571806716bd04861be8392821f04dc05f80270046009404b809903020194007801103061d8c0b682ad06be48140bb856d0b0a162c2c7859102420444086810f02e226044c9898b131225fc38a832903a20b1c160898f12f619fc1a4c2fb245d0a3e916835a83a3264c38a89890946261c194897d0d0a471c382897b110e0b3439d898f0d4e3dd441184fb071a16942a3898282e316ac1b9836f06be060403282c905860b4492689c102e20a3c0e8800c851f16ac2d4837d06fe0f520e8c1a3046207ac31385e1040619120b8c181241248548e39200824302fc032818306be05dc2c8858b0b0a15b40c084c5017e01940c1835f02ee16442c7858b0b0a16ac2d4920506de0ab40c082c905860b444e0817103a22294926811d0242064c4ed800c83a30b241b7835f03a2000c00581930402495a0e8c36f06be074400080090086495a0e8c2c906de0d7c096819313b6077c11881c523f905c60c09217240e482490a8305065e279c907416d8ec6060c05f802700460094032870906820d14147816d130222744bc806b130a163c0b8810d021e495400681a9004105b6147870906920d141a0833b06ca0d841908763030602fc0138023012e02640c08065001e00440b6858f02e20434087811303a227e44ec89c7249a27c438a8573028a1fdc2e1921b13ea1a041598705110e1cec3e3835b05fa0f5a90dc5130a1a27b425189ee8fef15cc38a846108ba27cc4f485470e0e221c39d87f7080a18041ebc18b132d074622f9255088e0e041fa86290bc2))) (q (q (ReplayFast.packedGroup 6 0x13b4279864f0b911ef612487210bc611fc2b683610d8e191c1a3833f0d51146e03380bf0302065c4cf851b09ee142c28b8511135a26c44d582b90cb213342a689a70a8701640c9451b88be019c44f815d02b606042a189b10e320ae43f989ad018e1fdc3de851b0e3e26cc40ac30723d9146e0c2851b0b851ef62af8565135e128c4d5451b85721c642c689b50cfe0d244d187bd049e146c4ca434985721c641a447f386c21d3e38e87230c51150e22f8067113e05740ad81850302019439085e308fe0d8436383db0ca626b433e80c70daa1fdc4d78697136a1c5425189ab0cd61fcc4d9442d8022003c04c80970046009c087812b01e602fc0c0895d0a860844124923b24a2257c216856d12e110b60958185021e008c04b8181001e1c6415c91c7085a258403983130e7e0dec394871f0e9e25cc06583070cae13ec149442d85721c640c291c712c20c4c1bd871d0e3e25d44b9832f0d020c1c147842c8adb0614390831b06f5150e4ae8185017e0604032819723b2150c27b85b10a16145c288923512d625c44b489730e320ae432c84a3063e13344b6814b0a9a045c08d826912c9150e4ae922308be226c0c2836112d6150c40a89710e3215b240ac45f0bc611fc1ed86c70ca619f434b86d512ea25b438a85730666128c4b4866b12e61fce18385490e0b1c143768887111221e22a1c89b06c225ac4ae895f0fe625c438c91c712c2150c3bec31308be06140a58115023249541ec877d07a91fce22f85e307b20e94924824f0325161602c89648adb15b42a185c28adb0ae438c856d0b1a25d433f83330b0a1ef41a489608f7b0614189833706f5161619982b90e32093c4ac851b860648ba1b0c45f030a161c1d185c307aa15941abc569072903ce0c280f285a70cfc92841d183a21502095c10f026e009c0118025012e0604007812b055a0d5c28d8981152e290416582d302b62c541b08b288a370ab416482cf05a226e44b1894d0a3627d21abc12b06de0d7c156810f026e02fc0118025012e0604032800f0b0a1ef44ab894300ce056c0348979130a1fbc1ab82ff060a0c244bf897b12ee0b0416681df12fa08c40638625131206b42858587074613cc000800324d11fbe38a862513251ef61b8879d817e47a22c2c12b055a043c09b8023012e003c16482c3059e0b442c2809500ca473c3b1c36f06be1d360df82308b0b06043fb858500ce0cac4a0895d06c225c22c2c95b128a267c4d8851b82b60d86182871906ad04e6035806912b504ae0878137017e009c011802501320604007812b0272260454b8a411002057427b85150a362c9459485510e32490a09cc12b021e04dc05f8023004a025c0c0809500ca20544ab806702b60574034813912f104ee19c837a8273004400780bf102a255c4a189850276227409c897b13ca0c5413a82058c92172209cc943001e0c1409c876b0e76221c1028339067e25fc4a3897c840b2794123803900ba26144a1800f06c225fc4a3897d0c461894152898d132619f438d8704827702fc6448c8d1e46322c0c8818f0daa091c18a898b06f6152c1a3833f0276264c4be876b018e1cec4c488870a16161c1d184f30cfa1c120b8c38d07a904ae08780bf004e008c04b8181012a019410281710256258c0338069134a27ac007803913ca017422e858524a612222c2c94d114a003c0c5858524a226e44ec8947138d1cb619c89da8e4f160c2e142818a2212ca0cbc281069504ae0cb925d02e104a6095800702511b561be845f0b0609b44d085c307da14441ca46458b02170a2c9c72308d21912252c24909490bbe2d685af06f5065e0b88205021e008c04b8181012a01940078197000e064c12782ef0e4e0ce419f812b0b2601a436a805d0e13160c22f836506c6156c1f685c3088e0f34384472785de08140b881970326002c003810f017e4944011809703020254032800f00ba118c2c2812b0a3a164c03486d507da0fe4127820f04161c9c1bd8ca722b232ba393ccad22b2329236ac94f137a27744a389ca8b2725044af8961128e25722c2c24f03be0d84118841d041e07042e486d30c4e0cf6391864485df019404a80bf021e05c410281970006001c00581930046009c140834b0b0a0d941b1845f00ba0bbc09585830ab60fb44d0870f0c52184420d42ef812a065c003805d00ca02fc0878171040a000c0058011001e064c011802705020d2c2c2824f03de0b541778337067a1fdc2c9840d1eb20a240d78f368b2701741fc800f00221b5492081af0396164c1e48bf11ed51b5600785872492178c0e086a70b262fc47c5828d1eb9164e79982891e8d161622f824f00ba0d84095855b0b060fb4223845f049e083c2e4841b0c9a0f24152924886c30fe40f7800f00220b5418891cf227e2fc41b0837b194e103464f4361993a1034652428180d601a48ec4197840a05c408781370046025c007819705020ce401c8124850300e404a8065024e049419e828108be49542c1925b088d0a062c28715242d065e1028171021e04dc05f8023012e01940078011032e00e4124812503260c442528c9f193a0dea0cbc039032d09b62ac855b0729065e093812503260194127809500ba09a4107819684d3118c92a858307da111a0cbc55b08c602fc0c08065240e482418281390ede1ccc3de81970a7e1b5420d921706fa) (ReplayFast.packedGroup 6 0x31c251897d13160cfc3d1837b048e074408d800d0627069c91b41d183a20fbc1f6805e855f0c5c22f81850aca14442e185871312031c4be833f06f6091c0c74197817e25ec0cb87130e3e1c845959221131d065e4bd8981030a02fc3f78197130e09a427b850b0a2e26244c780c7057219644be84cd067e153c4c8831f06f608741504269930e117c44e82f904d2262c2518988832f2604288819684d3117c0c285870746170c1ab83d4832f260422f81850aca170c2c38989018e25f419f831b06f6091c0c6413b8072017a09bc12b030a043c09b80bf004e008c04b809903020254032800f002203cc09d88a512c6019c0ad815d00d226944f58249032e0c5c157837b04d20d1c19f84f70b6227e44e380c713de142428689ed13ea1a044cf89f10f460c4c08d800d00430ea40d18020862716c418b82d3830a052a157c72313e61c7c4fb8c8d193e062c01c899700be17fc20c8cae84d30c5c124818506f60d1c19c833f13f227644e380c713de161c13489f50d020abc4f684ff133e27c416982f8855f0c5c0c285650b86052c22e803924cd09a64ec8185114a09a44f682af028a170c169c46108ba27cc4f483d705fa48e2157c3931e4509a618b866f04e9065e1248185137212240cb837b0e261c7c39089f7244227d20cbc313063e27dc38b82d3249504ee008800f0132025c0118027021e04ac0798185026e02fc0c0809500ca04ec18b826902b6057403482af09ee16a42d885bb0a16145c2888197049222841bd8347067e1a9c322842d1152273c50a921d133e283c3d18709064110b61a3833f0d4e270412480bf018e198c45189d713a61e8c384867f06430c8408d9266832f019c05f818100ca065c44f89ad136226ac06387190fee128c4d787a3128d0abe034815d02b602fc0c08095055e146c389871f0e4210b43828943140e282450084a589fe1292382c0bf05a61c8438e86a70e0a273c50a921d19691c16390871d018e275c4a689d28c8b27340638a0c885b32342168c9e8a37092418b8185017e0dec1a38339067e146c4e086451286282c4e58a070d021ef450084ff133e28142af85810b86118c4ad89fa8c8b0c5c0c2824906f60d1c05f8339067e146c4e088a108be0be43228663139e284450a8a0d141e13fc90e899e8cc7031c4e684a313a1191618b81850aca052c01c8815025d146e2f1847f0cde198c36386530cda250c33e8a091416277450087170e090abe0ae8067017e060404a8065032e227c3f989ad018e1fdc4a289ab09f20abc389871f0e4226cc4d884a58caa153c2d2923f094d0abe22f82f9135e128c38b8719136626c4336847e84d30c5c0c28181012a019444d826904920b4c4af82af0b5216c42dd850b0a2e14441bd896b12e225a41a387190d06128c353896d0f4625dc190c1d1205e00f425242af91360b4c4af832112ce250c4b582af12e21a0c28d895f12d625c4341871908be092418b818506f60be41a3896d0d4e128c393896886430b4c4af83210e261c7438f872112ea25cc4b8857b065e0acc34083e1110e1cec3e3835b0616253a190c2d312be092418b818506f60c841a3833912ea25842bd87ff132a25c434087bd12d213fc4b2899f12da157c322499f8e2a151491e47bd862e06142b28727029600e43de92690b0204ba3dec03908fa1ef24cac7150bc611fc33786c70ca619b44b4867d12e61c16180854f0e091ffe18b818504920dec1a389750e2a0c84169895f12d61a1433189710d4e13ec3938969094625b42af87a312ca1ffc4bbc11b094a3dd24b2c57b0e2a118c4b2895b8a9a48f2393c317030a15940a58f75085b00e43934269830202540328197085a16a42d8850b0a2e14444b5897112d21c64251826912d9251e4a3811b07de0742134c7a3113609a23d1c3170adb061408b814a84d315b408d826924cd15b60e8803d07da499a216c45f11361fcc4b5842d0ada25c438c894512d2128c4b682f90f46253e0c58958928b0c5c0c28565029600e44a28947a4aa00340d28020928b00e440ac0a90f7b12c4393c18b244d15b622f872108fe19bc17c866d12d225b44b98717094510b644d87f312d6257c15789710d0610b428dc71d0d4e32d2216c95f11361fcc4b582af12e21a0c38c845f062e061417c896d094625a42b285c30296062c2c6803900be1a9c1c68f7485f3061439342af88be061439085e308fe198c33783db0b1a0e542b485c2827700440078099012e008c013810f025603cc05f818100ca10b40ad815d00d2146c2b684f70b76142c28b85110f7a22841698249030a20544e78a11141a0abc38c8659238e0a4c4ef82f9027520561248185018e274c4e687190572205432c84a306f613344e8854d0e122722450c0bf14060b4c54947bd817e25122b6c249017e22842b687bd12860b4c4a349438b0e0e8c4a1838309d9251e0c28947139e284438c91c713be0c4c19c837b0e3a1a9c50a86811969251e06389d3102a251c38e89d70d4e253633f8cb4928f06141bd83470672275c4e2867f06911c9e2af8726902b0ae438c82f9063e0d6c4ea87c90cae1cc43dd826e8f7b117c2f191f70f7915b6124818505a6272c15789470ada281c38c91c713ba0c4c1bd871f102a28224a3c3470672282c91989dc914302fc45089bd128625164df80c705a626da4a1c5870746)) (q (ReplayFast.packedGroup 6 0x368a28dc71d0e422e8c38f8ba50b7616d43298655172a13fe1c684b4812f1c743918b9f0e3e2e942df85bb0b6a17fc28d8b4500ae249404b83db00b2172c52e84ff172a16c4384831a8b631c74390876117450c6e38f871d174a0c342ab8723173e116c12281810e422e8c3898379063513fe38f871d174a0c342ab8723173e116c12281810e422e8c38983790caa13fc18dc6bd10d221ac39887330eda1d14413813f013a169407e815700ca009456640978e3a1c8c5cf871f174a17fc5a2851b0e422e8c38985bb06f20dcc1c2838d172a195427f854f012e172c35e88690e62204425380fb13ae02c42d840978e3e1c745d2838d172a153c3908ba309fe19543918b9f0bfe2d1402b892508b6060446187130b7e16ec1bc837706e60f640e5801f031606bc5b5867b060e08b4640805100b2003452e831b01763464012809702ae2b32331c3d70e3a1c845d18723173e1c7c5d285bf0b76198c2e585cf163a31441ed85ff0bfa2d145c7818b071a2dac33d865718a91c1605f871f0e3a2e9438985ad06f20d942ab830d0b4a04fc1ad815f01fa05cc56646638e3a1c845d18723173e1c7c5d287270bfe17f45a28b8f0a361cb4382805700b2249452e8181048a155c18683ef0e861cc43b6813f0cc61d86283832113ad146e38e8721174616ec1bc83730a351d36028800c8e5b1c743908ba3172a1c7c5d286550e462e7c39385ff168a313c62a867b0e53062c2f343ef80ae24940c083ee8e4f0f5c62847098ca612d2382c3d70e3a1c8c5cf871f174a0e345c785fd18a1198e07e871d0e422e8c3918b9f0e3e2e9438985bb0b6a0de41b684b50296194c52e86bd0b0a21ac2ff85fd0e662d145c7874500ae249412283ef88b602821ebc71d0e422e8c391871f0b7616d430a83ef07ae13fc2818b9517160e342584645848a116c31e458d860e1bc21ebc3ef0e461c7c30a86170e3a16341eb85b180b229721ebc3d70bea1c743908ba30e3e2e9438985bb06f20dcc2c2851b857e146a2c6c71d0e422e8c38f8ba50b7616d432986552331161618685570d7a1bc4434854d90fa21ea2a1c057124a00bc28dc0fb13ad13de02b8924899b20843eb44a58bca378a251c6570913062c5b543d787ae0fbe38e88c323450f5e391871f07ae185c30a84190e3a1c8c5cf87211746173c58e818b07dd10b639c876087df1c743908ba30e3e2e945b586571bb616ec2da84af1b4e2e5424e8cb087af1c8c38f861707de16ec2da84b10e3a1c845d18723173e173c58e871f07ad0fbe391871f0c2a185c38e8b9f0e422e8c2e68b8b0b9e2c741c683d7831619ea1d8ccb50d5a32aa1b0cb930afa2b321abc2db10d10d262e287d510ea20c2190c5bb06f20dcc07d431b8e3a16ec1bc837306da029413a80f719622dac05789d6862700fc09743038e461c7c30a42afa2ee067a156c78722d20e7a149c37706ca007c00c823084d30a2440641d186ee0d9400d80150461065e00e80f282e307643cb8729106a05c20c6c0a9007e00320b8c5f30b8904de0f784a882571c742c685c2821f177c36440f581ea0c0417e8a4881eb29141858a6e81e70dfc1d8409988c605c204bd2310281009e38e8628804b0d942d681748043009c0118025012e02640c08065001e0044087812b01e60ab41b980f50042255c4c0806702b605740348979130a1fbc09b898704d213dc28585171312263c063897d058225ec32c84cd0a9a260c02c818c826f117c44e8373030a02fc2b285110b8616342c389931312031c4be82c70582263c4bd867f069225fc18982f90605008607a82ad017e060403282c905860b4409b81d102b605740348197114a271c4f589b913ea031c38c89ef2496008417c830313da13fc32c8293060e27dc2b582ae8607159415742f98232045400642af86ce0b4a0cbc2d105860b2415680bf032e0be4157831b0c8a273c4df8a1109fe1964149830313361d8c17d81df13bd0c6e2858942855f0b4416182c906de0d7c15689bd1396281c500871909fe19648e3829313ba0c0c157899885f312dc0638645136e274c27f8659099a15342a189c8832f0b4416182c906de0d9c05f851105f20c6c4a188a9139e26fc5088719238e065c4ef431b85a20b0c164836f06ce229c4de89cb140e1c648e3819713b90be6288856505a20b0c164837306de0d9c0c280c71396228c4db89d308be170c2c689d70cfe0d240cb89c483a3019416882c305920dbc1af82ad030225744af89710e32471c8f081d112d213fc32c829306062564157c1df0e99074644d806505920dbc1b381978aca06140a58119022a00343968192826f0b0c07a81390fee0d2c09b8067018e269444f89ad0a161fca09bc0f502720d2c16187f705a20b241b982ad017e06044b1895d12e21c648e391e1026e25a427f865905260c0c4ac81970a1625ac266854d0b09065e22f889b06c20be44b584a312d904de09c834b00ca1594288877c81eb061405f82cf058a065c09b8b17018e2c9c28780f4832f0b3c0c280bf23d504de0c2879c81e704ac08780bf004e008c01280970132060404a8065001e004409b80f312ae2604033815b02ba01a44bc8985032e0744389871f0e422cac4c782af094a261a157c723131a327c1c6818f1306083c2fe8cae83a30c5c44e8185017e1fbc157898704d216a42d8850b1312) (q (ReplayFast.packedGroup 6 0x19ee6c38d4706e60d9467082a10cf51fde391871d0fee173440847f78e461c743fb8bd487af173c1eb48c3913e208a454c5a5114f1d6c4368826914b1cd43a348a38e72207a450c77502c9227e4448774913b03c4331814091371ec442fc87710bd21be390871f0e3a191c35086a30cea12dc13b826310a711d48b9825c902b1c8438e8814906b1c8438e86a2906300e4012481589d21a823eac543077a1f523ebcdbb1bb2131c6f6479f8e461c7c38e879f0fae304a408c5d316791ffe6d483fd1ba91fde2e78b2c8fe71c7c38e8721182a1c8c60985bf0b760f6c5ec85cd0062313a3f7c68318051f9e390871f0e3a30543418c068faf18045ad479f8e461c743cf47d5877236e22f6c7230e4217b438e8c1114322cf45ea85d3006a313a3ddcd8b22c2352a3cfc5fd0c062d623cec24508b618ea3cbc65722cd1e4635e87bb10fa21a233dc28900f519a639c874a87af00bc627405380a61c8439185e707ad129689485c487af1c8438e8be70e462f940298b2f0b9e12941eb866911a21722252d19107af0644029c71d11a21c845f3871f17d21c8c5f2871300a62f1422b85cd07ae2d340c58b730722195c25285858e421c7c2dd85b50cea19ec32584b087af08fc2ff83d680a71c743908be70e3e2fa41b9836d00a6194c32b827516e50c0e00a80a2822716fc1bc837700c6018401b80a280a71c8438e8be70e3e2fa42df85bb06f20ddc1b981131262028c01b805314f201842ab830d03162dcc15c826b015e1612135c17d23e9014e2df837706f2028c03283030e3a1c7c5f4872317ca1c4c2dd85b506e60db40298b4d047e17fc1858c1d18a207ec3cf87a50e761cd43ba888101f632bc0a586f113fe03a407e859519be05840b48aee822716d41bc836d012a044c0c5806300be00e40a541138e3a16ec1bc837316e61614390871d17ce0ae438f8be9060e1c8c5f282450302025446887130b6a0de41b9836d06ca141c3c880af14f2052c01c805f04021e5c39887bb10f609ac089835b0f961ccc43586bd0d72172c33e878705f200345d580a504b60a9403d41138e3a1c7c5f487130f3a2bbc0898be30f7b1524376479d8e3a23441b98365064e0cc41968bab16c201ec17c81a303a20a823cbc7210e3a2f9c15c871f17d20c1c3918be5048a060446887130f9221a41ad86bd0b961e1c17c800d175604341938aee8f231c8438e8be70a0e0ae438f8be9060e1c8c5f2845b048a060438985ad06f20d9413787bb0e621d0c3ac87c9013a03b41ad8065017e056c0bb8aee8f0f16fc2dd837706e648423bec01f03951d8e39187210bcd1d8639187210382179a393c8310b8919a63258dd70e3a23446558669072a2f6c24e8da08e0b171488d83e68cc71db443e87588b631cd4429458581f627fa2a1cc4518820edc627451b8d7a0f0c43784f790aa1f9a251c20f0c2d122605b80b114a90fbe00b800c8637128c1e1407b8e3a1c8c5cf807b1716115c3908ba30b9a1c7c5d2831b168a17fc389823f07af18f442787310f420c2c0fd431b8e3a1c8c5cf8721174601ec5c585cd07ae1c7c5d2831b0cae2dac1f78b8f0bfa378439187210911128e1c284b487df1c743908ba30642275c15f817f00f62e2c2818723173e115c251805900ae2974492824507de1d0c3a287470e621ccc39a876d0eb61f34414870501dd0d860dd87390f210c6e38e832113ae0d843918b9f07ae1c7c5d28de90bfa2e3c18d84a38e3a0c844eb807b171600c427b43618e461c8403d85e506c112260c585ec86371c743918b9f0e422e8c03d8b8b0b9a140c22b8713057e1af44358733063605fc3a28a5d00a6249412280a086371c743918b9f0e422e8c03d8b8b0b9a140c38f8ba50e26161418d85fd124a015c5c743618ca61c743918b9f0e422e8c03d8b8b0b9a140c1eb871f174a37842ff85fd168a2e3c02b8059124a297418d82bd0572122458e40978e461c842f2407b87ae1c743908ba30e462e7c38f8ba51186025c5c785fd00f62e5432a8de9072a368c339864b1bb21274657407b8b7e16ec03d83d90b96150c1c2871d0e462e7c04b8b8f08a61c7c5d285fd0aa61c845d18713080a1fe43fd87310e6a213c440863d06aa08fc12186f1168a128c58e407b8a860e141eb871d0e462e7c38f8ba5012e2e3c2fe8c1d08a6154c3908ba30e260ddc1b983c90a3637842e78b1d039606bc20285b10ff21cc4412884f0b4a01ec49282450c7101ee38e85bf06f20ddc051807f00f60d822a1c6630b7616fc1ea851b0e3a1c8c5cf871f174a025c5c785fd07ae16d41bc8373195e03ec25889d701d2337c05384e101c5146e38e8723173e1c7c5d28097171e17f41eb85ad06f20ddc1b9836d06ca006400e83a702ee47e466f8b9b159a030c4eb40978e461c842df85bb012e146c1c685e707b5146e38e8723173e025c58e86630e3e2e942dd837906e6146c2ff85431689146e38f871d174a1c845d18b950caa1c8c5cf8097163a173c1eb8de10e4e37a204bc66307ae1c7446185bf0b7616d41bc837706e60db404b851b0b960f6c1ec81cb071a007c5ca8caf01f6275c05880e914ba337c396c04f02961c26052800c8a37025c1eb851b1bd2378438487278cc60f5c38e87210e3e16ec2d686730c8e192c6f68dd90022368c1e48dbb09d6131c5cd470987ae025c331838d0022) (ReplayFast.packedGroup 6 0x30442dd85b506e60db413a84b303f1034e03d81b501021c7439188d301a600320dcca8b0aae02bc3ea866301d9048e3e5835a81a71c743908723182216ec2d6837906ca048c3418c0301a613bc0548172836b0de401b883082471c743918321143216ec2d68123014a02a467284ef09fd048e2d6837906ca048c0b9410d8b6a0de41b6810d0295048e38e87210e4630441908a19057e141c38f8c130e2616d41bc836d0246052c3298a8b02231ae42ab830d10d21cc40dc409b81021c8c38e88d30e42304404d8111001a02940da8b0f01a2034c03d8c030d4e1a0c0f18d4a836b1c7c38e872318260db404d808111a6044400680a50b6a0de40a58a8b061a0c8450c81230ca602fc3908c11057e141c0bf871306ee0dcc1b284890e621d643e4886901de1af435c85cb0cfa072c1518b3d00f606d440844898e3e1c743918c1306da026c04088d30222003405285b506f2052c545830d0aae0c8450c81230ca61c4c0dcc87b0dd90446391871f0e3a0de41bb8365007600dc01c81b9046200945b18b0f00ce24f4025804900a618743cf8d6702223512091c71f0e3a1c8c6098721182216ec2da837906e60db405380a504ea12cc0a58b7b17f2122432b8cb08137020438e872306422864469837306da026c09181b9001a1cd413a87230e421c7c38e85bb0b5a0dcc1b285fb054219cc03d80c5180611f441a84ee8e6b1c8c390871f0e3a2dec39a871f0e3a1c8c60987211822195c33d47358cea17ee391871d0b7616b41b983650c8e192c15484ef12b113fe0628c0283f32fe43cb8b7a837300dc01c81e318cd048e04d871d0e460c8450c85ad06f20dcc1b2806502ee13fc587409b8e3a1c8c1908a190e42304404d87470e9e08440918c5f0c4e107421c8cd50e6a08040dc87a110fa253a0dcc1cd0e461c7438f8c1304022d6418581f503f208f42fd879f0e7a01c2091c08101361d1c01d8cc10e461c744698721040200340f587350bca45f41e481b903c610ec09183f6929f21a44a74735985a3304391871d06ee0dcc66e81cb0e69253e15f85070e260dcc1b685cb0d7a064c3298274914311143164747998233140888c5f0e6f1c7439184450c4d1cd60d98b3c8373335466f85bf0b6a333420d83fd00a50446391871d06ee0d94032821704622d8a04dc3210e9e08446608cd10e461c744ae8def083a189a040c71d0e460204041807700f218b2041c5bf06f20ddc051408183721c8c1bb83730102025c0e581a3004d02060dc81110e3a1c8c49e872118220c8450c82bf0a0e05fc38f8c130e2616d41bc836d0f0e172c4a78065002a005c0418bed089e1cdc5b18081161e15f404d8351047a2d640c58b7b0cae02bc35e8a8b10ce052c39d80fd1141026e38e87210e4630441908a19057e141c0bf871306e60d9404e87450e6a1ccc196809a8e6f1c74390872318220c8450c82bf0a0e05fc389837306ca08dc04e87450e6a1ccc195809b90d601ec35d867d0551020e4a7806503721e1c2e5871d0e460c8450c893d0e6e04443908c11057e141c0bf871f18261c4c2dd8083010a2c3c5b18331046e1cd404e809b0b321154074805302ce02643ba8bf90e76195443386bc8e6b1c74390872318220afc283817f0e3e304c38987450e8e1ccc39a886b0f9a1af41ad865706162dec0c58b58929f1c743918321143224f40dc87370b7616fc1ea80010b5a0ddc1b291a1088e009c20681a30462080402f47918aa6169239bc00300021c8c38e87210b5a0de41bb837306ca007400c801f02ee072c58789570bca300c92a80c317da01a462f41b98e3a1c8c49e800300020c8450c817f167a00bc12085ed03721ccc3a280a10136113c0328bed24aa253a0dcc241005e1c74390872318220afc283817f0e2616fc2dd875b0f1621ac07780bf0e6e0f642e581b90d76065433e895a8e6f000c00087230e3a16b41bc836524aa00645f68c2502ee01a458744ff81820a8403d41118e3a1c8c49e84ff0222113c22c8bed17aa1c8c38e8001000649544a780850c5113fe38e87230642286411e8b590f2230a2088c71d0e4624f4000872118220c8450c82bf0a0e1c7c60985bb0b6a258c018802f17aa2cf43c385cb0f222d6402f805b0222194c32a84ff17f104461b685b506f2052c38f871d0e46304c185872118220c8450c82bf0a0e05fc38986bd10d221ac39b8c9b0e621ccc58787a10f9604440fa835b05ba2eea3c8c71d0e4600bc59e803117aa1e1c2e5872118220afc283871f18261c4c4b2818b16f6195c3c8826e92cb1c7c38e872318260c1c0c58b7a92c705fc07880a112bf1d6c43687448e6f05fc43588710e661cdc3a287cb0ebe02741ad815b01d925762df85bb06ee0dcc0e583d90bd9256e391871d0b7616b41b9836509e60aa44accc03018a01ea4abc7230e3a16fc1bc837707520e9c5f680a317aa24f401880691849253e38e87230b7e0ddc1bc80a3127a16ec2d6844f08b211545f68bd500a6111c20683d4929b1c7c38e872318260c342ab817d0e26253409f87730e6e220c376494d8e3a1c8c1b6836501fe0bdc5dd494786f20dcc2dd80f6928b1c7c39185bf0b6a014401e86170835250e15f86b901e224c64388925905a1d7a1f7c04107dd2346391871d045a18a2408c32d06b51f5618681408b1b195c2c645438faa150c6c983bb1b41))))) (q (q (q (ReplayFast.packedGroup 6 0x1c4c1bc85b50b5a0db439e814b151e15542d2840107ba150460685210a4a341a268c71f0e3a235438986530092172c1bc83730b7603ec50e8721182a08fc05f87310b6a0db45fe839501621cb4547423f86061c7c38e8721182a194c1bc83730b7603ec50e82bf0092172c38985070d7a21ac43688510e760f243b184d107462fbc040844d0b0a01242e5871f0e3a1c4c0c58b5b047e18ea268c71d0e3e0de41b985bb01f6287439084d08e770c0c38f871d06f20dcc2dd80fb143a16fc1ea82330e751dce390871d0d411cee2dd85ad09da1c8438e84d186ae0f5e32386a086af1c7c38e837306ca0d5a181c72100921c8c2f240498e3e1c743908c1511aa02041bc85bb0b6a0dcc1b68049029600e418180fb143a0f5c5ec85cd1956313c074870919b90f5e38f871d0e4230541bc83730b7603ec50e8507057e0c0c1b685b50092052c01c865311aa020438985bf07b60f641c28233001a043408b80a51626303439d867d0c8e1ae433986a110d20e341d1887d17d22fbc3fc84530a8e1342181c71d0e3e0c8450e8721182a02041bc85bf0b760ddc1818bd90f0e0f645a0801907ae115e051893e82270f5c5a040498e3a1c7c0248321143a00041bc85bf0b760ddc089830317b20f643ba801901460172181c71d0e3e0c8450e8113070a1c8460a82bf0ca6020438983790b7e0ddc2e68457195600c4074893f06063372089c71f0e3a0de42df85bb06ee0f6c3f98bd9127e150c00c80a280931c7438f8721182a235404083790b7e16ec1bb8373009203ec1ed8a1d17b21fcc2e6893f1956044c62780a301d200dc8cf8cdc82271c7c38e85bb0b6a12c43ad8bfc80931c7438f877316fe08cc0248bd901021c7c38e8721182a17346eb8cab11aa0de42df85bb0b6a16b41bb837301f6313c50e8035006203a45a0893f19ba062c0518113225a10340528dcb0a82343c2938c0c809308cc1c2871d0e3e1dcc5bf8a8f02fa194c3908c1511aa020438983790b7616d42d6837301f6287415f85070eea2fa408984530aaa062c5a085cf07ae32ac6278dd70d7a24fc074886910d6012466e887d10da00343fc8827014a10042d28d0f07ba148c2a08c0c8eeb1c8438f851b871a46ca22bc4570b9a140c28d47738e421c7c131876d8c9219d21abc2a506ad1d6e6558da1093a375a1abc35717491d6639187210b7e16b422383a50bc91cee38f871d0e4230542dd85ad06e60d9427782a5180e01ec34180c719c91b762ab87d50dba1bc239cc4e101bd0d5e38f871d0fce0d5c60347338c8e21bc24886728e6305fc15f850701da24c435e46dd910617ee41687728763191c2e44357818a33920dcc1b9151229c40828a3c837306e4570810117710be638f871d0c921b7210cc2110c5907e639c877a83eb086431e41b9820603fc58440d380d231f204dc69d0b91020638f871d0e46304c3908c11064228640bf8507057e026c5bd81f5037207d438e872301a62c3c0408321143205fc46985b506f20db40a580fd00720be40fc800d177621e408b83270e7630243ba857502c507e638f871d0e46304c3908c1101362dec32b83070102234c3898039001a045c3de8c0883eb1c7c38e872318261c84608809b16f6195c0698b0f01020c8450c82bf0a0e234c389837306ca02fc06180c1180601ec152867d0d3a1ae443487310eda0c2c54581f500720034054867503f10c2e0bf8557015e1f520fac5b506f20db40a541b7876232c204dc7230e4207d42f3837306da09d4040809b0e461c740fa85bf061616ec1ec81ab035a17ec59e80d3161e1c84608832114320afc283817f0e3e304c389837306ca194c0db82a50cfa191c35086b90ce60e8c435838d17da1ccc029857d0892209c3c841b781360654040871d0e421c8c608832114320afc283817f11a602fc1ab893d005e090407781b70eba21543c643578b7e0de41bb80a306ae44b43a3c0d501e517ee0fa830b0b7e16ec1ed45ed82fe2272185c3210bd907d638e872301a62c3c04d8081064228642df85b506f20ddc1b9836d04ea1d840c5865316b217ec0fa807b018206bc11987470616037400380a502962a2c02d80a3044625323a3c7210e3a4982185c71d0e421c8c60885bb0b5a339427787ee84671c8438f84ab0c9619ca0fac71f0e3a1c8c609830b01a62c3c04d80810e4230441908a19057e141c0bf88d30e260dcc1b6836503422d8c198823306b61f243e587310e661e8443581f50d7207340e7867d17760a9417b873d814a1cd601c800c8bf71c7c38e872318262d6418580d3161e026c040872118220c8450c82bf0a0e05fc46987130b7e16ec1b9836507b62f542a183ad075e17ec0d08b63066208cc1ad87c90f961cc439987a110d607ec35c879f0cfa014c15289450cc7035400645fb8e3e1c743918c130616034c587809b01021c84608832114320afc283817f0e2601ec0d780c1065a0d5c49e823d006213fe1ad80ef0f961226436875a86af16fc1bc837700fe028a069c1b501021c8c38e88d306e60d940698357054a03440064357836a020438e872311a6003438e872306ca16b41bc80d301360a7c0b980fd0cfa1c84608832114320afc283817f0e3e304c389810d01522a2c0fc8557061a194c09f83570d71034e38e87230642286439080d30d46191c32781f98e3e1c743918c130e42) (ReplayFast.packedGroup 6 0x1ef466087bb051a349a3afc7230e421c7c3af47f79bbe132467247f38fc20e823f7cb37234e2f2a3cbc7210e3a02043fb87970ba22f5a3f4cc35001e47ba3f3c0a502d2039a3eac479083a46a23e4c27722a91e8639187210f4246745c385cf17111ef63dd828b052a33223d0c7230e422c6458d85cd162d1e7e8bb819c8f3b2ccc59a85cd16451e5e390871d0fee2cfa3c8c28922a91e36267828d17211e1e00a816901251dfe20e83ea8ef745b40cf47758b9a2ce23b9c83b0b891d8e25b83a08ebf303c59d85d317a51d5e6a28ded051636123a5c5f30e091d2610b84a88e7717cc0b847318b8a20cc43b877f235d1cb6034806b15511aee2e29129073919ee0b6892a8ccb1c543ab8889110e1c1a327c17d01620aec078463b806208f44b1461d8cca1722268d11903ad11b6236825901451206231855b0b85115e38d863a889b1c7c166866d0d89112618686ee86af142c2c3845f0b850c8600a8088860705ec224806d055b16944618166829705f417f81030279045e0b1852b11461dea04bc17d06120502024c2bf0a0e169445380ec804f01241b9836d0e3a1c7c2dd80970b6a12d45fe8721182a045c38e871f06f20dcc2dd80fb143a012404b85b5096a2ff401388d506da315465880b101d22a3c670814b01f3005439e40f78c9a1b6a04bc027006e009c024871f0e3a23541bc85bb06e60db404b800d002e005407c8a1d04ea19ec07b8b7f04ce33240748c3c836f33440748c4482270ab40ce40f78e3a1c7c1bc8373004e00542dd80f9143a005c07b83210b961c8460a85ad06ca0a845d28113018a301c27684e309e5044e28382bf02fe1c4c0768cc919821d7c145882d10e21aea04bc09700921c7c38e8721182a0de42dd837306da32c407d8a1d022606da04bc0030e3e1c741bc85bb06e6025c07d8a1d02262ff405884d1151d044e02485bb0b6a12cc240847d014e1dcc1ab4097812e03de22b80f70e3e1c743908c15010216fc2dd85cd07b22f6207bc02700321c7c38e88d5225a012438f871d06f216ec2da837306da0c0c05280a901ee044c13a84b3089a2872181c0490e3e1c741bc85bb0b6a0dcc1b680fb0226052c13a83031439115e0248de30e3e1c741b9836d195609d46c1826716fd0c86391872122f1020e01d800c804f1c7c38e83790b7e0ddc0138456809b09d40c94027809a012438f871d0e4230542dd85b506e60db40418bd9004e32c408983c9096a06de5fe81178cb2045a089c04919621c7c38e8721182a16ec2da837306da06dc13a8b7f0cb22ff425980958c9e44ca013c71f0e3a020c5ec837906e616ec07d8a1d012a013401380490e42305404085b509a22a3c0588bfd096a0f24190811281071c7438f837906e616ec07d8a1d00921c8460a80810062161462a80831851045e13a8b7e809b009c38f871d11aa0de42d68365009a045c58940d3881a00f402e404d8e3e1c740268a8f0b7e0ddc1bc80a3127e1c8460a80810b760dcc07d8a1d01a60e142c28bd907b218740178b410642316c651806700d237bc3b08c908c3b1c7438f85bf06ee0de4051893f009a2a3c06985bb01021c8460a837301f628741c2858517b20f643918c290642179a2c2c50708b609140c085cd006202841e1874b0fa61fa2069c71d0e3e0de41b985bb01f6287402485bf0b6a0f5425a8bd917fa00c40588c28809b009c38f871d11aa034c2c28b13009a00322c2c0270e3e1c7446a83790b5a0d9408bc1770e7a05d2069c71f0e3a16145ec85bf06ee0de4051893f004e012438f871d11aa0de42dd85b50b5a0dcc1b680fb0296287439e80a9022e00c425984ed181a312c5fe8471180d013638e871f0b7e0ddc1bc80a3127e020439185ad007a0134027844716b618745f48bef0c02034a2c2c0270b7616fc268871d0e3e0ddc1bc80a3127e23542da85ad06e60db41b280fb1852052c50e802f0e7a2d040bb8c870e9e2c4c060925117491346024871f0e3a23541bc85bb0b6a0dcc1b680fb0296287401c800d01520a0413a844d97fa02dc5bf440181521cd2190c71f0e3a2a3c05880af17fa2dfc1c6818b00c50c0e54780af16fd06d615e81ba8107012438f871d0b7616d41c284a1096a2ff2013c0810e3e1c743908c15004e2f642e683790b7e16ec1bb8373014624fc041801d01f228740188097189d020e040871f0e3a1c8460a802717b217342df85ad036a31e46dc80831b96111c2138bee836b009c04b40838e3a1c7c0138bd911aa150c2068390804f1c8c2df85ad23420e94223802700f3020c39187210b7e16ec1bb836507b20f542f381a304620004100840d00bd01de416874880931c7c38e8721182a020438986530092172c1908a1d057e141c35e886b10da214403b80830f3a24fa03bc71f0e3a1c8460a8653036a0c8450e82bf0092172c38985070d7a21ac43688510e8a05fc0408065047e24fc03b807916ca2fbc11c844d0c7508fe122845b013906d602485cb0ca61c7c38e8721182a1c4c1bc85bf0b760dcc07d8a1d060608fc05f873108020f5438e871f143a23541bc85bb0b6a0db439e814b151e02c45fe84b1014e138400681b501bd100638f871d0e4230541bc83730b7603ec50e8507057e194c02485cb0e261af40bf823f060621ac436882710d221f43fc8385046613441c68be90102114c38f871d11aa)) (q (ReplayFast.packedGroup 6 0x448c32e895784be076c4a7c26303de064a32ec4cb098e1c9c41785c5228e472c42f883905aa253c7d7837f040a3edc356865d10fb0fe41fe8fad072a0e4424883b310f9253e263884d128519763d1851d08e2197433086e504b61b7c37f868892873ce40078e4c925b0fa423b83f907fa12441ca906091131ab443ec65d0bfa175243bc41d07cd02f605e905890c3461423a40bd90c202f4808885da302208205ed07d017a4604430847508f2148442e4875884e0e7c89c83e690bb34f469d91cb223e45748aa885f2246454c143827b03b6097c0f881f310ba24ac34388930e0502f68c080bc90db0e6c435c3e70766181e1fc8390817b41f443084790a3e148428e847505aa02f483691cb223e4574893885f107a454c303828d1f660c4c40e8ede817b21841bf820520fe17148c280bd08e9218625b84c7099641b47d9801d01e610742e2884d228e24b4808468b8ea20fa205ec49f1e7d02d605e80b504ba45c4066460785ae0b7416a8d3d1a76097442e868b0dfe1c0c37186df1122224c32486e520fe099424a892b105607c431b860690bb098c24886ab0cb241fc324867690b70f9c89b838a90ab149c17183eb04c21ee43fa484d803a0dfc39e48478dfe1a1a416c62f0eff14743bf48218a4e11e240ec42707411fe631c86dd8b62209a331c68f08f21bfc28e86e28af715ec332411782f6045a31dc4590c75044638b8110809305fc024417d82fa1b72135c30504d50d2e38c894285cb05f4172413982720d2a271c4e30cc51f4e012886a8e0f00943fc464f8a02193a224c7170891163638c858c821f1c84087447f8e4211fa35ec7190d7904fe0be813e827b05f409e414182fa0502381c7150e0d1c0638a87008dd71c5438146b98e321ae20c0c7170dd502860c080a0813b060404e463d8e3618f2078c17f01e103b60bf80ec81df05fc07746ed8e2e1bb2378c7170de11bbe38b86ee8c731c6c31c47a98fa61ea23e2c82d10391de641687788f731f143dc47698f8a1da23aac7c50ea91d9e41087668ea720843a9480390aa200a3fdc8550ff51e9642a87a4902721b440947e590da1f9240dc87d103520664448818907f213442e483d90c2211a41cc877107d20be43a885a905321d441e45c5907217122d2c82f0b49209e41485a4904b209c2d24823904a16923e7c8230b490d6e3e7835a8f9b1f341ad494d86fa44b20b0c17b02c1058e0bd816282cb05ec0b2409f8302027a0b3c17b02cd08fe0c0823e8297152c0a546458e361912136c37d04d90266288809881470624051439186fa0e421f9c38107e505de0c1817682e7060c0b9439586fa0e52245c3830915121e1c184868f4717cc1f4438f86fa0e3a1d7c37f075d0eb61bf83ac891b0e0c246448f8706123a1f8c38107e103ee0c380fa87eb0e041fa46fd8e3e1bf2364c7210d911b1e39086c68d8b1c8436246c38e421b0a0bac18302e911b60c4846c8abf157c3d14945808e0fda49fc0251aad0eae1bf862b075618c41d985d48f970d6c3e5878b90da1e2a49ec2610f6a076a498c631083a18aa3e8c35b0b4a49643e848a78d1e11e437f851d114d24b629383ea910f1bfc28e85210dc61c1c16a888703b622240f987c78f8e0d6a495c35b0fa61f4246ac26103ba1ed68e887b491a7111400c80f29187073c0cf48a78dbe1b9430388a38c6218a2189c0a502d20c4a253c3e908f211dc1ff83fd0972129a3c3c03f0f0d20d61fe91588f5722243d5470980861c22408c51d07d5089e264912a81cf006c07340f783c60bd403cc71f0e3a03da012c5bf0e3a1c8c31385ad0c52089c223802500f21f6e38f871d0a7e1cfe32686d88cc71c8438e85bb0b5a0dcc1b282a109da1a9a03cc5bf0e3a1c8c31385ad0c52089c22383812346445403c8d330e3a1c8c0128627083a1c7c69c881107421f6c43b880708f2147417a86de86f30edc1c541df85aa1b7a06dc65b180901e601285bf0e3a1c8c31385ad0c52089c223871f0e3a0bd441a86de804b16fc38e87230c4e16b43148227088e011c1c09115004a1934390871d06e60d9435186a10542036c331402583be0de438e87230c52089c01285bf0c4e16b422380470702084420e91150e4216ec1b983650546078c6338d3319da17941d9839d0fba218439f8073029e330403c800d014e13ac07d80e483bf1c7488a87210e3e077c27181e31a4e34e432686a30d421b6436d8277096e147416a917483bf16fc38e87230c4e16b43148227088e107488a87210e3e16ec1b983650546078c6998d4b1a7e478c328864909d634e44088d4723361ab428e8bff172e301436f81df0c2e2d542ff8756913b133c1d047758eea1e5a43dcac300d2248a438c20103d521ae6ab8d63076e354a41dc6ad0d191e76573806912591746391879d0ba2174c2e78bc68ba31c8c3908beb0ba22f223bac83b0ee9218e38f871d0a761b62428c84d10c520ee34287a0906b14fc0f1479d8e461c843ce47f98ff235ba419c1b1239920464088d4a906336e46f384c71bad204669984c71a711fe66af84c71aad1dd639087750ff11ef61d091270f291dd639087bd234e1dd23fcc7bd179a173c59347f78a3a11e23f3c0150fcd1fbe3f787f91b851fbe3f787f6855f0844157480d842220323fccdb1099633423f7c4c7099e33623dec7230fdd086620e82188f77) (ReplayFast.packedGroup 6 0x90e3418453135611bc33e86c313620a3412185c5228e461423a8491093e25744ddc3e7083a26ea4aec3f9072a2572361c9910d07114c4d584b7075e03cc2c9841d13861c144e2867d0c02272413b86830d0a06bc0d68625037e1b0c60849c5938a272620e8855208e45748a98f2b138f099c12e49c38996270a4e2c277035e084425449c3896e03cc222841d075e117c22989ab08de1714426914707ce0fe41fe89af1fbd270623380a285e70bcc1bd49bf87fa0e6c86e49b788a626ac237884d137e26d423a84450ea226da4dfd0d7093e3d824d8c92d08a626c482389571e5526f636585c8936326ac237867d136226ee42689b493730f9c1f583ff07f614843e849b188a626ac20e8433088a26e44d883e6937307bc3f89153193126de20e843307ce114c4d583f907fa26bc85d49b581e60eb4285859309de26ce3868626936311bc1fc83fd135e43d44ab895c935f00e41ca83910a2212cc051814500b926b61f58527204121a6434854d0dd926ae10e81bd035526a620b8394934f04844d2c3b3073d268e131867690ef0ee41cf45d78d0e175c37f86310c0221dc31349a1835e06ac13b868f0dfe18bc314899f88c2265a4cdc41d0d1e1bfc31749998d1a09dc0d681b10bb6175c1d9860110ee0eb24cbc2570679228e34485d70dfe228a4cac3031c85264e00f80f29323472c2e2911f10be4614891883d03b6076416a8211114e263e13b81ae931b2084810498b8742109c7684989898e132c7f34987898e43124c2c82107d612dc20e80f292ff149c1d683af083a12dc4bec3eb0ea220824bdc7510f4525e64268fd292d308b40d5493183b20f9c3048211126125761fe8f6e92af127c1338852925b149c41082e3101245d4891827703ba08440d7489d876610741d646f58c921bd4370488783b2182410886310c5521f6116878690bb0b8c49e439b80720df4006430386fa0812121c84d200102f605e830304860e6c42e90128cbf0b8c4ab439b8736416a2bdc6ad077f472c42f868c8737460423a839b22421e8c28e83e7083a472c88f915d224e489441c885f2246454c1df906f084e3b844bc8fb5051a098412e868f0d1a03341cf82dd0d661ad405b802b0af603c21dfc49106fe114c84086ad093625744bf906487370fe48e585c5224e461423a847909220f7c1df908108a641bc1cd83b3076e0e3c832445386fe08121dfc49f1e81090e6a08d43096e131c25c84cb098641bc7da837f003a081407983af210210741d986ad2396171441c91470bb617541f583e708a6090c28f87f8860702f41df83030b8a461432f88212011198e24d84748cbf1c9c41785c5230a451c8e58839098e132c33187a30a4e3e8432f900c8cc7131c331900d0a4e24b2331c4cb06fe197c4b4889c86070efc2e291850606208423a8663202a127c78e46638b8a46141df83031042472c41c885f08ea11e4290851f0cc640342488ceb19ce45748a9911f107a448c8a391270c9221f41f3841f12f6221c35586b30d6a19cc33b85a50dca098c305825d03e60a1c49548878d1a1a1c143827b110d25ee31a81f10c1121f61fe83df10da402a331c49119d6339c1bf8205202a1ab424a849b0d1a1a1c805828707261c0c1d98891231620aa181c727105e447c89185c5228e1d9c8e58839098e12e426584c306060dfc32f82051f423edc29386ad10fa0fa2181d00d1a62149c17183e907d6042c0ee83ff06620c0a32fc4b706fe007410283af01e60ecc20e83eb07ce149c2388889202919764158890877f197c32e8663077e41542e291852396449c23a8491073e0e1c1d9812120a525a6356887c877f197432f86630b8a46148a391cb10be20e41bf820512d21e8c1f385210a3e107482e86ad0d1a1a1c4ae8715065e1c0c2258d23112220ac1df8e4892d30fe41fe847509220e54829489d840a4172331d15d22a6447c41e85c5230a451c8e5885f1072449c23a847909221474290851f12f622741f386630d5a12543468687051a0a1c38a87031f5e32ec448841f1055198e2e291472396449c8c2847908ea124441c885f223e20f48ae91530a3a25ec44e83e7083a147c2908985083e198c7db828d12f9198e8ae9153223e448c32489570b8a461423c851d223e20f48e5885f05aa0b5c16e86630dc21b8c146827b0dca1bfc65f8cbb12d126167d7907113070a34324826113030b54331489d87f20ff41ef839520c222747d6497b89220dfc102897b07ce10744be828d1f6e1ab424d895d1f5a25fe1d9839292fb098434782d50dfe1b7c31386e50c6218124bdc3f907fa0e547d6906712cb0a3441d465f8cba447c89185c5228e197c426905512ca1e8c1f3851d083a109c76b89798f0e0c4c10882d503b925962e291852396449c4b2465f8cba45748a9911f224617148c291cb224e21344b2865f12ad25de49584950b49197e2e2914707ce461423c851d0e4e20bc88f883d2396217c16a82d705ba0c4c4bb86ad0d1a1a1c12d86ff0cbe1b9436f497788f2147c290851d12f2109c20f8c6518c63b8c324897692f311e428f85210a3a34c469690711db6192421089778dc21b8c33186e50dfe09ec4b4c6050d0e18d435987d092cb11e41ef83a11285257634385d50dfe18c4313465d8996131c32e9055109a3eaa4adc4710f452566356849f0cc119768ae9153223e))) (q (q (ReplayFast.packedGroup 6 0xd7c153486b90d60e7252ec2e322bd29561da84bd073d290688b8a41033d292616a916e948308444cd4a1d851a455250dc4ab024114d60d9819c8a5f14bc29a85c293ef0f241d6911f083a27da50cc3c9072127de41b89f6942b418c10b8ef2941f12ac1ca448f8ca2123a506c49b113b11d44048805106e44d41f3889d071525ee4bd84788fe7109c3f941c5838a0a5c0d64a0b84c609724ccc01f0d5a26623a8c75108ed28263fb86de838708740e181aa940f40b424f8f228f7f049c0c287be940b127c23a497d8a4e25f2500c70d088d27fe14a80ce93f71cbc0ec49f9878a0eb2299c3c90759136e26d83130a66170a4fbc60707cd27d68bf847493e70a540cf48c38516230a4f8c807244a033a4f7c77906b527b6317850b0e1a13ba4f5d1cb0b8a447c42f9185224620f445382d51a9d230e8e59155222e230a4cdd12710be266c1d049e990c22192446c6bd248a2232148c217033d09fe148827f0fa11dfe8138ef11fb20c4c3bf8786900710bc401882693cf0f241d749dfa30a11d41c3839e934b12944d289dd824212444d849db894a0e7a4ecc9cd074241824e8c51d102527361fe8704871f0e3c2e2498d82420e4428485610b850e3e8a3918507ce0fe44c6838e93931b8c370812d0e3a06142b585c293770ecc4dac491024125761d9898d024121d628e83e88deb085c0ec465d8d1a1a1c38a832f0cba1c0a35ac3f907be0e5424884728d670eec1cf45218766129e4c68392884346148a385270f460be623b83f909220e52097c12f223e448c2e29185228e472c42f8839224e26ac253882113420844115822d03b2077416a842113921c6435686b30d6a14844da82f9206e26ec76983b707fa21d217cc1ef040a002424c8193031e09cc0d8895d07d2147417c86f506f60b4c4dcc18900b526d618189b91da514864e486ad134208b411589ab0a4226d44dd83fd00263dfc4d68ebc93931a342eb89bf84ee06c40d649bba1c2207477b49b583de0814004800b0932064c0c78273036225741f4851d05f204b40c2881292bb07bc1fc86010bb2017c2a1818906f514860f789a1045a08ac4ae4421a23e448c8e5885f134208440ee81d903e607c411685c5230a20848a388390cfa114c4cc87190d5a1acc35a89b51a2a3b4c4dc902d07fa0fa41f385210a3e10843e882dd204526e668a81f303e207bc0c781b12046265416e83e907ce0d6c290851f084220aa4dac1f303e226ac23789bf136a0ff44dd49b588a626ac2378da5109a42fc4da82dd083a26e24dfc1ef08de063c0d889bb132b0fe4300839107661762253c9ab22ba454c88f91230b8a451c26684c7132a129c4df8887139a0fa429384711392409a4e6c5c5230a0ff487090270a4e11dc24f8f68910f131c8ae91530e4e20bc88f883d224617148a391cb1072272c356888907d20f9c238841d0cc2253c443488987f20e541c88491076622224e5d0370cbe431a4dfc303137e0ff41f4852708e227261c589c3877a38e24dfd0270cbe42d2253c9ab132a130c26584b9098e12dc393882f223e20f489185c5230a451c26684a7136e26fc1f483e708e2107444381ef13861ab48bd8660938743841c583bd1d2126fe1fe90e10d5a42d47b4849f137d26de26584c70e4e20bc2e29147239620e41be89b707d211c44e149c58d5a19824e1c73d1fd63c447e786ad137f099c33049b786fa0fe41ca839109220ecc444873d1fd5129e4d582050016126425383e907ce147420e91a11026061c0c180df199d204e17984f6894f1264181865313560ffc1fe83fb1b26363c6c88d8d05e6209427b8e7b1026147400784a6932b132c25b8727105e17148a391cb1072114c1d780f307661074219844507d60f9c293847107f20ff444489b7205a26540078f2e936f26dc4268fe0936f11bc4d749b190c217124c0c85f230a26024d6c42722760f9a4c8c391072a0ecc4c5c491130f0e7c3adc80b08e9090e1468956825f090c097875b130e472c2e2912710be46144d08821045a262c819475b825e090c3ad91cb0b8a447c42f918522462684108822b045a07640f7895d2176004473a495d935625744c6c49108e904be121812f131a131c49691cb224e217c4d0822d131526368198979a23e457489191530cbd04be121875b025d1a0e16182a4825f04bc12189ab239617144c8912710be451c8c281ef134211d4115822d0922257434183e707fa0e8486e468392f2126c34190dc92f344142138f0492bb0df41ca8393031e118c0df80a307b216ec2de837b0072050c02d475b931202941cd83c0825f090c181812f0d86131c496902b0b8a461423a849d1e551b0e86e903307fa149c8a1412f840a002c1818243078204ba341c4271de90bce17682f289ef192437186e10e1e1bdc1bd449984e206fc0c8412f840a002c0048303135611bc8e585c5223e264442f9185224607bc4d0847508f2063c0c98211045614743ad81bf04e607741bd82d5030604ba1e0c4c70972130c6db8db321ba26fc2e284cd228e0f9c1f4851f08e20e2c2258011104e13dc1e04243848612642e29147230a26b420e80f3096e263224cc2430cfa26dc2658978850f1074382424388a61a0c49682431a12411c68691cb0b8a264442f9147230a07c40f989b1134211d423c828704f608b424a84990a421f4476884211371) (ReplayFast.packedGroup 6 0x171441b87e1114614bc10b8a15140212f420e878713860e7c1db8a49877639fa4e1c4cf1fba004471644bd939a0f9c1f583a11b36365c1ff83fb0ade12f44e14a158b8a13343f0911f106e3bfc7798c7518e60ff44e683b7071629543d18425083e15144e1d1db0a5514be8e5885f107217d44e189eb135626840d581b1037e27b44688a010a5e274620e83990c5618c42ec452fa396217c41c911f106e27341f58d9913a214ba500d0ed00223a7a4f6cef3002237fa4f5d063002239424e1d1cb10be20e42138b510e9e273428e8d9920c614bc4d584991025228e86d80111d1521ae435837d07560234108911f23964574891883910be454c451911f22ba454c89189c313d645748a991cb222e27b44ffce73001e3d7a4f6c28b14ba06740d98e3c914708144f588a30d5a410432f90d293d740f432f90d09387403c32f905690d70eac046886a932f109c1f3486b842217d42e291cb22ba1f8442f9153057a21ac267839f1342265c14a8a40936f07bc0c74997a0ee0eec728486ba396217c41c85c50fc2447c41b837d04220f044cb86c3042e21ac20e89b70f0e3c540078e2c936f1cf4764499786fa228c10286ad0e7a3fea361c73d1f610f0639e8ff6857b0df439e8fe51ef2430c146825d04ce0c0c881408d811a17d409780bd042e08442e287e1230a0af41e086c31042256c1cf8997076e0eec71b4997a0560ee471f495ba04e004471c46c3a23e20dc26384b909861b0c4ad852707d20fac401c3ff07fa0fec6c68d911005256e2e284cd223e20dc81389c312b50f062e287530fc200fc1e08997073e0e84444841d01261e1c0a688871fa60edc7e64997878200fc4c489cd083a024c3c3814d0b8a1d4c44488871f9d262644490b4878303f488f8837098e132c1e0877f0b8a133488f8837139a256c20e83bd0f0e38a23bfc4cb098e1dfc52490b492b70ff44ad838a87830f0405289889187149c8a242bda396217c88b85c5230a1f8404685f5025e02f410b8211132e26141cf83a1084a0af41db8ee911130a2c46189ea857b3bd444486630579265e10b84c7130b3bc40098eb491130a2c777452186fa00fc07c8093029a221c42384c70a420e7a443c4cb13fd211e788800f1c511b4e263839e8797131c265873d1d8d023610885f507961b4c20e862b162e0e44232833d04b20232369c5c50842461488f883707ce0fe41ca84910da611d41be8205098e221c81946d386fa081407c8475136e26221e5d11f107a20dc89182110bea0f741e5839107f20f9c498841d082207bc3158997031d0f2e58b862b0c52117c50043ab87560f2c4fb8211223e45748918837107a454c42382170da619f477990b913da29748144847a23e20f441b9123102e1b4c83143cb87960eaa26dc46107590f2e108881713ee206c10b881706fe17244fb881b0796447c2e291cb224620dc41e918510be136c369c3fd139a24c420e81ef0c560eb42f0818e89b7114c33e884701e618bc8d083ad096e142c37f870d0da62084277868f051635c477484db2039211e1bf841d088a0fac58985271d99206e1bf84530cfa447c2e2915d224620dc266918522a613ec1fe89cd0f46107429380f30c5e0eb454b850b0e1a1cf42774817838206aa27dd06720a6197c8058039154e00321d5c98507550a3e14787028757084422991cb1072217c2698195042e13ec58e8a151dfe3c044e686ad083a0eac31784b7108d13ee393882f239620e42fa8b0f07f20e4458b862b088a3bfc4448f0089a7114c8e5885f10721714266911f107a17d4269852f07fa273420e83ad01e618ac31783b3096e18c437f838b0d0e2684302865520f1134e229915d22a61c9c41791cb10be20e488f883722460e5c2fa867d161e0fe41ff83fb07222c5c3158629083a1bfc38783eb162a06ac0d789a1037e09dc2b782a50d1202fc38c84fb09a6205c8ea881b0f9e14ac32f8d7c962b41e444490768a5f418c876852f21e126be16481ca930b17d409780bd042e08444d78453162a2c744c283fd139a447c2e2841d106e13341d687a30766149c1c5849b1da52c7622283ad01e618ac285846907b526167668527223e171441b918513092c6e25b80f2962b114c58785f507f20e4458b862b088a17148e58727084220e44178b14962f164c12b8253031d2c5676888891da526be10b82110cfa26bc58a83fd139a171420e84cd075a004c1d9838b0936114c4f68ebc962b08441bf867d08a627b42e29185162527b62228787075a27b40794b139dee1cf47628eb3099628124d7c211135e2c3e2fa911f224620dc41e83e7126210740f783ad0c56063c12b8592935f0fe41c8839509222a4c22985c5230a0a042b28475096e03cc2228039135e081c0304ae795ce4182584c1c915df09c40c84ae780263ce2570c37d060641548388acd201a1cf47d782431e712b362108ac38f361edc32f4aa7814a3cdc7d682438996090a54bd00b202a126c1c58475076612dc1d749fb93f61fd2297c6ad11451356328848d091613542974a93886627e2547c3190df92a2e16386c4879710cc1e583ac94f33a340078f7a90eb0fe443a4a7181e60ebc20e83b307ce18042ea49a7884e21aa451c1ab035e06c413b88a2911b076c1afc7b504bd0af60cf819d042a1a3c34685030e060af444642ab890e12dc4d342a78556)) (q (ReplayFast.packedGroup 6 0x24c64988dd493870b6c09f49af888e46824d2c3b309460edc1c88da284331c8c38e81d904320faa4d0c82f0e4d266e6ca83bd189126662f9871f0e3a26623bbc8a50eed266636c86db0a3a0b548dd4995989e003c655498f9aa60ef461c4989a2fe11da4c2c7210e3e191c33984911abe21bc6a849778f761e821a4c3490715256e2f9895a889706c4225495b93f60f9a498c6ad1ba1235692a91a089471c8c38f84a28f6b1ed431c48318eb60e8203cc36d06ca01e23edc7210e3a12dc4f1883080f301e43ed82f6914f0edc35d46878d5a1a1a431c65110c5228e391871d0872189a447c49b1361205640a82a081a303440b9488d8a9a208a444c5b10ee12146347885122b9206e8ad825c8d3b1a7440d486d80860bd40f6486b84ea064241ed18704b9206e1b983650549200e8e588390bb51f268dc83e68f6b16c444747ad8a3a077a3bfc6ad1b851b0e01e840f07e50b1e16386c68d6b007c0d74175868a05d22ebc2cf01f514be2888509097d14861e381208a07194429e80a9091913de1d985e889a7392c0078f3686df08444c741cf8422073c1b744c3898e0e82212c1c1102e06b40c882c1067e0a9220fc18f032207bc131888c8803337466d837a878315342624137842e04da1d5c21104ee23521b7c7c9035d0cae88f912303b607bc8ae915323610b7629e80a9091d0af60f7918e84270da41b78274811b469404641c3851a09820c6c383080105c61c1818c817b0c54123837a811b130c05e85f507ba05c404689eb038607041098816811b05c405e808d223e448c0ec89eb057a280416e89cd00223a2c4d08427045a27b216ec5c514021f8486d89a10a5e109c1168ef2857b472c42f8839223e20dc2298a01065643c40088ea084f71b8c36d855d151d05c605e808d02e2447c89181d903de063c0e08e5103e3003c79e4171817a02340b8911f22ba448c8a981dd05ba0af42e287e1223e20dc4d3915d22a61c9c41791cb10be20e40f7818f03260b242fa84bd03620c0c1d5827503e209ec86841f1932a0f9c20e862b045a3c040f88dfe875707bc0c781b120ee41e458a86ad07ce175c1cc85da857b0af481882e321850b7688f912303ba0b5441b81ef031e064c164845309a62a4c12483ab045a028c13a836d06d60c6418b82dc8657266435684b714e10b76549806307f2105c3d183e70a3a107436f80f3075a1c3428585c28567341c682837a82e302340b8427b86fa082c0c9826304ba097c14682e3078240f20f9c22b23c907c635683bb0bb5072635685da817b023409b832b011a02f413284c7072e447c2e2915d22461f848c2915303b207740f781f103e6063c0e081c9038e276420e8425083e468416a84c71042064c13184f704f63924008905284f711d416e825d04f611e428f82b31a5634a44bb90668567004c15944f78c920814004800b08f2147437184f70e1a17042de89c919d10666145819889f70a2c12e432b8656130e0468136897b2c5c12b8391094f119419e43aba24607640f789af032504de4198137031d0cae2fa83dd017a0eac19584a703860704109c22b035a084c3b081c1040a00240c8818f09320c541bd84b98b6e17040c2818908360172253cae706fe114c25c84a7139a107407984b70022283472b44b987fa129e88f915d2246454c27d432b86060cac0e0821303590eae40b832b10362b9a195c9f715c10ace24d8f42842706440c782c1062a09d2097c191031e098c0f7825d0f6a076205ec5f5025e02f2046c3ab011a084c108832b0565112e131819086570cac4ff8421a2ba454c8e5911707970a2c10ac19d03620852195c81713d6205c1be9057223e472c8ae912322a6197c80786c3099e0a344cd42d7a23e171441b87e1134d0ace108881720d6228c861915d22a6297415e903084ff21443c14265898e269210aca0b0321084e108808d102e0eac88f85c52396448c41b883d0fc2461442f821504ca131c410881d0566084c3698a41074222242258295083a109431786ff0d0e1c6428182d7203a0ff41dc87a3126230bc28f81f304fd0b5e16b87871c4a0ee47e642d79dd20ee46fb42b38b8a461426388210566402c0098f1c856717143f084c7103a447c8918837107a472c42f91850b9608441d0841d0c5e1bfc347868706560acc16b878707960ff449881f108ea086c249849b0f5a491435e43cba0a60a347d642d79db2004c75642658756023410a911f106e17148c2821104ca0b5c1e5842112b6149c41083e90972130c4014421939a0fac2939026879717143a98985007e0f2c20e8787012605344438fd900263c421e5d11f106e27344c480fd0efd0b5e40b894284cb08541088817042e2b9a10ac5c5230a1f8488f883d106e448c108837d042a131c436841d0d6a18ac49881ef031e178425342158b8a1084181911f224620dc41e915d22a6472c42f91850ea61f84108881715c2085410b8213079633f467c901f13960a2c8aa825d05aa073c16b8265114e24c41ad84b909860ffc1fd882a87970df41e5852101f210741f383f9072a124423a84cb108d0f2e1e58eeb1df60a2c4ab8eb4811b0eac108808d10d645748a984bd1146270c4e88a158022004c70b49d1a052297485c49c3940227ac4d0d1cb10be20e42e287e10bea26840d581b113a214be4e68a49073912f607e8211223e) (q (ReplayFast.packedGroup 6 0x18b235dc5bf0b5a26ba07bc0f70d7606643b08dca8d771c8c38e86290e4e03dc88a8d5b0422128c6e685f10e461c74313841d08e637543288dc71af62624265877319aa1cbc0ee82e3109a340a239c64d0e4d03de239873701ed11ce35d82111a6a36b40cc8dcb08e637ba35dc4a31b9a1c8c390871d10de00946d681991ab6372c2f885e5076618b420e86ba90df03dc391871d114121b6390871d06e60d9415086a681ef03dc3c1c37706ca08c43a740f79a6a1c8438f871d06e60d94012837f1af617240f180f70c92194417a886d1baa0a8c6e88dc70dbe0844145851d033e01ec3c28783230a454c23c847704ba19fc8b5404380862352157c7230e3a0abc3144861976e03fc54347d38be2447a3e4c52708ed1eb600f81ac8adb15b4006476d810217f4013460795ae2afc06289608c07011c0f54601807a003228dc03d081a0fca143c5ef0e0908ce37487d08433109c3e441d187f21f22086c10d129906662e585bf0b760f640e88199046617bc303828683a3066411985ef03a2025410c8da707af0ff4143c287234108662df85b50946106c2dd85cb07a600941eb83fd0a36354c2f7871f0431146e391871f13310f5e39187210e3e2efc5e18bc1131e195c2e78b490fa62dc2119c4a303a237a40cc80251ace17cc04a8d850ee608cc3dc8caf096e00942518d670e421c7c38e826704ba097c13b82d505c61a9c68987d70a7a1b7a119c0250946359c2f989db1b75074625181d11b76180411986030a36128c390871d096e0f5c3eb451b894608cc6ec87210e3e146c4c84603894607443008233033200946b385f3024212442518d850946376443785c50fae2182300c4a303a2368c0098cae83a3066401280950b96128c39187210e3e16fc2dd85b50f5a0744300841b1aa60f4c1fe8bbf17822d242e78b2103161db2300c93f004a1c8438f82331abe19244cd86730e0e262a0e8c7ad0b961c8438f85bf0b7616b40e883d304661924339838d133613ac38386030bfe18045f0499b804a2612301c7230e421c7c38e86a10e0e30043018bdc83a31eb40cc85ef004a02544cd8233136e06c40e885d91072472a0e8c02513360df42ff89a513921cf40e8874e939300946af893f0e3e16ec2d68cc509da13245e749a59abe1c7c2da85ad0a8233c42938bd09337128c2df85b50836354c1fe898e933318043018bd2931f1c8c38f8bbf0bfe2f0a3d6c7ad0331234626389b08f5b192423987230e3a2664108862884331c7488f9123106e076c3d682188fa7062c5904709836206420ccc19908e710748d04199812a00946ad84a31b9a17c435d8dac812b1c8c38e85bf0b5a11cc04a86290c4e084420e844711a206646d683bb189106662e584a30e4216ec2d6837306ca1c24328864d033213ac3eb82a30eae2e5a384c9990fd61f4a0ccc5ef004a16ec2d6837706e60db41b286510c9a472c49884eb222e1c1c8f38d6f1a42469c0cc438f803e0eba04ac3b30e461c74314870905260ebc25b91a1083a08442e980951312356c6af85ef07660e3c4c749898be224c440a8dc68e131c9c32685d3012a0dfc23983b306e60d9488a82a313121eec00e870903c633b469c8d350bde25fa4c4c7230e421c7c5d08b9d0bfe08045a145d38ca21c9a2e8c5cb0efa174204ac3b3094637342e9801f075a107488a8d67012a0844498c5f30e3e1c743b985c50e5e451c0ee87ad07d50efe14683be902b1c7c38e877322ba1cbc8bf81dd0f5a11e2302c51d0dbd02562518dcd0ba6007c1d991151ace17cc1d784b70e3e1c740d782771b0a02546ec915522ba0b548bf8a08812b0dcc1b2809509c20a922e9c37f08e60ecc25187210e3e1c741b983651a8a078c2a185c901ee0bd402186490ca221b46c28ded0eae0a8c36f81eb1bd23764108919d17421e8428e819903161e145b491850cb611da2a1c7230e3a1814313447388e6150c2e685d3076624c4390871d06e60d944c4864d102a1a8a4c4c5cb0e460dcc1b282a313121eec58c86050ef9262600e8605075924c623985cb06ee0dcc0e587ff8402063a3bfc3350e051816391871d06ee0d9422282310c5111ce88a854306fe11cc28e874f0422172430289310b9a020438f871d0dbe114c32682d50efe44946b7475f8cfa0f8239fc64d09dd150e239851d0e3e1c7439f84730a3a173404087230e3e1c7436f82d50a86171c324860512621d7c3bf8dd5236a189c1fc82868eff1ab434091551b0d1d7e3bf8dbe8a871c7c239851d0e3a1b62239c4a308e637343028543004a1c9e1bf85c88a870ecc25187230e3a359c2f985430b8a451c1f5841d075a0a4c3164605894619243268de90d5a37b22a1c4a3004a36ec6b39151134911ce2e683b30b9624c4239875f0e4e17148e491470c0a0fe41c887ff07d610742a1877d86ee0dcc3be47ff87660fe44e4447392620ecc23983f90c060e443ff899b0ee61714397914704311ffe2e587d306fe26241fe85c90c9219343ff8da693131724324864d1ba21ffe35687fe926317bc2f88d5b004a44541bf8d350b9203dc324893088e7450c239477d8efa0eb2239c5cd0766128c2df85b51396106c090849108e63744119915d1312371a239c4910e421c7432986ad0cae375432686a1096e27446e3918108e52746391837306da11ec13a8b7693970ecc4e4c3911335) (ReplayFast.packedGroup 6 0x3044a843a5861a155c09f876b24561baa157c32f0af2031c06283e112e62504445830d0aae270a088c07d00aa012c38f81110af20e941578acb018627521d2ca2701862522157c30d0aae04fc3b5922b0e0104465cc8a59139e255c088415f8b760dcc40080f7008617bc2d683651abe32540af84ef054a35bc33f868114b2273c05889b082bf0d941b6837306ee479c6af87210e3a19344c286a30d4235ac13b84b712ad057604a815b82260dfc8d1811306fe47c488a811502b60bd4438415b8226021405f85ad0b7613bc079841d01ee010c2f781e319da34e41d28d4a826329dc57580ff17510476054853d024d046e2f7808c823303dc02185ef010a377c0468d5e822b00e401d8094821b288454f810315390256089871f0e3a16d42d6836d06ca1c9c328808185ee150436f407d8b6a0db403e808102360b4a040c71f0e3a16d41b686df02320b4a03ec11306fe021438f871d00fa1b7c00685b506da0454169407d82260dfc04285b506da15b2032c06900ce256a02ac0bf0b5a0d940b98177007e044c1bf808500a9015e26589b080ab0034029c71f0e3a0192027c11306fe0214006404b817e16b41b28027128e013c0bb817300a60c340254053894616fc2da804300a6106c04080270bfe044c1bf80850e3e1c7402b805900aa019608f811d0dbd015e38e810d1495012e021805301fa01940138081022602140988557027e1dc42fd88a5110608fc37686530caa025402b807d1636012a04ac71d0b7616d449b818d096501563a68a4a809f010c0298081004e17fc38e8713055e013c02a897512aa26740bd830d0aae04fc02b87710bf60b6c47388a51106091422d823f0dda056c0ae835b0d6e208a02ac04f055e128c2df85b50086014c20d8081004e17fc38e871302fe0afc2838055012a056c0ae815f074e0c342ab813f0bf60b6c1ad863710450e9e525805711fd057e0ae850702fe16fc2da84a30086014c20d8385004e020438e8713048a116c2c2815f104e229401080a082bf155c2a78a75071a29fa04ac385154228f402b830d0aae244409f85850bf62ba4441838d0dda195457d4055809e0abc02180530102009c2ff871d00aa2a8451e8057061a155c488807b827e08fc452877080ab141c15f817f0086014c0408027017e03dc2f787130182030c03d804b00ae0154122845b047e1d144529245012a214435c40958dd21b9c3e6815f104d015638e893b0d3a0252025c5b50086014c04080270bfe044c1bf80850e3a16ec5258b57061a155c09f87710bf62294441823f0dda246c329865500962d4c006847d0965013e2df85b50946010c029841b070a020401385ff017e044c04287210e3e1c74027805900aa2a844ce891b0182030c2c2807b16ae2d2c34e83a3071a19cc5a7808b16a601a432a8c80855f16d41b680fd05a60abc1a4c5d302250abe07e80270e3a16d42d6854103720b541d383490caa0abc07b85bf0b6a128c0218053083617bc08980850e3a25fc293838d17ed0e9e07b80430eda02fc2f78113010a16ec2d6867d09de03cc20e83e70fe2454c0e18d7f074b132c4be43498b6a03f42d68541004e03dc38e83490a4e0abe1578dde86932a2450b8111857e141c08840958e4e044a021c4a30226010c2e98dd88087128c089804308a637a2021c4a3055e37b4089808501ee025425b84cb01e60ebc66f841d0766010c3b08de10d5a44546b385f31262472c1088839035606c42ed4043810a044c25b83af094635140f180a50086150a04ac4a31b0a0abc04a875712ae32ba04ac4a3055e37b404280f70ec2378404a86ad0692472c2f991151acd0d2641c885f0bb626fc34642af88e6044a029c76d00a50a4e1fe83488333447c41b915d22fe06641f141b78e421c7c39941a3894637641fe8d9c833310748c680f282e312dc8df80f282271aec0d181e3033200940898d630346078c089803f0332021407b871f0e3a06dc149800d02e2171c6eb87db0db214744bd41b781ee17cc25181991bc2068c0f18195010a0294271808d1bcd044e0d18195010a1c8c39085bf0b7616b41b983650bce17940d883b307aa0df407c817101f613b415084e30fde1eec4e78113036e328a149c4a31bc2021407b83fd129a36820d1c1a3033226520d1c7610e6d0216391872106ee0dcc1b68365010a0abc1498025033234840d18d628527007c00e874f055e007c00c8c670b7e0ddc05185ad06ca00740bb87230e420dcc1548d4b05260ea41d385e50efa34fc04a85d10f2e1e84340879c85270abc00f837306ca007415487230e421d642f383a505251d6600f837300320ddc0e5875923410abe3918721055e17941d287230e420abc2f283b30bce06c40ca8085004a24fc35d8015198a1e0c2718d6e8f07133c14a8112855f021415780250332358a157c2af074b0e948d0477595322cc40348912855f065400e82af0e9f21b41d491a0855f0ddc1b981950396007407b8365055225dc251837706e60db41b28de10802379c2f78295055d0a4e69f87751a9502160428293039a1e0a149c4a3052607bc07b85bf0b76007c00b8761033236e41ec8c791bc2109c3a7821112b60fe41fe83911b41068e2f381a30e9d0a4e14980858e9e02148d0473786ee0dcc1b683650fd10a4e0c781cd0e461c741bb83730d76007c14981cb0eb2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x136c19e45c3803e0f5c079850b07b516fe00b89688b77006c14d81ae8b6b132423a45ad881e083c02f4591835a0cfc16080248b0b0b2c0c8456d87b60eba0ffc1eb03da07fc0fe8221004d07860e08001031e078440b454383820b340c8451984021022286c5170a260e4a271c6df0dc6192437e44d58c4e18bc126c24d067913062c080430a1614241c9407980f2161c1c98509008512ee1ca83f5072214442c1855908be010a251c3ad01e60d962c083648903162c0ba447f911a1bb223ec001081307ac0f4818f03260ffc18783390492009a1ffc1930592063a1fdc2010ffe0b240c943e38ed21fd21ebc01f07590f5600b822d035d0ea60c7831503210e960e0818e86f71a8c354850d0d910d2635683490bb50dde28c85d686e708940f442f585ea03321b2c50b01090b1e00f836484a30944163436583560d940f6436d88120f1c021436583d20cdc161824e8623163c2c8862e849f093c188802686af07042f542a9899235ca014c1891266060c484806d12420d5c060887b017e0dc41b182a9034200a43ba43578312060c0c38a0311c601a44b543498fc2210a17ac7550fc50bce284858700850b4638586a0857b18a4317899f03550abe29d83f4850f2a2c128c6930b91078e168847e83bf155c2a686ee83af142c28c80e2836f081437e41a3803a13a4079415f8cce1722072c3d10bd50386070800301c9056e20c8390823318fc31541158ab61584246411380c2017412880a2817b18fc30c4025804a02f2088c025102503de012898c81b700943df40bb804a135204ac02505e50216012848080f300941ab404f804a1b52021c0250b85009e1bd8025a34210742d6802710c616ec0128079114613ac042804f0c92128c38f871d008636ec6c287d71bd20e846b987df0a3a077c05d4043804a010c2f88025010a009c03c911f22461c8c38e86290422468420e88a300861c7c0ee82d50dbe147404a8d772336362a04ac0270e3e1c743918629042200940428079223e448c02181dd05aa1b7c29f88a305c6205468e84c719fd0216012802710c6010c25187230e3e1c746ec8d7f0be2447c89186290422077416a82e30dbe14fc6834043810a010c49f4085804e025428e836d06ca1c7c38e86df05ee01141fb841d05aa013c3248d6b06e60ddc8f388631abe02146b785bb0b5a0e5c26384eb01761f7c1d040bb8e421c7c8a9917f04be11d432c80da812b009c4318d5f010a010c383893f0faa4682042c079004d02061fc841d07e501564308b0680a70404537404fa3c6009a025c2bd03ad010e4518026804b009c4518024804f009c08a804e804f044c1bf871f0e3a16d42d680270096029c05280530a82078c2e486df0c920b5405380a501ee010c2f78055193635fc6c38cf500fb127c8c140558b6a029c05285ad0a8203dc88a85bb0b6a12cc38f8d391a8e33b46488527093e46245fa404b8096044c1bf80850b7616d41b9836d06ca332402a818d00fa33646438cc50b9219343249115054a338425982750f76127c1338b6680ab012c07b80430bde02140f181191982056c6729115011a3312013c02700aa012c0298cc50e421c741b9836d06ca332403e811919720bdc0ad82e319ca0a945de8bb10d0a2e0a03ec04b01ee010c2f780850e421c740c68cd9190e0234672864d0d46056c0db8277096e255c6704055809603dc02185ef02260dfc04287230e421c7c38e837306ca468c2e4864d00aa336415291150f7633045ce81e30bfa0bd4302819880ab044c1bf85c90c92468c07b80430bde1c7c38e85bb0b6a16b41b9836d014a150416984b304ea1b7c16a805500fa32a46bf91571bb501f61b9836d04ea03dc390852719ea323468c849f04ce2dd202ac72117e62a145bc865b00a9009e089837f01ee1c8438f85bb0b6a16b41b9836d234617243248027014a150416984b304ea302c5468bfb16fa02ec64685271951009e089837f0b921934013804b0e421c7c1b98365012a33941528c050d0a2e82029c71f0e3a16d42d6836d06ca029c05280808097012c03e87210e3e044c05f80530222301203ec053008601f402580bf02261c8c39085fd02222ffa0aec57f066a48f2029c04300fa1db40ae86850982132c33e80850af203dc1ff83fb009602fc390871306e60d941a481a3183620ac4488053054a1dfc564415d896e057425d834902b6377a0aec4b702ba010c03e876d0af203dc1ff83fb0e2620ac448870082bb056c610407d82260d2403e84b7010a03cc20e80f7050e010a0adc7210e3a278a03ec085017e128c2df85b500fa106c029804b02261c842dd85ad06e60d9423984ef054a2bfc5cb80c11002284208cc11302230dfc04ac5bb0b5a468c39f85c880a716b41b2817702e6014c4a6407da3421c8402580bf0b760dcc0898111100227f41c8807d0b5a0d9404a83a317be030c576805302e5044603e81111aa603dc02185ef0226021404684731b51044602180f70bde0f5a04ac11306fe021439a809480fb012c05f811306fe1c841b983650b9219341528b8d222a1eea02ac0bb1961012e02a807d022a056c025811d0129012e05f804b00fa056c07b8043022602140ae80fd02be046c23985bb06e602fc400804b00aa01f40ad871f0b5a0d942778119054a362c65a8111065e0abc1d483a51426030458043a99466) (ReplayFast.packedGroup 6 0x141c15f878b031224a40bc857d037215fc3818891112620ac495844f046e1fa65d6862316b915f60c4892903062b640bc86210c3e2d745d682370afa113c3e8477f8afe1dfa35ec8690d7905660c383d313c211fc5da878b030a29a40c4892903062b640bc836b0b6e173c43086fd118a081209ac15908b609143e8835b026a01dc492823f029e03b20acc24502b1173e12282bf061a173c0acc15902ae0d6c03b823e8b9f0c342ab845b048a141c15f87d10b4a0554334823e88ff1e2c1e988c5030e27840c28a69031224a40c18ad90b7a0dc40bc836b0b6e1fa42e782bb05620adc58f8b8116de1d3c34b8bb30372116c2bf847f0dfa1b140f188610cfa2e9c2ab850502b911fe0c389e1030a29a40c18ad902f2194c337866d175e21842a8850108fd1e2e1e988c503062b640c2836b0b6e1c5c0db88608b9f0f4c40a87e90b9e061c4f0818514d20624494818315b216f41b8817906b6131409189250a9a1e2c4098b1f005e193c5d787ef0d92172c0dd481387a620543f485cf031224a43a7881308b62eca40ac8c503062b640c28335065a06e434b8b808fd306141e98a6903062b641b585b7060a0c345b787e910c1204e0c389e1030a29a40c4892903062b642de817906b61314492854d10022e9c0f187ef175e154428080b10fa2054c076480180ee1e823f7c6530cd621842ab86ec8b9f06244948241048a2c7c3a78bb287a706240c18179030a1d541e980ff05fe22f448585cf0b2e16842cd850109fa14142838af915fa2b9458286710d2a06e43ce87bf125609041228a9b0f762c0a3dfc5bd03060aec15b8a9b156e19bc0f1479d8b7a0dc40c18893110a0f8433e86c50ca619ac3df46958b7a0dc434a872d840a1b12338c183117a06141918329158a1a5c0dc45cf83060f4c07f8189121622f417f875502f206143388a9b005e090415d879d03721cb4581871b08b61fbc1918ac50d2e2c142e780a10e8a1e2c0da47ef85760904017835b0e7301dc050472d8312060c48581790c3e1884579808f1552113c3968325182e1ce23cec755057606240c180ff1216090401782ff02f21c54194892b06b6224c03b80a10b321c0a338c18307a603fc0c4890b117a1d540bc818506d616dc3ce8671069e0ac415f82b7158a2c1455b874f1606116c34b81b90fb619f434c8afd0af20f84448882b0eae1fa633686fc8fb7060c07f818912160bfc2de8371089a1b1c5458757160e172c32986ed110216c42e946978b7a1a5c1028a8a8ce30f4c07f8183030a19c4192832306522aa456281b903421c2c3ebc37106c60a8a3bec36b0b6e06da338c3d301fe06240c1890b06d616dc3388237048a2aa4581862109c519c61e980ff0f3a06240c1890b05fe1d542de817912560d6c44280770f422b943be8ab70ce22c140f186530cda1d5c3dfc6ed160d19c61e980ff03061df455b87550312242c0bc879d05fe048c244835b00ee1e8457287bb160624ac442836b0b6e1efc37e86710faa2be23bec17907a603fc3ce82ff024612243aa80af0efa03c23eac0b1004603c23dfc3d305fe03fc0c181850eae2c1c22486ed0cae17fc55b818b02191eee2e083750bc20cf23d0c03108b202823cec1830e361c64581874f16091df61e9818301fe1d540c4802312150f4e2db836b030a0f4c54386fd030a22c410243d38306061451a8327031223ec3aa86e506021df454286df07a6172c3ce8237048a293c3108a828f3b141c15f8717030a0dc40bc836b125621cc35e86530cae09d452943d3857e1c5c0c2818911f605e42e08375067a2a0c122845b12560d6c03b827d110a1b941e981810d5a37ac3cbc64d0dc10f4e0c283750b820cf454185cd14e6062447d845b0a0e1c5c0c18a3502f217f409883d30b4a055c11f43d38b7a06142e085b70a9e29f41c6841b07a600f421c83f68efb1b943be86de8f0719bc53e477d8dca16f41b8870b0d8a192437047758312060c481824515b51db60c1818515ba040453640538306061402947698312060c481845b089e2b6c30f8ad28ec3060c0c28187129604044b04759950a03fc582475781fe155c5834755830606140c3896d01fe254a3a7c5c106ea177c19e4739813e22943e6473781820ac44f7816680a7014c56f4733881a146c1fa8393009e0e42391c4c7140915b638e856c8b1705fc0bd84c9019514561db89da82e7145407d40d981b2162c0b94721859a19bc364471f853e0f5238ec3af08be03ca389c64d0dc51c1e32486f30dc1130624d89c4891f156c090846309810bce22e8651022a194424782f309191bae0c4818500b91ba638586268dcf132c8ba46d581ba038400e84ea818b060c0c38967018a2bc235dc01501151ade26384c919c51aa6264828922e91a761d981b10bd51a4e0c48183003210ec04546858306061c05387388ceb1afc33a46678f4617cc422465b827a058c44f876a8cb30c343764637883a022a1dec3bd076e310a302c2c9058206b22ebc3150632186a048c20f0325023e04780010121174e122845b08ad13d615f850701de257c04f44f189ea16a4278456786fa0e042b386f30835174616182490342072a2e3c7e113bd164e2888509075d110e1068209004d081e103820b004d10d621a844300f2010c1e383ae8727010421d83f280f30dfc1d18079072215841c944db8b26)) (q (ReplayFast.packedGroup 6 0x60c0c281290b7a0dc41b586e50dc219243628d1705b6187c57a865704ea2aca13ec0b702aa060c0c2812904fa08cc20e818903060b94310808f18c20f0c487806b15590f0e0c4818306d616dc37e83c300d622543be43c391660812156c08f05590b962db836b03062c3437e88bf030e25bc0afc15f157202bc644427d8dca1b7c20e81550306061409485bd06e206243858d1b0dc2192467986c504fa31840478621045a33a43eb828b158d09f60c181850252055468b837103060dac13e82db0c422aac32b827515450b6e1b8818306d62c2c32b8275157109f61b8818903060dac035890d0cae09d448040b782aa060c0c28129031222ac47480b7146e1df436f86210c3e0b6a05bc18503060554094827d016e28ea16dca23011e28bc156c06b18c102de2db836b0dfa06140c188ab030e25040af861d144a28c405b8c8884fb18c40c181850252055468885bd06e21b942ff8a210dbe1c2c3708d1b0c921b1468b8a390cae1ab451281598e52342a0aac23302b20554082810304fa06140c182ad146e06140c188ab06d616dc17282db0a92151451d83d314610b6e16d81850312060c474845b048a1c6c0bc8827060f229405042e5830a06240c188e9030e008c4a042db830a060c4558187128213f42838a330d2a28e213ec18502b205540818105030622ac1b585b704fa0c0417d8a3b144a057c37e427d82aa05640828103030606142b981b90ae228bc3128a23064a061c4a088ab0ade28cc34a8a39057e062447482ad146e116c12285bd02f2170413e85cb0b9a28ac1d183d8855b05640aa8103020a060c0c282ad0ae615c40dc861f145d0ab60ac8155020a040c17282ad0306061445585c106ea0cf43be8a3b0602152438b85cb031223a40c389410b7a0dc40bc882b104a220c3c787e50dda194c16d8a2b00620f0c1c2830714721e5c36243078ca6060c0c285bd0b6e195425a8a3085b7060c0c285c106ea0cf42e5818911d2061c4a082db0f7628e450f802f048206d2172c183030e06144a085050a0e28ac16d8a38855b05540c18159020a040c0c288ab0efa28ec1808717031223a40c3894102f216642278459145e28ac30f862305b606e45118a39065208dc15f828e82ab05640c4818302f206141b585b70ec2055445a8a2912060c1c156876d057e0b942cc845b089e2b6c569861f0c4606dc0dc8aa500a60ccc11b830d051d0b960ac8761055a1db42838307030606140aa8a290a960624481817905ca06e42b9882b0b4a2244334847f0e060d443d08457159e00bc3dd8a9488ff05643b082ad0eda141c0bc8183030a0554514854b060e0b940dc857308fd0b9618381590ec20ab43b68507030606140aa8a290a9605e417285a50cd20624481865915a61ac43108aa5046e01ac04e46b18306055418381590ec20ab43b68507030a28a42a5817905ca11fe2d2818908fe240a32cc30702b21d84156876d0a0e060c0c281551452152c0bc82e50b4a0624481861f08ff1dd401184578cd20282172c159055a1db40c18155116a15bc292857115ae2b4c30f8adb05ca0cc4197c70b065d0cc60c183a308722b3c2e68dc8865f16f42d7836b0b6e13ac2798651014e1b841e9848c85cb05540c181590ae22b4c30f85cb02aa1dd40c18adb02b21d84156876d0a0e0afc0c28a290a96062448188b50efa174c0298857109e0c3403b854d0d7a112432b85ff155e0cc408642ad860e060c0aa88b502b2061423f82e5055a15bc2b98ad70d2a06e2183c18302aa22d41b585b70e2e06dc56f42e5830605540c28a29116a05643b085bd06e2140427e850515aa2b5c567869503720b6c3ba84570d8e1b2439086990cd62abc55f8053060e02bc15b832f05c9115e16d877503062b6c23f81891206172c2f18a95005e028403b885708ad0b6e2e0837505b511fe0c18189120617041ba845b08b22b6c56782db8bba0cf2156c159030606140aa8a290a960624481876102f217041ba882b1046169444182db0cd210b41568adb067a1d3c2ee8a95159e09043d042ad82b2060c0c281551452152c0c489030ec20dac2db8245055a194c37e8053089217fc086833106162aba198c1830312240c050802f03162a52156c1830312240c0c28a2906d616dc32c8adf0dfa19ac3368ad5155e0adc3ea423386d616dc2714155830a05540ac8101115a1df436f415582aa06240c28159020223c445685750b7a0dc40c18179055a29ac310861f0efa2934531808f08fe014c11b8067089e31ec38b870b040a320c3628c7f0eda1abc3588232855b06140ac8101115a16f41b882ad06621db4385872c866306240c2810111e22934033845b048a1c6c2ba876102f2141c23f85a50cd2008c04f42ad82aa05640c48185020223c422d871b115a15d43b081790c4a298c034847f06621db434b869514ae299c06084fd05590cc6283833088ff0614456836b0b6e15242a28a6f14ca0f4e30e86fc866306240c288f108b6091438d85bd02f2170441587cf10ae474c22b842f0b9617341cb83d914bd05560c4818502b2040447888ad0ec2060c1a8833502aa0544198832d0372293452b86210d2e29ac3b6845b004613d20acc183030a0f4c56c8159176611fc2bec335066206e43108b5c88ff06141e98a6903062b64462815917661df4430830d0aae061c4f0847f176a) (ReplayFast.packedGroup 6 0x15542a88131175e0e348d184ae81db0624494818713c2079c5a3863b174e08f4329813303062b640aa85bd02f2025c2f6876f0bf600bc2448b1f01da078c0a881610e320d6a0f3c653031224a42de8371011e01540a08241048a2c7c5d9810f02c2195c0c58b6e8283023c02a81891252060c56c803302822ecc3088ba908aa079c452809d00ce01a43f441e7811e01540c389e106e20dac3b8830b04ea2dba0a0c5570e2e04cc0c48929030e27840c18ad9118a055401985f50b7a0dc40bc81850b9e116c0b086c9102a172c322885710b216c403b892b03ce0ac458f815f03c61a5c5d381b90a0a15fc413408f8266061c4f080330c1e184c5d98ba90aaa023c3b88141015f0ab40578b6e811f0624494845b048a00cc2fa808e82670554019835306aa0c241828133061a2d1c5b78bb70c1e2ecc13e81891252116c0c389e1006617d42de80a112c601dc280850710ae2ebc0b0863d0b961c8213ec1891252061c01189e083eb091422d81f4847f116c36e864484671c1c01941f98306061454180ff1605079e01780a0836f16f41b886c70c7e00ca0b0c15502c22ed202ac1550306061402a41658b7a0dc41b585b7016202bc13a84b316d905860c181850eb1057e0aa8183030a2e0455f810114ad05560c18185025200cc0af8189030a10641078062827f131c4c841178c2a1b2c31340eb844a080c0f340c7887e0fda05bc2450c71023e2d88638811b091422d87f880f700f420783f48067060c0c2812902aa00cc0f781891a22052c677805b007a3404000807a8067052c0aa8183030a04a40198d1107f21bac01e8d01000233bc03dc5f104661c2c0468d1a806700cc0c28189030e01ec49388df125e031c479407b80f601440758233011e0fdc0198189113205540c1818502520dc41b585b706ea0d8c38584391a3633ec197820512721bf426386e10ca20aca047c0eb046600cc0c3818911ca226403d80510296060c0c2812902aa344467785f1016e16bc2e08d010f461fd439781d904221c2c68d808f18c201b437a893519d2111c00f808c811f1c2c01980b702aa060c0c2812906e206241b1808f0642111465b82a5065e030c060892281d7052c0198183030a04a40aa8cef016e03ac0c4818511e234442f881db0f26472408b830d0c15045e0c4818511e2152c0c388dd0aea33cc0ed879922a6097c49e80af065a030432d40eb816e15d401981550306061409485bd0b5e0dc40c48363030e0c9c07588d70a960bfc09f876b113e15dc40c816305ce14ac05f846f04661c2c68d84ef054a498a075c0b70aea0dac01981550306061409485b701d6138c08b854b05fe04fc29688190ed5045e6808381064e15d41b88189030a0d8c08b852d103e07e40b180bf0186030447c88ef0d3e0a9208bc189030a0dac2db8549036e23f2075c36b06ea00cc0aa8183030a04a41b881890b8216dc1b183dd0836031c07585490a8a147c47e88f7056612ac37e40eb818e02dc1938575006605540c2837103120d8c07581170a5602fc06180c10f8a23e44778891054a19f434f8701074d03ae23780330306061409481551a22052c67785f1016e16f42d7837106c6061c119870b1a36023400180eb196e006c15186d481d716f42d78189030a02fc06184ef11f1031e05b83270aea00cc0aa85bd0b5e0dc40c483630a960bfc09f876b113e20640b1852b017e030c060846f04661c2c27782a5124501ee0198155030a02dc2de85af0312061c46c8915123223ac19385750a960bfc09f876b113e20640b1852b017e030c237891704661c2c277403382aa060c0c28129029602dc01983f91a2233bc2f88189030a018c0f7805d006e3184033806583b2448c3e940338306061409481551a22052c67785f1016e062401981ef00b600dc01e8c611a0201a4382403382aa060c0c28129029633bc05b8d1105b634040328c61006e30c4677806518c217c40c4818300f61e8c3f687f5224e445c39781d9042209f404483210032005c65b8cfb19d20e741d08033018e067203dccef0be203ac0328c190aea182c304854900f503ae424884b228e1cbc1f3827d03b101ee0bc8185030e116c11f8741114a227c413816102ca03ac1a6832700f6252a16dc183030a04a40aa818901a6057e67b8011186104f62638830816f02dc09e85b706d61bf40acc381040904f60c181850252055411980b7027a33bc0a5c189030a473a09ecd110b6e0dac37e8d010e16346c2f7814b07f204f4375414b830617041028567117104f6000808c816f02dc0ac82ff04661bfc0af8183030a04a40aa8d11183216f41b88179030e1c2c68d86e10ca219243628d17027a342c35686350c662c144b88b110a9617dc8e5885f0d121a1c19182b10ade13f43e8413d9a2e0bfc31881890306061c2e585e5055a052c5828971157624342a580af0ba6222409e42ad86e20dac13a414b8312060c0c382ad160e243c4b98abd0ba602bc42b85fb02950ab62de81830b6e17f432b86551562480c55a41598466057c3188183030a04a40aa8d110b7a0dc43858d1b055a2b7c37085ff0c922a743628d1715ba195c3568159155d0ab60c188b50ef909f6108818903061074156415f846609f405b815503060614094836b0b6e061c16d82e512de22fc586815f0df90b960c1861f11761df457b42db8e16))) (q (q (ReplayFast.packedGroup 6 0x6240c18185030e04144748941146e28ac04ec2450133116c32280310e72215a047c183030a1db40828a3880cf16f41b88185011e019c536408f80aa05542de8371030606140828a3900cf08cc08740558066023c0338054812f053c0ab88a901dd019e0c2818911f608f41078a4680ab060c0c2808f146a061c4a9818911f629a40aa8055012e053c0338069149e29ec312809906a60bf417d8a4714a603b40b08507013a03bc017818b148502760c2808f012e060c51a818911f6019c527806914f6189453481550372055c19386648133060c0c28155011e015404b8a35031223ec0338a4f00d229ec31281b90e2a055c0a78a69064e061c4a985bd06e205e404e80af02c202643e38123245612241f080ef0cfa1404362866b14f902be28382bf09fd02760c2808f031223ec0c3802312a5025e0c2808f030e254c0c488fb004600cc2de8371012e02740b087070d8902760c28189011e23ec04e8183146a061c4a9837106c613d405f80c1054a296a04bc1850312023c47d809d013e1d04915807714d2060c51a8327030e254c0aa867d012e058427a80c10186054c52d8a8107c21a7c0dc409780aa06140478a69030628d419388b102f2026404b835b05f6294c07f80ec812f061404788b102aa060c38a80968133061c0c2808f12a622c415882b714b6294c34b80ec80ab02740c2808f14d205540c18a35064e062447d80b10b2a02640dc80af0262027c3a0805524561d7a098c187030a254c0c4802311f501560c2808f14d201541808717030628d4193818712a600cc2fa85bd06e205e43a180770a9a0d6c0c082bf0ca61b140b040af811e06140c18a35031223ec0348a7b00ce293c0aa80990372027453480330bea188c3bf87b503f102660c28183011e28d40c488fb015e29ec04c80670c4a293a04cc08f030a02bc53d80550162153c53e818302aa154c098859514d20c0438b809d146a0c9c0c38953031223ec45881790e6e296c34b8161057e1f341ad88a50ef2027c0b38031018629cc54083a3013102be0c2808f00aa02c40c1859514d20c0438b809d146a0c9c0c38953031223ec458817900d21cdc52d869702c20afc05740b18162015207fc6910b9102c60c2808f14d20c0438b809d030628d4193818712a622c40aa80330bea16f41b881790dde21e44418885245624ac15882bf056e296c0b08a530d2e06e42bf83e1105619f428087830d8902760c2808f14d2060c51a8327030e254c0c488fb1162055401985f50b7a05e42d1859d08aa116c09881f90c22183402a80f50dde221449582bb05620afc5218a5b02c2177c128408f82aa00cc2fa8183011e1d5407f8133026a02c41a7867102c2141c04e80550eae112443f8489028202b4078414182aa023c07f81830312242c3aa8133026a02c401985f5013a1d5c02a84491106200457288810b620c945548323158a00bc54d85d10b96178432281f8813b0554047875501fe04cc09a80b10ce205842838183030a0ca40dc832515520c8c56282e10312242c17f80330bea05e431081f908b60504086861315d615540af885700ee1ff4415809d080610a43128af282bf06240c1890b08b602da0a0c45b03ee1e9c0b78077109e028431e802f0b96174454d41358312060c0aa808f01fe00cc0c2871b0e2e07e4583860d0c1e018a099c1890306055404780ff121608dc1228aa903f218840c4818302aa023c07f890b048a07e40198185047a043430786de8163060c0aa808f01fe22f417f875502f2061405885970b3613f428085070a0a2bf457c816115ca1a543df81b912561e72058c18302aa023c07f88bd0eaa00cc2fa818501620ac415f82b7158a058455b8697037203b402a87570892220c43c922b026615e457e8699036e1f6c0fc41338312060c0aa808f01fe242c0bc882b08b60f840fc867d036d03b62de8713089902c60c4818302aa023c07f890b05fe1d5401985f50b7a05e40c285c10f9a24ac262835b0f4a16c4442880115ca02c407687d10eae15542a8813115f218341c681f907b6172c0fa40ed82aa023c17f80330bea165431c81f901da1bbc02a40ed8306055404780ff05fe00cc2fa81850c1e07ec08640b18312060c0aa808f01fe242c17f80330bea061422a845b026207e430681df00a9023e0198707011d02be3e688a50139023e0c389e1016205842838719015e04cc0c4892903062b64462815502f206140478bb30b9e04d45db8335012f26f40dc408f83062b640aa81850afa02c40b08719015e025c0998189006617d40bc8185011e24ac0a0888500c6183402a85570de1023e0c389e1016205842838719012e04cc0c4892903062b640aa80330bea05e40c2823d046e2d1c5ae808f0c22188402a8ba90372155c37884550afe2232058c0af012e04cc0c48929030e27840aa80330bea16f41b88179102a08cc60f86c90b9607d45d9810f163e00bc62940af812e04cc0c389e1006617d41ac82bf056e05845b780af0cda19bc02a8baf016205f2057c18713c20afc0b082b102be23142de8286812f061c4f088c50b7a194c04b82b1057e057c1438160812f194c0c389e1015e062449481e7168e08f4099818713c205540bc80ed0b42166c283809702c217ec40a835a81db16dc32981891252079c5a3818713c223140aa85bd0306061431d8ba701da) (ReplayFast.packedGroup 6 0x3d6101847c81df00f42d640ed8c9a14a206cc64d05a103062f983e680ab006c02a40b786820362058c01d0d0902be0208692813f145c0f1409d86fa143204cc01b0389025e24d808f8da6131c3ad408d8c7e179a03bc45f072101ae10e81ae80cf133c1cf4055853e06ba029c24704610126107818e8067092419f81a1046100be0c18185006617d40aa8055005e040c0828053037201242ca85990ae228bc0338a3b06021bbc44085b1030a06240c188e90c3e02dc51b4067830606140aa8053037201540178105020622ac4de4049830606140aa80530372019c02a802f0206061c08289410a0e06244748719006617d40bc806b069a0c945118077009228ec37788831056116c3108a36809300cc033871902aa01540178103020a060c0c381851282141c035834d00a606e403b80490f520b841a8818911d217d40bc81f7011a043203bc183030a22ac2a489bd147501ae0c1818502aa019c02a802f0206061c08289410a0e06244748719006617d4035885900ee043417e823d009216742a48547147628b43068639146d012644285f5030605e40c285a50dde012451d4077830a06240c188e902f201dc2d2845508b628b43088a3680ef060c0c2808e80d7019c0aa8055005e040c0c18187030a04144a082bf031223a438c803302f201dc086806b011f15242a38a3b0c2628b2035c155030a060c02a802f020a05e4033871902060624474818712820afc03b810d0a0e00cc2fa806b14760236307808d146d01de17e823d125501ae033815500aa00bc0818183030e06140828941057e141c0c488e90e3200cc2fa817906021bbc4958883048a08f44158a37021a11543088a2c80a7019c0aa8055005e040c0c18187030a04144a082bf0a0e06244748719006617d40bc85730652014c51d854906021bbc4418885105624ac22a845b047a28b451b86110219014e017832900aa15cc03381550206060c0c38185020a250415f818911d21c64019817900a6151c516860d0c2628dc086824505fa0a3a029c03302aa01540178103020a0124194857300ce060c0c3818512820afc283818911d21c641b8817906c61f3c2d2922b085a0f8433e8681144e008c07780bf054901260c28189030623a422a845b145a183451b402f80661c1c02a8155009204043b080770066055402a8053009204040c2854714c21514532818911e200bc535845b048a019c3b082bf0a0e17d4035814f01de0c1c3ae4077830a062401188f080d706240c288f108b609142de85b7013e01dc42b86450b9a12d41c68a5e80a706240c2805502aa012408088f1005e29ac22d82450aea019c3b082bf0a0e1c640bc85a50cd2008c04b809e805f061402a8155009204042ba80670ec2141c38c80330bea05e404c802f147e01ac2d28827105619a43fd888300a6291404e808f14c1014e04c81850bea183c029858d0316294204ec189030a23c42de85c1047a02842028031070a297c2f083da811f02642fa81850c22183407a86ef00a501ae02a8155009204040c2818911e2019c3b082bf0e3200cc0c18455089e29845318611148a187c11e81b9066a01aa017c03302aa01540338761057e141c38c8101030a062447881790ec215d404c808f08aa298430680530c2203d401782410bea01ac377815110fe12240774099830a15242a380530c1a2982047c02f0482025c2d28669013d01ae0c4818511e217d40bc859d08aa2984308860d01ea014c49588850ddd01260c1818912060554019818500d61dd411e8237021a2a943088ad108aa1884024406b80aa060c0c28a290a960624481806702aa1d8415f8719006617d40bc806b0372012422a845b089e2b4456d8ad30c221834311810d00a62a9418486ef06660f02024c15500aa060c0c281b90ae628a42a580670ec21c642de85af06e20d8c0c387130dc619440b28049017e0a94277860680d701540c181851452152c0c4890300ce05543b085070e3200cc2fa8179011e01ac2e5863f047e2b6a035c1830312240c2de81790b82027456d861f0ed2188456987cf0b4a2a948e9866900d610bc3d08397013102762fa81790119023e0c1815500aa1d8403380330bea166429285710ade2b4c56b808f0c3e2b6c0c18189120616f42e08331016e215c400809987b22b3a047c1830b3217d42e5808f0c7a18fc56d408f83060614514854b116a17d4427854d089226f4029406780aa055401985f50b7a0dc40c48183030e019c08081031206258456e808f0466078c364810f159e172c56d87750131023e02a815500ce04040c1810300662a54383815500aa019c0818187030604044b08189120600bc1208add006617d42de83710d92023c05081830312240c1b885bd0d92023c2e5818712c200bc12085b70e8a01dc24487e510ae193c31e8ad515b6177456785050635023e22d845915b61774567406780aa0554019808f0466019c0578761031206144788a3f005e090415d83710b7a1b242e585f50c7e027453540af86e216f402a82330d92172c0aa8033030606140828a1f015e18fc51b40af8306061c0c2815500aa04144a0818911d200bc12082bb006617d404ec64506c22162033c15500aa023c1b885bd04661b242e580330bea019c0f180af031206143b088f114d6027452f40af86e216f402a82330d92172c0aa80330bea)) (q (ReplayFast.packedGroup 6 0x44e35589a280af004c02b409b8ac21594089405782ea015c1e1809b025e13b228fc49b074513b60018007191e05e2097c013029611bc09782f38016000c00381c1035a10e43a3851e825f13b47b085491ea1026e009809a815f30cc28c409b813602bc0038c8f0a3102be04d8307017e11bc057409b802604bc05f800b0006153c27e81c106c60dc40d682a50872026c079412f8006153c40b81c1035a09dc112821105e60d3c2f8812e8a9f0e141b6454d9c0e029470443c3878605d22a5cfa9014a401a2a4c5f112f10f0e009852d0022000c1fe85ef0786126c2298e1c8a8f132c12081c28a5b004c295c0111c2914a60098f3a82070894081405782ea11bc0ca8057029614a40098003000e02bc0528c8902f114a60a5800b0b92004c29485f10a5502be0058003000e02ba295c5290006001c326852b22ba454c52e8c9702f114ae0018007196605e2294c003000e324c0bc40af887205e407985c906c60dd42d785bd015e08c4277869b0c5d149635f86768a3f10e40bc80f30b9216bc2de873e83330514089405782ea015c0cc8013065e149405283fd0bde002c28f849b040a3cba292c05702ea004c292849b08a63c62292c057033205d4009832f07fa17bc28fc003078506660ba80030332147a23fc80908fe203a28fc013000e147c26283a68a3f3d74005800723e23e2c8b7877305c646dc22b8f4c80af05d428f80130a4a17bc00591f108a63d9c02b8f648a4b05d428f85ef085d147e005851f0be2004c7ae8f4d02a246148f884531f163e2426586628a3f004c2178f5c8a1b08040c940578936015a0ccc5ef07fa0662192c42f0649141e0078e508a0b253c12f45018022382a27fc0111c1d13f640b81c1032216440c744e38e120672012c6050049123e0e0848e82eb138c2f884fd02ea13f427185ef0be2001c8508dc50a3113f600591a289c7004c27184f58022385a217d177085d13b61c285cb06d9138e00980a909c6004470444e38ee61ee439780111c1e197c00380111c1a309c28c41758006001c0ba8178898b1464100824489771114116862a894709cc0c9448f8322063c0d681ab0c0a0cfc25c8206885f0a2440d844b033905d60a58d5c810f10bc02a80870346163c0ba447fa2461ee432f44599f4e0a2480b4457a2de0a2c16a881b03da098c22ac21122620642226c44d014a029c818444d9f4a02a47f244498f5e20bc4e24087834610bc0438054826317cc1718527125a12dc079841d02620dbc8de443ba152029c7e2442f853e13a40ab81ad06ee0382216c0111c2510a60098f408837099c40d44058a7e01ea1f1c7a307c6042a201c4e507db110407943e98a7e0fd218ec31d0db50f862f89088874f17bc1d343598006001c1ac43d38a4e20d21e1c89d096e0ebc07983b3083a216a0ccc52703310f064388289075707a416a880c874f17c47a643a389960a344f4883a87331ab426583be87272a4423b4359872610ec057835886db000c003843902f217042e1414b8006001c0a5817885df000c17740b78006001c469822d07aa111405b809284d30b8c134436187ee0d841f941cf8ee61cbc0ed81cf03b90d861f683d706ca264a1adc4d9075d0d6625183f6865b17bc1fe832c86ab3d7c0538f0c8213003c74240b9817204221a9c0a9014a3f72184c3091ffd0d4678480a71e790d3e78580a51e3d0c1e1838f08869b3f2405390ac869740a40538fa285cb132441040fd81fa0b9219ec0cf020a09820a9c3fd0b8a450c2e3847102a5086e3d5821a866b3cac0548f8c86673e0c0538f1286630edc156432586620c940538f06866303f40548324865f3c9c0528f12865b149c345832789361f22192cf15014a3ca2191c41d0ec50c6e38586e2862b126c2da430d855a202c2da430b8992126c3ad82ac82a30a243c287b702a10c0624e830086130294822425384a60cf2183c0a51e390c1624f85b482a3001c0a8430189363d520f3c26703cd0bfe144829084d3085c13442b38a7e0fda037c2b3029e01ba161c1af058606aa17ec0111c3101be395806e85e73c340528f2083b70b8c0ed42ef835a0eac0d542e79e32029479742e5817e1b3a158c0cb019e0ac407841658fc6203c0b242e19e5a029478b42dba24e1b4a168c29f03590b1e73d82bf8026384a15dc49f1d090ace26483a0855f127c4d842ad89920e7a151c225035d0a3e28484b080bf016c02f856905a50a1e01382ef0b7a13b213fc3b3096e0e3a13ec05b13820182128c2cd0d9109160c289b8843b0c5c18a821d06d20c5c18a80a300b509068b98474847f157c030423d913620ea119c3470d450876030846700b507ee19b802683f306bc34181aa83ef1ab41df41f5851a206a0f3c2e304bd078e2d385a90969077e2d985b90969071638586d8837310cc320862a836f308c0078c588303149c1f4417d8bf203320bcc43907ee128c1f9416f8ab215841fa4167852a067413f883a82cb0e840b0c41d0fee0fda04bc3b7012d057e29d82af05e60fda0aed2250199055e274801d075d055625b851482a3054413041538bde0ff42e284cd071604cc1cc85c682a3067c16a821103d905062f98136826b05ec0ae41338bde273206dc03901b504c62f98854824700f4399410f86fa123a086c3c506d9040e16386b4820312ec1f940ff82fe0d2a03bc45d00ed) (q (ReplayFast.packedGroup 6 0x19d207ec6f30c3502067f680a520710136009804d01fa13fc00585a123e204bc2a68205098e21dc17387df093627d2026c013020a0204026800b000e13147a385f109a205468f88f668103004c0a88081009a163c7ae415180260134003823f1ec5020602680810aa504160268596810301340098408809b004c0a88081020a131c0b8804d03a620844039127103a0ae400585f31e663abc2df82050382070a0e9c171020a02040e98150809b05c40a88105098e02040e983d31042201c89388770296013470d41d380163cec0e98f850132126c1028f8883a7000c65284fc82e305440e98105810208c415c800b02e217cc08242b981fa15fc2b442318102002c0b883d323e208c20b8c00b23e23e2a040c00b040a020204cc3b7011d020615c81510102131c2bb809903860b6c1db81711e8614ac70e87e310ed0b6e7cb8f3f093611d4295880e8387131c7aa8f5109360edc4c340998572054404084c70cfa15dc00182db05c60ba42f881c3084a13f40e0809906d621aa0e1c00b0b92001c7a18f41093618fc0e182ef883a20c2174c88f05de3d0a16dc0031e66324c27e42b982a202040e9c5770016074c0bf849b040a3d5212dc7df0fc6454c120d1b7079505fe263817e83a70c0452e838705b61ec2040c14b0aee002c0408549020b47c47ab408182a215dc0e9800b000e47c47cf8f991f3a126c1db8105100e2014893913501020e720e9c00b000647c47ab81d31e8a32cc27e41d385c6002c8f8800712f217c47ce85c90c7e070c20e843f1d7e085c0e987950f6214140ea41d3a24e445c1ce84f70335070e1fb86d10c4d05c624d898682a313fc21641058b3611da07ec3db0022004c07e81050992153c2c685990f0a1edc43281c30aee05447ab83310a3e1f7c8bf817082a305440e1c5f31c290416008801309fe384a07ec013020a13242a780fd076e0cc428a830b0e4a16643ef851d0f6e21948bf857700f605c42f8814b1f3505c67ab89831ea903f62a78105002602fc2c685990f0a1edc07e81510be205742d3828d04ba098c0b880911f2905c608280bf0026153c2c685990f0a1edc07e815102e20576144819f03a609820a8c0bf1ea208542128f3281fb041405f80fd0026153c2cc88650f6e132400881cd02a2169c14681c30d1e1a3412e832905f60ae417487c30f8224948f9826f062a1abc40380f181e20572082c01309fe001c082825b0be208fc7be410581fa13fc2a78f8109960a3427f888f1efe19247c085c5239626042d140cf89920a341c385990e4a0ab43db87df0386470c08280ce810302041c5417f82fe11d4403880f222e1ee412084fa89c71a341d986ab0bd513462e287e1098e0e7c1c389b0842b0a2410a425b800e13147a5424184c6096c271417f898e09048af404b82fe098c12f87b10f66445c891804b033505fe0c88193036207bc268819a82f706440c981bf040d03260bd817f0191169e2d38f44881310247b145a7884a3e62204cc97081116961d982ac8b4716847ad8a1d1f01168679280a51e210c0626383008b3b131c23a459b8a3a01ea2ccc7e1230a0ab41c385b485df0704177459789fe004c7ad45958c8e1afc3394591851a1b9a2c7c5f30afd163626489b12396449c1c382ac8aff149c2bec57d230513fe23784fe8afb0e248a1457980263d3211fc07b081e083c11f809084ab095405145618bf211d22a9c0131e8d13fe02b83db802613fa0dcc44511a608b41d6850b03720f6a296c63f0bd1015e009805689ef06c427b45018892271a1b6c09100920d6613181b122c5015e02b84f48603090452e42f3851a132c429414b80160812081c6f30cf1015e02b814b020508c67ce8cb3081105d62d785bd09de15b202bc0570206065400585c906b2000c003817908720d8c1ba83f704621b4431740578026040c02b8359001608142b0405780ae0e147a082f306d905c62128500820714b40b881030a9e001c26285f302ea004c0058f5705fa081418041758be6004c05f800b1e663d5c21282051ea2147c7aa41038026040c2a7805702ea3e2c7c38553060e3d322a9c28b065e015c7c38a5d0f62445c2a9819c82eb040c0b8854f02ea15de00384c482eb17cc005834f1eae0a2c1028f5502ea0c9a081c1710026040a295c7b90e5e000c171826104be09dc13181af032608440f781d4820714ac02b81030be60c1c2bac0111c19040e7a08f872282001c656810285fb132c2ba847482e30bf421781708aeb0a240ba445781d2033217ec01305fa1402183c0070812080c12241718026153c17e8773236e17148c28003000e15d418381711f16115c79d43078ee646dc003812f08ae0c1a2bac0110a9a25e47064569865e25e47a642fd8026153c2b48575017e109417e45758ad2153c00885750732387a2bac00b0022081470e4425800610922b9c541005d05c6410852702e115a600980070ae615a42298575014a02dc2b045758022000c2a68e150262388a2b9c01300ae15c60088e1a8ad3080c1b9404d8812080c1b583710099159e293875103011586003820f01220ffc2afc21d04e9155e02b8e1a8aa706c4024454f801647c2204c00704061022043c003014a021a22cc28d08b114667c980a71e3513b66e98519214d0f0e6a4851920a105d6403880f222e1ee40ce844b09f504be79880a51e35) (ReplayFast.packedGroup 6 0x238447a821706e20dac1ba8363015a47ba01ac2b10b5e1704223836300a60dc40c48183030a0dac1ba81871ab234846aa8c69084e0ca448388e1041e01746b283f90bde08644d683e7096e030c3f68cc3222e038413b819d006a30da194c183030e04e40c48185041e01746b283f90bde08640188c3685630ac41bf91a305f90c9e649800f186d0c061808c4685630c9c1bf91f1050a114c1bf85bd0b5e0dc41b583750b92083c42682b1097213bc00189e704ea072c0c8432780720c5217ec5af06d616dc1b182fc851f060c0c28127051e172218ac183030a047215bc2b7193a003c61f4285800e16bc2db803905090c362d7836b0b6e0d8c05282fc818b053c0c180c515810c2e2d785b70ca20a162a082848603003c65242fd85ee15ca174c01b0b7a16bc0c1818706fe002c1c1823501be0a7c27542d98312060c35d41c58c9a07120b6c189030605b215fc3bd189a0ee46da42b78022004c613416d82da0adc48e806d12090ade0c481830cf50ace0c48183002e08b404442b1850a1944147c5af030606142db85410dae0492142c5bd0b5e060c1b585c106c600bc06d82f684a30dac1b180a9090a0bdc017409f813a027c1e48251032101ae03581af068a009a13cc041012509ae2aa8551119d09a601d820103c9097e2b284b283f70b040fd41db85c60d7c0ed4239845616ea11bc29f003606b211ac01b01b9086e27884ef0a160eb20fec1bd03fa063a10ac64b0006041c24541e184ba1ec4893806682bb11044d941358ab211ec147410f8ab214242c08042820f04841ca8365091901be2068390808f01bc023810f002610bc2f88106808f0a24023806f00263d2c2cc87850f6e0852087c5990b1a1e143db815c80df0044009806f0872078401e810507ee147470684530a7e390c8cb8e40820f04147be40ff803210d2078c7150269033e1c091a281930d4c1a540af821e0e52022c04507d1021602282b281070f34042406f8106132402680af01920edc198851500260c3418587250fb21f743ef84970926033c28e85231052167c8e19153067a004413c817101e201bc03d82bf1be901be2c584c9029e01bc06582b1084603fc24485d50e362092078c3310fbe470c3ee859f0fb220a400983b7128a10740378df08193004400980c91c3102be04184c901e20edc1988013061a1c9418587d90fba1f7c24b8493019e20a43b291232386454c19e827905120a1400880af05c6097c131826b0322041c0d8814f032617642ed81ef0d7207544338239043502be02681c31c8e0004057406f8992053c0378073019608dc07f896308b617520e1c3810c0103c60788083802208d404181c3003e0adc09880131c2908d60e1837f009a020c00f86008107020c174814f046a0b64134852885d3070c134808305b20134173858f1db90b9e1bf914c85b3020c171826903860dfc008804d007a003400c8df3029e10e41fb851d0b220e4c72c849b0762395a041c2690106004c79942698022041413482d905c61e442f982df8be23a6216cc1050106004c16c83d31ea50b66041857904d304140e1837f0022013401e800d00320adc17182690f220afe2f88e00856f020c00880131c190ad601e81788107070c1bf804d056a007c04142b583860dfc008804d05f600ec100800d048a03d415a801100260f4c70d42b5840200ec1e08e4e84df064c1ac818e846b0b8c293823484c317cc2f890fa846b0f8c1c4839283c30a2402341b9803e12ec2df81b9039f095c26d41bb85c6073a0dac6f30db1011e10080470756180a082c28906d903260088013020a03240dd81c10322098c0da8e0c83a700148f841bb83821ffa0dac2e304be16643db41058b960324078c0f10022004c70540f18022004c26482890b321e143db819f033a098412e823505b20ad40dd878f0f12249490c826f062a0c2c40383b501e103260268105019200440e1837f003e00340e981e1007a114c0da41d398ae13f20e1c011057d06d614684cb036a126c4ab854705c638320dac01f1cd204c474d40c9820a0324009845308de02fc27882a71f02132c14688c10409032608285cb0386126c173801300220ba40e984cb051a151c23a82df05b20b8c403880f244a445c42f87b9019a032412e82b7036a3cca0e9c49b03a60bf440787b906020a2483a90510be611fa180c26105c63d5a17ec3271d39074e7a282891eae0b8c13087b7230a074a174c49b05f60ba4265828d08ea203c3dc825d04c614320dac68f0d1a27cc0ce8715046a1f2c0da42e9839a0ba4193880f0f721434131825d051200ec1e142e9839a0ba217dc04709890ba601d84ec85cf070c24d810500220b6c749854705c60bf482542db807613120e1c105009a070c00882db00263e7c7a1828d002239a42a4836d1d510b6e1bf808318a6080423e423f85123962082c1050c9a0044393864d0b92001462184fc820b08fc00982db08a604141448f38820b193429381050de63df41fe85ef1186159c3f8849122a6282c29241058b2a0414248826310790b6e23980111c9a0a24008823f1d220cb41938807101e445c3dc825d04c2098c16a82e305b6024484d42dba3e2002422a81ec847f11cc118823e8573001427e423f80223a22118c38123e1074e21c847708ea147425b91d707ed070e0088e9082e30e041f741058c8e))))) (q (q (q (ReplayFast.packedGroup 6 0x61e01082b882f700840bd4185804213f20c1c02106c1057e010815e82f3008415a4175804205e2091c021024503fe01080fe82db00841034139804207fa095c021088503d601080f4815f00840574079804201e2088c021049d0436010810c8203008408040f780420442078c02101ed02ee01080ba812b008404a404f8042013a069c0210255010e0108042804f008401340c7804203141f983f7071a043c25f40c38042031429991df0002030a062c3c5080e0e42061c10f07ed02c602080c68117082412b818e804306240c291cf056e034c0108245000e279418587ea8113257436940698c9a1a92029c5f3239500de1c191f0806b19443f54033814e00c600a894c805f44e41f2402988160e42011c37d23e1008601880210046014c1594023805200c401085af0b82111c01785bd0b820f6433e83710312060c0c2836b0b6e0dd41b191f10e161ba41be838305d218bc12684b100460a1c30888c7112e22bc45b88c9119a232c135844f09f203c2017c0290b5e17042238031004200bc32691ff23e21ba41be863f091d00be0e98020805311cc010c021006e00c41598020804700d415f8d8e804300c4017802105d2006c8cf803100360ba4186800c804300c40f785bd0b5e0dc42db8363054a008400f86b5035a08440e08453234a13bc0ba8993096610741ca83f9004600a44ad8d791ba637146e78243194900a66a68d6d1aba35a41218c928047334c4ad8cc280430d8c1b882a503de16f42d785c1088e13cc0198211234a01a40108c5d19a6330c66b842722921adc3de4021804630ec6358d89099e0082011c02318ae320c6ee84c90043008401440238312060c0c3828d099e1e344e7892310f6008c61140698b7a16bc279836306e20a940c481831aea31bc6e08d551b56333c6d7828d099621ec04540338b5e1704223836306e20a9401780310112000c00280ad006635d46e08d551b56333c14685f301860a3c17e40338b7a17041ec85af09e60d8c1b882a5006631746118c6b190631dc14684cf07762e12019c033084e311c0348dc8815b07040d440338b5e170422385bd09e600cc1b18371054a01a46c08cdb0f1a3792044c36306e20a940d7803080670d8c1b882a5187630ac3c68c56805f00c41b8836b06ea0d8c000802f0066205c0448c2b054a317420086b500d2333a044c001006200cc40b80b1015a31c46238dc900d202246d540b1800200c440b8c69186e358403480891aa902b62f982850002061c0c1800701be12dc018823504ee00cc40b80ad0b7a16bc2e080b1088e0f6406180c5143604e2062c5bd0b82000440b80b107b2061c0c1800701be12dc09c80c5024104e62de85c107b200d40b68c770a2a31b2062c5bd0b6e12d40288390818716f42e083d918de05b415f8d8f024212ac6de841b194100ce01780070062030c019819106e20dac13a864923fd030e0c18187046a30ac0078c84815b00bc003800103de060c0c38d4d1af2331c63585f301be12dc056821103b21e548938089103a35d2056cc6b005e331c0188c3b0002205c6c080691aea0226058828480d316f42d785c1072e0eec22383d902d900be1b88363017e0a940178c3b001e325a017c02f18ae003c659402f817e00240f785bd0b5e0a3403484ef06020c9c2f9893d05aa00bc24185c880d30a34018806903de0c040448d550be624f4171803919f50226146800103de16f41b881870d6a264c0d682110c4a10740e086c70112022c64980e9186d022e2f9893d03b20b543cd802f228e2042044c9d3139e19fc4eb4069817e16f42d78189030617041cb844709e606dc03484271ba60a34267887a80d316f405f85af072e13cc062878d0072346a029c00923e100c60188009000e00e418585c8806b0afc6cf83bb187d00c60c48183006200d419082d9083a084400a830105620dc40c2836b06ea0d8c0c391a5061a0bf406e80df024a049c13b84b705aa14748de8d210ef6355201ac2b100620c040f780351a3e17cc02991a505f9014e65e8d2506e20d8c1508d2f1a3e06240c1818506d60dd418a82871a6e03b46a4828d127a0b5401781250a3a000c31b82a8806b0ac418080351aaa333c2f9805319f635540f78d7505122172029c2b1006a333c1b8818506d60dd41b181871aea0a8418a8289050e36bc0768dc10996273c0568a58806b0c0401a800300a602241938183030a049416a8068811300d402980050b5e16dc8d1854080d314740f782190ccd014e0018183030a0dac1b18068806b00c41808189030606141b583630112022c108841d006a014c034c02f024e0bda029c5af0b6e46b428e8183030a049416a91bd19860c5416a851d1aba1aa46a64035806206240c1808901161074108830106e20dac00585c904a200d4017851d040a47c413a81910362066c3c287e1228e0e841f586b70be6357201ac2b106ea0dc41b1836b006206240c180890116002c2e48251050e107410881ef05aa0a84076820504ea06440d8819b0f0a1e043f091230742075435b8d5c80630c04158836300a616bc2e08447006a06dc0c48185030e00c42138d2f042e01a447680ad11b501a610b8427030606140c3813900d2288c056c0ad194100c60f780c30432256c06082170fda34bc8938183030e04e41ce8031186508661fc86ea818706240c28187123e) (ReplayFast.packedGroup 6 0x1c2c10d4215842a09cc83984c920f509ce26584cf20d509a67d0828b1f4d095e7ad800f1cdd07a629c804282070d1c19c86da8013040c004818b009106d638786da81fb09cc0134009840a1bcc324867302060b340c78383001203f437986170c92095c0f48273004e1c3c36d81b5012a0bdc13483390c5d09a62ad85832451068e0ab81a309d2007414f805505a2178c31286a684a30a7414c802681e3000c07883ae8493010400c817484530bc401340e5882e010c072851304a1082600c83ac83eb133c07483bb05ea019a0f5c01b0309078e0868394820f0f2408341e1800e00820efc1df1e323f8424e8ffa83bf077c78a84a11fb9077e24f849b1e1d076e17686da83ab3d7c7b2849b1eb1040e3248102836b19240da41a7934227120c6c0451cb9026e2d9809a82ab10c41f94107875e0eb408380f082770ab41d989b50b69047601e8100822b110410441058996158444340f785960b3c0c840ef87020dfc74440db8e220a741bd40d781ae0b7c73040d78be617bc73340bb835a06440d581a7031d02b611485ba80cb08ac15e8343035d017614681e0809706fc14c81a8808b0044009804500963834100803b06e5014e100826905aa46c2025c0130022012c029804d142a02a4077405380a6004c00880450096383c032805d1c320e940e0818503de082c0c8801f04c609d470981db0582150c704835700d20b741d98e1f047e285202ec0130022019470e804b0b9602b470983b72396171489384cd073a107402e8a15093646541bc851d07f20f7c1f88e1480bb004c0088065070a012c02e89791c1102b60298045070a00440098993071e007c92a845f0ada00f401c85111c2a382405d81311429019602980130022011402580651c3e02b470c91cb12f2449c70482dd0072285406b91dd1c25035e1db86d2815b011403ac187040901960328a1500ea47c4022849900260044025800512f238244d580f680eb1474008801304623854025857c80cb19248d5405380a612dc0098011008a012c03a8e0d01ae384c28a8e19074a07bc0f5820f015a386c108806481af004400984b700ea3834022805306fe007c26f8a15009a003401e80391c2a38240988e0e80a712dc008801300ea014c706407580260044022804b040200ec1d28e190a2a384c1bf801f001a0c1c2ab40538022004c03a8e1b008a387c0298e070096035c70981551c3207040c8826303ea383a06bc0450022004c00f81790236385203ac011002612dc1c280450096083c1d28e19008e385403a81b90a2a384a03ac013002201141c2820f074a01240de804b1be201d405183f9082626b470985c3083a1d2a051c0630c3604ec0ea407588da028c233861880970b6c0258e0c80a712dc02280110026006c0c28e1900a6285403a80d71c3a126c23a8807100a217c417883b098209dc13180911c3617c41518e0c81af0b6c70685f302b2385203ac04d00260044022801b030a386428a911f0ee6171470991230f7246141bf884d08f2383c0068e090a4e197c01e803b1cc1014e0098011008a006c0c28e19096e0e0c05384e1001a384c01e803b076e0e7c70a8e0d224e014a02ec65101520b74281818d007214f428481e303be035c25a80db022a159402e807502390116008801305b638340228105049238542f98e0f1c160e0c2178979028204ce7038e0901f237c2082c013002201147078e0b07060b6c70680a70152381c70482e323e2387c8b781050be2386a077ce0912f2383a022c0110026011416d8e0c808b00440098045009717cc2f88e151c36011e361840f041e03bc21f846d0c31011650a80130022382c707804d026638541c0803d008e003470380151be2085c01e80110026012c16a82e31c1214fc022812d00b21cc2099c0110026383c0998e1b041e09bc1458e1f04ee041470383ff009a15fc70482bf028237c215fc01502d21f9c06e84dd01f50ae63c383230fcd04ce00980111c1e01348e585c5106a04cc1e991170a3a107470482b91c2616642138e071be20c4c3c382d50422012a15cc2e7109a37c417f8e06856f0a941ae8274856b285473f800f1ed90ace7fe8fef02363fe2158d043207e046c81d41638fc2451c4d340a181421ddc0b14189861e0622154c5170d8903c62c380f0849b061c2e44249807a057a03dca93008501de133844909f500a603d86c30b06103c0148077072a1444136804284871ab440141a7834e090a0f5c299053a05b20f4c1eb03d2064c1ff824904990a861458534851f1c2c37484d50c86129a0ebc287032e0f1c273804280f30f5c1c7845d00f105de2eb8192824f075c2b6411d824e05dc09640d780020b7428184d701ae12d42b2811c850f00741d6428593421982069c0f30e3a034a135c70b0c51044619b811084a30f440904177867605da127c463008509361878339004d091600f81ab0f5a06440c78243867e0092080c40d020108fe25286d2836f12ac0db4235851a08fa10cc5870b1218ba10acfaf1f72131c7d842098866010a103c419072907fe4c9871d0b06010a06fc01502d2037a044c4c70f621edc8939185011107ee8c9851b09220bba0eac56b063e0b4a0e9c64d0635041e22e83cf0721008632584ab091600840834025804200920dbc0210429043e010810e831300840fd406b804201aa041c0210105)) (q (ReplayFast.packedGroup 6 0x346068817087433de4188c00f1d150be6293825484f317cc2f8910e8303060429382f8823f13242e289b10fc2047a0f3c1e7101d076e37d81da823f12442d281208167132405940d1802e08b41ea80b1087e09e408f831101a10e7e0078e5e87270eec4ed4067899e138c033438f899e115a1c6c5b30b7212ca155c3b707723a5a113c2810729066628986a082c312ac5078875055501061c08041225d055e2e291850992058411341278072105c0cc4087810e055c274829f024d0e2e25b841d23bd0e260008106870b127c1c24387885e3f0a1c2c267034d09be144826e82fb11140be4221844216ea02bd1a500ae0b9a1bdc5f30bde42aa120c7b904810de60078f8482270a3440d8113077d0dd6727800f1e750dce0078f0a85a30b4471843719c8e0dbe0078f3286db396c0078f4685bf0b7c8aa436b801e39c21b2cf4d04ce42921b1c04506c339f41afc00f1ed50d6e1d38f8686b30bdc7384357801e3e2a0f3c7b903cd06ce1e281b2821b04347434353808a38dc0078f22869701141a4c3271cb90d1e02284d284df24f40f7826e868b1e7c225881a868737dc0078eb0867b38840078f08867739240078f348673003c7b04331808a39b40078f58865b39640078f44865317cc8464327801e3d22143c433050d08961b482248263007c0984105808a0412072c41101c90c8e79f800f1ca5086e0078f6e82fb0064469862f0432086a05ac4cb016702d44298475016605f2190ce0f00223d6218fc5f3063b149c1664313a186029c7e7403f807e0c4a18dd1f11c5d0c568f88fec86270dfc89e406f8e161afc037430d898e13247f1430b9d06046c7434307a3e23812180d1f11d250bfe25585028013399c0048e6885fb47c473c41d38e1620b40e942f7801e3d7206cc64d0e160c7406c42bd894a0af217ad1f11d7d0bc63f086b283bb17cc0ee42998e160a6413542558bde0b3206cc70b0c9a074c36d855d0df901be06c86a3096e0952027c04f00dd0bbe8f88f7485db003c72d42b7901e1f8c139c2730b3905562068155056d0ba60078f2883a30ecc0e842df86de449216ec01712990b6631f861685a71fcc2e24111801e3912061c01f022212ec06185be859b0b348c142d1801e3c72167c37d07610b36248914f0729067688b91270e1606740cd8277042203b4191862e84ab09dc12a42cb893e099c28041ff83fe064214ac4910011038e06e848101c508fe1dd823e80f301e41c8425b88322642128c251004e08cc35a417f84b605fa147c4c707760d24359417f82fe09ce4dd86d284b300740834255a24e445c1cf869d0339092e00f8184849338ec0078f2683db0b8c0f640bd841e02f211ec391072a061428883d8839f12ac325848680bf129c12c805e82bf0a340af41b388220e420bcc5b30b7212cc1e2812082eb13941394155808205520afc23d138d043e0d389bb048502be08780ae821b003c7ba410584963aca063c0451c4e003c78740c38bc2073a042c00f1f19020e02284390d8602140418123049d021621c817900020fdc2988537003a05d40af83f3050e010c0638521008a10e404186c31ee1020e21c817900020fdc2988537003a05d40af83f3050e010c2fa8083020a021425b84bf021a059c15a84cb0026030a0b3c00f02cd021621c817900020fcc1fb85310a6e00740ba815f050e010c2fa810501060214007840d02cf0114743414f801e3a8a082c28f0e16136436089e2810b01140428083087205e400083f70a6214dc00e817502be0fcc1438043018e148400e80c3801e389a042c381040a0114041843902f200041fb817502be14740428249003e053c0618255056a0a5423c8807244a115c7428e371bf2127c082414f8bea10e40bc801d02ea00040af83f307ee14dc14381b2810717d421c817900020fdc29b83f302ea057c00e801f008a053c25f8083021a0a3c7878f6d1eea05642658166829f10e40bc800107ee14c429b801d02ea057c1f982870086147400f8085049212dc26c81b301863cdc7878f6d1d663c8c7ba8479029e0a544f841b38702135436885c882cf3cdc7878e111ede3dd47b981b302cd017e253825306d2017a143c5b908ca118c37484ef097d093e0078e8282df0a1c0cb84e7049d031e21c852f070200040af80c702de081425740c38792048421c80c28587001c013821d02f50b060de81bf004d0afe0de81bf01fa05ea13fc24304fe15ea15ec4c710390a4e0b785110085034e06986a082cb131c0b241198bde0a4a060c119017a10740604105829e041215bc007232601bc28d816f0a2210f402141758006001c0ba40c187f20302156c3c706b502a67c880a91e5d09a60078e7a84ab003c725424b801e37e2123c51d03a503461a080d0844b091c125805e81cf0a7c073420983821eb20eac65303a907b60f6826883ff0b0415b4077893e01da0f6c0bf08b106ae00f81fe81bf029406f4111888a0822066c46b04a9032e001800700db0a8c112837303560b0c08881ec8057201c89384c90d66003c015800b000606147b080cd23e23e62015c8070992003c0158f35019a002c016d1f11e8900ae0079117244a449c0018007073e0e84016802b083a06740cd80cb051208440a6806d01263ac2066d225224e0e7c146802b01990a66230862e84e7136402141d583aa127c25090b88437) (q (ReplayFast.packedGroup 6 0x2f40108a0f0956078402982ff014e017c2088121236e1cbc1ec81d1013a142c20e8673039e1b340ca82cf0c5a08440cf81ed03b901ce02b833080df1bcc10782d880d300cc324806e80af0c0c01940538fea1f8c019864b02c100ee01d850d07f6157a020c5ef006900ce16d8032806b08048ae877322a646dc1ad8052806700d4019811d069500d60198047006601a401a807700e601042f880831ef90106058842f026e070c0208eb5003a3aaa020c05700823c4203bc033006a00f4034838100e601dc2f891f11f3a05940678f8e80ef0e042178979026e01da058c04d064901de008813280e700d4034803300e617c408e8f7080e70e042178979026e04741f84035806a0cc2034c013006601cc08e806901060f0a034c0c900e600cc034811d085e04dc4bc8077010602c47784077826e10bc03b83e680e703240348033023a00f41c091f100e617c414c816521dd01ce2178345026e25e4039828b1df202c61c080b10a3a460c50380f903bd0326067803280ef10bc4bc80c880e710bc1a289790516032477c80411fc501a6009803300d200d485e90bf217217c403e81370a3a02c47744069806600d485e85f1026e3ba429d80b0806b0474019c0730696065405e8073006642241b290a51e9a00d4850849f00d2028423990a700ee0bcc13d82591f8101a6852849f08360abc1428277051612dc3558069214d00ce03981950066469405e80dd01f605f47a7842f063a3c2c4268f1e81f7065405e83e900e600cc8d280fb109a060207dc0dd032a02f407d40dd80e60db2019c0730066028c0bf839f00e600cc05180dd02fe00d4050816882ff05f41eb8f4a82d30b5c0adc00f1be90376051807301ba421a051c049041e1064051815a81bb078c1d5403380e6065405e80dd22823d1c7a5842f038a3c2c0198f4e81bb03740b4817f032a02f40508073052505fe0ca80bd01ba05a4050837d02fe03e4039800f1cc60c74719417f80e60e1c0bf8073085e0d148ae8fc91f9609dc41f8267093e0abc330819b896e1aac0344181801e0f94731416981ba065405e803301f7003c03980d7085e388a06ec07305d9036600791f11d0d03068f89112802b05a405280152396449c15c87e701ba084428791cd01f606c42c2407380e603041b14073832a02f403940a186fa09e4130407387d601cc06083b880e7030403983eb06fa25e412480f9085e3c4c0078e2a80e703041ac40718be6447c41b91232396445c8b29127042e1d2414891c106f60b4c213899723f62b8c144828305c615bc038807308a208ec05040c181b217cc04880490592447c41b91cb222e06c4109820f033608440ca80c1039503660c082f501b10c6e00780111e463c3c4268f6881b30c6c2f9800f2396445c8ae915306560f2c00882d501b23dd218dc5f32396445c8ae915306560f2c16a804501b23a1a17ac1810be645748e5814122a6445c18c837d07960c1c00782f486330df42f991cb222e45748a98979085e0f2c18d800f07a603e41e741818302024402482c904ea024418c8331041e106430d4181866206040a08342830346942f983f503023d7c18e8f208303457488f917f106e003c73981811c690fd61be83f507ee3d8c7ad801902a3046c0a843f7801e39bc73b801905fb046c17e43f586fa03e48d285f307ea3d7c08f8f0c87eb003c739811f1c490fce70980111ed10fc67878f2301f23aca195c5f306550f4600783d0849f004c127435f808a0d7a085c52702150fbe0228e7c87d705f41f4c00f01ad0f961f285271c65089e113839087cf3f740208ef287cb01f473443b9877204dc0078eb687c73a240078f76838b0df416b831d023e071475743e1801e3d3a1dcc1371bf9075e0eb8e7c817b02f41dc43df85b60d2a1edc04504d23da2163c00f058d0f5e16b8eae84f347c413c43d3a3e23cc2059c28901650c6e18d80f923e239121e8ce291c7203e46fd4135806e04d21e7d1f11e3507161e78f0a833310542568394826b07143858559026a066425843cf81f23c7a1e6cf4f001e398a192c97906490aa629682a901190ede04190b6853342542f890f684d705b40c74119876e17bc08c851484a709ac14c82528787423c2f890de82330464238883487830c3423c427ba14617bc85742418e1e1b2c095861681b31c2c326827b01b2064a0b2c24102c90efe38684d4877b427c2f990fe87731064107804907fe1864045c08b03950a4e217829284c3098484d85ef212d0ec61d88773026e090477e43b18842427a149c37d2132425c18e901901f23efa13cc3b1052605fc13c43b58bde099205ec41901790ec61d885ef052605fc85943b1a14205fc85343af885e3efa03dc2ad080601ea1d5cee505ae42220c1c01d1526060c2c98520843f0844117821f004e20cc1d4435b842246ba143d1a5050d05e68d2817882fb45041ad4125814a0492093c5b3024d05568d2817c816b0a3405a404f82aa013a02fc46500bd0dee213914a85e3171426782f08653397c0078f4a83a312ac50781d10241076e38581da85270dec85085f12219078e0f185ef0651078e1f090cc83af0eec87340a3819a028a0d1c01b0e79060e08a81d681e3099c4ac404f800e146c206804f07e9031600380c5030610dc078829303c5021e0d18086874b15d47a441718ae23dc2092c1690249) (ReplayFast.packedGroup 6 0x248c140af801226c2050c0090e090276004915c8133002432f409780120762049cf43001e395a046c009023d01de0048772805f00bc5024073800a3942038c00905e101a605781aa80cb002420f405d801212a202bc0092395014e00488d0806b0024132403380121712017c0092301004675e800f1c05002616d91a50012004403885f307c10046017801100e217cc0348373001100460198035002201c42f9805306064272029c0710be60024229800f1ea900d600880710be6423c2299092806701c42f9805306fa01cc01991f1002201c41ee803100ae132c01a83bc80af00cc02e8057100e11d4248820680bb01cc019803106fa47c403885f3211642c414689571ea1015e42f837d23e2004403885f307ba015c1de8965210d015e0198073006200d2008c0090022015c03b80710be601748f8837d06950176019805700620e5c02e841900c9017603885f300d200cc0048fbd210a424484a809107760172039c0710be600141b7800880e3002403982f700120044046807300ae00cc0388453234a11cc0348fdb21d6439487480310996439c0af8f6a811b01c402b801f020e00cc01ac035014501ce041807180e600cc20c805700cb0e441ca851100661fac018807107b1015e03282db000a0024007805680ef00cc10180f503fa064c0758189054501a603b8069011700141a3407780ee00cc01380eb061e024203bc06900ee17cc1a5407780d201ce032835f001101a6019841900d101c6019846908be045a034c033017a009c1068176804f006c4d58239004e0a5c034406f9da23b3c769828f1da901a611c82c103590196023803280af3cec2f98f3280670b6c00480570be2004400780331ee1017e08e904880bb098c02e4057806600bc029c327001100ce08e8032809708ac40b80648083126415f826a80670b6c1f5402f80220022014c1bf0932012c0ff81a880130b6c004402182720bac1144009800a002408e8021069617c40228e828043011c004c0210052035c2f98e5b1c1a469473180311cca002472f845308e639a4735849f0746388c01b834a801317cc0188e65234a398c2f78009005d00c6126864d006100267068033001239a424883030de6192472e8135013239aa019c2770596255c73584c9053e388a017c5f3234a398c70683d51bea109c01786490c9a39a4735849f027900be2f987eb031900a606b802100523a748d28e9500623a5c01780ef1d12081474d80331ce100de11c8245030606fc20a86f90256186a01ac1b911a60f54116815501aa0b72019c2450362011473e807907660724420883f01e23852018c24d038219240468543055100be8d28e95098e00bc12d8e7c805f3a5c1558097011e0a5474d40298c9a1fac1f740219c8e17cc7278e47004217c472a84051c6100867238021008e17c421440218042391c2f8802920ca17c40178231210500be2f8808320de131c0fd4029870208140108e470052419c0419061070247c483490531e6e079c3914021819e394200cc199093201e400f8a93078e26ac02183ed043208ac09584a3004d00560028f3c8027469400c82e7012605ac0554005800a0e0402f4005806600140378053000b00141b182db002600147c38f5d074e3d342178549026e3c4c19780311d6d0016009805702e2015c0388013006a015c00983f30042015c0098037008217bc0198015000a054c27a40058bde00cc324870f040a001408d8f750d7e00ba020c04105b615d2020c2db1e9100de1c1805e805f00bc3518069066e1fb40e9402180ae01c4009802102e200d62f7803506fe0e5c1d285ef085e05042a4831b0265008602b8071002600847b88f951efa0b6c0be8f53114e1454217814112f2107425b8f171d763cb43c380df0fce0b1410f402180e20104009805700e200dc0108f491e9604647a840218bde10bc2a480210636384a010c5ef22ba454c8e591170796054c0108f74806f004c02b803709ea3db201bc01300ae0e94009805700e215240a085ef085e0e0c09980370bde004c8e5911700e600441508f6e80e7004c7ba80111c3d01c602b80130641017e102803280a700cc0ca808a8027004c2298032805f0cfc11940218e1600cc32391cb068a067413b81b10d46063c0c88aef04d619b408182528027015c0098362802b2c240b6826b0326071c07e401380660054037801300660b6c32487eb0695004e0108013006619243f582688043005401986490fd6093c2f98033040a001408d80330c921fac8e5800f002601a4743401580420054163402180e6005401982db032a02f41308021059e00bc14983b0805f01cc00a82db032a02f4130837d026e10bc4bc83d0804300cc01080a705b60ebc0198021014e0bfc0db8195017a00bc08d8fe9206a0b8c137402f80660b3c0078e92802b00541ef8195017a005403982db005e02841be91f105b60d14007828b1cd500be0ca80bd0066192416d8a0f0956078417f83f90822048402f83b307b2027428586730cee073c37b86cd04e21474017841d084e18b41128027045e056a017c02f07390056039807700a6003c15a80b3018e17cc038834512f2041413b801506a501de039800f02820df42f9834506320a2c183405380a601da045c6f301220124107861704e2022a03bc3830be6004c21080d880a717cc0198649032a)))) (q (q (ReplayFast.packedGroup 6 0x17c0838e4d1e7203a400a803708de02fc153821520e613c414689cf01ee482a02fc015009a0494027c003030900de02f80cb006e0cc2025c025011a005201bc01500960db401b804f00d6020c1b5406b81063d72027c037009e430201bc015004a02fc08c8037001e01ac0b28f6280d7002c0018150806f002c0018e35006e0bf473b405f800a0cea025c08d004900ee13180b2802b469401d8015000a141a00ac0150077032c15a804b000606140ca805f21a24404854803b066a0b8c027832b2215017e02f804b00d63de2036c003017501ae025831080bf017c0078f5f004a0ad400591f106063e4c07a8f9080bf0ad40ca8e730076385a025c54f0095016e0ba80d28033000c01280bf0156006403d80c3024d012e15a8303048a06c403c83b30006061402590d121aa03ac869404b809609140d8805b00060614042404b848a06c402d804b019642b406b800f0151012e12281b100f20ecc075804b1f25016e0018185004a39cc74f8ea31d420a3407d404b804a053c0078e7302ae3a8201dc303009600ea02ac1bf04560b0a025c025051a002c8f8814e8077033c012800b0006024c0608185222207d47504025800a009402580a70076141c1a8403b8076001416d8025009a412402a805b06ea149c12a80bd209d016e012800505f600ec026805e80ab0014012803b05b6152a01dc03b000a0134012804b014a015408e900a80ab035c00280250096029c027809480770094002803b06ea009402580a5000a4024053831f012900ee002802506ea0094002803b00960294168403b800a013401282e30a4e037409c80d90ece3cdc05c8476804b012c0128245037a06fc0528239016e0b0a012c025019601b402580a7089a0c4c06b9098804b0094036803b0096000c0c2804f004e08e44d58367075201040bd82c30362098c38f805b021d009601d804b0006001c03c824515260f1c1bb81bf037a01ac01d804b015a009402a406f80de38fa02dc11900f900960bd8003000e01e41228025078e0b0418b806100b6105c03f816e80ab012c0bd80410076001c02a8081048a1ad4160818b01aa0c5c0cb8061082e03fa040c06d0076000c0c2804f00fa046487f90f921823ddc00490fc80fb01b40258003030a02942d09033203e0204004903680d70b0c14d806b01c2139c021809b135101be7328e7502623a5a036c06f0076001c025806d014a0404124406f8a9e01f4036806f0076013c044835700de00d401d4089800606140038e9d1c2a3a5c0048e9b0932035c730802183fa0082037c06d0076012c053800700de040474a406f80da00ec003800f02020cca036c54f0096029c037806d029e1462036c04b014e01bc03e80a501120ba4025807d00de022403e804b00060614003802700da052c1d481b101ae10ec0b0834c8113029c00180a5000e38f403680d71cc501be2a7803b009602940378119022204ba037c03b00fa040c2a7804b00060614052814b023201bc2a68e3f0012390a037c027075206c411c839700060614052806f01120f5413b825d04c605ea03ec03b0096029c052807d011e38d408c8e72811f01f4738804f007501f62a7807d011e003c01d80351ecd023e01d804b014e001c08090c880fb02642a7804b0006061401d80a5067201f4047902480fb000c0c2803b0a9e0ce4293808f1ece01f40a590d8811f0eec1da808f001e12441038f628133003c1aa403b866200ec02580a500ee0d4c04c834a8077012c01d8221008100ee00382010a1a0fec01d827504460c3c0f240998e5e1ee404c404b818e4694002816902ca058c001854f00960acc7e1404b82d6153c0b481630006012c7e083751fea06147f8809d01ae20fc19780f106063fca025c16b0a9e05a40b2800300963ed47e39005030a04e418482e100120c0c801404b82d6153c0b4800300963ea47e581851f8a0be41a7800906063f22025c54f0006046c7dc81771d96000c0b2800b026a0c544d58245009606fc161417782ca05c6001822d009607e20b5c54f02d205940b180031fa23f547dd811b1fad05a600280cb067901a603c83c5078e09b40344165806e46940554163809e031a0b0c3bb01d5057e01a8f448283003c15d4125800a134a086c08d1c49012602480050219025682b804d20a502467ee90f321e203d487640498072083c024809107fe06f404a814104ea0d740a1821d024a0f54152864d03b5043601b8346821304340af81091ee5057e00480c91e1d028620e80a081b7193406d41418c921bcc0da8040806f469405e837d23e20c0c3f5820702c2007c03c8245006e0f1c54989ab050206fc0a080950ac6057c36f4161840e0c0c1c680a3002e106411e415f84821c3c31081f882b7056c09a80351d29056e09a8e9c82af0a34067406b86ba0d04035410fa1fe43f408790f882ab132405740f5899e03d20a9c00506e9050613681e8801300241c2410f8012043a09ec009072504e60048acc826f002411f413580120b5a099c00905a504ae00481ba823f00240ab411980120c72089c0090225045e00482de820b0024166410380120af207ec009050903ee004827e81f300240d340f5801207da077c00902c503ae004824281bf00244ee40dd80122b0a06cc00908fd035e0048978819f002420d40c980120e6203ec00900f902ce004881a8163) (ReplayFast.packedGroup 6 0x4613b803b0322064c0d2800d00a246941ca838d0479002e022800b234a0ad2005c08b0022009c00b8f591ee2002c787802f004200c40c3806705dd00c62648f6f027a3842017c0091eb20dfc00f813100563c8a005c009017e006c01780210236002a017c009003600bc08d8f74805f08dc14f81c11c223dbc018813c802f022c0088017001e006c017829f008e00c625b80ec805f006c0174017801e022c0138031003e005c0108e27009a37e2018c08b006200fc023c0091cda027408b917f05aa091c23c403f8012009c7368e27099200841bf8131005638da018c08b002200be013830b0011009e013815906c1009e01390b7217e01b47e683b7234a42e401081d502a9009e018806d006200bc004801b025609244268021004e015c89381d7073a107443e806e80630d8411891a5005e00c404180d1004202441868057013a02bc893885f22fe0f042a2803f1fbe332c7f08fe31d8a1ab424a84c30856108c32e403fa34a0084048803d023d00c68d290e521ce43ac87480c91fb500be0c391f100ea469415a802f006207ac787403182ce00c4010814100a500c610483b7010609dc06790e8805f469401790b9216e0614000801f023e0082017c185003e0084033802f1cfa08c4743402f801e46940c2801f004200047b6811f1ed50046008804706c500460088009234a012481480d7217100460458031011600240248331002204c41a94011802201241988021005e40ac81784c7027a38da017c0d7001100460048049066211cc01083530a4e037406c82e30ece11e4172810b096e031c0a6803e80130b6c02291a5079a0d2c02d806100be00840048023006a047485340098606017c01081351dca00447578009019e099c24f802f1dce09dc0cd80fc80c30df40308025000a391a030c00f000a0df40128f3280bf01941be801f024600ac02f800f00e1017e73081191c65016e0309091000a01ac010805b00bd01ae035808d1f8901ae002806b00360df40d1801520360464851406180c20196002837080c30d241b681c1048a00840c2801703d601840338ec102060192030c1eb030e01848f88fca80cb04747e0406183820914046802080bf391c1258e64804346941d0802100f60f8a010c05f004200a41ed402180420182014c0030145008604083db00520084007807d1cde04e471c402980be0f6c03f800300fa000400d8065043a09d41ff802903de084439d406580be0f6c03285f5032205ec042c4bd03e502061f98f5b00fe01f409c832b020a0b5428e80191e4901fe18183da80cb0f6c8d283a100f60f8c02f806503d6211a032c257234a0704001807d06fa04e403282d500fe3c940938303044e006429c80e480ff003c05a830080fb0b6c194407b823a0f6a035c2db2099002e787800b1ee901660158f308033469401c8019028a050c113805900d6064a016c37d001e00b2038cf4d02323c7a037c03906d2082c0a1827c80db006c00a406b87fe09d2034c0d70491019e14681c10322098c12e87b1224e217c146806680c33a3c0078f7c80bf00144a14025802e009202acec71d9209cc765400d86fa0032027cfd11ce2432c86780712181013626481328007000c16e404b8006038a01fc00301cd00de001874c8057000c39a4025800644b2010c00307350036001800c8033000c09640158006070a009c5ab050d002e00f8086800f00fc001c54f000e0014001832c800f00140018019006e005401280c90126192403d40038016001c051802b00da06f4027800309b6009405f854f004207cc0fc40078016000c01280bf0056153c01081f90d6a0cdc1a08069002a11bc0558129028a001c07f80128017002c102854f002a006401b804d004a02fc084402180be00ac061806d037a015200cc04f003201f40358e9680330064010804b009e032c02dc00f1ea10086025804f0196399200cc3dd009600ac03681bf0042013c00a804d08de000c0e6807d1d023a9c037807900320ab41e2809f01b61934160805b028e012c03681bf000e05b420b806080fb0084027807d001e3e6203ec015009e013410d802b002a012c03681bd037e013c2378003000e01e400c82ad0366027c32680db00b609440b6841702920182025c005009e0c8a010c005009e0c8c010804b009e0de40158025006e0a3400a84cb009e0134062845321ea255c7b7404b8056013c00a804d1d02031474b4021805601b40df804f002a000c00383dd00960084732806f02360124752404b801e012c03681bf009e001c0108f508097003c012804f002a11bc05f80030236012c7ca406b810600ae015806b009e29e203dc025002a132c01b80af0922044a035c02b000a0054026806b20c200dc012800b23e20c0c03d406b80da013c03585f500fa12f42a7802500da06fc00189ab0bea02fc0f98171058501f60158037002a0134012800b23e2052c87180c921c101ee04980c920e501ae02f8015009a00ac86f8037004a002c8f8830322120324883405f802a11bc01280bf00970124055402b8096005401284c9009e01340a5805f005601ac87a83051edd01ae0128015099204f202fc015009a3a14057849f1c21013e001805f020e00140278037002a11bc01280bf0296024c2a7821500d6255c007823480d7153c035804f000a00540af805e80d70094002804f0006)) (q (ReplayFast.packedGroup 4 0x3c0088e50801f003c00a8005000600d40164015a34a00140018f3c802300d472c40038606004400b80030052157c0c8817b03820212008c017000600a40088001007200f40c281ad035e007c02580150012006c1e381790006004400081ad019a06bc00b8211030a00a425e80770e5e025c0f7819304ea0c5c031841702ba010a00dc0790072004400081af0006005c0d6801f0096061401e8029002b008c00491a5004200cc3f09185004a04d400a801b00a900960048069009d007e1bb81730241006e06b808d0561005e00881bf03520ffc0f7821100ba0022008c37d004a46940088079048a007c0c281bd0052136c0d081bf019a0f1c31581151352105c256825f00c607cc0b64015a34a3bb40468ec2802346940088021002e006c14f8343002a056c09a82f6802f004401091a5002e003c7af808d1e19005e08691a51ce5004600491a5004209dc1be801100820a740138017001e00bc07787b701ba097413181910326069401b802b00b204fc794402fa34a010414e8017001e00bc0c280151f0a3e2c09b8f82805f09dc0d2819104c609743dc811d234a3e2c15b8f82802f010414d8277026a005c8d281a5002a3a540468e2a804f0044020829b053a09dc01991a500421f843a9918500aa04ec7818dff071e3ae200bc03b0321) (q (ReplayFast.packedGroup 3 0x84041800f0002114c010400180124694005800302a6003c0108005012600041c8839514320ecc1e384910022003482c81392022001c09384b2801b0014001809314320e441d98395092200440068009000a000c0a9905f02720cac058901705aa147400c4011a34a0014001907b20ee003607c844b01d50006005800f0002008400691a50006004403991a5000600140f8401180120f241fc800302a61d2c1c580de801b0084006801d00420024001815307f21d2c20e8013002214bc290400187f2002c00181530142002c007802100020eb4079850b13f20e24008c003017a105c1df8042801f002c8d28003000a) (ReplayFast.packedGroup 0 0x58023001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34698 : (runProg 6 (evenMask 217) (s34698,get4 s34698 0) p34698).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1.H2 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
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
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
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
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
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
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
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
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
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
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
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
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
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
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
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
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5926 := (m.poolC false [40] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 12] [15] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 24] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6117 := (m.poolC false [6, 18] [15] 0 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6141 := (m.poolC false [6, 40] [15] 0 0 (by decide))
  have Z6143 := (m.poolC false [6, 40] [63] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 12] [63] 0 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 24] [63] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6241 := (m.poolC false [10, 18] [15] 0 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6243 := (m.poolC false [10, 18] [63] 0 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6253 := (m.poolC false [10, 33] [15] 0 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6297 := (m.poolC false [12, 18] [15] 0 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6299 := (m.poolC false [12, 18] [63] 0 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6325 := (m.poolC false [12, 51] [15] 0 0 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6327 := (m.poolC false [12, 51] [63] 0 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6337 := (m.poolC false [12, 57] [15] 0 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [63] 0 0 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6427 := (m.poolC false [18, 51] [63] 0 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6429 := (m.poolC false [18, 53] [15] 0 0 (by decide))
  have Z6431 := (m.poolC false [18, 53] [63] 0 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6451 := (m.poolC false [20, 24] [63] 0 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6505 := (m.poolC false [24, 40] [15] 0 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 51] [15] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 51] [63] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  intro h2 h3 h9 h50 h51 h57 h68 h70 h74 h82 h89 h114 h115 h119 h125
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u2 (R u1 Z4 1) 2)
  have u17 := (R u2 (R u1 Z6 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
  have u66 := (R u2 Z35 2)
  have u6 := (R u70 Z247 70)
  have u18 := (R u82 Z883 82)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u117 := (R u125 (R u119 (R u113 Z2718 113) 119) 125)
  have u55 := (R u119 Z2787 119)
  have u61 := (R u125 Z3105 125)
  have u81 := (R u113 (R u82 (R u65 Z866 65) 82) 113)
  have good : Claims4 f s34698 := ⟨⟨⟨⟨⟨⟨(R u65 Z24 65),Z3682,Z7385,(R u65 Z24 65)⟩,⟨(R u82 (R u70 Z1127 70) 82),Z5029,(R u82 (R u70 Z1127 70) 82),(R u82 (R u70 Z1127 70) 82)⟩,⟨(R Z1946 u6 6),Z5858,(R Z1946 u6 6),(R Z1946 u6 6)⟩,⟨Z2750,(R Z6743 u68 68),Z2750,Z2750⟩⟩,⟨⟨Z343,Z3877,Z7624,Z343⟩,⟨Z1370,Z5178,Z1370,Z1370⟩,⟨Z2119,Z6160,Z2119,Z2119⟩,⟨Z3006,(R Z6842 u68 68),Z3006,Z3006⟩⟩,⟨⟨Z622,Z4771,Z7776,Z622⟩,⟨(R u32 Z1523 32),Z5301,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2255 48),Z6318,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R (R Z3232 u55 55) u61 61),Z7155,(R (R Z3232 u55 55) u61 61),(R (R Z3232 u55 55) u61 61)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4942,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5658,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u112 Z2428 112),(R Z6510 u89 89),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3501,(R Z7263 u74 74),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3756,(R Z7438 u89 89),(R Z139 u68 68)⟩,⟨Z1185,Z5058,Z1185,Z1185⟩,⟨Z1981,Z5946,Z1981,Z1981⟩,⟨(R u119 Z2822 119),(R Z6766 u68 68),(R u119 Z2822 119),(R u119 Z2822 119)⟩⟩,⟨⟨(R Z379 u6 6),Z4072,Z7660,(R Z379 u6 6)⟩,⟨(R Z1407 u89 89),Z5221,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨Z2156,(R Z6198 u74 74),Z2156,Z2156⟩,⟨(R Z3046 u115 115),(R Z6866 u68 68),(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨Z658,Z4820,Z658,Z658⟩,⟨Z1572,Z5373,Z1572,Z1572⟩,⟨Z2306,Z6404,Z2306,Z2306⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z7191 u74 74) u89 89),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z967,Z4967,Z967,Z967⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5705,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2466 48),Z6548,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3528,Z7294,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3797,Z7471,(R u65 Z233 65)⟩,⟨(R u32 Z1218 32),Z5078,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u119 Z2020 119),(R Z5992 u68 68),(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨(R u119 Z2869 119),(R Z6788 u68 68),(R u119 Z2869 119),(R u119 Z2869 119)⟩⟩,⟨⟨Z518,Z4492,(R Z7697 u89 89),Z518⟩,⟨(R u96 Z1440 96),Z5250,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2199,Z6244,Z2199,Z2199⟩,⟨Z3086,Z7056,Z3086,Z3086⟩⟩,⟨⟨(R Z697 u6 6),Z4904,(R Z697 u6 6),(R Z697 u6 6)⟩,⟨(R u96 Z1604 96),Z5417,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2343,Z6429,Z2343,Z2343⟩,⟨Z3392,(R Z7222 u74 74),Z3392,Z3392⟩⟩,⟨⟨(R u82 Z1019 82),Z4986,(R u82 Z1019 82),(R u82 Z1019 82)⟩,⟨Z1843,Z5758,Z1843,Z1843⟩,⟨(R u112 Z2485 112),Z6594,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3593,Z7335,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u70 (R Z298 u66 66) 70),Z3854,Z7588,(R u70 (R Z298 u66 66) 70)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5139,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2064 112),Z6110,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z6821 u68 68),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z561,Z4743,Z7738,Z561⟩,⟨Z1480,Z5267,Z1480,Z1480⟩,⟨Z2230,Z6284,Z2230,Z2230⟩,⟨(R u125 (R Z3156 u117 117) 125),Z7102,(R u125 (R Z3156 u117 117) 125),(R u125 (R Z3156 u117 117) 125)⟩⟩,⟨⟨Z746,Z4926,Z746,Z746⟩,⟨(R u96 Z1645 96),Z5558,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2385 112),Z6470,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3439,(R (R Z7242 u74 74) u89 89),Z3439,Z3439⟩⟩,⟨⟨Z1071,Z5007,Z1071,Z1071⟩,⟨Z1885,Z5805,Z1885,Z1885⟩,⟨Z2673,Z6656,Z2673,Z2673⟩,⟨Z3649,Z7359,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3701,(R Z7412 u89 89),(R u65 Z30 65)⟩,⟨(R u82 Z1134 82),Z5034,(R u82 Z1134 82),(R u82 Z1134 82)⟩,⟨Z1955,Z5865,Z1955,Z1955⟩,⟨(R Z2757 u50 50),(R (R Z6749 u68 68) u74 74),(R Z2757 u50 50),(R Z2757 u50 50)⟩⟩,⟨⟨Z347,Z3881,(R Z7635 u89 89),Z347⟩,⟨Z1374,Z5186,Z1374,Z1374⟩,⟨Z2131,(R Z6174 u74 74),Z2131,Z2131⟩,⟨(R (R Z3021 u51 51) u57 57),(R Z6848 u68 68),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4778,Z7789,(R (R Z643 u5 5) u9 9)⟩,⟨(R u32 Z1533 32),Z5306,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2269 112),Z6325,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R Z3236 u55 55),(R Z7175 u74 74),(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4946,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u2 Z1730 2),Z5669,(R u2 Z1730 2),(R u2 Z1730 2)⟩,⟨(R u112 Z2433 112),(R Z6526 u89 89),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3509,(R Z7269 u74 74),Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u2 Z155 2),Z3761,Z7446,(R u2 Z155 2)⟩,⟨Z1191,Z5062,Z1191,Z1191⟩,⟨Z1992,(R (R Z5964 u68 68) u74 74),Z1992,Z1992⟩,⟨(R u119 (R (R Z2835 u115 115) u117 117) 119),(R Z6770 u68 68),(R u119 (R (R Z2835 u115 115) u117 117) 119),(R u119 (R (R Z2835 u115 115) u117 117) 119)⟩⟩,⟨⟨(R u65 Z450 65),Z4100,Z7667,(R u65 Z450 65)⟩,⟨Z1411,Z5230,Z1411,Z1411⟩,⟨Z2167,(R Z6208 u74 74),Z2167,Z2167⟩,⟨(R Z3051 u115 115),(R Z6875 u68 68),(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨Z667,Z4854,Z667,Z667⟩,⟨(R u32 Z1576 32),Z5379,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R Z2316 u61 61),Z6409,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3322,(R Z7195 u74 74),Z3322,Z3322⟩⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z4971,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨Z1809,Z5720,Z1809,Z1809⟩,⟨(R u112 Z2473 112),Z6564,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3534,Z7320,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3816,Z7568,(R u70 Z276 70)⟩,⟨(R u96 Z1232 96),Z5100,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2032 48),(R Z6000 u68 68),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u125 (R u113 Z2924 113) 125),(R (R Z6807 u68 68) u89 89),(R u125 (R u113 Z2924 113) 125),(R u125 (R u113 Z2924 113) 125)⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4564,(R Z7705 u89 89),(R (R Z533 u3 3) u9 9)⟩,⟨(R u96 Z1450 96),Z5255,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2204,(R Z6252 u89 89),Z2204,Z2204⟩,⟨Z3104,Z7061,Z3104,Z3104⟩⟩,⟨⟨(R u70 Z717 70),Z4909,(R u70 Z717 70),(R u70 Z717 70)⟩,⟨(R u96 Z1608 96),Z5464,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2351 48),Z6442,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3397,(R Z7228 u74 74),Z3397,Z3397⟩⟩,⟨⟨(R u82 Z1030 82),Z4993,(R u82 Z1030 82),(R u82 Z1030 82)⟩,⟨Z1847,Z5765,Z1847,Z1847⟩,⟨(R (R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115) u117 117),Z6606,(R (R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115) u117 117),(R (R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115) u117 117)⟩,⟨Z3615,Z7340,Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z309,Z3859,Z7595,Z309⟩,⟨(R Z1328 u18 18),Z5143,(R Z1328 u18 18),(R Z1328 u18 18)⟩,⟨(R u112 Z2073 112),Z6122,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2982,(R Z6826 u68 68),Z2982,Z2982⟩⟩,⟨⟨Z567,Z4751,Z7745,Z567⟩,⟨(R Z1490 u61 61),Z5276,(R Z1490 u61 61),(R Z1490 u61 61)⟩,⟨Z2235,Z6298,Z2235,Z2235⟩,⟨Z3176,(R Z7118 u89 89),Z3176,Z3176⟩⟩,⟨⟨Z761,Z4930,Z761,Z761⟩,⟨(R u96 Z1649 96),Z5595,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2389 112),Z6482,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3449,(R Z7248 u74 74),Z3449,Z3449⟩⟩,⟨⟨(R (R Z1091 u81 81) u117 117),Z5012,(R (R Z1091 u81 81) u117 117),(R (R Z1091 u81 81) u117 117)⟩,⟨(R (R Z1896 u5 5) u33 33),Z5816,(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨(R (R Z2677 u114 114) u115 115),Z6680,(R (R Z2677 u114 114) u115 115),(R (R Z2677 u114 114) u115 115)⟩,⟨Z3660,Z7365,Z3660,Z3660⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z39 1) 2),Z3708,Z7417,(R u2 (R u1 Z39 1) 2)⟩,⟨Z1148,Z5044,Z1148,Z1148⟩,⟨(R u70 Z1963 70),Z5870,(R u70 Z1963 70),(R u70 Z1963 70)⟩,⟨Z2776,(R (R Z6754 u68 68) u74 74),Z2776,Z2776⟩⟩,⟨⟨Z351,Z3885,Z7646,Z351⟩,⟨Z1378,Z5195,Z1378,Z1378⟩,⟨Z2136,(R Z6184 u74 74),Z2136,Z2136⟩,⟨Z3026,(R Z6853 u68 68),Z3026,Z3026⟩⟩,⟨⟨Z647,Z4783,Z7820,Z647⟩,⟨(R u96 Z1547 96),Z5310,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2279 112),Z6330,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R u119 Z3255 119),(R Z7179 u74 74),(R u119 Z3255 119),(R u119 Z3255 119)⟩⟩,⟨⟨(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114),Z4950,(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114)⟩,⟨(R (R Z1761 u66 66) u114 114),Z5681,(R (R Z1761 u66 66) u114 114),(R (R Z1761 u66 66) u114 114)⟩,⟨(R u112 Z2437 112),Z6535,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3515,(R Z7275 u74 74),Z3515,Z3515⟩⟩⟩,⟨⟨⟨Z159,Z3765,Z7454,Z159⟩,⟨Z1195,Z5066,Z1195,Z1195⟩,⟨Z2007,(R Z5970 u68 68),Z2007,Z2007⟩,⟨Z2840,(R Z6780 u68 68),Z2840,Z2840⟩⟩,⟨⟨Z472,Z4172,Z7676,Z472⟩,⟨(R u32 Z1419 32),Z5238,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R Z2184 u74 74),(R Z6224 u74 74),(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨Z3056,(R (R Z7042 u74 74) u89 89),Z3056,Z3056⟩⟩,⟨⟨Z671,Z4875,Z671,Z671⟩,⟨(R u32 Z1580 32),Z5391,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u125 Z2329 125),Z6415,(R u125 Z2329 125),(R u125 Z2329 125)⟩,⟨Z3331,(R Z7200 u74 74),Z3331,Z3331⟩⟩,⟨⟨Z989,Z4976,Z989,Z989⟩,⟨(R Z1817 u115 115),Z5740,(R Z1817 u115 115),(R Z1817 u115 115)⟩,⟨(R u112 Z2477 112),Z6576,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3555,Z7325,Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u70 Z283 70),Z3828,Z7576,(R u70 Z283 70)⟩,⟨(R u96 Z1241 96),Z5116,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2041 48),(R Z6012 u68 68),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u125 (R u113 Z2936 113) 125),(R Z6811 u68 68),(R u125 (R u113 Z2936 113) 125),(R u125 (R u113 Z2936 113) 125)⟩⟩,⟨⟨Z550,Z4620,(R Z7712 u89 89),Z550⟩,⟨(R u96 Z1457 96),Z5259,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2210,Z6260,Z2210,Z2210⟩,⟨(R u125 Z3143 125),Z7076,(R u125 Z3143 125),(R u125 Z3143 125)⟩⟩,⟨⟨Z736,Z4915,Z736,Z736⟩,⟨(R u32 Z1629 32),Z5488,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2361 48),(R Z6452 u89 89),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3427,(R Z7232 u74 74),Z3427,Z3427⟩⟩,⟨⟨Z1051,Z4997,Z1051,Z1051⟩,⟨Z1858,Z5781,Z1858,Z1858⟩,⟨Z2647,Z6620,Z2647,Z2647⟩,⟨Z3619,(R Z7345 u89 89),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z3863,Z7602,(R (R Z323 u3 3) u5 5)⟩,⟨(R u82 Z1348 82),Z5147,(R u82 Z1348 82),(R u82 Z1348 82)⟩,⟨Z2084,Z6138,Z2084,Z2084⟩,⟨Z2991,(R (R Z6831 u68 68) u89 89),Z2991,Z2991⟩⟩,⟨⟨Z591,Z4757,Z7751,Z591⟩,⟨(R u125 Z1507 125),Z5286,(R u125 Z1507 125),(R u125 Z1507 125)⟩,⟨Z2239,Z6304,Z2239,Z2239⟩,⟨Z3184,Z7128,Z3184,Z3184⟩⟩,⟨⟨Z772,Z4934,Z772,Z772⟩,⟨(R u96 Z1653 96),Z5608,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2403 48),(R Z6494 u89 89),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3455,(R Z7252 u74 74),Z3455,Z3455⟩⟩,⟨⟨Z1099,Z5016,Z1099,Z1099⟩,⟨(R Z1918 u117 117),Z5839,(R Z1918 u117 117),(R Z1918 u117 117)⟩,⟨(R u49 Z2688 49),(R (R Z6731 u68 68) u74 74),(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3666,Z7371,Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z127 65),Z3733,Z7425,(R u65 Z127 65)⟩,⟨Z1165,Z5053,Z1165,Z1165⟩,⟨(R u70 Z1969 70),Z5895,(R u70 Z1969 70),(R u70 Z1969 70)⟩,⟨(R (R Z2783 u114 114) u117 117),(R (R Z6758 u68 68) u74 74),(R (R Z2783 u114 114) u117 117),(R (R Z2783 u114 114) u117 117)⟩⟩,⟨⟨Z360,Z4032,Z7653,Z360⟩,⟨Z1395,Z5202,Z1395,Z1395⟩,⟨Z2142,(R (R Z6191 u74 74) u89 89),Z2142,Z2142⟩,⟨Z3035,(R Z6858 u68 68),Z3035,Z3035⟩⟩,⟨⟨Z652,Z4808,Z652,Z652⟩,⟨(R u96 Z1558 96),Z5359,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2286 112),Z6340,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7185 u74 74),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z4958,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z1770,Z5696,Z1770,Z1770⟩,⟨(R u48 Z2458 48),Z6542,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3522,(R Z7281 u74 74),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z225 65) 70),Z3773,Z7459,(R u70 (R u65 Z225 65) 70)⟩,⟨(R u32 Z1210 32),Z5070,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u119 Z2015 119),(R Z5984 u68 68),(R u119 Z2015 119),(R u119 Z2015 119)⟩,⟨(R Z2864 u55 55),(R Z6784 u68 68),(R Z2864 u55 55),(R Z2864 u55 55)⟩⟩,⟨⟨(R u2 Z477 2),Z4220,(R Z7690 u89 89),(R u2 Z477 2)⟩,⟨(R u32 Z1426 32),Z5243,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2192,Z6236,Z2192,Z2192⟩,⟨Z3075,(R Z7046 u74 74),Z3075,Z3075⟩⟩,⟨⟨(R Z692 u6 6),Z4889,(R Z692 u6 6),(R Z692 u6 6)⟩,⟨(R u96 Z1600 96),Z5405,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u125 Z2337 125),Z6424,(R u125 Z2337 125),(R u125 Z2337 125)⟩,⟨Z3339,(R Z7218 u74 74),Z3339,Z3339⟩⟩,⟨⟨Z1014,Z4981,Z1014,Z1014⟩,⟨Z1822,Z5746,Z1822,Z1822⟩,⟨(R u112 Z2481 112),Z6580,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3561,Z7330,Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u70 Z293 70),Z3832,(R Z7582 u89 89),(R u70 Z293 70)⟩,⟨(R u96 Z1247 96),Z5132,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2048 48),(R Z6102 u74 74),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2962,(R Z6816 u68 68),Z2962,Z2962⟩⟩,⟨⟨Z557,Z4736,(R Z7730 u89 89),Z557⟩,⟨Z1472,Z5263,Z1472,Z1472⟩,⟨Z2223,Z6268,Z2223,Z2223⟩,⟨(R u125 (R Z3152 u117 117) 125),Z7097,(R u125 (R Z3152 u117 117) 125),(R u125 (R Z3152 u117 117) 125)⟩⟩,⟨⟨Z740,Z4922,Z740,Z740⟩,⟨(R u32 Z1638 32),Z5505,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2375 112),Z6462,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3433,(R (R Z7238 u74 74) u89 89),Z3433,Z3433⟩⟩,⟨⟨(R (R Z1065 u5 5) u17 17),Z5002,(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,⟨(R Z1869 u68 68),Z5788,(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨(R (R Z2651 u50 50) u51 51),Z6636,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3642,Z7353,Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z333,Z3873,Z7615,Z333⟩,⟨Z1363,Z5164,Z1363,Z1363⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z6148,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R Z2997 u114 114),(R (R Z6837 u68 68) u89 89),(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨(R Z616 u68 68),Z4762,Z7770,(R Z616 u68 68)⟩,⟨Z1519,Z5293,Z1519,Z1519⟩,⟨(R u48 Z2243 48),Z6313,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u125 Z3192 125),Z7135,(R u125 Z3192 125),(R u125 Z3192 125)⟩⟩,⟨⟨Z777,Z4938,Z777,Z777⟩,⟨(R u96 Z1657 96),Z5644,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2407 48),(R Z6502 u89 89),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3465,(R Z7258 u74 74),Z3465,Z3465⟩⟩,⟨⟨(R (R Z1120 u6 6) u18 18),Z5020,(R (R Z1120 u6 6) u18 18),(R (R Z1120 u6 6) u18 18)⟩,⟨Z1924,Z5849,Z1924,Z1924⟩,⟨Z2738,(R Z6738 u68 68),Z2738,Z2738⟩,⟨Z3672,Z7378,Z3672,Z3672⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3684,Z7389,(R u65 Z25 65)⟩,⟨(R u82 Z1128 82),Z5030,(R u82 Z1128 82),(R u82 Z1128 82)⟩,⟨(R Z1948 u6 6),Z5859,(R Z1948 u6 6),(R Z1948 u6 6)⟩,⟨Z2754,(R Z6745 u68 68),Z2754,Z2754⟩⟩,⟨⟨Z344,Z3878,Z7625,Z344⟩,⟨Z1371,Z5183,Z1371,Z1371⟩,⟨Z2121,Z6162,Z2121,Z2121⟩,⟨Z3009,(R Z6843 u68 68),Z3009,Z3009⟩⟩,⟨⟨Z628,Z4773,Z7779,Z628⟩,⟨(R u32 Z1530 32),Z5303,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2259 48),Z6320,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R (R Z3233 u55 55) u61 61),Z7156,(R (R Z3233 u55 55) u61 61),(R (R Z3233 u55 55) u61 61)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4943,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5660,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2429 112),(R Z6512 u89 89),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3503,(R Z7265 u74 74),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u2 Z152 2),Z3758,(R Z7441 u89 89),(R u2 Z152 2)⟩,⟨Z1186,Z5059,Z1186,Z1186⟩,⟨Z1984,(R Z5958 u68 68),Z1984,Z1984⟩,⟨(R u119 Z2823 119),(R Z6767 u68 68),(R u119 Z2823 119),(R u119 Z2823 119)⟩⟩,⟨⟨(R Z404 u68 68),Z4076,Z7661,(R Z404 u68 68)⟩,⟨(R Z1408 u89 89),Z5222,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨Z2158,(R Z6200 u74 74),Z2158,Z2158⟩,⟨(R Z3047 u115 115),(R Z6867 u68 68),(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨Z663,Z4843,Z663,Z663⟩,⟨(R u32 Z1573 32),Z5374,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2308,(R Z6405 u89 89),Z2308,Z2308⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7192 u74 74),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z968,Z4968,Z968,Z968⟩,⟨Z1796,Z5706,Z1796,Z1796⟩,⟨(R u48 Z2468 48),Z6552,(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3530,Z7297,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3799,Z7472,(R u65 Z237 65)⟩,⟨(R u32 Z1219 32),Z5083,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2021,(R Z5994 u68 68),Z2021,Z2021⟩,⟨(R u119 Z2876 119),(R Z6790 u68 68),(R u119 Z2876 119),(R u119 Z2876 119)⟩⟩,⟨⟨Z519,Z4512,(R Z7698 u89 89),Z519⟩,⟨(R u96 Z1444 96),Z5252,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2201,Z6246,Z2201,Z2201⟩,⟨Z3100,(R Z7057 u89 89),Z3100,Z3100⟩⟩,⟨⟨(R u70 Z705 70),Z4905,(R u70 Z705 70),(R u70 Z705 70)⟩,⟨(R u96 Z1605 96),Z5451,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2348,Z6431,Z2348,Z2348⟩,⟨Z3393,(R Z7224 u74 74),Z3393,Z3393⟩⟩,⟨⟨Z1022,Z4988,Z1022,Z1022⟩,⟨Z1844,Z5759,Z1844,Z1844⟩,⟨(R u112 Z2487 112),Z6596,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3595,Z7336,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u70 (R Z299 u66 66) 70),Z3855,Z7590,(R u70 (R Z299 u66 66) 70)⟩,⟨Z1307,Z5140,Z1307,Z1307⟩,⟨(R u112 Z2067 112),Z6117,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2976,(R Z6822 u68 68),Z2976,Z2976⟩⟩,⟨⟨Z562,Z4745,Z7739,Z562⟩,⟨Z1483,Z5269,Z1483,Z1483⟩,⟨Z2231,Z6286,Z2231,Z2231⟩,⟨(R u125 (R Z3157 u117 117) 125),Z7104,(R u125 (R Z3157 u117 117) 125),(R u125 (R Z3157 u117 117) 125)⟩⟩,⟨⟨Z747,Z4927,Z747,Z747⟩,⟨(R u96 Z1646 96),Z5583,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2386 112),Z6472,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3443,(R (R Z7243 u74 74) u89 89),Z3443,Z3443⟩⟩,⟨⟨Z1082,Z5009,Z1082,Z1082⟩,⟨(R Z1892 u33 33),Z5810,(R Z1892 u33 33),(R Z1892 u33 33)⟩,⟨Z2674,Z6664,Z2674,Z2674⟩,⟨Z3651,Z7360,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3703,Z7413,(R u65 Z32 65)⟩,⟨(R u82 (R u70 Z1138 70) 82),Z5035,(R u82 (R u70 Z1138 70) 82),(R u82 (R u70 Z1138 70) 82)⟩,⟨Z1956,Z5866,Z1956,Z1956⟩,⟨(R Z2759 u50 50),(R (R Z6751 u68 68) u74 74),(R Z2759 u50 50),(R Z2759 u50 50)⟩⟩,⟨⟨Z348,Z3882,(R Z7637 u89 89),Z348⟩,⟨Z1375,Z5189,Z1375,Z1375⟩,⟨Z2133,(R Z6175 u74 74),Z2133,Z2133⟩,⟨(R Z3022 u57 57),(R Z6849 u68 68),(R Z3022 u57 57),(R Z3022 u57 57)⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4779,Z7797,(R (R Z644 u5 5) u9 9)⟩,⟨(R u32 Z1534 32),Z5307,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2273 112),Z6326,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u125 (R u119 Z3248 119) 125),(R Z7176 u74 74),(R u125 (R u119 Z3248 119) 125),(R u125 (R u119 Z3248 119) 125)⟩⟩,⟨⟨(R u82 Z920 82),Z4947,(R u82 Z920 82),(R u82 Z920 82)⟩,⟨(R (R Z1733 u33 33) u50 50),Z5671,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2434 112),(R Z6528 u89 89),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3510,(R Z7270 u74 74),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u2 Z156 2),Z3762,Z7447,(R u2 Z156 2)⟩,⟨(R u119 Z1192 119),Z5063,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨Z1995,(R Z5966 u68 68),Z1995,Z1995⟩,⟨(R u119 (R (R Z2836 u115 115) u117 117) 119),(R Z6771 u68 68),(R u119 (R (R Z2836 u115 115) u117 117) 119),(R u119 (R (R Z2836 u115 115) u117 117) 119)⟩⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z4124,Z7668,(R (R Z455 u74 74) u89 89)⟩,⟨(R Z1412 u89 89),Z5232,(R Z1412 u89 89),(R Z1412 u89 89)⟩,⟨Z2170,(R Z6212 u74 74),Z2170,Z2170⟩,⟨Z3052,(R Z7037 u74 74),Z3052,Z3052⟩⟩,⟨⟨Z668,Z4860,Z668,Z668⟩,⟨(R u32 Z1577 32),Z5380,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R Z2318 u61 61),Z6411,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3324,(R Z7196 u74 74),Z3324,Z3324⟩⟩,⟨⟨(R (R Z985 u81 81) u115 115),Z4972,(R (R Z985 u81 81) u115 115),(R (R Z985 u81 81) u115 115)⟩,⟨(R Z1812 u115 115),Z5724,(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u112 Z2474 112),Z6570,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3536,(R Z7321 u89 89),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3817,Z7569,(R u70 Z277 70)⟩,⟨(R u96 Z1235 96),Z5101,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2035 48),(R Z6004 u68 68),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u113 Z2927 113),(R Z6808 u68 68),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4568,(R Z7706 u89 89),(R (R Z534 u3 3) u9 9)⟩,⟨(R u96 Z1451 96),Z5256,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2205,Z6253,Z2205,Z2205⟩,⟨(R u125 Z3132 125),Z7066,(R u125 Z3132 125),(R u125 Z3132 125)⟩⟩,⟨⟨(R Z720 u74 74),Z4910,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1624,Z5472,Z1624,Z1624⟩,⟨(R u48 Z2352 48),Z6444,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3399,(R Z7229 u74 74),Z3399,Z3399⟩⟩,⟨⟨(R Z1040 u68 68),Z4994,(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨Z1850,Z5775,Z1850,Z1850⟩,⟨Z2628,Z6608,Z2628,Z2628⟩,⟨Z3616,Z7341,Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z310,Z3860,Z7598,Z310⟩,⟨(R Z1329 u18 18),Z5144,(R Z1329 u18 18),(R Z1329 u18 18)⟩,⟨(R u112 Z2074 112),(R Z6126 u89 89),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2984,(R Z6827 u68 68),Z2984,Z2984⟩⟩,⟨⟨Z574,Z4753,Z7746,Z574⟩,⟨(R u125 Z1501 125),Z5280,(R u125 Z1501 125),(R u125 Z1501 125)⟩,⟨Z2236,Z6299,Z2236,Z2236⟩,⟨(R Z3180 u61 61),(R Z7119 u89 89),(R Z3180 u61 61),(R Z3180 u61 61)⟩⟩,⟨⟨Z764,Z4931,Z764,Z764⟩,⟨(R u96 Z1650 96),Z5597,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2390 112),Z6484,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3451,(R Z7249 u74 74),Z3451,Z3451⟩⟩,⟨⟨(R (R Z1093 u81 81) u117 117),Z5013,(R (R Z1093 u81 81) u117 117),(R (R Z1093 u81 81) u117 117)⟩,⟨(R (R Z1897 u5 5) u33 33),Z5832,(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨(R (R Z2678 u114 114) u115 115),Z6682,(R (R Z2678 u114 114) u115 115),(R (R Z2678 u114 114) u115 115)⟩,⟨Z3661,Z7367,Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z44 1) 2),Z3710,Z7418,(R u2 (R u1 Z44 1) 2)⟩,⟨Z1149,Z5045,Z1149,Z1149⟩,⟨(R u70 Z1966 70),Z5871,(R u70 Z1966 70),(R u70 Z1966 70)⟩,⟨Z2780,(R (R Z6755 u68 68) u74 74),Z2780,Z2780⟩⟩,⟨⟨Z352,Z3886,Z7649,Z352⟩,⟨Z1379,Z5196,Z1379,Z1379⟩,⟨Z2138,(R Z6186 u74 74),Z2138,Z2138⟩,⟨Z3029,(R Z6854 u68 68),Z3029,Z3029⟩⟩,⟨⟨Z648,Z4793,Z7830,Z648⟩,⟨(R u96 Z1548 96),Z5312,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2280 112),Z6332,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3264,(R Z7180 u74 74),Z3264,Z3264⟩⟩,⟨⟨(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114),Z4951,(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114)⟩,⟨(R (R Z1762 u66 66) u114 114),Z5686,(R (R Z1762 u66 66) u114 114),(R (R Z1762 u66 66) u114 114)⟩,⟨Z2453,Z6536,Z2453,Z2453⟩,⟨Z3517,(R Z7276 u74 74),Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z160,Z3767,Z7455,Z160⟩,⟨(R u32 Z1203 32),Z5067,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u119 Z2009 119),(R Z5978 u68 68),(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨Z2852,(R Z6781 u68 68),Z2852,Z2852⟩⟩,⟨⟨(R u2 Z473 2),Z4200,Z7680,(R u2 Z473 2)⟩,⟨(R u32 Z1420 32),Z5239,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R Z2185 u74 74),(R Z6226 u74 74),(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z3060,(R Z7043 u74 74),Z3060,Z3060⟩⟩,⟨⟨Z677,Z4877,Z677,Z677⟩,⟨(R u32 Z1581 32),Z5393,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u125 Z2331 125),Z6416,(R u125 Z2331 125),(R u125 Z2331 125)⟩,⟨Z3333,(R Z7215 u74 74),Z3333,Z3333⟩⟩,⟨⟨Z999,Z4977,Z999,Z999⟩,⟨Z1818,Z5743,Z1818,Z1818⟩,⟨(R u112 Z2478 112),Z6577,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3557,Z7326,Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u70 Z287 70),Z3829,(R Z7578 u89 89),(R u70 Z287 70)⟩,⟨(R u96 Z1242 96),Z5122,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2044 48),(R Z6018 u68 68),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2946,(R Z6812 u68 68),Z2946,Z2946⟩⟩,⟨⟨Z551,Z4720,(R Z7715 u89 89),Z551⟩,⟨(R u96 Z1458 96),Z5260,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2211,Z6262,Z2211,Z2211⟩,⟨(R u125 Z3144 125),Z7079,(R u125 Z3144 125),(R u125 Z3144 125)⟩⟩,⟨⟨Z737,Z4916,Z737,Z737⟩,⟨(R u32 Z1632 32),Z5493,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2362 48),Z6456,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3428,(R Z7233 u74 74),Z3428,Z3428⟩⟩,⟨⟨Z1057,Z4999,Z1057,Z1057⟩,⟨Z1865,Z5784,Z1865,Z1865⟩,⟨Z2648,Z6622,Z2648,Z2648⟩,⟨Z3620,(R Z7347 u89 89),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z3864,Z7603,(R (R Z326 u3 3) u5 5)⟩,⟨(R u82 Z1351 82),Z5152,(R u82 Z1351 82),(R u82 Z1351 82)⟩,⟨(R (R Z2105 u9 9) u33 33),Z6141,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R Z2993 u114 114),(R (R Z6832 u68 68) u89 89),(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨(R (R Z612 u68 68) u74 74),Z4759,Z7752,(R (R Z612 u68 68) u74 74)⟩,⟨(R u125 Z1508 125),Z5287,(R u125 Z1508 125),(R u125 Z1508 125)⟩,⟨Z2240,(R Z6306 u89 89),Z2240,Z2240⟩,⟨(R u125 Z3189 125),Z7130,(R u125 Z3189 125),(R u125 Z3189 125)⟩⟩,⟨⟨Z773,Z4935,Z773,Z773⟩,⟨(R u96 Z1654 96),Z5624,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2404 48),(R Z6496 u89 89),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3456,(R Z7254 u74 74),Z3456,Z3456⟩⟩,⟨⟨Z1104,Z5017,Z1104,Z1104⟩,⟨(R Z1920 u117 117),Z5844,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u49 Z2700 49),(R Z6735 u68 68),(R u49 Z2700 49),(R u49 Z2700 49)⟩,⟨Z3668,Z7374,Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z128 65),Z3735,Z7428,(R u65 Z128 65)⟩,⟨(R Z1173 u55 55),Z5055,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨Z1971,Z5926,Z1971,Z1971⟩,⟨(R (R Z2785 u114 114) u117 117),(R (R Z6759 u68 68) u74 74),(R (R Z2785 u114 114) u117 117),(R (R Z2785 u114 114) u117 117)⟩⟩,⟨⟨(R Z374 u6 6),Z4056,Z7655,(R Z374 u6 6)⟩,⟨Z1403,Z5203,Z1403,Z1403⟩,⟨Z2144,(R (R Z6192 u74 74) u89 89),Z2144,Z2144⟩,⟨Z3037,(R Z6860 u68 68),Z3037,Z3037⟩⟩,⟨⟨Z653,Z4812,Z653,Z653⟩,⟨(R u96 Z1559 96),Z5360,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2287 112),Z6342,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7186 u74 74),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4960,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R (R Z1787 u3 3) u33 33),Z5697,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u48 Z2461 48),Z6543,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3524,(R Z7284 u74 74),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z226 65) 70),Z3774,Z7461,(R u70 (R u65 Z226 65) 70)⟩,⟨(R u32 Z1212 32),Z5071,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2016,(R (R Z5986 u68 68) u89 89),Z2016,Z2016⟩,⟨(R Z2865 u55 55),(R Z6785 u68 68),(R Z2865 u55 55),(R Z2865 u55 55)⟩⟩,⟨⟨Z478,Z4224,(R Z7691 u89 89),Z478⟩,⟨(R u32 Z1430 32),Z5244,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2193,Z6241,Z2193,Z2193⟩,⟨Z3077,(R Z7048 u74 74),Z3077,Z3077⟩⟩,⟨⟨(R Z693 u6 6),Z4893,(R Z693 u6 6),(R Z693 u6 6)⟩,⟨(R u96 Z1601 96),Z5413,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u125 Z2338 125),Z6425,(R u125 Z2338 125),(R u125 Z2338 125)⟩,⟨Z3341,(R Z7219 u74 74),Z3341,Z3341⟩⟩,⟨⟨(R Z1015 u18 18),Z4982,(R Z1015 u18 18),(R Z1015 u18 18)⟩,⟨Z1828,Z5749,Z1828,Z1828⟩,⟨(R u112 Z2482 112),Z6584,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3564,(R Z7332 u89 89),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u70 (R Z294 u66 66) 70),Z3842,(R Z7583 u89 89),(R u70 (R Z294 u66 66) 70)⟩,⟨Z1255,Z5133,Z1255,Z1255⟩,⟨(R u48 Z2050 48),(R Z6104 u74 74),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2965,(R (R Z6818 u68 68) u89 89),Z2965,Z2965⟩⟩,⟨⟨Z558,Z4737,Z7734,Z558⟩,⟨Z1474,Z5264,Z1474,Z1474⟩,⟨Z2224,Z6270,Z2224,Z2224⟩,⟨(R u125 (R Z3153 u117 117) 125),Z7098,(R u125 (R Z3153 u117 117) 125),(R u125 (R Z3153 u117 117) 125)⟩⟩,⟨⟨Z741,Z4923,Z741,Z741⟩,⟨(R u32 Z1642 32),Z5508,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2376 112),Z6464,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3434,(R (R Z7239 u74 74) u89 89),Z3434,Z3434⟩⟩,⟨⟨(R (R Z1067 u5 5) u17 17),Z5003,(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,⟨(R Z1870 u68 68),Z5801,(R Z1870 u68 68),(R Z1870 u68 68)⟩,⟨(R (R Z2652 u50 50) u51 51),Z6644,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3644,Z7354,Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z334,Z3874,Z7616,Z334⟩,⟨Z1364,Z5167,Z1364,Z1364⟩,⟨Z2110,Z6150,Z2110,Z2110⟩,⟨(R Z2998 u114 114),(R Z6839 u68 68),(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨(R (R Z617 u68 68) u74 74),Z4763,Z7771,(R (R Z617 u68 68) u74 74)⟩,⟨(R u32 Z1520 32),Z5297,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2248 48),Z6314,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u125 Z3193 125),Z7142,(R u125 Z3193 125),(R u125 Z3193 125)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4939,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1658 96),Z5649,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2409 48),(R Z6504 u89 89),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3467,(R Z7259 u74 74),Z3467,Z3467⟩⟩,⟨⟨(R (R Z1121 u6 6) u18 18),Z5021,(R (R Z1121 u6 6) u18 18),(R (R Z1121 u6 6) u18 18)⟩,⟨Z1927,Z5850,Z1927,Z1927⟩,⟨Z2743,(R Z6739 u68 68),Z2743,Z2743⟩,⟨Z3675,Z7380,Z3675,Z3675⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),Z3697,Z7390,(R u65 Z27 65)⟩,⟨(R u70 Z1131 70),Z5031,(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨(R Z1950 u6 6),Z5860,(R Z1950 u6 6),(R Z1950 u6 6)⟩,⟨(R Z2755 u50 50),(R Z6746 u68 68),(R Z2755 u50 50),(R Z2755 u50 50)⟩⟩,⟨⟨Z345,Z3879,(R Z7633 u89 89),Z345⟩,⟨Z1372,Z5184,Z1372,Z1372⟩,⟨Z2128,(R Z6170 u74 74),Z2128,Z2128⟩,⟨Z3018,(R Z6845 u68 68),Z3018,Z3018⟩⟩,⟨⟨Z634,Z4774,Z7784,Z634⟩,⟨(R u32 Z1531 32),Z5304,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2260 48),Z6322,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R Z3234 u61 61),Z7160,(R Z3234 u61 61),(R Z3234 u61 61)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4944,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1712,Z5666,Z1712,Z1712⟩,⟨(R u112 Z2431 112),(R Z6516 u89 89),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3505,(R Z7266 u74 74),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u2 Z153 2),Z3759,(R Z7442 u89 89),(R u2 Z153 2)⟩,⟨(R u119 Z1187 119),Z5060,(R u119 Z1187 119),(R u119 Z1187 119)⟩,⟨Z1988,(R Z5960 u68 68),Z1988,Z1988⟩,⟨(R u119 Z2833 119),(R (R Z6768 u68 68) u89 89),(R u119 Z2833 119),(R u119 Z2833 119)⟩⟩,⟨⟨(R u65 Z443 65),Z4084,Z7664,(R u65 Z443 65)⟩,⟨(R Z1409 u89 89),Z5224,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨Z2161,(R Z6202 u74 74),Z2161,Z2161⟩,⟨(R Z3049 u115 115),(R Z6869 u68 68),(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨Z665,Z4848,Z665,Z665⟩,⟨(R u32 Z1574 32),Z5375,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2310,(R Z6406 u89 89),Z2310,Z2310⟩,⟨Z3318,(R Z7193 u74 74),Z3318,Z3318⟩⟩,⟨⟨Z970,Z4969,Z970,Z970⟩,⟨Z1798,Z5707,Z1798,Z1798⟩,⟨(R u48 Z2471 48),Z6557,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3531,Z7298,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3810,Z7474,(R u65 Z238 65)⟩,⟨(R u32 Z1221 32),Z5091,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u119 Z2022 119),(R Z5996 u68 68),(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨Z2892,(R Z6791 u68 68),Z2892,Z2892⟩⟩,⟨⟨Z522,Z4536,(R Z7699 u89 89),Z522⟩,⟨(R u96 Z1445 96),Z5253,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2202,Z6248,Z2202,Z2202⟩,⟨Z3101,Z7058,Z3101,Z3101⟩⟩,⟨⟨(R u70 Z706 70),Z4907,(R u70 Z706 70),(R u70 Z706 70)⟩,⟨(R u96 Z1606 96),Z5453,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2349 48),Z6432,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3394,(R Z7225 u74 74),Z3394,Z3394⟩⟩,⟨⟨Z1024,Z4991,Z1024,Z1024⟩,⟨Z1845,Z5760,Z1845,Z1845⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),Z6602,(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57)⟩,⟨Z3613,Z7337,Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z300,Z3856,Z7592,Z300⟩,⟨Z1311,Z5141,Z1311,Z1311⟩,⟨(R u112 Z2070 112),Z6119,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2978,(R Z6823 u68 68),Z2978,Z2978⟩⟩,⟨⟨Z563,Z4746,Z7741,Z563⟩,⟨(R Z1488 u61 61),Z5272,(R Z1488 u61 61),(R Z1488 u61 61)⟩,⟨Z2232,Z6288,Z2232,Z2232⟩,⟨Z3158,(R Z7107 u89 89),Z3158,Z3158⟩⟩,⟨⟨Z748,Z4928,Z748,Z748⟩,⟨(R u96 Z1647 96),Z5586,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2387 112),Z6474,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3445,(R (R Z7245 u74 74) u89 89),Z3445,Z3445⟩⟩,⟨⟨(R Z1089 u81 81),Z5010,(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨(R (R Z1893 u5 5) u33 33),Z5813,(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨(R (R Z2675 u114 114) u115 115),Z6666,(R (R Z2675 u114 114) u115 115),(R (R Z2675 u114 114) u115 115)⟩,⟨Z3654,Z7363,Z3654,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z3704,Z7414,(R (R (R u65 Z34 65) u66 66) u81 81)⟩,⟨(R u82 Z1139 82),Z5036,(R u82 Z1139 82),(R u82 Z1139 82)⟩,⟨(R u70 Z1957 70),Z5868,(R u70 Z1957 70),(R u70 Z1957 70)⟩,⟨Z2774,(R (R Z6752 u68 68) u74 74),Z2774,Z2774⟩⟩,⟨⟨Z349,Z3883,(R Z7638 u89 89),Z349⟩,⟨Z1376,Z5190,Z1376,Z1376⟩,⟨Z2134,(R Z6176 u74 74),Z2134,Z2134⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z6850 u68 68),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z645,Z4781,Z7798,Z645⟩,⟨(R u32 Z1535 32),Z5308,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2274 112),Z6327,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u125 (R u119 Z3251 119) 125),(R (R Z7177 u74 74) u89 89),(R u125 (R u119 Z3251 119) 125),(R u125 (R u119 Z3251 119) 125)⟩⟩,⟨⟨(R u82 (R (R Z930 u66 66) u81 81) 82),Z4948,(R u82 (R (R Z930 u66 66) u81 81) 82),(R u82 (R (R Z930 u66 66) u81 81) 82)⟩,⟨Z1749,Z5677,Z1749,Z1749⟩,⟨(R u112 Z2435 112),Z6533,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3512,(R Z7272 u74 74),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u2 Z157 2),Z3763,Z7450,(R u2 Z157 2)⟩,⟨(R u119 Z1193 119),Z5064,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨(R Z1998 u55 55),(R Z5968 u68 68),(R Z1998 u55 55),(R Z1998 u55 55)⟩,⟨(R u119 (R Z2838 u115 115) 119),(R Z6772 u68 68),(R u119 (R Z2838 u115 115) 119),(R u119 (R Z2838 u115 115) 119)⟩⟩,⟨⟨(R u2 Z470 2),Z4148,Z7670,(R u2 Z470 2)⟩,⟨Z1413,Z5233,Z1413,Z1413⟩,⟨Z2179,(R Z6214 u74 74),Z2179,Z2179⟩,⟨Z3054,(R Z7040 u74 74),Z3054,Z3054⟩⟩,⟨⟨Z669,Z4865,Z669,Z669⟩,⟨(R u32 Z1578 32),Z5381,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R Z2319 u61 61),Z6413,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3326,(R Z7197 u74 74),Z3326,Z3326⟩⟩,⟨⟨(R (R Z986 u81 81) u115 115),Z4973,(R (R Z986 u81 81) u115 115),(R (R Z986 u81 81) u115 115)⟩,⟨(R Z1814 u115 115),Z5727,(R Z1814 u115 115),(R Z1814 u115 115)⟩,⟨(R u112 Z2475 112),Z6572,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3539,Z7322,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u70 Z281 70),Z3823,Z7572,(R u70 Z281 70)⟩,⟨(R u96 Z1236 96),Z5104,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2038 48),(R Z6006 u68 68),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u125 (R u113 Z2930 113) 125),(R Z6809 u68 68),(R u125 (R u113 Z2930 113) 125),(R u125 (R u113 Z2930 113) 125)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4588,(R Z7707 u89 89),(R (R Z536 u3 3) u9 9)⟩,⟨(R u96 Z1452 96),Z5257,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2208,Z6256,Z2208,Z2208⟩,⟨(R u125 Z3134 125),Z7072,(R u125 Z3134 125),(R u125 Z3134 125)⟩⟩,⟨⟨Z724,Z4911,Z724,Z724⟩,⟨(R u32 Z1627 32),Z5480,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2359 48),(R Z6450 u89 89),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3424,(R Z7230 u74 74),Z3424,Z3424⟩⟩,⟨⟨Z1042,Z4995,Z1042,Z1042⟩,⟨Z1852,Z5776,Z1852,Z1852⟩,⟨Z2645,Z6612,Z2645,Z2645⟩,⟨Z3617,(R Z7343 u89 89),Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z320,Z3861,Z7599,Z320⟩,⟨(R Z1332 u18 18),Z5145,(R Z1332 u18 18),(R Z1332 u18 18)⟩,⟨(R u112 Z2076 112),Z6130,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2985,(R (R Z6829 u68 68) u89 89),Z2985,Z2985⟩⟩,⟨⟨Z588,Z4754,Z7748,Z588⟩,⟨(R u125 Z1502 125),Z5282,(R u125 Z1502 125),(R u125 Z1502 125)⟩,⟨Z2237,Z6300,Z2237,Z2237⟩,⟨(R Z3181 u61 61),(R Z7121 u89 89),(R Z3181 u61 61),(R Z3181 u61 61)⟩⟩,⟨⟨Z766,Z4932,Z766,Z766⟩,⟨(R u96 Z1651 96),Z5601,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2401,Z6486,Z2401,Z2401⟩,⟨Z3452,(R Z7250 u74 74),Z3452,Z3452⟩⟩,⟨⟨(R (R Z1094 u81 81) u117 117),Z5014,(R (R Z1094 u81 81) u117 117),(R (R Z1094 u81 81) u117 117)⟩,⟨Z1899,Z5834,Z1899,Z1899⟩,⟨(R Z2680 u114 114),Z6684,(R Z2680 u114 114),(R Z2680 u114 114)⟩,⟨Z3663,Z7368,Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z3716,Z7420,(R u65 Z125 65)⟩,⟨Z1159,Z5046,Z1159,Z1159⟩,⟨Z1967,Z5872,Z1967,Z1967⟩,⟨(R (R Z2781 u114 114) u117 117),(R (R Z6756 u68 68) u74 74),(R (R Z2781 u114 114) u117 117),(R (R Z2781 u114 114) u117 117)⟩⟩,⟨⟨Z353,Z3984,Z7650,Z353⟩,⟨Z1380,Z5197,Z1380,Z1380⟩,⟨Z2139,(R Z6188 u74 74),Z2139,Z2139⟩,⟨Z3031,(R Z6856 u68 68),Z3031,Z3031⟩⟩,⟨⟨Z650,Z4802,Z650,Z650⟩,⟨(R u96 Z1556 96),Z5342,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2281 112),Z6337,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7181 u74 74),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z936,Z4952,Z936,Z936⟩,⟨(R (R Z1763 u66 66) u114 114),Z5692,(R (R Z1763 u66 66) u114 114),(R (R Z1763 u66 66) u114 114)⟩,⟨(R u48 Z2456 48),Z6540,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3519,(R Z7278 u74 74),Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z161,Z3769,Z7456,Z161⟩,⟨(R u32 Z1206 32),Z5068,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2010,(R Z5980 u68 68),Z2010,Z2010⟩,⟨Z2853,(R (R Z6782 u68 68) u89 89),Z2853,Z2853⟩⟩,⟨⟨(R u2 Z474 2),Z4212,(R Z7688 u89 89),(R u2 Z474 2)⟩,⟨(R u32 Z1424 32),Z5240,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R Z2188 u74 74),(R Z6228 u74 74),(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨Z3061,(R Z7044 u74 74),Z3061,Z3061⟩⟩,⟨⟨Z678,Z4878,Z678,Z678⟩,⟨(R u32 Z1582 32),Z5394,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u125 Z2333 125),Z6420,(R u125 Z2333 125),(R u125 Z2333 125)⟩,⟨Z3335,(R (R Z7216 u74 74) u89 89),Z3335,Z3335⟩⟩,⟨⟨Z1008,Z4978,Z1008,Z1008⟩,⟨Z1820,Z5744,Z1820,Z1820⟩,⟨(R u112 Z2479 112),Z6578,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3559,Z7327,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u70 Z288 70),Z3830,(R Z7579 u89 89),(R u70 Z288 70)⟩,⟨(R u96 Z1244 96),Z5126,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2045 48),(R Z6020 u68 68),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2958,(R Z6813 u68 68),Z2958,Z2958⟩⟩,⟨⟨Z554,Z4732,(R Z7716 u89 89),Z554⟩,⟨Z1466,Z5261,Z1466,Z1466⟩,⟨Z2217,Z6264,Z2217,Z2217⟩,⟨(R u125 Z3147 125),Z7080,(R u125 Z3147 125),(R u125 Z3147 125)⟩⟩,⟨⟨Z738,Z4920,Z738,Z738⟩,⟨(R u32 Z1633 32),Z5496,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2363 48),Z6458,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3430,(R Z7235 u74 74),Z3430,Z3430⟩⟩,⟨⟨(R (R Z1063 u5 5) u17 17),Z5000,(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨(R Z1866 u68 68),Z5785,(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨(R (R Z2649 u50 50) u51 51),Z6624,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3632,(R Z7348 u89 89),Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z331,Z3866,Z7610,Z331⟩,⟨(R (R Z1356 u74 74) u89 89),Z5156,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z6143,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R Z2994 u114 114),(R (R Z6833 u68 68) u89 89),(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨(R (R Z613 u68 68) u74 74),Z4760,Z7756,(R (R Z613 u68 68) u74 74)⟩,⟨(R u125 Z1512 125),Z5289,(R u125 Z1512 125),(R u125 Z1512 125)⟩,⟨Z2241,(R Z6308 u89 89),Z2241,Z2241⟩,⟨(R u125 Z3190 125),Z7131,(R u125 Z3190 125),(R u125 Z3190 125)⟩⟩,⟨⟨Z774,Z4936,Z774,Z774⟩,⟨(R u96 Z1655 96),Z5635,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2405 48),(R Z6498 u89 89),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3460,(R Z7255 u74 74),Z3460,Z3460⟩⟩,⟨⟨(R (R Z1116 u6 6) u18 18),Z5018,(R (R Z1116 u6 6) u18 18),(R (R Z1116 u6 6) u18 18)⟩,⟨(R Z1922 u117 117),Z5845,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z2734,(R Z6736 u68 68),Z2734,Z2734⟩,⟨Z3670,Z7375,Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z129 65),Z3739,(R Z7434 u89 89),(R u65 Z129 65)⟩,⟨(R u119 Z1181 119),Z5056,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨Z1977,Z5934,Z1977,Z1977⟩,⟨(R Z2786 u114 114),(R (R Z6761 u68 68) u74 74),(R Z2786 u114 114),(R Z2786 u114 114)⟩⟩,⟨⟨(R Z377 u6 6),Z4060,Z7657,(R Z377 u6 6)⟩,⟨Z1404,Z5211,Z1404,Z1404⟩,⟨Z2145,(R Z6194 u74 74),Z2145,Z2145⟩,⟨Z3041,(R Z6861 u68 68),Z3041,Z3041⟩⟩,⟨⟨Z656,Z4816,Z656,Z656⟩,⟨(R u96 Z1560 96),Z5362,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2295,Z6344,Z2295,Z2295⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7189 u74 74),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4965,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5702,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2462 48),Z6544,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3525,(R Z7285 u74 74),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z227 65) 70),Z3793,Z7468,(R u70 (R u65 Z227 65) 70)⟩,⟨(R u32 Z1215 32),Z5072,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2018,(R (R Z5988 u68 68) u89 89),Z2018,Z2018⟩,⟨Z2866,(R Z6786 u68 68),Z2866,Z2866⟩⟩,⟨⟨(R u2 Z479 2),Z4236,(R Z7692 u89 89),(R u2 Z479 2)⟩,⟨(R u32 Z1431 32),Z5245,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2197,Z6242,Z2197,Z2197⟩,⟨Z3078,(R Z7050 u74 74),Z3078,Z3078⟩⟩,⟨⟨Z694,Z4900,Z694,Z694⟩,⟨(R u96 Z1602 96),Z5414,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u125 Z2340 125),Z6427,(R u125 Z2340 125),(R u125 Z2340 125)⟩,⟨Z3384,(R Z7220 u74 74),Z3384,Z3384⟩⟩,⟨⟨(R u82 Z1016 82),Z4983,(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨Z1834,Z5751,Z1834,Z1834⟩,⟨(R u112 Z2483 112),Z6590,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3566,Z7333,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u70 (R Z295 u66 66) 70),Z3847,(R Z7585 u89 89),(R u70 (R Z295 u66 66) 70)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5137,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2058 112),Z6106,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R (R Z2967 u50 50) u57 57),(R Z6819 u68 68),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨Z559,Z4740,Z7735,Z559⟩,⟨Z1477,Z5265,Z1477,Z1477⟩,⟨Z2225,Z6272,Z2225,Z2225⟩,⟨(R u125 Z3154 125),Z7099,(R u125 Z3154 125),(R u125 Z3154 125)⟩⟩,⟨⟨Z742,Z4924,Z742,Z742⟩,⟨(R u96 Z1643 96),Z5537,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2377 112),Z6466,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3436,(R (R Z7240 u74 74) u89 89),Z3436,Z3436⟩⟩,⟨⟨(R (R Z1068 u5 5) u17 17),Z5004,(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,⟨Z1871,Z5803,Z1871,Z1871⟩,⟨Z2671,Z6646,Z2671,Z2671⟩,⟨Z3645,Z7355,Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z335,Z3875,Z7618,Z335⟩,⟨Z1368,Z5173,Z1368,Z1368⟩,⟨Z2113,Z6152,Z2113,Z2113⟩,⟨Z2999,(R Z6840 u68 68),Z2999,Z2999⟩⟩,⟨⟨Z618,Z4766,Z7773,Z618⟩,⟨(R u32 Z1521 32),Z5298,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2249 48),Z6315,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3210,Z7143,Z3210,Z3210⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4940,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5650,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2410 48),(R Z6505 u89 89),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3498,(R Z7260 u74 74),Z3498,Z3498⟩⟩,⟨⟨(R u82 Z1122 82),Z5026,(R u82 Z1122 82),(R u82 Z1122 82)⟩,⟨Z1930,Z5852,Z1930,Z1930⟩,⟨Z2748,(R Z6740 u68 68),Z2748,Z2748⟩,⟨Z3677,Z7381,Z3677,Z3677⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z3699,Z7411,(R u65 Z28 65)⟩,⟨(R u82 (R u70 Z1133 70) 82),Z5033,(R u82 (R u70 Z1133 70) 82),(R u82 (R u70 Z1133 70) 82)⟩,⟨Z1951,Z5862,Z1951,Z1951⟩,⟨(R Z2756 u50 50),(R (R Z6748 u68 68) u74 74),(R Z2756 u50 50),(R Z2756 u50 50)⟩⟩,⟨⟨Z346,Z3880,(R Z7634 u89 89),Z346⟩,⟨Z1373,Z5185,Z1373,Z1373⟩,⟨Z2130,(R Z6172 u74 74),Z2130,Z2130⟩,⟨(R (R Z3020 u51 51) u57 57),(R Z6846 u68 68),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z4776,Z7788,(R (R Z639 u5 5) u9 9)⟩,⟨(R u32 Z1532 32),Z5305,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2261 48),Z6324,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R (R Z3235 u55 55) u61 61),(R Z7173 u74 74),(R (R Z3235 u55 55) u61 61),(R (R Z3235 u55 55) u61 61)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4945,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u2 Z1727 2),Z5668,(R u2 Z1727 2),(R u2 Z1727 2)⟩,⟨(R u112 Z2432 112),(R Z6524 u89 89),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3506,(R Z7267 u74 74),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u2 Z154 2),Z3760,Z7444,(R u2 Z154 2)⟩,⟨(R u119 Z1190 119),Z5061,(R u119 Z1190 119),(R u119 Z1190 119)⟩,⟨Z1990,(R (R Z5962 u68 68) u74 74),Z1990,Z1990⟩,⟨(R u119 (R (R Z2834 u115 115) u117 117) 119),(R Z6769 u68 68),(R u119 (R (R Z2834 u115 115) u117 117) 119),(R u119 (R (R Z2834 u115 115) u117 117) 119)⟩⟩,⟨⟨(R u65 Z447 65),Z4092,Z7665,(R u65 Z447 65)⟩,⟨(R Z1410 u89 89),Z5225,(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨Z2162,(R Z6204 u74 74),Z2162,Z2162⟩,⟨(R Z3050 u115 115),(R Z6872 u68 68),(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨Z666,Z4850,Z666,Z666⟩,⟨(R u32 Z1575 32),Z5376,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2313,(R Z6408 u89 89),Z2313,Z2313⟩,⟨Z3320,(R Z7194 u74 74),Z3320,Z3320⟩⟩,⟨⟨Z979,Z4970,Z979,Z979⟩,⟨Z1800,Z5712,Z1800,Z1800⟩,⟨(R u112 Z2472 112),Z6560,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3533,Z7305,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3813,Z7476,(R u65 Z239 65)⟩,⟨(R u96 Z1229 96),Z5097,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2025,(R Z5998 u68 68),Z2025,Z2025⟩,⟨(R u113 Z2921 113),(R Z6806 u68 68),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z531,Z4560,(R Z7702 u89 89),Z531⟩,⟨(R u96 Z1446 96),Z5254,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2203,(R Z6250 u89 89),Z2203,Z2203⟩,⟨Z3103,Z7059,Z3103,Z3103⟩⟩,⟨⟨Z707,Z4908,Z707,Z707⟩,⟨(R u96 Z1607 96),Z5459,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2350 48),Z6440,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3395,(R (R Z7227 u74 74) u89 89),Z3395,Z3395⟩⟩,⟨⟨(R u82 Z1028 82),Z4992,(R u82 Z1028 82),(R u82 Z1028 82)⟩,⟨Z1846,Z5764,Z1846,Z1846⟩,⟨(R u113 Z2518 113),Z6604,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3614,Z7338,Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z308,Z3858,Z7594,Z308⟩,⟨Z1317,Z5142,Z1317,Z1317⟩,⟨(R u112 Z2071 112),Z6120,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2979,(R Z6824 u68 68),Z2979,Z2979⟩⟩,⟨⟨Z564,Z4750,Z7742,Z564⟩,⟨(R Z1489 u61 61),Z5274,(R Z1489 u61 61),(R Z1489 u61 61)⟩,⟨Z2233,Z6297,Z2233,Z2233⟩,⟨Z3175,Z7116,Z3175,Z3175⟩⟩,⟨⟨Z749,Z4929,Z749,Z749⟩,⟨(R u96 Z1648 96),Z5591,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2388 112),Z6476,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3447,(R (R Z7246 u74 74) u89 89),Z3447,Z3447⟩⟩,⟨⟨(R (R Z1090 u81 81) u117 117),Z5011,(R (R Z1090 u81 81) u117 117),(R (R Z1090 u81 81) u117 117)⟩,⟨(R (R Z1894 u5 5) u33 33),Z5815,(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨(R (R Z2676 u114 114) u115 115),Z6668,(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩,⟨Z3656,Z7364,Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z37 1) 2),Z3706,Z7416,(R u2 (R u1 Z37 1) 2)⟩,⟨(R u82 (R u70 Z1140 70) 82),Z5042,(R u82 (R u70 Z1140 70) 82),(R u82 (R u70 Z1140 70) 82)⟩,⟨(R u70 Z1960 70),Z5869,(R u70 Z1960 70),(R u70 Z1960 70)⟩,⟨Z2775,(R (R (R Z6753 u68 68) u74 74) u89 89),Z2775,Z2775⟩⟩,⟨⟨Z350,Z3884,Z7643,Z350⟩,⟨Z1377,Z5192,Z1377,Z1377⟩,⟨Z2135,(R Z6182 u74 74),Z2135,Z2135⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z6851 u68 68),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z646,Z4782,Z7810,Z646⟩,⟨(R u96 Z1546 96),Z5309,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2275 112),Z6328,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R u125 (R u119 Z3252 119) 125),(R Z7178 u74 74),(R u125 (R u119 Z3252 119) 125),(R u125 (R u119 Z3252 119) 125)⟩⟩,⟨⟨(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114),Z4949,(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114)⟩,⟨(R Z1759 u114 114),Z5679,(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R u112 Z2436 112),Z6534,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3514,(R Z7273 u74 74),Z3514,Z3514⟩⟩⟩,⟨⟨⟨Z158,Z3764,Z7451,Z158⟩,⟨(R u119 Z1194 119),Z5065,(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨(R Z2002 u55 55),(R Z5969 u68 68),(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨(R u119 (R (R Z2839 u115 115) u117 117) 119),(R Z6777 u68 68),(R u119 (R (R Z2839 u115 115) u117 117) 119),(R u119 (R (R Z2839 u115 115) u117 117) 119)⟩⟩,⟨⟨Z471,Z4152,Z7673,Z471⟩,⟨(R u32 Z1414 32),Z5236,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2183,(R Z6216 u74 74),Z2183,Z2183⟩,⟨Z3055,(R Z7041 u74 74),Z3055,Z3055⟩⟩,⟨⟨Z670,Z4871,Z670,Z670⟩,⟨(R u32 Z1579 32),Z5389,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u125 Z2327 125),Z6414,(R u125 Z2327 125),(R u125 Z2327 125)⟩,⟨Z3328,(R Z7199 u74 74),Z3328,Z3328⟩⟩,⟨⟨(R (R Z988 u81 81) u115 115),Z4974,(R (R Z988 u81 81) u115 115),(R (R Z988 u81 81) u115 115)⟩,⟨(R Z1815 u115 115),Z5733,(R Z1815 u115 115),(R Z1815 u115 115)⟩,⟨(R u112 Z2476 112),Z6574,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3553,Z7323,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u70 Z282 70),Z3827,Z7573,(R u70 Z282 70)⟩,⟨(R u96 Z1238 96),Z5110,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2039 48),(R Z6008 u68 68),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u113 Z2933 113),(R Z6810 u68 68),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4596,(R Z7710 u89 89),(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1456 96),Z5258,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2209,Z6258,Z2209,Z2209⟩,⟨(R u125 Z3138 125),Z7073,(R u125 Z3138 125),(R u125 Z3138 125)⟩⟩,⟨⟨Z735,Z4913,Z735,Z735⟩,⟨(R u32 Z1628 32),Z5487,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2360 48),(R Z6451 u89 89),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3425,(R Z7231 u74 74),Z3425,Z3425⟩⟩,⟨⟨Z1044,Z4996,Z1044,Z1044⟩,⟨Z1856,Z5777,Z1856,Z1856⟩,⟨Z2646,Z6618,Z2646,Z2646⟩,⟨Z3618,(R Z7344 u89 89),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u5 5),Z3862,Z7600,(R (R Z322 u3 3) u5 5)⟩,⟨(R Z1333 u18 18),Z5146,(R Z1333 u18 18),(R Z1333 u18 18)⟩,⟨Z2083,Z6134,Z2083,Z2083⟩,⟨Z2988,(R (R Z6830 u68 68) u89 89),Z2988,Z2988⟩⟩,⟨⟨Z590,Z4756,Z7749,Z590⟩,⟨Z1506,Z5284,Z1506,Z1506⟩,⟨Z2238,Z6302,Z2238,Z2238⟩,⟨(R Z3182 u61 61),(R Z7122 u89 89),(R Z3182 u61 61),(R Z3182 u61 61)⟩⟩,⟨⟨Z771,Z4933,Z771,Z771⟩,⟨(R u96 Z1652 96),Z5603,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2402 48),Z6488,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3454,(R Z7251 u74 74),Z3454,Z3454⟩⟩,⟨⟨Z1095,Z5015,Z1095,Z1095⟩,⟨Z1912,Z5837,Z1912,Z1912⟩,⟨(R u49 Z2687 49),Z6704,(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3665,Z7370,Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z3718,Z7421,(R u65 Z126 65)⟩,⟨Z1160,Z5050,Z1160,Z1160⟩,⟨(R u70 Z1968 70),Z5883,(R u70 Z1968 70),(R u70 Z1968 70)⟩,⟨(R (R Z2782 u114 114) u117 117),(R (R Z6757 u68 68) u74 74),(R (R Z2782 u114 114) u117 117),(R (R Z2782 u114 114) u117 117)⟩⟩,⟨⟨Z359,Z4012,Z7652,Z359⟩,⟨Z1394,Z5198,Z1394,Z1394⟩,⟨Z2141,(R (R Z6190 u74 74) u89 89),Z2141,Z2141⟩,⟨Z3032,(R Z6857 u68 68),Z3032,Z3032⟩⟩,⟨⟨Z651,Z4807,Z651,Z651⟩,⟨(R u96 Z1557 96),Z5353,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2285 112),Z6338,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7183 u74 74),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z4956,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨Z1765,Z5695,Z1765,Z1765⟩,⟨(R u48 Z2457 48),Z6541,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3521,(R Z7280 u74 74),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z221 65) 70),Z3771,Z7458,(R u70 (R u65 Z221 65) 70)⟩,⟨(R u32 Z1209 32),Z5069,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2014,(R Z5982 u68 68),Z2014,Z2014⟩,⟨Z2856,(R Z6783 u68 68),Z2856,Z2856⟩⟩,⟨⟨Z475,Z4216,(R Z7689 u89 89),Z475⟩,⟨(R u32 Z1425 32),Z5242,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2189,Z6234,Z2189,Z2189⟩,⟨Z3068,(R Z7045 u74 74),Z3068,Z3068⟩⟩,⟨⟨Z681,Z4888,Z681,Z681⟩,⟨(R u96 Z1599 96),Z5404,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u125 Z2335 125),Z6422,(R u125 Z2335 125),(R u125 Z2335 125)⟩,⟨Z3337,(R Z7217 u74 74),Z3337,Z3337⟩⟩,⟨⟨(R Z1010 u18 18),Z4979,(R Z1010 u18 18),(R Z1010 u18 18)⟩,⟨Z1821,Z5745,Z1821,Z1821⟩,⟨(R u112 Z2480 112),Z6579,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3560,Z7329,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u70 Z289 70),Z3831,(R Z7581 u89 89),(R u70 Z289 70)⟩,⟨(R u96 Z1245 96),Z5127,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2047 48),(R Z6022 u68 68),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2959,(R Z6815 u68 68),Z2959,Z2959⟩⟩,⟨⟨Z556,Z4733,(R Z7720 u89 89),Z556⟩,⟨Z1471,Z5262,Z1471,Z1471⟩,⟨Z2219,Z6266,Z2219,Z2219⟩,⟨(R u125 Z3150 125),(R Z7096 u89 89),(R u125 Z3150 125),(R u125 Z3150 125)⟩⟩,⟨⟨Z739,Z4921,Z739,Z739⟩,⟨(R u32 Z1635 32),Z5498,(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨(R u48 Z2364 48),Z6460,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3432,(R Z7236 u74 74),Z3432,Z3432⟩⟩,⟨⟨(R Z1064 u17 17),Z5001,(R Z1064 u17 17),(R Z1064 u17 17)⟩,⟨(R Z1867 u68 68),Z5787,(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R (R Z2650 u50 50) u51 51),Z6632,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3639,(R Z7351 u89 89),Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z332,Z3868,Z7612,Z332⟩,⟨Z1360,Z5160,Z1360,Z1360⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z6146,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R Z2996 u114 114),(R (R Z6834 u68 68) u89 89),(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨(R Z614 u74 74),Z4761,Z7761,(R Z614 u74 74)⟩,⟨(R Z1513 u89 89),Z5290,(R Z1513 u89 89),(R Z1513 u89 89)⟩,⟨Z2242,Z6310,Z2242,Z2242⟩,⟨(R u125 Z3191 125),Z7134,(R u125 Z3191 125),(R u125 Z3191 125)⟩⟩,⟨⟨Z775,Z4937,Z775,Z775⟩,⟨(R u96 Z1656 96),Z5643,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2406 48),(R Z6500 u89 89),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3464,(R Z7257 u74 74),Z3464,Z3464⟩⟩,⟨⟨(R Z1119 u6 6),Z5019,(R Z1119 u6 6),(R Z1119 u6 6)⟩,⟨(R Z1923 u117 117),Z5846,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z2736,(R (R Z6737 u68 68) u89 89),Z2736,Z2736⟩,⟨Z3671,Z7377,Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z130 65),Z3741,(R Z7435 u89 89),(R u65 Z130 65)⟩,⟨(R u119 Z1184 119),Z5057,(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨Z1978,Z5943,Z1978,Z1978⟩,⟨(R u119 Z2821 119),(R (R Z6762 u68 68) u74 74),(R u119 Z2821 119),(R u119 Z2821 119)⟩⟩,⟨⟨Z378,Z4068,Z7658,Z378⟩,⟨Z1406,Z5217,Z1406,Z1406⟩,⟨Z2146,(R Z6196 u74 74),Z2146,Z2146⟩,⟨Z3044,(R Z6863 u68 68),Z3044,Z3044⟩⟩,⟨⟨Z657,Z4818,Z657,Z657⟩,⟨(R u96 Z1561 96),Z5368,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2300,Z6402,Z2300,Z2300⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7190 u74 74),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4966,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5704,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2463 48),Z6546,(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3527,(R Z7290 u74 74),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3794,Z7469,(R u65 Z231 65)⟩,⟨(R u32 Z1216 32),Z5077,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u119 Z2019 119),(R Z5990 u68 68),(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨(R u119 Z2867 119),(R Z6787 u68 68),(R u119 Z2867 119),(R u119 Z2867 119)⟩⟩,⟨⟨Z512,Z4240,(R Z7694 u89 89),Z512⟩,⟨(R u32 Z1432 32),Z5247,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2198,Z6243,Z2198,Z2198⟩,⟨Z3080,(R Z7051 u74 74),Z3080,Z3080⟩⟩,⟨⟨(R Z695 u6 6),Z4903,(R Z695 u6 6),(R Z695 u6 6)⟩,⟨(R u96 Z1603 96),Z5416,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u125 Z2341 125),Z6428,(R u125 Z2341 125),(R u125 Z2341 125)⟩,⟨Z3385,(R Z7221 u74 74),Z3385,Z3385⟩⟩,⟨⟨(R u82 Z1017 82),Z4985,(R u82 Z1017 82),(R u82 Z1017 82)⟩,⟨Z1838,Z5757,Z1838,Z1838⟩,⟨(R u112 Z2484 112),Z6592,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3589,Z7334,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u70 (R Z296 u66 66) 70),Z3852,(R Z7586 u89 89),(R u70 (R Z296 u66 66) 70)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5138,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2061 112),Z6108,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R (R Z2968 u50 50) u57 57),(R Z6820 u68 68),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨Z560,Z4742,Z7736,Z560⟩,⟨Z1478,Z5266,Z1478,Z1478⟩,⟨Z2229,Z6276,Z2229,Z2229⟩,⟨(R u125 (R Z3155 u117 117) 125),Z7101,(R u125 (R Z3155 u117 117) 125),(R u125 (R Z3155 u117 117) 125)⟩⟩,⟨⟨Z743,Z4925,Z743,Z743⟩,⟨(R u96 Z1644 96),Z5543,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2378 112),Z6468,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3437,(R (R Z7241 u74 74) u89 89),Z3437,Z3437⟩⟩,⟨⟨Z1070,Z5006,Z1070,Z1070⟩,⟨Z1873,Z5804,Z1873,Z1873⟩,⟨Z2672,Z6648,Z2672,Z2672⟩,⟨Z3647,Z7356,Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z336,Z3876,Z7620,Z336⟩,⟨Z1369,Z5177,Z1369,Z1369⟩,⟨Z2115,Z6158,Z2115,Z2115⟩,⟨Z3005,(R Z6841 u68 68),Z3005,Z3005⟩⟩,⟨⟨Z621,Z4767,Z7774,Z621⟩,⟨(R u32 Z1522 32),Z5300,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2254 48),Z6316,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3211,Z7152,Z3211,Z3211⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4941,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5652,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2411 48),(R Z6508 u89 89),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3500,(R Z7262 u74 74),Z3500,Z3500⟩⟩,⟨⟨(R u82 Z1126 82),Z5028,(R u82 Z1126 82),(R u82 Z1126 82)⟩,⟨Z1932,Z5857,Z1932,Z1932⟩,⟨Z2749,(R Z6741 u68 68),Z2749,Z2749⟩,⟨Z3680,Z7383,Z3680,Z3680⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34698 ok34698)
