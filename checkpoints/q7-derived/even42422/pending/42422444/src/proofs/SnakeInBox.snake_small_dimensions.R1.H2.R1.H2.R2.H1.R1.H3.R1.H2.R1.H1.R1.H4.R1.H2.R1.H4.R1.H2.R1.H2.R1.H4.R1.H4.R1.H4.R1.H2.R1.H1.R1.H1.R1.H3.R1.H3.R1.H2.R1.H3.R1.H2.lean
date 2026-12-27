import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1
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
private def s21865 : Store4 := (node (node (node (node (node (node (lf 1204357) (lf 9150566932148176764958) (lf 1204357) (lf 1204357)) (node (lf 134702322458773) (lf 6124985642184786214924) (lf 134702322458773) (lf 134702322458773)) (node (lf 8120901657) (lf 137452510806052) (lf 8120901657) (lf 8120901657)) (lf 3293461)) (node (node (lf 10403094675) (lf 1157515273583230988) (lf 10403094675) (lf 10403094675)) (node (lf 4228341807) (lf 7748326143371455447054) (lf 4228341807) (lf 4228341807)) (node (lf 17114587355) (lf 7748524331441874059332) (lf 17114587355) (lf 17114587355)) (lf 3539291)) (node (node (lf 52228882915343) (lf 882796797234806822) (lf 52228882915343) (lf 52228882915343)) (node (lf 40136939708425) (lf 1126034056791621646) (lf 40136939708425) (lf 40136939708425)) (lf 8389533773) (lf 7379472327789397770256)) (node (node (lf 1425580) (lf 738671705165299720) (lf 1425580) (lf 1425580)) (node (lf 14027432137) (lf 7231871359099246788634) (lf 14027432137) (lf 14027432137)) (lf 66528440393785) (lf 8043555121041219354652))) (node (node (node (lf 581671) (lf 7379508373079091216430) (lf 581671) (lf 581671)) (node (lf 12282388647) (lf 6567788564747913576460) (lf 12282388647) (lf 12282388647)) (node (lf 138003542139091) (lf 8560172046994641551398) (lf 138003542139091) (lf 138003542139091)) (lf 3178789)) (node (node (lf 1243039680132513813) (lf 1157532865903755278) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 17114325167) (lf 1125990076325855246) (lf 17114325167) (lf 17114325167)) (node (lf 1827025) (lf 8560235114981610897478) (lf 1827025) (lf 1827025)) (lf 3539313)) (node (node (lf 1319069) (lf 891820489163980868) (lf 1319069) (lf 1319069)) (node (lf 120410416455883) (lf 1071946881200062484) (lf 120410416455883) (lf 120410416455883)) (lf 1153054011731804336) (lf 7600761203478323494936)) (node (node (lf 16040468655) (lf 891802890870751240) (lf 16040468655) (lf 16040468655)) (node (lf 8929206034056162730178) (lf 909835986715328538) (lf 8929206034056162730178) (lf 8929206034056162730178)) (lf 1144052860663513274) (lf 8043618171436002656284))) (node (node (node (lf 1207006484530167821) (lf 9150566947541339553850) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 12416622761) (lf 1071965572361142284) (lf 12416622761) (lf 12416622761)) (node (lf 9224362949183415074970) (lf 137452510822438) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3424565)) (node (node (lf 117659959279762) (lf 801729254290505748) (lf 117659959279762) (lf 117659959279762)) (node (lf 2105529) (lf 9076599803072016171022) (lf 2105529) (lf 2105529)) (node (lf 16443580645) (lf 134156392153204) (lf 16443580645) (lf 16443580645)) (lf 3391869)) (node (node (lf 1026915284316102788) (lf 115462278226002) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 990906280989769868) (lf 9002812830075578630164) (lf 990906280989769868) (lf 990906280989769868)) (lf 68727597867061) (lf 7379517368183718068248)) (node (node (lf 11879702697) (lf 130855037599752) (lf 11879702697) (lf 11879702697)) (node (lf 119311307415701) (lf 1099009161297821722) (lf 119311307415701) (lf 119311307415701)) (lf 140204578889967) (lf 9150566931048665137180))) (node (node (node (lf 113811198828687) (lf 97867339808776) (lf 113811198828687) (lf 113811198828687)) (node (lf 9224227824150620029082) (lf 6124985643284297842702) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16980353237) (lf 1071965574911279154) (lf 16980353237) (lf 16980353237)) (lf 3342661)) (node (node (lf 981871590655615122) (lf 945844442769276954) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 125907840311429) (lf 945866981952339982) (lf 125907840311429) (lf 125907840311429)) (lf 128108474212521) (lf 981891931754414110)) (node (node (lf 89464347826477860678565896) (lf 111060069744648) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 122609439662223) (lf 8560235087493820203028) (lf 122609439662223) (lf 122609439662223)) (lf 9298262528114529304756) (lf 7379409283991684235292)) (node (node (lf 102816619585683) (lf 134156391448584) (lf 102816619585683) (lf 102816619585683)) (node (lf 135804250415303) (lf 1071954578855313444) (lf 135804250415303) (lf 135804250415303)) (lf 3449251) (lf 7379535385880762466334)))) (node (node (node (node (lf 10000375941) (lf 7527082322370501181480) (lf 10000375941) (lf 10000375941)) (node (lf 9002839869819446395028) (lf 8559955859918876213260) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14564368585) (lf 1126035157779660836) (lf 14564368585) (lf 14564368585)) (lf 3473689)) (node (node (lf 1466515) (lf 111061480079372) (lf 1466515) (lf 1466515)) (node (lf 8523341879) (lf 9076491716680959082510) (lf 8523341879) (lf 8523341879)) (node (lf 14967038111) (lf 945866985576218692) (lf 14967038111) (lf 14967038111)) (lf 3440993)) (node (node (lf 10551960982613844549646) (lf 141300801519654) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 99135754527527676485877768) (lf 7305604288900155785236) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 140203907735759) (lf 8043618164838932889616)) (node (node (lf 3020201997) (lf 111060606681096) (lf 3020201997) (lf 3020201997)) (node (lf 14027399313) (lf 8560036932408750424090) (lf 14027399313) (lf 14027399313)) (lf 136905775456473) (lf 6862999529118679597084))) (node (node (node (lf 4899086345) (lf 7822320306140008218676) (lf 4899086345) (lf 4899086345)) (node (lf 16577388711) (lf 7748380185467472363532) (lf 16577388711) (lf 16577388711)) (node (lf 138003676356819) (lf 909835987520634918) (lf 138003676356819) (lf 138003676356819)) (lf 3326245)) (node (node (lf 7822230220957885309074) (lf 141300801323022) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 499769) (lf 909818393723715598) (lf 499769) (lf 499769)) (node (lf 2105565) (lf 1126015368851767366) (lf 2105565) (lf 2105565)) (lf 3342709)) (node (node (lf 29140078370853) (lf 130855038361668) (lf 29140078370853) (lf 29140078370853)) (node (lf 119860593516738) (lf 7305658332095684329492) (lf 119860593516738) (lf 119860593516738)) (lf 16577896691) (lf 6862900447727854010392)) (node (node (lf 16040452263) (lf 891803990382395400) (lf 16040452263) (lf 16040452263)) (node (lf 8929206034056095482002) (lf 9002902905366661087258) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 2072701) (lf 9371783744745506291740))) (node (node (node (lf 112711552835717) (lf 9150503904843137646664) (lf 112711552835717) (lf 112711552835717)) (node (lf 16711622809) (lf 945866981818122252) (lf 16711622809) (lf 16711622809)) (node (lf 6241869901) (lf 9076743931454231822374) (lf 6241869901) (lf 6241869901)) (lf 3375425)) (node (node (lf 84628054252200188107194376) (lf 945844442366623764) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1614019) (lf 7748515294555805351950) (lf 1614019) (lf 1614019)) (node (lf 16443547813) (lf 1071984268756713554) (lf 16443547813) (lf 16443547813)) (lf 3539325)) (node (node (lf 3691323431) (lf 134153975898228) (lf 3691323431) (lf 3691323431)) (node (lf 12322848423588720590862) (lf 909835986312675348) (lf 12322848423588720590862) (lf 12322848423588720590862)) (lf 136905641320629) (lf 7600959361861928157208)) (node (node (lf 11879686289) (lf 1098987168514752520) (lf 11879686289) (lf 11879686289)) (node (lf 8117540287063797563540) (lf 6567788577942053109796) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 9445881518900173848766) (lf 7379454321087469649950))) (node (node (node (lf 927837191354318991) (lf 13557309448) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 4094074909) (lf 909808498118918158) (lf 4094074909) (lf 4094074909)) (node (lf 9298154428528259072156) (lf 945866984368259122) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 3457353)) (node (node (lf 1286173) (lf 747687708901818404) (lf 1286173) (lf 1286173)) (node (lf 8412670170696942895236) (lf 1107996568537972750) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 136904835670185) (lf 7379382255796850196496)) (node (node (lf 128104984289447) (lf 693632409685573640) (lf 128104984289447) (lf 128104984289447)) (node (lf 8781587041621250719886) (lf 9003056024455457079316) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 140204444672215) (lf 7895918118056491204636)) (node (node (lf 1089971177462849682) (lf 6124958620587021942796) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 14967038163) (lf 9002893903664964468772) (lf 14967038163) (lf 14967038163)) (lf 3358983) (lf 7896044219945569435678)))) (node (node (node (node (lf 13221666949) (lf 7379535391378320605224) (lf 13221666949) (lf 13221666949)) (node (lf 65424767508531) (lf 8559982881516640485388) (lf 65424767508531) (lf 65424767508531)) (node (lf 14564270233) (lf 7748434242956652068902) (lf 14564270233) (lf 14564270233)) (lf 3391773)) (node (node (lf 14161436819) (lf 725160913396727822) (lf 14161436819) (lf 14161436819)) (node (lf 12819325111) (lf 7231862345302922264590) (lf 12819325111) (lf 12819325111)) (node (lf 778321) (lf 1099009164116394052) (lf 778321) (lf 778321)) (lf 3539297)) (node (node (lf 14966579343) (lf 141303217438758) (lf 14966579343) (lf 14966579343)) (node (lf 128106595147973) (lf 9002704743684521541652) (lf 128106595147973) (lf 128106595147973)) (lf 139654084813006) (lf 9150485859658302554128)) (node (node (lf 11611185293) (lf 1098959680723648520) (lf 11611185293) (lf 11611185293)) (node (lf 1522266157846528083) (lf 909824991598886938) (lf 1522266157846528083) (lf 1522266157846528083)) (lf 9445854497302812229816) (lf 8043591149838238384156))) (node (node (node (lf 22541666230281) (lf 8043618185729653817398) (lf 22541666230281) (lf 22541666230281)) (node (lf 8120639541) (lf 7305712370893166362636) (lf 8120639541) (lf 8120639541)) (node (lf 138003407855819) (lf 9002902911963730853926) (lf 138003407855819) (lf 138003407855819)) (lf 3457321)) (node (node (lf 12282224787) (lf 141303217242126) (lf 12282224787) (lf 12282224787)) (node (lf 1564849) (lf 1125991175837499406) (lf 1564849) (lf 1564849)) (node (lf 1777825) (lf 9076897071433748742214) (lf 1777825) (lf 1777825)) (lf 3408249)) (node (node (lf 160532187676709) (lf 111063962533921) (lf 160532187676709) (lf 160532187676709)) (node (lf 114912724082829) (lf 1071947980711706644) (lf 114912724082829) (lf 114912724082829)) (lf 16846348531) (lf 7379454317788934766616)) (node (node (lf 131404458746023) (lf 137450093854728) (lf 131404458746023) (lf 131404458746023)) (node (lf 64327135158293) (lf 1044946174559977498) (lf 64327135158293) (lf 64327135158293)) (lf 139105067245757) (lf 7822338307344378200092))) (node (node (node (lf 918828891648401540) (lf 88520619204628) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1414164371881811994) (lf 1071972169431007244) (lf 1414164371881811994) (lf 1414164371881811994)) (node (lf 6241820701) (lf 1108016361357885478) (lf 6241820701) (lf 6241820701)) (lf 3506497)) (node (node (lf 1269787) (lf 1098966829697499156) (lf 1269787) (lf 1269787)) (node (lf 1613893) (lf 9076680867865308987406) (lf 1613893) (lf 1613893)) (node (lf 66528037642313) (lf 137454927282280) (lf 66528037642313) (lf 66528037642313)) (lf 3441023)) (node (node (lf 11678318759) (lf 137454524047464) (lf 11678318759) (lf 11678318759)) (node (lf 114912858267791) (lf 9002902902068126203924) (lf 114912858267791) (lf 114912858267791)) (lf 139104933028053) (lf 9298059816646293913624)) (node (node (lf 16174686353) (lf 15973564424) (lf 16174686353) (lf 16174686353)) (node (lf 9003002018649834291348) (lf 7748380198661611896868) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 1056881) (lf 6862972508620426952734))) (node (node (node (lf 82208726765350394861289480) (lf 15973228552) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 12685107373) (lf 9002677718788222386190) (lf 12685107373) (lf 12685107373)) (node (lf 6376087583) (lf 137452510920754) (lf 6376087583) (lf 6376087583)) (lf 3277139)) (node (node (lf 85837127537679366701088780) (lf 111061681578020) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1468220762757857351) (lf 9002956941965119864846) (lf 1468220762757857351) (lf 1468220762757857351)) (lf 1117020815994978472) (lf 7379400270195359711248)) (node (node (lf 8560118009301034123428) (lf 882783596853706760) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 5436465169) (lf 6125057707475405668378) (lf 5436465169) (lf 5436465169)) (lf 140204310192311) (lf 9297870667660967264284)) (node (node (lf 29140480991253) (lf 909805199449767948) (lf 29140480991253) (lf 29140480991253)) (node (lf 135804653068487) (lf 1071965573971755044) (lf 135804653068487) (lf 135804653068487)) (lf 3375377) (lf 9297996769550045495326)))) (node (node (node (node (lf 319497) (lf 8043618180232095678508) (lf 319497) (lf 319497)) (node (lf 12416639155) (lf 7748371178268217606156) (lf 12416639155) (lf 12416639155)) (node (lf 51133398278171) (lf 1125997774517977126) (lf 51133398278171) (lf 51133398278171)) (lf 3359007)) (node (node (lf 46732801155093) (lf 1157516373229092878) (lf 46732801155093) (lf 46732801155093)) (node (lf 12819292335) (lf 8560027918612425900046) (lf 12819292335) (lf 12819292335)) (node (lf 729121) (lf 1044946177512767558) (lf 729121) (lf 729121)) (lf 3285391)) (node (node (lf 270365) (lf 111062621102130) (lf 270365) (lf 270365)) (node (lf 128107668906181) (lf 7231862348601457147924) (lf 128107668906181) (lf 128107668906181)) (lf 1974385) (lf 6346382606463792283672)) (node (node (lf 1360121175547961358) (lf 1044919782924828680) (lf 1360121175547961358) (lf 1360121175547961358)) (node (lf 120410953392339) (lf 1071964473789022234) (lf 120410953392339) (lf 120410953392339)) (lf 140204578857147) (lf 7379535384781250838556))) (node (node (node (lf 42333143965709) (lf 8043735281518988918842) (lf 42333143965709) (lf 42333143965709)) (node (lf 12416639157) (lf 7748515293456293724172) (lf 12416639157) (lf 12416639157)) (node (lf 9224371956933029675210) (lf 1044946175365283878) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3195187)) (node (node (lf 100066162573458) (lf 725164212334313492) (lf 100066162573458) (lf 100066162573458)) (node (lf 1548449) (lf 7748434229762512535566) (lf 1548449) (lf 1548449)) (node (lf 1990885) (lf 1098993771356258386) (lf 1990885) (lf 1990885)) (lf 3539321)) (node (node (lf 125906229502117) (lf 1044943976006484038) (lf 125906229502117) (lf 125906229502117)) (node (lf 121509793800333) (lf 7305712375291212873748) (lf 121509793800333) (lf 121509793800333)) (lf 16846315699) (lf 7379481339386699038744)) (node (node (lf 3288702993) (lf 130853829492744) (lf 3288702993) (lf 3288702993)) (node (lf 121510330785989) (lf 8560235090792355086362) (lf 121510330785989) (lf 121510330785989)) (lf 1153060609204125884) (lf 8855392004271011168284))) (node (node (node (lf 25840603766799) (lf 88520618311688) (lf 25840603766799) (lf 25840603766799)) (node (lf 16845889723) (lf 1108016359613054988) (lf 16845889723) (lf 16845889723)) (node (lf 14832853197) (lf 1071964475399634994) (lf 14832853197) (lf 14832853197)) (lf 3195205)) (node (node (lf 50031738740763) (lf 747686059164614682) (lf 50031738740763) (lf 50031738740763)) (node (lf 117111747322053) (lf 8560181040999756775438) (lf 117111747322053) (lf 117111747322053)) (lf 136905372803301) (lf 878288799225069596)) (node (node (lf 22542605918217) (lf 17249026286) (lf 22542605918217) (lf 22542605918217)) (node (lf 113813078204559) (lf 130855440908308) (lf 113813078204559) (lf 113813078204559)) (lf 139104664461493) (lf 6420178592157042720796)) (node (node (lf 168229171789875) (lf 1044950569250865160) (lf 168229171789875) (lf 168229171789875)) (node (lf 65426781003847) (lf 9076545771971115532324) (lf 65426781003847) (lf 65426781003847)) (lf 2105585) (lf 7822230222052832739358))) (node (node (node (lf 7674638256168252850316) (lf 725157614727577612) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12684992669) (lf 6567734522651896659982) (lf 12684992669) (lf 12684992669)) (node (lf 6375989279) (lf 1099009162908434482) (lf 6375989279) (lf 6375989279)) (lf 3424597)) (node (node (lf 6936696433977169445004) (lf 1098968479837356068) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 117661167575234) (lf 1126027459721756686) (lf 117661167575234) (lf 117661167575234)) (lf 925741) (lf 7379409277394614468624)) (node (node (lf 1044936280432255140) (lf 130851413278728) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 14027448525) (lf 1071946881602715674) (lf 14027448525) (lf 14027448525)) (lf 1144050111280234678) (lf 8043537106642709839900)) (node (node (lf 93091568025198314593222676) (lf 9002650696090946486284) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 5973401625) (lf 1044946175231066148) (lf 5973401625) (lf 5973401625)) (lf 3522833) (lf 8043708244528061857822))))) (node (node (node (node (node (lf 1597573) (lf 9298140884738121613342) (lf 1597573) (lf 1597573)) (node (lf 6936804533563976614036) (lf 6567707499954620760076) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14564384981) (lf 1071972171041620004) (lf 14564384981) (lf 14564384981)) (lf 3326229)) (node (node (lf 12013707411) (lf 747686058225090572) (lf 12013707411) (lf 12013707411)) (node (lf 4228341791) (lf 8559982882616152113166) (lf 4228341791) (lf 4228341791)) (node (lf 14967070879) (lf 1071965576119238724) (lf 14967070879) (lf 14967070879)) (lf 3318163)) (node (node (lf 52231030431771) (lf 891803996489564198) (lf 52231030431771) (lf 52231030431771)) (node (lf 44535120453641) (lf 6125012668180596998164) (lf 44535120453641) (lf 44535120453641)) (lf 8389533741) (lf 7379508356586416799760)) (node (node (lf 1523884) (lf 801722100888010760) (lf 1523884) (lf 1523884)) (node (lf 16174948557) (lf 7305658335394219212826) (lf 16174948557) (lf 16174948557)) (lf 113643749955258445950812216) (lf 6862972507520915324956))) (node (node (node (lf 1179981587828293640) (lf 8043618181331607306286) (lf 1179981587828293640) (lf 1179981587828293640)) (node (lf 135801968418983) (lf 7231871351402665394188) (lf 135801968418983) (lf 135801968418983)) (node (lf 121510733439131) (lf 1071964474594328614) (lf 121510733439131) (lf 121510733439131)) (lf 3195173)) (node (node (lf 117108257235077) (lf 891801246435426318) (lf 117108257235077) (lf 117108257235077)) (node (lf 516157) (lf 6567788565847425204238) (lf 516157) (lf 516157)) (node (lf 1826977) (lf 1071972173323321414) (lf 1826977) (lf 1826977)) (lf 3178869)) (node (node (lf 1319065) (lf 111063829061700) (lf 1319065) (lf 1319065)) (node (lf 981897982156300482) (lf 9002749779680795328532) (lf 981897982156300482) (lf 981897982156300482)) (lf 1153054011731607728) (lf 7895909108658213191704)) (node (node (lf 131403519221927) (lf 111061680553992) (lf 131403519221927) (lf 131403519221927)) (node (lf 8043744303020015894674) (lf 7748524308352129875994) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 1144052860663316666) (lf 8855274910680699322396))) (node (node (node (lf 95117487743109) (lf 9298140900131284402234) (lf 95117487743109) (lf 95117487743109)) (node (lf 16711622837) (lf 9002902897670079692812) (lf 16711622837) (lf 16711622837)) (node (lf 9224371956382669815962) (lf 8560235097389424853030) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3359035)) (node (node (lf 1253401) (lf 882794047583322132) (lf 1253401) (lf 1253401)) (node (lf 1450145) (lf 1125997772907364366) (lf 1450145) (lf 1450145)) (node (lf 15638241477) (lf 135255903780982) (lf 15638241477) (lf 15638241477)) (lf 3416479)) (node (node (lf 1026919682362613892) (lf 127556906131560) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 990904631520952460) (lf 9076599806370551054356) (lf 990904631520952460) (lf 990904631520952460)) (lf 68727329169461) (lf 7379535382582227583000)) (node (node (lf 11879702673) (lf 111063962533896) (lf 11879702673) (lf 11879702673)) (node (lf 121510330671253) (lf 1108016360552579098) (lf 121510330671253) (lf 121510330671253)) (lf 140204578824383) (lf 9298140883638609985564))) (node (node (node (lf 95668115996815) (lf 141299189956616) (lf 95668115996815) (lf 95668115996815)) (node (lf 4094124085) (lf 6567707501054132387854) (lf 4094124085) (lf 4094124085)) (node (lf 16980353229) (lf 9002902918560800620594) (lf 16980353229) (lf 16980353229)) (lf 3211591)) (node (node (lf 981886983952629915) (lf 1044923634571608090) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 8412670172896167502018) (lf 1044946173754671118) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 136905372803273) (lf 981891933633462330)) (node (node (lf 97318121824421) (lf 130851279044616) (lf 97318121824421) (lf 97318121824421)) (node (lf 131405532684431) (lf 1071972169967878164) (lf 131405532684431) (lf 131405532684431)) (lf 2023543) (lf 7526983236581629083676)) (node (node (lf 133603213631667) (lf 16779165704) (lf 133603213631667) (lf 133603213631667)) (node (lf 14564384967) (lf 9076599815166644076580) (lf 14564384967) (lf 14564384967)) (lf 3482023) (lf 7527109338470707314718)))) (node (node (node (node (lf 11074117765) (lf 7822230227550390878248) (lf 11074117765) (lf 11074117765)) (node (lf 9002857884217955877012) (lf 9002677717688710758412) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16711885013) (lf 7231925408891845099558) (lf 16711885013) (lf 16711885013)) (lf 3490073)) (node (node (lf 1728659) (lf 1044923633632083980) (lf 1728659) (lf 1728659)) (node (lf 4228243487) (lf 1125984578767634446) (lf 4228243487) (lf 4228243487)) (node (lf 17114587343) (lf 130855441301572) (lf 17114587343) (lf 17114587343)) (lf 3473761)) (node (node (lf 10671579279) (lf 945847192018108454) (lf 10671579279) (lf 10671579279)) (node (lf 99135754527527676485861384) (lf 909811797056503828) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 140203907735727) (lf 7527172381168909221904)) (node (node (lf 11879686309) (lf 945837291111350280) (lf 11879686309) (lf 11879686309)) (node (lf 16174948497) (lf 1071947981114359834) (lf 16174948497) (lf 16174948497)) (lf 136905775456441) (lf 7379508363183486566428))) (node (node (node (lf 2751668233) (lf 7822338320538517733428) (lf 2751668233) (lf 2751668233)) (node (lf 9076653869361651925158) (lf 1071947980174835724) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122610245066907) (lf 7748524314949199642662) (lf 122610245066907) (lf 122610245066907)) (lf 3162407)) (node (node (lf 7822230220957683957892) (lf 945844441963970574) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 96718788214909369626001440) (lf 7748380186566983991310) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1810593) (lf 9003056051943247773766) (lf 1810593) (lf 1810593)) (lf 3211639)) (node (node (lf 1315079681447624741) (lf 141303217684548) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 1679437) (lf 909818394126368788) (lf 1679437) (lf 1679437)) (lf 16846332147) (lf 7379409281792660979736)) (node (node (lf 12819226767) (lf 111061814788104) (lf 12819226767) (lf 12819226767)) (node (lf 1744981) (lf 9076689881661633511450) (lf 1744981) (lf 1744981)) (lf 8389566557) (lf 7527172387765978988572))) (node (node (node (lf 112711552966797) (lf 8855392028460266979400) (lf 112711552966797) (lf 112711552966797)) (node (lf 9150418326558640242840) (lf 1044946173620453388) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 8389369947) (lf 1071984265803923494) (lf 8389369947) (lf 8389369947)) (lf 3408193)) (node (node (lf 14563877013) (lf 1044923634168954900) (lf 14563877013) (lf 14563877013)) (node (lf 1630403) (lf 8560172033800502018062) (lf 1630403) (lf 1630403)) (node (lf 15369543845) (lf 1099009165055918162) (lf 15369543845) (lf 15369543845)) (lf 3359103)) (node (node (lf 1324087980348211239) (lf 135253487526006) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 114912858300615) (lf 7748524305053594992660) (lf 114912858300615) (lf 114912858300615)) (lf 139104664576213) (lf 7822320290746845429784)) (node (node (lf 16174686381) (lf 137452241600520) (lf 16174686381) (lf 16174686381)) (node (lf 9003002018649834406036) (lf 7231871364596804927524) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 1056895) (lf 8043537107742221467678))) (node (node (node (lf 113261375897743) (lf 115459526115336) (lf 113261375897743) (lf 113261375897743)) (node (lf 8389107765) (lf 7748299121773691174926) (lf 8389107765) (lf 8389107765)) (node (lf 6376087639) (lf 1044946176170590258) (lf 6376087639) (lf 6376087639)) (lf 3359055)) (node (node (lf 15944730714125) (lf 801730904430362660) (lf 15944730714125) (lf 15944730714125)) (node (lf 8412670172895966150788) (lf 137452510625806) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 1117024664621449416) (lf 5829873768000938803216)) (node (node (lf 128105521160359) (lf 738668406630367240) (lf 128105521160359) (lf 128105521160359)) (node (lf 8781650092566125297806) (lf 1099009160895168532) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 140204444672183) (lf 8043492070646436053020)) (node (node (lf 1089973376486105234) (lf 6567680478356856487948) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 135804116164807) (lf 909835987386417188) (lf 135804116164807) (lf 135804116164807)) (lf 3244301) (lf 8043618172535514284062)))) (node (node (node (node (lf 13221798021) (lf 8043618178033072422952) (lf 13221798021) (lf 13221798021)) (node (lf 65425170161715) (lf 6125057699778824273932) (lf 65425170161715) (lf 65425170161715)) (node (lf 16711884953) (lf 8560090982201348735014) (lf 16711884953) (lf 16711884953)) (lf 3440925)) (node (node (lf 1220629) (lf 725164211931660302) (lf 1220629) (lf 1220629)) (node (lf 12819325103) (lf 7305649321597894688782) (lf 12819325103) (lf 12819325103)) (node (lf 761945) (lf 137454926987332) (lf 761945) (lf 761945)) (lf 3211625)) (node (node (lf 8191210140627843104910) (lf 1098969579348983846) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 128107132035271) (lf 1125984579170287636) (lf 128107132035271) (lf 128107132035271)) (lf 139654084812974) (lf 9298059812248247402512)) (node (node (lf 12684992653) (lf 1107966880112607240) (lf 12684992653) (lf 12684992653)) (node (lf 185823237144659) (lf 1071954578184224794) (lf 185823237144659) (lf 185823237144659)) (lf 9445854497302006923448) (lf 9297969746852769595420))) (node (node (node (lf 40133852274697) (lf 8043681238323460374586) (lf 40133852274697) (lf 40133852274697)) (node (lf 3825541145) (lf 909824990659362828) (lf 3825541145) (lf 3825541145)) (node (lf 120410684874907) (lf 9076689888258703278118) (lf 120410684874907) (lf 120410684874907)) (lf 3506473)) (node (node (lf 14429708435) (lf 1098966829294845966) (lf 14429708435) (lf 14429708435)) (node (lf 1564833) (lf 7231925395697705566222) (lf 1564833) (lf 1564833)) (node (lf 2105553) (lf 1126034060549718086) (lf 2105553) (lf 2105553)) (lf 3424633)) (node (node (lf 99517413531813) (lf 111063963279430) (lf 99517413531813) (lf 99517413531813)) (node (lf 121509793849541) (lf 9002758786880050085908) (lf 121509793849541) (lf 121509793849541)) (lf 16577880275) (lf 6641602569237720039448)) (node (node (lf 131403384938639) (lf 882803388063301640) (lf 131403384938639) (lf 131403384938639)) (node (lf 64327135043605) (lf 130855440957466) (lf 64327135043605) (lf 64327135043605)) (lf 1153060609606975676) (lf 8043699236229295472668))) (node (node (node (lf 918828892453732493) (lf 16778535041) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 12685107379) (lf 9002956940865608237068) (lf 12685107379) (lf 12685107379)) (node (lf 8389369933) (lf 1126034058402234406) (lf 8389369933) (lf 8389369933)) (lf 3522881)) (node (node (lf 32437673631771) (lf 1107974028952256532) (lf 32437673631771) (lf 32437673631771)) (node (lf 178125984563269) (lf 1126007668512161806) (lf 178125984563269) (lf 178125984563269)) (node (lf 66528037642281) (lf 9076897090125446414440) (lf 66528037642281) (lf 66528037642281)) (lf 3473791)) (node (node (lf 12215189671) (lf 134156391817332) (lf 12215189671) (lf 12215189671)) (node (lf 131405666967695) (lf 1126008768426459156) (lf 131405666967695) (lf 131405666967695)) (lf 139104933028021) (lf 9371846792941266337816)) (node (node (lf 1466419) (lf 134153975529480) (lf 1466419) (lf 1466419)) (node (lf 1761367) (lf 8560036937906308562980) (lf 1761367) (lf 1761367)) (lf 2105599) (lf 8043564129339985739806))) (node (node (node (lf 82209907429036952849072140) (lf 17248927752) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12685107357) (lf 9076464695083194810382) (lf 12685107357) (lf 12685107357)) (node (lf 8523604055) (lf 1071972171981144114) (lf 8523604055) (lf 8523604055)) (lf 3293523)) (node (node (lf 85837127663781805736280076) (lf 945846092506480676) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 118211393167559) (lf 1126015365093670926) (lf 118211393167559) (lf 118211393167559)) (lf 1117024664621220008) (lf 7822122127965194256400)) (node (node (lf 1044931881915957412) (lf 891790796242665480) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 5436448841) (lf 7305649328194964455450) (lf 5436448841) (lf 5436448841)) (lf 1144050661371822294) (lf 9371657643955939688476)) (node (node (lf 64324987412517) (lf 7748272099076415275020) (lf 64324987412517) (lf 64324987412517)) (node (lf 16577650887) (lf 9002902910864219226148) (lf 16577650887) (lf 16577650887)) (lf 3440913) (lf 9371783745845017919518)))) (node (node (node (node (lf 581641) (lf 7527172396562072010796) (lf 581641) (lf 581641)) (node (lf 12416639143) (lf 8560027917512914272268) (lf 12416639143) (lf 12416639143)) (node (lf 52232909905947) (lf 7305793449980110340134) (lf 52232909905947) (lf 52232909905947)) (lf 3408159)) (node (node (lf 46732801187861) (lf 801729253887852558) (lf 46732801187861) (lf 46732801187861)) (node (lf 12819292319) (lf 1071946880797409294) (lf 12819292319) (lf 12819292319)) (node (lf 106390194915959185433296928) (lf 130855441317958) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3457393)) (node (node (lf 270361) (lf 945853789087875122) (lf 270361) (lf 270361)) (node (lf 8560262142083443769540) (lf 7305649324896429572116) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 13577380161131920359472) (lf 6641530511643681980440)) (node (node (lf 11142112670088899641358) (lf 130852218683400) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 118211795902611) (lf 9002893898167406329882) (lf 118211795902611) (lf 118211795902611)) (lf 140204578660539) (lf 7600896313666168111132))) (node (node (node (lf 42334217707533) (lf 9150539925943575281722) (lf 42334217707533) (lf 42334217707533)) (node (lf 12416639145) (lf 909835985775804428) (lf 12416639145) (lf 12416639145)) (node (lf 8191345281055680184474) (lf 130855441055782) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3277107)) (node (node (lf 117658348617874) (lf 738678859507204116) (lf 117658348617874) (lf 117658348617874)) (node (lf 2105533) (lf 8560090969007209201678) (lf 2105533) (lf 2105533)) (node (lf 1876163) (lf 137453047988306) (lf 1876163) (lf 1876163)) (lf 3187075)) (node (node (lf 125905692565637) (lf 141303217700934) (lf 125905692565637) (lf 125905692565637)) (node (lf 990906280989769924) (lf 909824991196233748) (lf 990906280989769924) (lf 990906280989769924)) (lf 16309182643) (lf 7379508360984463310872)) (node (node (lf 3288670225) (lf 1098976173398310920) (lf 3288670225) (lf 3288670225)) (node (lf 121510330785941) (lf 1071972170370531354) (lf 121510330785941) (lf 121510330785941)) (lf 1720445434923499582) (lf 9298113862040845713436))) (node (node (node (lf 43432789811215) (lf 88521021014024) (lf 43432789811215) (lf 43432789811215)) (node (lf 12550824091) (lf 137454926528524) (lf 12550824091) (lf 12550824091)) (node (lf 16980353243) (lf 909835988325941298) (lf 16980353243) (lf 16980353243)) (lf 3227973)) (node (node (lf 120407060603027) (lf 882794047985975322) (lf 120407060603027) (lf 120407060603027)) (node (lf 125907840344261) (lf 1071965572495360014) (lf 125907840344261) (lf 125907840344261)) (lf 132506789388489) (lf 878304192388087836)) (node (node (lf 57727112241189) (lf 1108019659557224564) (lf 57727112241189) (lf 57727112241189)) (node (lf 131406606491851) (lf 1098989369685868564) (lf 131406606491851) (lf 131406606491851)) (lf 139104664330421) (lf 6641539521041959993372)) (node (node (lf 168229171806259) (lf 130855977238536) (lf 168229171806259) (lf 168229171806259)) (node (lf 12618104422856315822150) (lf 1125991177313894436) (lf 12618104422856315822150) (lf 12618104422856315822150)) (lf 3187075) (lf 8043591150937750011934))) (node (node (node (lf 936845490254913678) (lf 725160913262510092) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 16980091053) (lf 7231817309306648477710) (lf 16980091053) (lf 16980091053)) (node (lf 8523603999) (lf 137454926839858) (lf 8523603999) (lf 8523603999)) (lf 3359063)) (node (node (lf 8117414157133615939732) (lf 1107975679092113444) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 117661570228418) (lf 1099009160492515342) (lf 117661570228418) (lf 117661570228418)) (lf 1024077) (lf 8043492064049366286352)) (node (node (lf 12550791341) (lf 1098956382188716040) (lf 12550791341) (lf 12550791341)) (node (lf 14027448521) (lf 9002749782979330211866) (lf 14027448521) (lf 14027448521)) (lf 2039929) (lf 6641602571436743295004)) (node (node (lf 101716973740197) (lf 9076437672385918910476) (lf 101716973740197) (lf 101716973740197)) (node (lf 8120901717) (lf 130855441039396) (lf 8120901717) (lf 8120901717)) (lf 3178773) (lf 8043735266125826129950))))) (node (node (node (node (node (lf 1597587) (lf 9371927861033094037534) (lf 1597587) (lf 1597587)) (node (lf 9002857885867424759972) (lf 7231790286609372577804) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14564384969) (lf 1108016361223667748) (lf 14564384969) (lf 14564384969)) (lf 3408153)) (node (node (lf 14161191059) (lf 801729253753634828) (lf 14161191059) (lf 14161191059)) (node (lf 8523341883) (lf 1071941383239188494) (lf 8523341883) (lf 8523341883)) (node (lf 14967038159) (lf 9002902928456405270596) (lf 14967038159) (lf 14967038159)) (lf 3375457)) (node (node (lf 10551960982613844549658) (lf 1157533967026012198) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 57729259986953) (lf 6567734525950431543316) (lf 57729259986953) (lf 57729259986953)) (lf 7583932461) (lf 7822230214356251344912)) (node (node (lf 1523886) (lf 882786895388639240) (lf 1523886) (lf 1523886)) (node (lf 14027432081) (lf 909818394529021978) (lf 14027432081) (lf 14027432081)) (lf 113643749955258445145505848) (lf 7379481341585722294300))) (node (node (node (lf 1677860873) (lf 7822239241346715402292) (lf 1677860873) (lf 1677860873)) (node (lf 16577388723) (lf 7305658327697637818380) (lf 16577388723) (lf 16577388723)) (node (lf 138003542139083) (lf 9002893904764476096550) (lf 138003542139083) (lf 138003542139083)) (lf 3260709)) (node (node (lf 6641530511650192507012) (lf 1157533965415399438) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 516153) (lf 7231871352502177021966) (lf 516153) (lf 516153)) (node (lf 1810649) (lf 9002956972751445442630) (lf 1810649) (lf 1810649)) (lf 3277173)) (node (node (lf 1319057) (lf 945863684692525124) (lf 1319057) (lf 1319057)) (node (lf 113263389532354) (lf 6567788569145960087572) (lf 113263389532354) (lf 113263389532354)) (lf 9445818464106941382832) (lf 8043483061248158040088)) (node (node (lf 12819226791) (lf 945846087204503560) (lf 12819226791) (lf 12819226791)) (node (lf 8929188018558074372242) (lf 8560181047596826542106) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 1135045111048782010) (lf 9150422815860589019164))) (node (node (node (lf 112710479126669) (lf 9371927876426256826426) (lf 112710479126669) (lf 112710479126669)) (node (lf 12416524441) (lf 9076689873965052117004) (lf 12416524441) (lf 12416524441)) (node (lf 1810525) (lf 1071972171175837734) (lf 1810525) (lf 1810525)) (lf 3506491)) (node (node (lf 10330573028833030774804) (lf 891801246838079508) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 2105521) (lf 7305793436785970806798) (lf 2105521) (lf 2105521)) (node (lf 15638241445) (lf 16779165898) (lf 15638241445) (lf 15638241445)) (lf 3473789)) (node (node (lf 1026919682631049348) (lf 15973564577) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 990906280989720716) (lf 7305793440084505690132) (lf 990906280989720716) (lf 990906280989720716)) (lf 1675405039931916340) (lf 8043618169236979400728)) (node (node (lf 16174686383) (lf 945864778902454280) (lf 16174686383) (lf 16174686383)) (node (lf 134704470204565) (lf 137454926643226) (lf 134704470204565) (lf 134704470204565)) (lf 9445881521099733975230) (lf 9371927859933582409756))) (node (node (node (lf 113260302041231) (lf 107762944606216) (lf 113260302041231) (lf 113260302041231)) (node (lf 4094124061) (lf 7231790287708884205582) (lf 4094124061) (lf 4094124061)) (node (lf 14832738461) (lf 9076689894855773044786) (lf 14832738461) (lf 14832738461)) (lf 3260743)) (node (node (lf 981886983818403986) (lf 130852689494042) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 7822338331541218279556) (lf 130855440859150) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 136905372803241) (lf 5756068777307456864272)) (node (node (lf 101716168335525) (lf 1098955282677071880) (lf 101716168335525) (lf 101716168335525)) (node (lf 8781650092566125297862) (lf 9002956945263654748180) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 66528440148023) (lf 7600770212876601507868)) (node (node (lf 837769598330101906) (lf 5460875833932270125068) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 16577667287) (lf 7305793448880598712356) (lf 16577667287) (lf 16577667287)) (lf 3514795) (lf 7600896314765679738910)))) (node (node (node (node (lf 13221601413) (lf 9150395800859894513704) (lf 13221601413) (lf 13221601413)) (node (lf 9002857885867424645268) (lf 6125012663782550487052) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14564368537) (lf 7305712385186817523750) (lf 14564368537) (lf 14564368537)) (lf 3522841)) (node (node (lf 12013756563) (lf 1098966829160628236) (lf 12013756563) (lf 12013756563)) (node (lf 8523341871) (lf 6125057700878335901710) (lf 8523341871) (lf 8523341871)) (node (lf 14966972575) (lf 137452511068228) (lf 14966972575) (lf 14966972575)) (lf 3490145)) (node (node (lf 12819095707) (lf 1157540564095877158) (lf 12819095707) (lf 12819095707)) (node (lf 114912455614661) (lf 8559982885914686996500) (lf 114912455614661) (lf 114912455614661)) (lf 132507191861423) (lf 7822320286348798918672)) (node (node (lf 11879686285) (lf 1044916484389896200) (lf 11879686285) (lf 11879686285)) (node (lf 1728595) (lf 9076545766473557393434) (lf 1728595) (lf 1728595)) (lf 136905641238713) (lf 7527082315773431414812))) (node (node (node (lf 4899151881) (lf 8855392017465150701620) (lf 4899151881) (lf 4899151881)) (node (lf 3825655833) (lf 9002758782482003574796) (lf 3825655833) (lf 3825655833)) (node (lf 138003676356811) (lf 8560181054193896308774) (lf 138003676356811) (lf 138003676356811)) (lf 3211559)) (node (node (lf 7822230220957885309060) (lf 1157540562485264398) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1564861) (lf 1071947980309053454) (lf 1564861) (lf 1564861)) (node (lf 1777873) (lf 1099009164250611782) (lf 1777873) (lf 1777873)) (lf 3252619)) (node (node (lf 160531650773029) (lf 1098986072023400516) (lf 160531650773029) (lf 160531650773029)) (node (lf 5167947789) (lf 7748380189865518874644) (lf 5167947789) (lf 5167947789)) (lf 16443662547) (lf 8043492068447412797464)) (node (node (lf 16040583343) (lf 945847186716147720) (lf 16040583343) (lf 16040583343)) (node (lf 64327135158341) (lf 1126008768829112346) (lf 64327135158341) (lf 64327135158341)) (lf 8389566525) (lf 7822320292945868685340))) (node (node (node (lf 774704907479523460) (lf 9298113886230101524552) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 1531963) (lf 1098989369148997644) (lf 1531963) (lf 1531963)) (node (lf 6241869853) (lf 9003056034351061729318) (lf 6241869853) (lf 6241869853)) (lf 3440961)) (node (node (lf 14564139161) (lf 130852689444884) (lf 14564139161) (lf 14564139161)) (node (lf 1663171) (lf 1071964472983715854) (lf 1663171) (lf 1663171)) (node (lf 1099005867796758692) (lf 137454927102034) (lf 1099005867796758692) (lf 1099005867796758692)) (lf 3383707)) (node (node (lf 100617059377319) (lf 130855977885778) (lf 100617059377319) (lf 100617059377319)) (node (lf 131405666967755) (lf 8560181044298291658772) (lf 131405666967755) (lf 131405666967755)) (lf 139104664576181) (lf 8043681219631762702360)) (node (node (lf 11879653521) (lf 115462277578760) (lf 11879653521) (lf 11879653521)) (node (lf 9002984002601856041108) (lf 7305658340891777351716) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 1056893) (lf 6862963501421172195358))) (node (node (node (lf 9346855575561) (lf 141301337702408) (lf 9346855575561) (lf 9346855575561)) (node (lf 8389107741) (lf 8559955861018387841038) (lf 8389107741) (lf 8389107741)) (node (lf 6376087631) (lf 130855441154098) (lf 6376087631) (lf 6376087631)) (lf 3539279)) (node (node (lf 51129237069845) (lf 882795697723179044) (lf 51129237069845) (lf 51129237069845)) (node (lf 1630279) (lf 8560235084195285319694) (lf 1630279) (lf 1630279)) (lf 1117024664621449384) (lf 6641530507245635469328)) (node (node (lf 128104984289445) (lf 747675606019325960) (lf 128104984289445) (lf 128104984289445)) (node (lf 8781650092566125265038) (lf 1108016360149925908) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 136905775308983) (lf 8855148809891132719132)) (node (node (lf 1089973376620322962) (lf 7231763265011608305676) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 14430134471) (lf 7748524313849688014884) (lf 14430134471) (lf 14430134471)) (lf 3293453) (lf 8855274911780210950174)))) (node (node (node (node (lf 882795696851353733) (lf 7527172394363048755240) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 65424633258023) (lf 7305649320498383061004) (lf 65424633258023) (lf 65424633258023)) (node (lf 9150562459341049888920) (lf 1071954578989531174) (lf 9150562459341049888920) (lf 9150562459341049888920)) (lf 3473693)) (node (node (lf 29139004497941) (lf 738678859104550926) (lf 29139004497941) (lf 29139004497941)) (node (lf 12819325087) (lf 909817294212071438) (lf 12819325087) (lf 12819325087)) (node (lf 729169) (lf 1126035159927144516) (lf 729169) (lf 729169)) (lf 3309929)) (node (node (lf 1318945) (lf 137450094862374) (lf 1318945) (lf 1318945)) (node (lf 128107668906183) (lf 6125057704176870785044) (lf 128107668906183) (lf 128107668906183)) (lf 131957436039342) (lf 9371846788543219826704)) (node (node (lf 846773498580074636) (lf 801725399422943240) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 185823505580115) (lf 9076599809669085937690) (lf 185823505580115) (lf 185823505580115)) (lf 9445854496202495295672) (lf 6863008536317934354460))) (node (node (node (lf 1155085) (lf 8043699252721969889338) (lf 1155085) (lf 1155085)) (node (lf 8120639529) (lf 1071954577244700684) (lf 8120639529) (lf 8120639529)) (node (lf 138003407855771) (lf 1126008769634418726) (lf 138003407855771) (lf 138003407855771)) (lf 3359023)) (node (node (lf 14429905043) (lf 1107974028549603342) (lf 14429905043) (lf 14429905043)) (node (lf 1548473) (lf 7305712371992677990414) (lf 1548473) (lf 1548473)) (node (lf 1712289) (lf 1044950575827714130) (lf 1712289) (lf 1712289)) (lf 3449251)) (node (node (lf 95119098552453) (lf 111063963017286) (lf 95119098552453) (lf 95119098552453)) (node (lf 112713566560397) (lf 9076545763175022510100) (lf 112713566560397) (lf 112713566560397)) (lf 16577880243) (lf 7379472332187444281368)) (node (node (lf 8781505959783715618958) (lf 891810587452260360) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 102762974726248130400632852) (lf 1098989370088521754) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 9445872513900345000124) (lf 8043708243428550230044))) (node (node (node (lf 918828892453707908) (lf 88520081375240) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 16845873339) (lf 1071984264059093004) (lf 16845873339) (lf 16845873339)) (node (lf 8389369885) (lf 7305793456577180106802) (lf 8389369885) (lf 8389369885)) (lf 3547567)) (node (node (lf 50029859676187) (lf 137449759211540) (lf 50029859676187) (lf 50029859676187)) (node (lf 178126521434181) (lf 909835985910022158) (lf 178126521434181) (lf 178126521434181)) (node (lf 1621357445551554600) (lf 1108019664724607092) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3506559)) (node (node (lf 12215238823) (lf 141303620681844) (lf 12215238823) (lf 12215238823)) (node (lf 122609439695047) (lf 945866982354993172) (lf 122609439695047) (lf 122609439695047)) (lf 136905641074869) (lf 6198817663272125448220)) (node (node (lf 32439284441139) (lf 135253487173640) (lf 32439284441139) (lf 32439284441139)) (node (lf 48934106587207) (lf 1071947981785448484) (lf 48934106587207) (lf 48934106587207)) (lf 2105597) (lf 6862999530218191224862))) (node (node (node (lf 82209907429036952849072136) (lf 134151224066056) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 16980091067) (lf 1125981280232701966) (lf 16980091067) (lf 16980091067)) (node (lf 6376054815) (lf 9002956961756329164850) (lf 6376054815) (lf 6376054815)) (lf 3342675)) (node (node (lf 85837127663781805736230924) (lf 130852890877988) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 963883583378350274) (lf 1071984264193310734) (lf 963883583378350274) (lf 963883583378350274)) (lf 1024113) (lf 8043483056850111528976)) (node (node (lf 1044936279962468516) (lf 111060203978760) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 5436416017) (lf 909817295017377818) (lf 5436416017) (lf 5436416017)) (lf 1144050661371822262) (lf 6862945485923151052828)) (node (node (lf 64324987412501) (lf 8559928838321111941132) (lf 64324987412501) (lf 64324987412501)) (node (lf 9076798002144061571270) (lf 1126008769500200996) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3457297) (lf 8043681222930297585694)))) (node (node (node (node (lf 319503) (lf 7822320301741961707564) (lf 319503) (lf 319503)) (node (lf 135802102669479) (lf 1071946880663191564) (lf 135802102669479) (lf 135802102669479)) (node (lf 1558297154291458074) (lf 909834888008990758) (lf 1558297154291458074) (lf 1558297154291458074)) (lf 3440927)) (node (node (lf 1243039678521868309) (lf 1157522970298957838) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 17114325175) (lf 9002749776382260445198) (lf 17114325175) (lf 17114325175)) (node (lf 1827037) (lf 1098989373041311814) (lf 1827037) (lf 1827037)) (lf 3482023)) (node (node (lf 270353) (lf 130853830402098) (lf 270353) (lf 270353)) (node (lf 1044953874766045382) (lf 909817294614724628) (lf 1044953874766045382) (lf 1044953874766045382)) (lf 132507192074449) (lf 6862891440528599253016)) (node (node (lf 11879702695) (lf 137449288450056) (lf 11879702695) (lf 11879702695)) (node (lf 120410819158163) (lf 9076680874462378754074) (lf 120410819158163) (lf 120410819158163)) (lf 138005018534075) (lf 7822257242551085383708))) (node (node (node (lf 42334217805837) (lf 9298113878533520130106) (lf 42334217805837) (lf 42334217805837)) (node (lf 12416639129) (lf 7748524300655548481548) (lf 12416639129) (lf 12416639129)) (node (lf 9224371956933029675162) (lf 1098989370893828134) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3309875)) (node (node (lf 117659959230610) (lf 747686058761961492) (lf 117659959230610) (lf 117659959230610)) (node (lf 1515697) (lf 1071954577378918414) (lf 1515697) (lf 1515697)) (node (lf 1990851) (lf 130857454616680) (lf 1990851) (lf 1990851)) (lf 3219847)) (node (node (lf 810742502202318980) (lf 1098987171535028294) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 8117504253868195217548) (lf 7748434233061047418900) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 2007157) (lf 7822230218754297856024)) (node (node (lf 7583703057) (lf 891820483057057800) (lf 7583703057) (lf 7583703057)) (node (lf 134704470319301) (lf 1071984264998617114) (lf 134704470319301) (lf 134704470319301)) (lf 14093889002893308837950) (lf 8043744272225569259548))) (node (node (node (lf 43433863553039) (lf 90170758299656) (lf 43433863553039) (lf 43433863553039)) (node (lf 16845856947) (lf 5682263785514463297550) (lf 16845856947) (lf 16845856947)) (node (lf 14832853149) (lf 7748524321546269409330) (lf 14832853149) (lf 14832853149)) (lf 3260741)) (node (node (lf 120409073901723) (lf 891801247240732698) (lf 120409073901723) (lf 120409073901723)) (node (lf 125908377215173) (lf 9002902898769591320590) (lf 125908377215173) (lf 125908377215173)) (lf 132506789388457) (lf 981891931620196380)) (node (node (lf 57727112224777) (lf 882782497342062600) (lf 57727112224777) (lf 57727112224777)) (node (lf 131405532717199) (lf 1107996568940625940) (lf 131405532717199) (lf 131405532717199)) (lf 9298276040563618513076) (lf 6715326497336932417564)) (node (node (lf 102816619602099) (lf 1098993765584617480) (lf 102816619602099) (lf 102816619602099)) (node (lf 119311441748167) (lf 7305712384087305895972) (lf 119311441748167) (lf 119311441748167)) (lf 3318163) (lf 6863008537417445982238))) (node (node (node (lf 936845490254913676) (lf 725164211797442572) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 16980091037) (lf 7305604285601620901902) (lf 16980091037) (lf 16980091037)) (node (lf 14967070935) (lf 9076897060438632464434) (lf 14967070935) (lf 14967070935)) (lf 3359067)) (node (node (lf 8117414157133615890572) (lf 801732003941990438) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1646665) (lf 137454926544910) (lf 1646665) (lf 1646665)) (lf 1024045) (lf 6641584550441164013584)) (node (node (lf 12483674284) (lf 137448483045384) (lf 12483674284) (lf 12483674284)) (node (lf 16174948559) (lf 9076536759274302636058) (lf 16174948559) (lf 16174948559)) (lf 66528440393833) (lf 7379472334386467536924)) (node (node (lf 103915996995749) (lf 5682263784414951669772) (lf 103915996995749) (lf 103915996995749)) (node (lf 5973385241) (lf 1098989370759610404) (lf 5973385241) (lf 5973385241)) (lf 3227925) (lf 8043744273325080887326))))) (node (node (node (node (node (lf 13020315780) (lf 7379508369780556333096) (lf 13020315780) (lf 13020315780)) (node (lf 9002857885867424759956) (lf 909808497984700428) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16711885015) (lf 9076897052742051069988) (lf 16711885015) (lf 16711885015)) (lf 3424537)) (node (node (lf 1269907) (lf 891801246301208588) (lf 1269907) (lf 1269907)) (node (lf 4228309023) (lf 9002704740385986658318) (lf 4228309023) (lf 4228309023)) (node (lf 17114587351) (lf 1126008771647684676) (lf 17114587351) (lf 17114587351)) (lf 3408225)) (node (node (lf 86441664369572614550798350) (lf 111061815795750) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 57729259970569) (lf 7231817312605183361044) (lf 57729259970569) (lf 57729259970569)) (lf 8389238829) (lf 7379535378184181071888)) (node (node (lf 1417261) (lf 891794094777597960) (lf 1417261) (lf 1417261)) (node (lf 16174948553) (lf 7748380193164053757978) (lf 16174948553) (lf 16174948553)) (lf 113643749955257345633878072) (lf 8043564128240474112028))) (node (node (node (lf 2751602697) (lf 8043618184630142189620) (lf 2751602697) (lf 2751602697)) (node (lf 12819292327) (lf 909818393589497868) (lf 12819292327) (lf 12819292327)) (node (lf 122610245066955) (lf 1126007670122774566) (lf 122610245066955) (lf 122610245066955)) (lf 3309861)) (node (node (lf 7822122132367603810436) (lf 111061480095758) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 516145) (lf 7305658328797149446158) (lf 516145) (lf 516145)) (node (lf 1810641) (lf 9076743949046417866822) (lf 1810641) (lf 1810641)) (lf 3309941)) (node (node (lf 1351717) (lf 1044942876494856260) (lf 1351717) (lf 1351717)) (node (lf 119860459299010) (lf 7231871355800711905300) (lf 119860459299010) (lf 119860459299010)) (lf 1153054011328954544) (lf 6641539518842936737816)) (node (node (lf 11745419407) (lf 130852889853960) (lf 11745419407) (lf 11745419407)) (node (lf 8929206032956583854226) (lf 1071965573300666394) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 1144052310303523002) (lf 9297996768450533867548))) (node (node (node (lf 112711552868493) (lf 8855355999663247949896) (lf 112711552868493) (lf 112711552868493)) (node (lf 16711622825) (lf 1126008767889588236) (lf 16711622825) (lf 16711622825)) (node (lf 6241869909) (lf 9002956955159259398182) (lf 6241869909) (lf 6241869909)) (lf 3350935)) (node (node (lf 10330573028833030774792) (lf 111061480144916) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 9445588753034933305504) (lf 909834886398377998) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 16443547845) (lf 1108019662308687988) (lf 16443547845) (lf 16443547845)) (lf 3506557)) (node (node (lf 1368103) (lf 17248927946) (lf 1368103) (lf 1368103)) (node (lf 1695823) (lf 1071964473386369044) (lf 1695823) (lf 1695823)) (lf 1675407238955171892) (lf 7527172385566955733016)) (node (node (lf 11879686313) (lf 130855171833864) (lf 11879686313) (lf 11879686313)) (node (lf 9003002018649834406084) (lf 1126034057596928026) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 9445881521099197104318) (lf 6862945487022662680606))) (node (node (node (lf 113261375783055) (lf 108862456250376) (lf 113261375783055) (lf 113261375783055)) (node (lf 8389107771) (lf 7305577264003856629774) (lf 8389107771) (lf 8389107771)) (node (lf 16980353181) (lf 1126008770439725106) (lf 16980353181) (lf 16980353181)) (lf 3424585)) (node (node (lf 981886983952621714) (lf 1098966830100152346) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 8412634141899923931268) (lf 1098989369283215374) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 132506789159081) (lf 6198790635077291409424)) (node (node (lf 128104447402149) (lf 666610811518697480) (lf 128104447402149) (lf 128104447402149)) (node (lf 8191291231262545068174) (lf 1071984264595963924) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 1684412239320891446) (lf 7822131141761518780444)) (node (node (lf 1089973376620331187) (lf 6051171644292049518604) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 122609976631495) (lf 8560172045895129923620) (lf 122609976631495) (lf 122609976631495)) (lf 3547567) (lf 7822257243650597011486)))) (node (node (node (node (lf 11074183301) (lf 9297969753449839362088) (lf 11074183301) (lf 11074183301)) (node (lf 1499191) (lf 7231817308207136849932) (lf 1499191) (lf 1499191)) (node (lf 16711885001) (lf 909824992404193318) (lf 16711885001) (lf 16711885001)) (lf 3375389)) (node (node (lf 14161240211) (lf 1107974028415385612) (lf 14161240211) (lf 14161240211)) (node (lf 8523341855) (lf 6567779558648170446862) (lf 8523341855) (lf 8523341855)) (node (lf 778329) (lf 1071972173189103684) (lf 778329) (lf 778329)) (lf 3514795)) (node (node (lf 12819095695) (lf 130853025095718) (lf 12819095695) (lf 12819095695)) (node (lf 119310502125765) (lf 1071941383641841684) (lf 119310502125765) (lf 119310502125765)) (lf 140203773255855) (lf 8043681215233716191248)) (node (node (lf 12684992677) (lf 130851815981064) (lf 12684992677) (lf 12684992677)) (node (lf 50033618231379) (lf 7305712378589747757082) (lf 50033618231379) (lf 50033618231379)) (lf 9445854497302812360920) (lf 7822230220953321111580))) (node (node (node (lf 4899282953) (lf 9298113875234985246772) (lf 4899282953) (lf 4899282953)) (node (lf 3825639449) (lf 1125991175703281676) (lf 3825639449) (lf 3825639449)) (node (lf 122610245001371) (lf 1071965574105972774) (lf 122610245001371) (lf 122610245001371)) (lf 3424553)) (node (node (lf 12282175635) (lf 130852689395726) (lf 12282175635) (lf 12282175635)) (node (lf 1564857) (lf 9002758783581515202574) (lf 1564857) (lf 1564857)) (node (lf 2105561) (lf 137454927003718) (lf 2105561) (lf 2105561)) (lf 3375481)) (node (node (lf 160532187643941) (lf 137452108128324) (lf 160532187643941) (lf 160532187643941)) (node (lf 114912724082885) (lf 8560036929110215540756) (lf 114912724082885) (lf 114912724082885)) (lf 16443662515) (lf 6641584554839210524696)) (node (node (lf 16040452239) (lf 130853024088072) (lf 16040452239) (lf 16040452239)) (node (lf 46734814781461) (lf 945866982757646362) (lf 46734814781461) (lf 46734814781461)) (lf 14020102025498824769596) (lf 8043681221830785957916))) (node (node (node (lf 918820095555379332) (lf 88520216551438) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 1414164371881812018) (lf 1107996568403755020) (lf 1414164371881812018) (lf 1414164371881812018)) (node (lf 8389369941) (lf 1099009162103128102) (lf 8389369941) (lf 8389369941)) (lf 3473729)) (node (node (lf 972878685320454292) (lf 141303217291284) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 1728707) (lf 9002893891570336563214) (lf 1728707) (lf 1728707)) (node (lf 1908841) (lf 1099009166532313192) (lf 1908841) (lf 1908841)) (lf 3408255)) (node (node (lf 100067236446375) (lf 1098993768604794962) (lf 100067236446375) (lf 100067236446375)) (node (lf 131405666967751) (lf 1071965572898013204) (lf 131405666967751) (lf 131405666967751)) (lf 139104933028069) (lf 8855337958876459368472)) (node (node (lf 16174686377) (lf 127556905664520) (lf 16174686377) (lf 16174686377)) (node (lf 9003002017000365523092) (lf 909818395200110628) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 1056889) (lf 8043555122140730982430))) (node (node (node (lf 26939175837705) (lf 127554154201096) (lf 26939175837705) (lf 26939175837705)) (node (lf 12685107381) (lf 1071938084704256014) (lf 12685107381) (lf 12685107381)) (node (lf 8523604059) (lf 1098989371699134514) (lf 8523604059) (lf 8523604059)) (lf 3162451)) (node (node (lf 33537050976269) (lf 891802896977936420) (lf 33537050976269) (lf 33537050976269)) (node (lf 5839069255) (lf 1071972169565224974) (lf 5839069255) (lf 5839069255)) (lf 1080992018976014504) (lf 6862891436130552741904)) (node (node (lf 828759099802173604) (lf 801718802353078280) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 8781650092016033906830) (lf 137454926594068) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 140204310421719) (lf 9150296715071022415900)) (node (node (lf 1482805) (lf 7305550241306580729868) (lf 1482805) (lf 1482805)) (node (lf 16577650899) (lf 8560181053094384680996) (lf 16577650899) (lf 16577650899)) (lf 3326221) (lf 9150422816960100646942)))) (node (node (node (node (lf 122889) (lf 7822230229749414133804) (lf 122889) (lf 122889)) (node (lf 101717107957927) (lf 909817294077853708) (lf 101717107957927) (lf 101717107957927)) (node (lf 1794139) (lf 9002812839971183280166) (lf 1794139) (lf 1794139)) (lf 3490077)) (node (node (lf 46731190542357) (lf 747686058359308302) (lf 46731190542357) (lf 46731190542357)) (node (lf 17114325179) (lf 7748371179367729233934) (lf 17114325179) (lf 17114325179)) (node (lf 1056857) (lf 945866985710436422) (lf 1056857) (lf 1056857)) (lf 3342697)) (node (node (lf 270367) (lf 891810593559330866) (lf 270367) (lf 270367)) (node (lf 128107132035269) (lf 6567779561946705330196) (lf 128107132035269) (lf 128107132035269)) (lf 139654017433774) (lf 5829873772398985314328)) (node (node (lf 1433647) (lf 891797393312530440) (lf 1433647) (lf 1433647)) (node (lf 185823505596499) (lf 8560172040397571784730) (lf 185823505596499) (lf 185823505596499)) (lf 139105067032763) (lf 8043600157037493141532))) (node (node (node (lf 24740957921293) (lf 8043708259921224646714) (lf 24740957921293) (lf 24740957921293)) (node (lf 8120639513) (lf 7305793435686459179020) (lf 8120639513) (lf 8120639513)) (node (lf 138003407790235) (lf 945866983562952742) (lf 138003407790235) (lf 138003407790235)) (lf 3162419)) (node (node (lf 14429905055) (lf 137449759162382) (lf 14429905055) (lf 14429905055)) (node (lf 1548465) (lf 909824990793580558) (lf 1548465) (lf 1548465)) (node (lf 9445732885817342951584) (lf 130855978221650) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3506553)) (node (node (lf 125905692598437) (lf 141300801781830) (lf 125905692598437) (lf 125905692598437)) (node (lf 121509793849485) (lf 1125991176240152596) (lf 121509793849485) (lf 121509793849485)) (lf 16846315731) (lf 7822194189957278826520)) (node (node (lf 3288719377) (lf 111062620192776) (lf 3288719377) (lf 3288719377)) (node (lf 119311307530437) (lf 1107996569343279130) (lf 119311307530437) (lf 119311307530437)) (lf 1153060609606779068) (lf 8043735265026314502172))) (node (node (node (lf 2080514063) (lf 88520215609352) (lf 2080514063) (lf 2080514063)) (node (lf 12819325107) (lf 9003056020057410568204) (lf 12819325107) (lf 12819325107)) (node (lf 14832853205) (lf 909834888814297138) (lf 14832853205) (lf 14832853205)) (lf 3178821)) (node (node (lf 50031738724379) (lf 738678859909857306) (lf 50031738724379) (lf 50031738724379)) (node (lf 178126521466949) (lf 7748524301755060109326) (lf 178126521466949) (lf 178126521466949)) (lf 1621361843598065704) (lf 3539327)) (node (node (lf 1384489) (lf 16779165857) (lf 1384489) (lf 1384489)) (node (lf 131405532717255) (lf 1044946174157324308) (lf 131405532717255) (lf 131405532717255)) (lf 139104664461525) (lf 6346391615862070296604)) (node (node (lf 168228903354419) (lf 16778870792) (lf 168228903354419) (lf 168228903354419)) (node (lf 52232641470535) (lf 9002758795676143108132) (lf 52232641470535) (lf 52232641470535)) (lf 2105593) (lf 7379508364282998194206))) (node (node (node (lf 82209907429036952849055752) (lf 16778534920) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 12685058221) (lf 6051225688587089690638) (lf 12685058221) (lf 12685058221)) (node (lf 8523604047) (lf 1071984266609229874) (lf 8523604047) (lf 8523604047)) (lf 3391829)) (node (node (lf 121506572181645) (lf 141303217422372) (lf 121506572181645) (lf 121506572181645)) (node (lf 113263121064130) (lf 9003056021156922195982) (lf 113263121064130) (lf 113263121064130)) (lf 925773) (lf 6862900443329807499280)) (node (node (lf 1044936280432255142) (lf 945833992576417800) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 7583965201) (lf 7748371185964799000602) (lf 7583965201) (lf 7583965201)) (lf 1117028513516011702) (lf 7379454319987958022172)) (node (node (lf 64324987297813) (lf 1071934786035105804) (lf 64324987297813) (lf 64324987297813)) (node (lf 5973401673) (lf 945866983428735012) (lf 5973401673) (lf 5973401673)) (lf 3490065) (lf 8043699237328807100446)))) (node (node (node (node (lf 581647) (lf 8855392013067104190508) (lf 581647) (lf 581647)) (node (lf 16577405111) (lf 1125990076191637516) (lf 16577405111) (lf 16577405111)) (node (lf 121510733439179) (lf 7748515307749944885286) (lf 121510733439179) (lf 121510733439179)) (lf 3490079)) (node (node (lf 1243039680132481045) (lf 882794047180668942) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 12819226783) (lf 9076536752677232869390) (lf 12819226783) (lf 12819226783)) (node (lf 1827033) (lf 137452511084614) (lf 1827033) (lf 1827033)) (lf 3506545)) (node (node (lf 1319071) (lf 141303217537074) (lf 1319071) (lf 1319071)) (node (lf 1044953874766045380) (lf 7748371182666264117268) (lf 1044953874766045380) (lf 1044953874766045380)) (lf 1153054011731804368) (lf 7379400274593406222360)) (node (node (lf 11879702671) (lf 747687700647411720) (lf 11879702671) (lf 11879702671)) (node (lf 133605361377491) (lf 1126007669317468186) (lf 133605361377491) (lf 133605361377491)) (lf 1144052860663513306) (lf 7896044218846057807900))) (node (node (node (lf 1207006483456327693) (lf 8855419042361449857082) (lf 1207006483456327693) (lf 1207006483456327693)) (node (lf 16711622839) (lf 8560181039900245147660) (lf 16711622839) (lf 16711622839)) (node (lf 9224371956933029609626) (lf 1107996570148585510) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3326259)) (node (node (lf 117659959279768) (lf 1157516373631746068) (lf 117659959279768) (lf 117659959279768)) (node (lf 1515681) (lf 9002812826777043746830) (lf 1515681) (lf 1515681)) (node (lf 16242213058) (lf 1099005865984163944) (lf 16242213058) (lf 16242213058)) (lf 3375485)) (node (node (lf 1026919682631073957) (lf 137452242346054) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 936861435992506508) (lf 1071954577781571604) (lf 936861435992506508) (lf 936861435992506508)) (lf 68727597867093) (lf 8043591147639215128600)) (node (node (lf 11879702701) (lf 111063828299784) (lf 11879702701) (lf 11879702701)) (node (lf 117112149942421) (lf 9076843004048964386842) (lf 117112149942421) (lf 117112149942421)) (lf 1720445434923302974) (lf 8855419025868775440412))) (node (node (node (lf 113811198713999) (lf 91270269943816) (lf 113811198713999) (lf 113811198713999)) (node (lf 16845856923) (lf 6051198666989325418510) (lf 16845856923) (lf 16845856923)) (node (lf 14832804045) (lf 8560181060790966075442) (lf 14832804045) (lf 14832804045)) (lf 3293509)) (node (node (lf 837756402579759250) (lf 111061480194074) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 125908377247941) (lf 1126008768023805966) (lf 125908377247941) (lf 125908377247941)) (lf 136904835899561) (lf 878304192522305566)) (node (node (lf 89462576903014139050622984) (lf 891789696731021320) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 131406606491847) (lf 137452510674964) (lf 131406606491847) (lf 131406606491847)) (lf 9150688575524852891828) (lf 6862900449926877265948)) (node (node (lf 102816485367955) (lf 130857453813768) (lf 102816485367955) (lf 102816485367955)) (node (lf 14564384979) (lf 909824992269975588) (lf 14564384979) (lf 14564384979)) (lf 3350935) (lf 8043600158137004769310))) (node (node (node (lf 1220755) (lf 738678858970333196) (lf 1220755) (lf 1220755)) (node (lf 4228341815) (lf 909811796653850638) (lf 4228341815) (lf 4228341815)) (node (lf 14967070927) (lf 909835989533900868) (lf 14967070927) (lf 14967070927)) (lf 3391835)) (node (node (lf 34636696870927) (lf 1157522971909570598) (lf 34636696870927) (lf 34636696870927)) (node (lf 57729259987013) (lf 9076897040647423164430) (lf 57729259987013) (lf 57729259987013)) (lf 630829) (lf 7379454313390888255504)) (node (node (lf 12483674284) (lf 693635708220506120) (lf 12483674284) (lf 12483674284)) (node (lf 14027448465) (lf 6567788572444494970906) (lf 14027448465) (lf 14027448465)) (lf 66528440393817) (lf 7822194192156302082076)) (node (node (lf 134702322573477) (lf 6051198665889813790732) (lf 134702322573477) (lf 134702322573477)) (node (lf 5973286937) (lf 1107996570014367780) (lf 5973286937) (lf 5973286937)) (lf 3277077) (lf 8855419026968287068190))))))
set_option maxRecDepth 524288 in
private def p21865 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xbaa35ac57d07621512356c01302891a9668183928d4714ac68a4699882e169a040c4590101028e03f80a28beb046c2fa469382323472347c3fd1af91a0e2e787c48c8f04646ae45d78482349a2dfc5d71101161e2e785868b0b173c2c240f3823203ca078c11901e103d608c80f48b7b172c2de45bb8b9616fa08ec5cb0b7501c608e80708b07173c2c14077823a01da039c11d00e5032608d80c8818b046c06240c78236031a2d7c5cd0b5d187e347861e8c7f191c31f46038c8e180a2f7c6470bdd180634186008bdb1a0c2f646798d6a19e2333c6b50ccd19fe361867e80471b34011467d8d9a19f2348c6990d4917fe34c85fe8bd71ab42f5468b8d7a1a4a344c6bb0d45126e348849a8d0f1a2c24d46858d12126a328c6870935193e342849a8557194415545e98c9e0aaa011c5e90045045e1648cde820b045c0824107822e041a03ac11d00e9042608b81089a5b174c6bd4d29801a35b2056c2cf01590ba600982e89a4b04746b046ab85921aaa68bc2cf1ab524ee0058d1691330b24696468d8baa349232ac2411a5101f6092807c80f7049403d40fb824203ea173c2c905cd01e6092807881f3048407c4325859a0c92292c5d90a49148e2ec85228a431764290451f8bb2147a172c2c905c90bae16482ea874b0b3c1d243a3859e0e8a1d0c2cf07410b8e16482e285f30b2c17c42f785960bda1d3c2cf074d0ea616783a8819f048c0674323859a0c8a193c2cd064d16e62ea85b88b2b175c2ca45c98ba617222c9c5d70b2516462eb85908b1f175c2c74113823e044a2e3c5d30b8d17162e985c48b6f17542db45b58baa16d22d9c5d50b6518be35a862e8ca70aac24d868d0ca5192632482aa86df0aac32a865285f70b2c1b182fa86d30dbc25083688c6b1b3431a432991320ca449d4d8b866a0652194c899003621ca06ec2cd01ba0ca26c4c1a702a933ce16684be920b105c1268cf2825707cc095489999ae174c2ec8513035e226400e89048acf15f42b34d8783220d126c2c5d50ba610c42cf40a3800e028c05d4905803e241206ec0dd00d533b6043810b01cd22666768898926f24dc4844d8385fe0b4a6c0c01d121135fe02d805d0fa535f608c8097046603222a5c54b0aae12fa6bdc4810b9135e61c08459096d146e2e8851a9aef175412185530b2103f609080fc815b14d404883a8815302b400080a89aeb1014242837b096d356624d8d59021117d611b8401093617d40624d738026001a6b8c0b502a935be0d38184846b08d40b04d6d866a013a2fbc68f0bed35860de837700e521162948805898212fa3f9c3ed01751f1608d8237080203146b085868c2f1a3c30b47a9898e12fa3b9c7f30f8a1ea406c87728fe720143f980d5108935ae16c834499b30b2c045852d19b1201606b80d3100935a600883449acf0e641e442e989960ba234ec11b08aa02546ae46318d3a18c2303c6b50c0d193632682aa9acb046c06480771ac7181c35a85f29ac31adc305c68f0c15357e2ec85d30366144a6aec26d01e9356e04283a49ab3186434245f58c0e1ad434445e38bc617d230cc6cd0c311aae00882ea8c431af435545db8bb618840964cf1872633c40eb4d5785de0b52040c007010210f26aac4c90285352e16b85f99a9604ba2f3c5e70bf1354e29784be9aa30b4c6a5812c8c23184436186048d37178c34d46698d3a19a26a7c09307a1353604286c18012001a358c6c30d8119de1da86770d6122fe01088be9a97189c32fc6830cbd18362f3860c9a930fb46a14d4783ee04c26a2c5d3091612da6a1c2cb05f5350624d85bd0d961a1269ec12108ba34f269bcd37087534fe29584be9a7b11fc25b4d3985920dec23f8d391a6612dc190840905d5149e2ec83870a4d34ee2ec85269a73115c22c82ea8c97192c1554d3386f634cc25b4d3787460e9429b843e9a6b0b241744d319a620aaa699c30f06cd1ace16580068d1b179c34845e18bc21aca33bc6c30ced17962f2868d093534c632486cb8d9a1b2a697c321087534b626182e8910313a42ca487f910221fc16346418d6a1902695c531097d34a609982770409349e13b81c7058d22fe45e88bf058d349623185b88b87170c2894d238a7212fa690c2cd065115e62e085788c871b343214d1f84ba061217ac2cb05e934762e68455055603d43258d1b8d86184268cc5d10a360aac34d869d0c9d345e0c8804c9a2b132425f467b8106001a339c6cd0cf519ae366866a8bbb19cc2a385dd0d4d0b1616282bb002600340ca462b99ca18aa686c5d50ba6343267ac3ed0181229667a85d90ba6144467a85d90ba6144c0d78021003a22941ab88a89a27003c0034d11859e343e29b84be8c5306440a245df8bbe18a2686c53904ba1682685c2cd001a0cd41754d098bb618840984d07875a34161ca8d0385ae340632b866e99ff004400345fb8d7617ea67ec00f107933ee0ec8cf1072933e634186728ce31a643384cf7862213aa67ac01910e520f603f80069077175c2ea883b0a8220f2679c39703b633c633986830c7924de010893699df03ac0504ced803a00844524ceb842a076a674cce319cf04c431b8ce58d761882671c1f303b118ee34c863a99c30b3c0034cdf801a001a32bc6bb0cad3376044800699b703ac02046638d7a198a66cc3ed075118b635e862c99af17642e981a90a25) (ReplayFast.packedGroup 6 0x5426c2c1a9030112de20284b69b0309540c14d7986660c3c1604d75830a35a60a88181052208ec69c4369830a34e40c040b7891a0da41b5837b016e0be269ec21b04150a560d48d3d052a06040aa8151043634e269ec1a9030934e60e38271041534ce1ca86030ce925564418911823e048c72b490d823e048412d80de9213049408f88ff834e018a47bc6750725233e6808394915b0df428681c50a4922960d48154913b100c24282c08ae717042b948738a26145c6c9815090db0f4c061820f0179218e2188326907707fc0f3483584f203ea417c07d038606023fbc56d1bc11266249849709320a1470f477d81160fbc29983a48b7f091c2df4231846215042c14487890e0a742b885c48e0306140c082710392065201ec025007d00ee01d8039007a1c0201dc77d00761bc20e8c1d100f91aae69d86118b6e176e40285b88bb31844062454d8a9a12fa2ebc1810526060a2eac45908be0e9a2e9c055009e072403d404980923832214c049085112de0248d78896701246ba44af809234e2254c0491a790ca602485d6858f012469942c1809212da105c049058d082610582b504110aee1ec82f0809324243fb8d85114a012448682bb115a005c43640498fee176c48482cd097e14ac19488350092255215dc5db12120b343fb84bf05820ca2024c5db12120b343fb84bf114a0ca46c0804911fe0aec160cd6f06b2167469042bb9b02012444e801710c501261948835114a012412689111ade21ca024c7f70bb6242416684bf009216741938329106a24243fb85db059a12fc2958d811b0a17642ea84af09520b0415d883b09660f2c4678207076220b427a882e8967242416684b3095201fc00380091ad101263fb8909065220d42ea85d30b46105c0248321107633ec1d886ab119d20ee194883512120b340f981f511ee33f44674049865220d42ea87f70ba6168c20b85db12120b3425f81830a56361425784a91a860c941e98049072e001c33a807f0c7e0f2c46781d9076220ea6c0c9090fee0b342ed8d229a83105c1a38d2092570b3466e42c581aa1e9a024c2c5096612a402483448d57176c1d583ad0d5624aa4acc547072a22c667c86a68bf317e416a4835916224223fbc909065222c44ac47cf88f60a3c6a047cd841e0f4c6ad47b38f661fdc06988348eaf1d5c3e780d70f99357e12f818299af3964416493790561404416491f88aa03d2454c3f30455210e42180d30f85176e2ed85d90ba6247c2888cd711520d8c6af893699af247c2ed8cd71b01396628188169caf088405c4e55829a02e2686c5410a7e352a4a3c63b03ad247e4a385db865222c44ac8329116239540c384b90baa174c2d088a51a1a09340bd8911123e0554107815103b6055c09b86370bb623da72ace5511620ca272ac181114a24440d388729ca70e54337865709fe0b5a728c009107b12ec41e467b801219ea727c3350649393618f82f89c9716b43294e498cbe0b52723c19100160502484c94719ae22944844e4583ee04ba6c2c5371b09390e1f683a8916317642e983570a2121ce458801710e537b667c865f1bd939061d683909bdb0eb416a8ded072138fe35886509c7b097c0c24e3b87e6350a71cc3f305f138de12d81849c6b02dc0344e338a1e1722718c23f0b2510fe22b843e9c5f004c1734e2d838a148a715c29f022538a612280ce9143227c45084b69c4f01ac0328e25838601f2711c0191379388617e82f89c3f16bc358864a9c3b083c0a94e1b82ce054a70cc01b12f1385e0108e158032271a709c01b137138460108a369c1f00644e44e0d84ee06fc16345c3804232920d8c1b10b85382e00c89b4829708540a54e09875a151a703c21503ad0e0e1c18d3a9c0b12ac25a8121024a0cec0274e0387ea02ea700c9ef002e257a4aec9ed002e25726ffc021194537f60e585229bf7006c4d74df986fa0bda6fbc16702a137d600c89da9a6334c42dd4df383fe07a26f8c017135137be1c98ded85fa37ae1e982f89bd302440f6442987da352417c837b0851372600d8dc89bcf0fb41d2442985f2373c18a84289bcb0d3c6dd4d2d8b4a168414e8d2c9bc7169c2cf82750b71378611f859086270d3c18982f69bbf02440f549a5803626926eec3ed05f1376e0108c809bb3006c4d64dd79ba20e9a6eac08b074d10a62108429096d374e26382e69ba300041754dcf8a6e0ea24c0ca5f002e26026e6c16b1b97086c0a94dc9802e2a4a6e3c3830a4537161be85229b87006c4d341a3834605a60b481509b8316442794dbf87620e4a402c52b100936f62f786609b770c3417b4db986220bda6dbc01d153536d601089c69b6705640964db186f20b9a30fc61f055536be00e8a929b5b00644d04dab86220be234cc24d0d3136a620385909b4f0b2426184be9b4b07cc0eb4da39aba1682543c01f150d36862be85449b3f048c08f80ba9b3b18f40eb4d9b83ea075a356c4cb0d5936661c2807a9b2f058c0a84d958d1218da19cc33905d5364e1be81cf1a7536460ae812c9b1f083c0aa4d8d82a2055c0964d7d82ae05426bdccf90c4d35b60d981509ac30d8c17b4d5d84f616e2673c1f119cd356e1d881f519e1349e1d786a49a3b07cc673cce703ad3456110815491030b243d4c52b0f511f160f7818702891b3616586a28d87179436a46bd89960baa35dc4cb0026)) (q (ReplayFast.packedGroup 6 0x1b1c30b864680af00ac00580090046000c461812302421c7c08f872b004e03543a680d101a61d0c46380f1020e0ae425184ab087a0e342db87510c8e184c30a86790bc60ed424a817b0e6a06e402b8072820f048c08f872b024a018c39c8059112103c615f82b90956048c29e83ad041a232439d84310a8616d43a840278246048438f802b0012008c0018001023e22e4070805308a2009a029c123023e1d2c44180ba804f047c09080010056002401188b901c2009c21a800b057e0ae4255812300a614f410685b50e76150c3a840538046048c090871f01e218542f186130cf2183c30c8027071a047c39583b5091e12540298107054e01ca029c11f0246015c39540278002048408f802b0012008c45c80df01c2048c395871f0006230c25884a3024a12ac46483c90e9611441d680f10c2e1b1c0ee8439004e016402d87390e9205ec190805283bb165c3a8807184da16ba013c11f024200040158009004622e4070843701be048c39584a3024a0acc448806500c60d7403885c712a9008e01580030046009a038c123023e1cac159860f0c2a18642f181071a4a11ec3a787530a1a166c72f40278246047c39581210e3e0004092807101be1d0c069885b004e006402b873111b2224c67680b880e3000400580090246047c39581210e3e01c4070874d01aa216c092811f0032015c46c88ff112501c609181210e3e0afc08f82b9017602e4441874b013615f439d40238006008c012886480470004015800b00121ddc0ee8097012a0b5432c86630002048c08f8031005602ec004800b057e0ae40118057003a1f5c42f89110405008e1e980310376049408f885700e201942f8834700460084433836310e1008e178802283bb0004015800b00121ddc01886ff00061d043c284b1023e048425581230176244442f87c903ba1e2c04c87ad07920fb401088668f93047c09180bb02421d8425181250956037c3cc885b01b21ebc02b802110ae219c03283ed06b210ea3a0c2bf02420ae43a088608f0b047c09180b88eef1bfc15f811f02420b0c091888b0eee05bc72a8121023e1d8437f82bf024a0ae4031878500b2244444d8741840607c43c546ff857e049408f81210586048c42e803101721bfc3b0877702de053403187410f091bfe091811f10ba02e401882bf024a0b0c04a86ff100e1f5c0b7814d00c620843a0c05911291bfe091811f01720afc09082b90586080c48881dd02de037c40887c901a6235a015c7410002049408f81230172221443d8855002e00ac43c86ff19db053403148858e82009442a487f9c9218f23a0c125023e048c374872b10f6221443f87410e720534398802710a925561478752910b000408f81231109222e04b80950bf121fe092811f10fd220e25884ab1acd21ee43d8882910b083c05c487f832e0164031887890f7006442a4695812e0e4a001c001057e049408f81210586048c009800d10aa000c37887610e3e00c43bb80b902de0534031888b0f09000e006885505660b0c15f82b9002621fc34a815702b2000c4414695801a004443d801300020afc092811f05720b0c0918695012a02e444282030e061f5c403816f029a018c410888b80b221e2442c001001a215400c89548d2b0034008801300020afc16181230e622214488816e8007003415982c3057e0ae4009887f0022051c001800109621a540ae888b098613c40a98ced110a088c6a98de0910b21ec15982c3057e0ae443f8123040622140f8873a99db21ec00082bf024a0ae404a803112aa080c381469590f60afc15c81230e6202544aa8203100d15f60ee82028a930c1c17f886680f30dfc03c4241848208e40a944d787660c1c2be82d50d2a135a07ec10b19da021c06f845d01f9103e27684ef081e090c2a485910a6a081a755c1bd06ee146a6b1c2370802031c6b180749d53016414581089d4f08ec0e0814d02ed3a9611b85828813102420182f89d470f9c6a14ea1893a129c1b54e9f8726340668082d49bf30c3c17c46958cbe1a52456c3590649149e2938df91a75101617b8d43080a0c7a292c1c5115a149417b4e9d86ba0c922c7c4070b1d3a6e11381549d33180c330451f86fa147a74bc153053208e40244e958996050a749c19103053a462d985b9093a116c2e485a69d1f08f40a94e8d830606140c7818b1d1706941054e8982f637da732c1911cc93a1e1be88ad0302062c69d4e85847e082a732c1810306175c73240798386017c03c4e83893a0d12740c4810b36171273fc2a1052e061273ec2990522061273dc5a31cdb169c29585b89ccf004c2658e67028a05040c1826f1cd939e6551835d18290a76245829d0b891af635e83249cef145c0e28d3a9ceb11f4160840508060ba2717c4b3090a0ba420182c08d7b004c26586bd064e38bc204847f08ae0dec1604e73864a39ae69084b785ee350c23e84b6891312247154e65801606447238e651cd6051271fce3f0b5d39c60cb81809cd709bc7354e6f84be0392736c18303020a4c735c1c1041539a633086030141399e0a28241028139960c8800b1c8e09040a24525870e1492731c1b302a9398622f82c086870de41b5433f8686129c19f4e5f8916171a72ec30105a5396e2458e329cb3091405c4e5789d205e270fc2ff05a938360d38d699ad235ba138c18504e206026c9c19d039e) (q (ReplayFast.packedGroup 6 0x11de2e485c70a621692127c4b50586142c2914109815a034c0cd8125023e1bec08a8121057212d425582c3021206dc0de87d30ffe148c23a850d0a161fd43fc87731cf60dd423b85b70b761cb43614109815a034c0cd8125023e1bec132861f096204541b7864d05561b2430385f7089e1fd408487db049e20042df853d0aa61cb42adc5af1005093e05680d3023e04243ed861f024a1bec08a819b04ca193430382ab0bee113c3fa84750ffe1924321836f0d920ae4255824f0b72156c2d587fa8213045405680d30336099432686070c3e025408480c88b57025c01280c8849f02b413280d3023e048439688030b5e1504281853d0fb61d5c32a81d3049d11d625a82c309ce34ea227c03306ea0a0e06481f981d601da0cdc11f0ba2173c3ff84e510010426056811f01a6187c09280250df502b630f82bf024a047c08a8121057212ac16181230ed61bd414180ad0f8616e429e81090aa615443c880a90f6e098c117809907fa214407a877909ca1efc0de864d0c0e190406481f90066049c72b87ae81eb00c40dd80f50191042625582b9024202b43e185b70b7214ac08f876b05061b7430f84b505861f040cd8d3b0f7e113c08482630f2206662ac84be8213048409286f5037a100411b85cf0a7a047c3b5811505660dbc32486b90c6a161c75284d109a6158c3d7877908ea042402c805b0f0e396c3da4109823e04843b586dd022a04240cc87970b561e1a23ac121023e1dac25884b508f211d43da87bd05e60c722d5c2bf058605342c2c6a302e1113e09080ad0f8612ac15c8e6d0b6d0fee29585a68337048425582b90b6e16e429586dd0b4e047625182b3108a1c0a056c11f02421dac14181250dea187c25a85a904ce113c3e08237080202b42d1811d099e066c0dc81b7037a1e043c387bf0a1637f20cdc5a90b46100411b85cd0242049437a811f0ed6128c08a82b306de192435c866d0d4218d42c285630b921cec68c87bf0a12142c3da878708f2016c1a480210335047609082c3096a34ec27a87be815b173409081250dea047c3b584a3022a12d416182b3015a17143b9847b023a133c69d87bf037a34c208ec11f02421dac23d85cd024a1bd408a811d0f7e06f41bb836f0ca61ae42d58586823b047c090876b08f6173409286f5022a12d416185230b761b4436a86d70bc20dbc2c381b70b561e1c2f2850d06e21ed2056c5cd0242049437a811f022a12d42b180ad099e161435786b90d960dbc0dc81b7037a1e043c387bf1bfa142c08e8772815b158c2e68121024a1bd4258811f022a12d425582c31a7625443df81bd09a2134c280850306de1ebc3bc87b30f021b5c35c811d0b060fec11887730a7a1edc3c8865505b20f1c29a809103da15c4056444f84ce17342d4811f02421dac14181250dea187c25882bf022a12d416187490b461dcc3a68d3b0b2616543df85630a7a06f408e86cf0dae1ac41b785af045e113c3c885550f6d1d3609081250dea21dc01980310f5e13a43bc474b806221da3a4c5a90962128c15f82b30e9217142c8852b0b491d2608f81230ad615a405f4743824a047c37b81bd0fd91ca608f81210fde03543d242c5823e0484162471d823e0484091871d01aa1ca23a0cd2501d6031239dc12502421bd475583710f7e14243da472d81a61154401461f823e0484091872d01a61c92272c4b50586139469d45e980ea178c2f44109845a187c084473987e608a405f42c5858a1fc239ac08903d11cc619a800d1c9e0c9c45684af05cd1cae1ec8dbe8e3f10241604715837e0652389c2f71a860bf41e98e9e8e1f1c3c59183af17d11c4622e88348e1f0eb41d88b188e1b1be47264707834e05421fdc3fb0a7e160a381c8050b89090e12185550b2907260e4807c8dff06bc0c246f985f20dec6a146f19a8e07dc374c4fd0a8d19e619383791a41187606b81d8807b00f404e461b875a36820cfc1ab033e082a19cc00d0671185604681eb047207b2309c1f10c1f04c40ec85f1830e09340c145d986f214dc2ea85371b9e22741d345b5875e0e522cbc3eb1a850ba616482e88afb17fc31242ad855a096473f8e7a8a230c4426184ee892b0afc08f82b3024602e445480ba88731704288443583fe35521dac24d03b10aa60d4851485470eb46808e4083bb0eb44684107823e048c0438229017104160ab84f081e3049408f806480af049408f835900c9014e046890c805713044a74027823e048c04587f2804712c425184b5095622841d788aa800712c4092811f024212ac0918001000600ac005800900461bc437486f9004e025c04a870d0e060f442aa855b0a7a1c443898237080209b422a8d9f1106038438780d501e6236c42d88d70c26222c2f0815d0b0d009e092811f00461be409186e902421bc401580090006000415988591b3e009c441870d08a20ff405c805301e2041c08288b908f6037c02b8714820f049408f86f902421bc415980d30e0e015c38a847b002e042207ac6070c9903c630d861d1a36181c07a82a90189015e2b88e8080a70a8c15285d901e9009e092811f0df2048437880e10e1e035445c4023805600240118859004a00ac00480030002047c09081230e3e1cac01380d50e9a014c228802b0012008c00188c3004e048c08f872b02421c7c06a80d30e86231c3a6800b01e2015c2cb81dd0ea2) (ReplayFast.packedGroup 6 0x16e42ca82c5099e140428187e30eae03143f380f50faa08bc34e844f006a35ac3f040f5823e04843af826d024a1bdc15f82b901ea00d448f8077012600c410681330f8d03d615c84b509560b0c0ca8345098a04cc16c84ee818b047c09286f702421d7c15c82c3012e150c32387d5006a065409381330f8e00c4119816080e3047c09286f702421d7c15c84ab00e21fc42dc85510aa61f9c3ea822f0b5501a62d1895680b3049409080ad01aa1bbc03487a306ee06f408f80590ee6172c06284710e3a12c415f8115057212ac2dd86d30daa1a6c28d84cf020216dc162844b0bca100439480f50b29040615c84ab1cf503d629e86cf0d621b5408a8121089616bc2f2826b07fa1e242aa879c80d3047c09080590ee6172c0628125015a035437786db08e21c7425a82c30a4634ec26780ed0b760b142d186d10daa1b5c22585e100d21ca4272874b0ee901a609281210dde045411b84010b0e17942d6837106de1e6c0db850d0f0501660628125024202b406a86ef0db611c425882bf023e045425a82c301ea1e8c2918d3b049e142407687830f3601a408082c5036e01641b888b70b9a170440288b50b2222cc394857f0b02392a07ac121015a035436d811f024603d408481030e510426092812101aa1bbc3c183770ba211c438e81150802040432786191d5103d606280ad01aa128c15980f50b92171c2b1853102121ca408080ad0e3a100411b81250242035437783770ba211c408a82b90956179435b85830a7a16e42d241098242035436d811f0246040e0a6819b017d03d6092812101aa1bbc1bb85d10db611c438e81150a1e1e6c02d810101ea1ca40cd879f07f2356207ac40101e9040609086db057212ac22584470f4e1e7407fc54b0b7103d609281210dde0ddc0de85d10962045425a85e50c9e1a7c335851b0692133c26882ed063a1e62062c125024202b406a86ef0db61c7408f82a7051e03fc14582870ee61e0c3ca824f029a1e8c3948377004a358a056c11f024202b43f580c5107e03d4147828b0ee6093c41140f5824202b43d0811f0fd61b8c25a82c3018a20fc2918d3b01da210c136845502461d1407a8841080208dc08481250e120454080877308f616ec36a86d70bca0dbc1b881b7106e14344114101896a0b0c29181250e12047c3f58115049e14244118837036e11e41b8865281db0ae42558610818b048c056874501ea2104200823702121b8c09087a1024a1c2408f87eb022a0ae425581bd06ee040c42185b70b7214ac07680c504d2066441340ed8dc6048c3a281250e12047c3f58121051e03fc14582870ee6358c4118831023a00c47538812818b04041bb81bd0ca60aac076860b018904060de8100820706f4200823704da07e4080c10302020aac2fb860b0e8107e6136845506ee06f420082370ca6126c07f85e71a4a03ac2fa40f5821202b437181230e8a04843d081250e12047c3f584b1057e045415c84ab08e603d4119822d045e204c418882709ca053441f877306ee11ec0fc85b90b2216fc4218563106611541ff87ce83f3048c3a281210f42047c3f581150a7a15542a98839108611441fe8e3e821302b4371811f0fd6048415c84b509560b0c2e885cd10a620fc42185db1a7503d6056848f08e603d4091874502421e840928709023e1fac25882bf022a0ae425582c30556192c32685f70c1607e4358862f10660a9440980310d1e20e408485b90b2a210c26784e302c220fc09383770a0601dc40c803503290a96056848f08e603d4152448f8dc6047c3f58121051e0a1c3b9814d106111ce09080ad0f42047c3f582b9095609a413688270ad6210a152c1230e8a04843d081250e12047c3f584b1022a0aac325860b0d6207e441985bf021220e41fe8097018907e630585f707fe113a084c53d0aa2210c22a85ae81eb049438481bb037a204c272883e815b049408f81150242187c05680d304ca1b8437d80f5091e125c24983fd07f20ffc20087fb0ffa1fd4400810903361dcc0fc82a506de06ec0de87cb08ea1ffa152c4b1023e08cc11787cb0fb615542df41f989620afc08f86d70d9216f42b185910a7a15442ad419b8962128c15f82b30ad2164c38185908213047c370812104fe0a143ef814d0ee503d608f80ad01a6049437d86e104ca187c15f811502420ae408487cb006206ec119819b0ee60a943ff85d106ee03d413f87df029a200426981f91aca01dc04980950be61f6c2f0862f0b0e08d429e8127041907e611981bb0062047c09082b9058600d401b80eb0eae03240ca8609024e18c411a40f5846606ec01882ab01ea17dc0fc42a5824a047c37d8115096a0b0c2918509049e1fe403487d306e235fc140884f0bd1066e30f8233024a047c06986fb037600c413281150b960a1407a836f055603ac36b85f700ee12442dd4109823e02b406981250df61b8430f811502420ae4255819b02120a941168237045e1f7c40087db09ca1ffc1bb814d0ee6142c2b1856d0ffa11cc2de86d50bca1cb42b5c5530b71142e08f80d3024a1bec13284b1057e35dc2c98de10e5a200c267853d0b5e1b1434d8eaa829b12c425182bf056615ac2c987031bc1042605680d3023e1b840908109050209fc14287d30fbe1dcc12787ff029a13d4401447789460acc23b414d829a0afc15c84ab058616dc2dc811d0b09)))) (q (q (ReplayFast.packedGroup 6 0x66613d814d88c216da099c1a915f5047600d801f099625aa08ac221022a090439a41158442022439a81ed04de0832084c4a7095a0dec17382e5098e0f2a081c253033d0406221849d088103fe114815481eb14d411281e881db14bc2af40e381a61e42064c1f30bba0e4a062c11f0246000405d40ad8b4a168c2988e5a80ef0d74690407390fa01b442d4071896a12ac16682c9067501a6036889280bb112c20e40318062216a02cc1a902a100ce08f812101c600cc46f8059023e0484071803311c901660c28d21023e0484071803306ae06a446e802111b100ce25882bf024a047c08a8121057212ac09180ad00b2036406b87170dd600cc3b685d1037a0ddc02e80690ee6040414285b70b761dc436786d30d96112c13386b10d36193c2d7851b080214f426785950edd01a602e8121015a016406c8125023e035c37580330eda0ddc2e886d9022a0ae4255807300d23aac34f85e50896111c3b880ff0ecd01a6056805901b2035c039806900ba0484092811f0dd600cc3b68377037a1744091871709620afc08a82b909560b0c26780710ac617042db87710896099c28186510d0a17943ab86b10bc216bc29e85950ede08dc269823105561d543ad827f026619543ae822302e101c626780730242049408f86eb06ee06f42e881230e2e12c415f85930ede08dc268876100e20484092811f0dd6048c012871680e30484092811f0dd6048c38b8115096a12ac06386090c0e178c34280770892111c01a87631ad61d9a034c2b9095601c42dc806909560ae42dc847680e7048408f86d902461c5c1fc84010ed2066c3b7407180ba0484056805901b2049408f80d70dd600cc3b68377037a174436c81230e2e045429e80710ee2112c13385af0d8e17941fe83f908021d9c3b4876f0aaa066c3ad8773045e1262038c121015a016406c811f01ae1b6415c84ab0b6e14ac0cc80ad00b2036406b8121023e1d6c36c81230e2e152c3b380a90132233202ec0ad00b20364090811f01ae1b64091871709460ae425582b308d611bc3b4877300ba17242e385710ade1d7425f85a50b72155c2ac87670eb602a40f3809903aa230202ec121015a016406b80d9023e1b6415c84ab00ba099c13187710eb616e42ac854c80bb016405680d901ae047c090846f0ee611b43b2850f0eb20a0409187170db211ac3b4819b0ede08dc09286eb00661db41bb81bd022a3464268876105e60534243893f02aa008448a4033815a016406b80d9023e048425a82c30a4600cc237846d0ee614243b24033815a016406c80d700e2017408f81210db212d416185231a7603b43b882670896173426781250dd6048c38b84b1057e04542f2849b0d0a1b1c319860d0cce16bc29e80730ec200cc18582d1018a1dbc2c888770b82168a062c53d023e048c0908717096212ac11b853f0192353c3b340738a7a01c408f81210db212d41618d3b01da1dc426781250dd6048c38b82bf0572031423a876f0eaa08dc2a08031037608d43ad80c9024e024c1064071823e048c090871707fe10043b080c50edd017602c811f015a036406b81210db212d416185231a7603b43b882670b9a049437581230e2e0454248837106ea1d943b080f50a1a03143b987590ede0a140db82371a6101660568125023e045409082b9096a12ac161871d00b21b7c3af86f7023a01c4394823700ba12441bb83710fda1f9429180f50a1a1aac3b987d1058a0a340db826d1a610176056871d00e21ca42008237023a047c09080590ebe113409286f7022a01743b9846f0bca126c36a85e70c1a01cc2dd82a7089e07e43f0803108ea1f1a039c0ad0e3a01c43948401022a047c09080590ebe113408e805d0ee611bc119405d823a02b438e80710e52100408f812100b21d7c22681150212126c30685e70bca1adc11b81250dee1b7c25a82c304861f941348d3b049e133c07687d10b0e0b140db805d0a7e113c03987e702061f82134c11f00b20474056871d00e21ca420081210ebe113408a81090467126c11b812504661bda121c11d015a1c7403887290802047c09080590ebe113408a8109093608dc09286f701ea08ce3a1802503f318342f38282821302b40388729023e048402c875f089a1c74235841b08da1fa43f2810902c3143c0c2414d8b8212c425182b909560fd429b808b0b4a03fc1d341098802047c090875f0dbe128c15c84ab056617242e385630ade169425f85b90ab214f42ab87d51d4a1f9c04a867681eb12d416185090a4501c608e811f00b21b7c056812101ea0424038846b08de1fa40cd8772823b047c02c86df02420ae425a84ab058617442e585cd0fda1dcc3f88d3b023a16e2084c11f00b204843af86df015a1c7425882bf07fa0fe41ff87e70fd21f840cd8773018a1d0c08181090b261654121856d0aa21f543ee82c504d6025411782890d25042608f86df0336049437b82b9095613a43e380311cf621da081c11f024a1bdc090875f096a12ac01a80391ad61f8a062c4b50586031207ac11f024a1bdc25a82c306ee0dd43f687e1018b138c69d4071815a047c09080590ebe113409286f70e3a045425a82c30bca194424d86c70c66346c2f3860d00e21fb469d84e509c61f1c3f081bb0466113a038c0ad023e048402c875f089a049437b871d09620afc15c84b5095614640de80710a7a) (q (ReplayFast.packedGroup 6 0x37b431386a7025e15140ab857b02a238b427941a3815611dc0d18e5115e229ac0fb838b15de0b5c33085df09bd068e72881a289cb0bfc221c8cf05a9068e055844305a213344598dcd15f604cc0d18e9b04e2082a221c0ab08ee110c2728ae50a020162221c0ab08ee110c2688adf15b62ad40d48d1e888702ac23b84e509de110c2808153041e075c31e85078cbe33e4146c2d7051a0e52280c15707fa352a221ca6308862b0c1ec8abd07ca2b02277c0ab09d312e408a44e5897207cc0fb811514c5138e6ca854689bf351c0c38d8489bb093467144d98c4e18f424cc499025d13460f984b705ae19842ef863f026217c467144b786560c9c20b839512b219bc2838d08819307cc1c980c90cde339432b81310a0e0b5a24cc1571c3a075a221cd270726110c33744978cae110c16b44919a4219e424882a4892719bc33a8ce5091f18fc3094477952a11dc44a8287153511de6e4896a87cb12e411485c1049e054c2ba83e509be091c2ca42a384421cd2055c2a30155113e0e181b4889700841c8430b8042299a151c44b06160eac25c82a286170c2c24783b3003211da225c44f08962bc2227c3ad0766113a1b8c02115ad0c2e25d8aaf075a0ecc1b88aaa815702ac1858ae488db2aa40108ad486170c2c055846d069f2bf4218834e8923122c1b6448f80422b7223cc3dd05f111b60558a9a86270084549430b81562b940558aad06162bbc1898a9a88a30c541f182f886270b4457d8e51079a29bc0fb8312879f189c097431395f622bc1fe8afd105639cc1b7832106250d3e1b7831395f612e4193832b0d1a0b5c2d28661049a097431f8ce315790c2e0108ada843f115c22f832681ef000438982f90df20d5418a82c1066e0c9c25485d28157087c25c846d01560e4407b83ab0547022c6f340f788a20eb400c8976815711e41d582d109722abc55383ad07662aac5308009010a345c05583e707ba03dc16083130999087e10f846d061612e456a82a3079e22cc1a743cf8616087c2368ad50546123c1f683ce88eb11d4575448f8972225c1a7cd4901160fb4135834f06be0e9422b871e85470a8c5548ae707a60f3e72882f914d207dc1e742a395ce2b84728848f14d1087e236821f05460d5c6908325096e11e61d588b307660fe2151c4bb15ba0eb41d98ad71a9a299a10fc46d0616087c23c82a307a60e4423dc3571a850e4600c8972854711e4151839106ae35221c8c8a301160b162308ade85470b14151847b15b90a8e151897302b22b7c1c883271a420a94195835b0462352c68f81f315690e4620b83910cde33947298db285470d5c69082f7082e0bf4151448f9a4e07dc1fe447b86ae348419284170656340c1c84479912e0a1c5534477811612ec3608966869b0d34198832488db0084236447595c2075455b81f30801075612e81d488e735041c84471830e39c2237c5df0d221bc2236c01b12d90c2e185846b952a2a4c44a828688c310c443185d91a41115622b82c0889319842244451803225ea223c57b04851106127836f1d0a090a10fc441043e2a5422383ab089611443be8af088a30eac1d9877d089f3944535444b9ca20a52224ce2105a9111e56a8aa915ce111c07a8ab6888f07cc71c83cf85fa17e40ac8974879b0f3c25283cc888707dc67286891a8e141c7044441843e0a3a200c38b07ff0b5c330865d0bbe1a443748130871713fc27d81310716151a1fec4ff09f604c4704838b8d221892185c02115190a9e0108aae851f0084554421f871603d410f83ff06160a3c0f983fd05a212e420085c106de0a9c15284cd15ae10941ab85b9064a10e44bb832b09ba13640ac880d1a1a203a200c21f08010a3e56e828f15e11006579828f15bd0ffe55c828f15690ff6553828f15550e2e010838a87f3048c09080a911210e2e10f84b915560a9c55843719a9a2982153c5c1054d087e07a821f08021704168818d07f20ffc1fe82a5084a0dc4126841707150ff61d683fd15b9100610f8401075a2b7445982868803110420b84011a4111061ca866f0cae0b5c195832508030d5c56f43ff95260ff61ab8e3a87f3226c1438ab4843f03d4010821e87170e2c67d81f311650e2e1b784b9099a0a9420b8425072a0dc433a824d04b218fc0ed820b041e162c2ba42a589720a941934375860205642fc421f831a12e45468aaf15460eb40f9821e86e312e46d1818286df064c6c04349866e0b02186c43d0065087e55885c1043e093c2ba83d30af60e4c4588544843f225c1078e7d1a3a061c6c0821f04150c2e549828f152d0b16455828715ad0aae53583b315e10a9e2188863054b0cdc6f14297864a348419584171a090a561d683af14e10a3e1ab8596851b105c1958326851702846a380e9030e01520c6c18d03420602144c45b1ab90a1e1ab8e72833f117c0cf4285859239d2141c2c91c5d0a061868d7882130de4084427f839220ba136cd7502a905d60ce8d9682e705d415e817284d7022c72142699c1a398a133c0891221098e08f8294849f14c42bc42438a6215ca11ac52f107508ce0d4851684630a8471940f5811203d2111c4070fed07461c581d083f30a5c74041e9882238a20f3c53b1bd1075629d8dde837b0cac19241bb83023a9c0f441b7860e0b520b1c15302aa05940b18e8a833f0f24256834483370b5c19583271529) (ReplayFast.packedGroup 6 0x15ae28280fb011215ac2b7457380fe2daa2b7c01b0ade384a2b8c5df0c7e183a2b7c9e107d30eb40f983e88ad7006c1ae8569087e1502282c553066203ec2828dc308df0d74237450581f6370c1ae8505052d15a61d682968ab705440aa821b02f1154e28d80fb00360c941ae85528aaf022c4c5455393b6218c4f1451b81f60c941ae851b098e154c00d89c08aa7146c07d84c10036154a2aac07f16cd154e1928327082e0d744ef82ff08860ebc03f832506ba263a28dc0fb064a0d746e1801b00fe146a2a7c07f1641153610e8d388a87006c2a0c07f1321146e4f0846b131d03261d680c88a0b0b4403f870e81f7036c07d808b15ad03ee04480db156a2a4c07d84c7158a10e4247c07f14cd10e61d784930b6a105c193832b07ff0b5c33081618bbe123a07dc0db01562b1419a807f0089036e03f80db098e01140b084390112036c022832b02c2146c260854107fe0bfc6c186590cc21a2c2ef863f0c1e07c44b3815d0a09036e03f80ab008a0cd400d8970808b0004193832501f60dfc03d85d3056e036c022443981162b221ffc08b15d9058619883370656022421c8d21068e131c26080890a860ffc5488ab314ca2b2c0f88acd06de1534312863b03b209340b08e7a8a9b04c4097818702b606040d48aa487ff13042a683ff0cb2198433185df0c7e153c17f82bb004215443098a7314c203fc0d48a6e8aa32b0455180ff03522af22a7c4c114da184c55d454d8972297c69383d307b22a6c54f85c10486153c2cf4543898e2a8456984c107fe19842ef863f1586184c53a43ff9b060ffc16b443986560c8420b84c70a9a150c21c8ab314ca15445664439898210fc5368d830cba19c41cb8a6f07b210e45394551898e10e456883d909260e5a2a6ca5f087e2a422a1c4c715a610fc53a454181162ae228dc08b152d03ee000851b00a2013c13c80fa89cb0ebc272453f8afa027a28ec1f5013d146e000832701b6013a285c5df1c8914166c884f989f21352274c25d0305137e02f804c89531274253836488fb07dc1d9809f08eb3a6416b44398982170473b843888df13040d7818d1a761452236c335099911ae1d88327082e0e5433785fb19ca0a2e00081f7051510fe1d7829687ff0ebc53640fb81f6012c1ff404581f601141ffc45d064d0136026805108ca03ea1fec47f087d0eee32f8cf9052b37bc16a420d841a09bc14a437186920b041a58324862711ac54d430b8972095c0f6829903090b16690832508fa116421e428f86aa0d2208ac04d1b320152055c0ab022a0a3a153c30702ba17e213bc121024a0132106c20903be09040c18277041904567288114852b020c1208204822b12e408a820884df09dc137818282d3068c0d28168851f02ac14a82a7051e2b5445182c4851f0a3c14a80ab054e008444b846115610a9e048808504110a5614a83bb054e008455542a7875a0a9a14ac46d061602ac189837105290fa61fe83fe86e307bc237847507d20dc4557447595ba134455a446f897619ea1f4c4b707fd0dd614c8048861711b405581ef06260c2c5578add06e30dd44bd430b81560a540f78313061612dc16b866108de1972189c31315190c2e1858a60852b0dc455540ab8156394414a43bb95ba0eb456b429585a2133425c80f707d20a5456e83b314cd0d3e24c81a9031a05540c2829104150d26198834885570d5475142958036259c1d9897a81ef0a5415540ab81ee02ac1dd80ab01ee0b4425c808b069e103625c840c81c711d4071875b01ae1f6a071c0d901c511d63c4882701aa1f52210c27301f510361ee840907490fa618a834f81160fb41a740ab9ca202aa0cdc6a91b4102ae07b819b01550f7e43f81d887a3086c72c81528733127424f83d0867717042cf42278cc20b520cdc38d05a212e419d84e90336022c1d283a9069e103424f80bd0176089c089843308e90d3e1d2850b0751066e0cd8a9a86770f7c19d834f15350cee1f782d109d213340cd88a5071a12e4107808b1b9a0fa419d85d508420e64193847588ea2b9a210c4a7074e107c2108367090e08ca19dc4df05a212e41e883a709522adc19d882b114e0b0428e882d0a0a339c534419b953a297c54781f50336146610788a48337075c31e865f15422a54218819a869f0d3c57244a988620d3445b82c0814b048c05243bb80120fb41dd40a5824202921ddc0850972345c6a186f907520eec204847f09520b0409180a489bf137c53881f1157d142e22b83d0862b0f7418a82f889e704bc277c9470c4905a61b7820b033a05a2270c0e900a912660d4827086770b4419585d51a960cec0ab84ad0a3a0e046e041a3830a06040a8815502d639f469c40f78156068c07b88ab15c20e2e1438aee81ef03dc4598ae7050e2bea07bc47705a213cc07b84cc8547177c31f849881ef0a8c07b84e109dd03de15180f70cde1c4c32b8357071607cc55e44f388ee0b4426684f30a13229c5728501835209b2279c4f30cc219742ef86910de222441438a6e89e70b5c1c5832b03ee0c941ab8a6e89c3198432e863f0ce20e4c1e982f909c2054c1078da5156d13be16a8ab705fa0be41e980c8854712e415144df83e607dc53143f983e6126207bc4bb0012001c04982d1072a0e4c20b83d3064e0be407b8337062a0f1c1fc438b85ae0b5419582fd064e0c9420b83570696))) (q (ReplayFast.packedGroup 6 0x4562c1801f13d9040e1968d8281ef045402a81030982130c0d18601003e03dc21c802109ae07c40998a2309070ec467741a38b8e00840d1410383a6049c02a8103098e0824241801f01ee07c417783b1004204ca177ccf9072a0e4c20b832705be0b6c177882882671464099858318a6146c6274133955e06240998d8f19cd1466516858313f103de00f8055004213942a6851914c203dc28d857c8a33160c0c48d1d0a3229ba2a6c9e50b062802272cb330b0629c2241c4c70c4e0d3c2e38a0b16d600840c4846d16650f7e1d68e1e8207040c010801f0cbe01541ef84830872135c6118aa50a36309a26bc58313da062467385191599120e0ef8d830906160c1968a0089070cb44f243df889e10e41ef444f965e160c536410380420d3c3138055089e189c02a8103140a2c9c5a3818908db06a46c6410380aa007c17f810308da2cc428d8a6088db160c4f28a6f065a06a46be82d2889f2cbc5048189025a2d9c0ab805883bf29942c18b268347130c26081df087224b40d141df898223440ef8b3287bf1544565411580fe0452181cb8911c62ef45df81a9030206140aa81510522153208ac12703a60454263820907be07c40b0834f09261aa43008087089e0ec41ca8393013e02842a38545082e0f541eb811b089a173411b8327083a0b7c16d86810cfa20a4306864f0606031a227c4c7178e2f0428d8a8687ff1a0400d860d018d0f7e0438b13161e146c00f8a5c83c31afc33e841c822b015408a84c103c2021c21c8a0f1736124c5cc818907621cac1c98d1d173a0f4c107824f173d078608a84c1010e2c441f48b068347130461281a31921077e0d18b6a822b015408a8327082e078404381df09ca283c2498b9903120e5c67383d307b2083c5cf824f1739077e0ef8b97065a28420f0c115064a021c587801f06ba297208ac32b022a021c0ef81610cc2360c5cc8b9f0a36007c53d41df972e0ebc1ff4115865601542b7808713fa2c1c0c482ff1aa22c3c010815700b22c0a081c02101ef29d42c18b3681b706a407f4083835212640c08151038e065202ac055098e132c261801f05da11b42a9405d81122cf202ac08b00ba0154647805500ba249415d859a80ab01fc02e808301ee131406d80870322117466581811d26175c00082770972108449d8055089e13a40f081df0206160c02f82c5027a091c0ab85770042310c59689ad09ae312202ac0f703220004043845d1d26108402a832b0106036c02e8ccb049a31cc2e786610c7e07640fa8b6281f724ec0e181910002045207bc08301f60174601408381b6021c0c680010b7a120c0c88e93030211740d780f70106108408a40f7832206040d78e9300fe0934262805d003e2bb45358ab901ee0bfc0fa83de8b7f13ec2a345bd80ba00842de40fb80fe16fc06d8089024e017417680fb003e154c19585cf0cbe172a2e7c2d71cba0ecc4c545cb8b8e31ca07dc12700ba0bb463a8b65003e03ec2a98583065627746238e5d02b219842ef85788b8f07cc24845bf824e120e0438482880307dc20045bd929e0aec62345ad876610022d5c4371a41036e04580da8b37008460f457983e204ba06dc0db0b0601740108dd881b7132417680da89f3063426084c90352156a248c6270c7a183a237c5a50aee325202ec46f0996022402e84f918b213e42378191010e3a4c03f845d084224ec0c0824d0996132402e8b470922007c0108575959e160c612449185da0ec40fa8cfb1926105c690805f092113e623781910302000413b84cb00ba0aec0d7801f00422a9222ec001066e0c9c22e805488df0bb427c805d08de0bb400f80fb0b0600846114551924e15d46104483803e0bb407d851b05da03ec2a9835d035e0cdc690806b090610f2237c2ed08de036c28dc35d0dfe06bc690859b0a2d11be02e80210a350d361a6846e8883096422040db803e036a28dcc27125e0aea27cc335003e146a227c001032209dc04681e104a601340b1844e89bf0ec437844d983e213621f2c927098224b21a7c63d0c4e184a15dc34f0352055411d8150839b07342ad41a38352068a02ec5ad075e13e4176843f068e0f9426f82ff05aa110c32c86610cba007c010801b0cc6180c31f869105e20aec1e983d507ae021c04485510b5615e40fa80a1013e07640eb8e09045a031c06b805d0cfe18122d5c4170992124457e455186ba15440fa80a103b2075c06b820f1512093c54544df87ca16b421f83af012613e4262801f010e02242d58af5000233440c8818106de137a2d5c4c9098a0d7455d81f515f206440c08e930a1e0934152841719f50f962d6843f068e0ebc27c84c90b7a0bfc16a8659003e008433182bb07ca16ac4a98575189d0f961ae8aaf15fe0f9458045bd8b5a10fc27c84c9098a007c57b835d199d16ee03f8089168116b62d684f90ad213242a145ad80fe007c010801b12ce0d742be45ab89922bea27cc2ed003e13e22cbc07f162d164e0438b048b1701fc591458780fe021c588456f80fe021c586456b80fe021c5874505810e2e4a27cc55301f60224282856f0ad50b4e16986590d1613e46a8458580fe2c922c0c07f167d15be2b784c10656160418082ff13bd160616986610bbe18fc01085810af1160e48485748b03184c03f857d919a15d45984579923a30542bac1a71ad236222b7c33108dd) (q (ReplayFast.packedGroup 6 0x10401f83e9003e29a40428ae080ab010401f80550156024c1d981f5031a0bbc29e81d304120b44266803f071a0f340dc82d51052197426d8691105a13d470441b98602268a0c6c1f50b5902ae01f80ab020700845e740ab808200fc1f48377007e089a02ac53d05da160c00f80aa80830104264803f00aa008461e4055899208ba020c0db01a20b440e9803f00aa0cfc02084cf098206e4526832d00fe08245ad811501d607c43c6404180aa00fc020818d0206110e00f8021152a160c5e7410385fe00fc08e81030607022c1814103807e160c26c865f003e040c4f8418d807e0634220c07f16390dde0428303804230da169c01f14d106360c6807f05fe00fc5038b2b065a056c169418d810601fc01f8b588083015406d803f0372292c196818900fe2d5c0f880eb026201042f6862680ab00fc02a84c1031a0a260458cb8845f00fc2c1801f15cd063601f8055099e06e4260807f16b6047418089d280ab06341178289007e0154177c08b17ed015617f803f03e205843308697003e360c27f84f719ce04c426a820f0c4a055c0ad81530c7630ec02a8aa8851301fc01f827981162d52117c03f011632d20c6c03f045e0ebc13c82ff05aa198432e801f0ce20e4c1e983d902c223c46008a9517f62ffc37f818d088109e601f81b9023a0c044e7422f80fe00fc4638b590576089e0108b2a83c301fc5ab41df876a3a4a0dccbfd09822fe208ec3af02c2089a06dc03f010e007c0108a7f0b062e1202ac3b50dfd00fe045803f045e00fc02a80db0996007c010827881b7078401f89a480ab077c08e803f00aa0bfc010801f00fe021c0dc83b303ea0b54330860319de036a02ac1df023a00fc02a84c5065a021c5dc807f16c203ac1d981f51cd20b5a02ac2d103a6047429e81e1007e01540438b7700fe045458f83cd041203ac1d981f50f1d047601f8021003e047401f81e1003e132454b858300422f4202ec07f00b909ce6de804083c3022c01f81e1045f007c01080891822160c55c41e184e607cc29e81d303c2049c01f80550b8e17b403f8209045e034400f8115004206e4075818900821dec19584fb064e0a243c9427383c200fc139822f01d6007c010811d098e0d3c2f6818900820cb413ccc1f0b062b22139c07f007e007c01081b8845f00fc00f8021010e036a0f0c08b03bf015401f801f13e6160c0108a28837329ac2c18b2c823b2bc42c18c4681b72a042c18b86807f022401f40758b82169a01fc03f00ea0e3406d84cb023a00842c18bc8807f0e3406d803f037101d61c680db00ea01fc139407580aa0e3406d803f0372131c0ef807503ee0ec40f08cef0c02057a0f0c38d01b6007c010827880eb007c01080748373007c0108ab30b06302a0afc6a70c4e137a01fc07f071a00fa094c3af075a16ea077ca3506ba27aa01fc0db007e13142608273003e008404483af00ea10045e48583151d01d655f8583182d00fe06d81e104e60ebc07782ff05aa196432d86610cba198c34585eb0c0619c400f802100360bbc1ea827901d633bc04e85b5045e105c06383270c120cac2f18631008200fc0dc807506ee1354094815e84f30224043827885df11cc178427996fe160c53c40ef803e008404480ef157509ce00f80210112298c2c18b2483c3036c02a81df803e00840448a210b0627aa0cfc089140503de0c48d4681df160c60940db80fe03bc06d84c101ee130c262870f079a015400f8087022a00840e984c1098a0824222819f09ca07d4075878e822b03e41398279030503be06d80f7098a078206dc0f701b603bc177807f0996045401084cb099212e404381df003e15d41d881f5060633bc30085fb0c7a1a9c33781d703b236842a3854507260e54107824d0b5215ec1e9841708dd0c0e5c0858314f5077e00f81de822b015408a802114450bbe07b80db01de01fc181802105dd037637f81af06ba0372177c0f703a612e422782090a9a110c26b83b103ea007c04384e505de33bc31e86a70bf607640eb8da10a8e1514337824d041e16a42bd8393072a0f4c20b85770b4a3022272cb710b0629da26bc01f033d113e2638443803e110a222cb150b06297a221cbcb0b062a42181c0f703c3015400f89e7143e146c50e40ef81de132c00f8acb00421542077c0ef0b0600845e940ef823a2f9a06dc07f08860b4407784c9079a036c01082ff09920b4402a82ed065a360c32e867103c20a5c1ca8e87082e0c9c33c8345094a118c18d884d09ea212a0f0c3af075a007c27240db8042110c07784c903c2111419682d71a4e19841ec8603010e0c0c06d81f519dd111600f844e83c30ebc1d68b6881df0b4407784cc833f2a742c18bd681df03dc22184d705fe01541968d830cba19c407780210a9903be29e82d105da0ebc69385b507ae105c1938679033e0d1422284a508c6119418d87ad109a03ac07781e10b5d153658a8583003e297a26bc01f00422a642c18bd2888701fc07b844309921532221c0f709ae0bfc168805505da0f342a98443082e0c9c33c8345094a118c18d884d09fa13d440e884b039634ea2a9c3af075a282a2a6c055143a27fc21f835d003e279a26bc05509ae295c2b48133803e04ca06dcc4d199e036c66945198352060409b815089af13242608a1a837b0d740de41a3810e2c0a099ca5506ba27d207bc07f01ed) (ReplayFast.packedGroup 6 0x441e8087051d01e603c80f302c21542079c02b044e00ac043808b11c20a1c1ea407989c20f5c2a686a7075e11cc0fa85450af6154431f8d9b041e1c4c015808700f203cc26b44e187ae153435383af08e607d42a28e090aa218fc6cd856509f6349a26bcb7d098a2efa079c1f50c362edc1ab8bc280f312e41f9857680df1914321860b0c2e192406380f300de00d403c870488e700ac04384730992239c5e08287176911ce46b8b75050e2de21ebc02b05a20f5c1ea8593044d0f56043808b17750dc600081911d2609340ec863d0c02197c05084e105ad04de1ea80fe808b01fc4c4402b808a00ac1688473026e0dc426285530aa90dc62ba8001107a135c1b8898089af000441e85750b36135c26080170a8104de0008137002e20f42ab4473808a15d4015800105a2133c239853d099a154c41e85d288e711cc022802b05a2173c2678001107a175c27c88bd050d175e000883d0aea174e5378017131d0e2e11483f3071638e2239c045005611ca2e7c4c90aa615ca239c575000211cc143883d003a2242239c57507bf00740efc07f14dd04de045807f0b9d0116015813703be073428c804484f309340ed41df8056036c09b812704f20eb4389804506c6007403f8a68826f00ac1688137039a020c02241cd80fe2caa09bc001008a007441e8a6901f70d8c0d782fb016601aa022c001107a2d62015c1df026e00ac02280d1012615d4168855301f60ecc0fa81b913ee005c4b140fb83223a4c07d8180808b0ecc0fa81b90a7a024c06881d305a20824266818d011611cc22881cd07be1f6402285510c0618fc05080d303b101162ba88f3008a28620e6c8e9142607345ed4045808a39ca015c1370056132416885530aea174657d801713c100ae09b802b087e0d5c21c844f889e0aee00b89a68057022c09b81df0ba217742e982bb005613e22e8c1df026e022c2ba84cf0bae005c2f085d113b5178648582871889177e47982871805177662384c118850f7e2ba811f1ce609b41aa8e2a87ab08a41f98e3906aa38ac1c5c15303d202fa09bc1df07aa0ecc0fa81b90716022c1ef85510c7e366c0ec820f049a060c749813702a6289a1efcc370a3232da1eac1df0716132461e851919810e2e0ef808b07be15440b0828987aa2f3a0efc2d101160e2c14485750aa617741d981f50372007457785510c7e077c4fb45dd85a20e2c14485530aea132400e8afa85130e2c264812701160b4414481f5003227342a8854d0c7e1a9c6cd81d91c12052412681831d2613ec09b8139067e2022144c289075e1c4c6608363003a2b9a1c5c08b003a17742ba838b075e1c4c21c835715350e2e2ba88ab0715177600c808b139a15341a789a28aa30ebc2a844d58d16135207dc45d084203ea1ffc3ff156d0fe62ef863f07f1176e55f84c11575176663184c118bd09be0ae8578848309bc120820289c30cac2704361807e2ca426e8b4e86a30d841a882c08baf2aac45582bb15dd175665284c11941174e66484c11995174627c83de8b9f2d542ba8a6a8b97116c21d45c78a9a13622dfc3f106bf0d7c6a145bd886e0c9a1b8c3ad0aa207cc2b8420582460ae409082bf040a02a2139c32d01d609cc16b428f91722c2c1438b0e839b0a3c216842506e106ce17d83630366398c6b681cd1c6916ee01f8b830a322e9a2d7cb5109822d322cdca71098229b2147cd21051e0c9a2c9c4c50afb0d5c14384b5080915d61ac80571ce5154e1ab8287064a12ac25a8121024a24ec1a245518cea198414a454d875e0eea022c28f0089148601f84dd17e1020e00082bb1c0a020a227ca9b11ea113a27cc2bb06ae0b0c29382a889cb32742608c9889bf2fbc2608bf289bb00fc15d808309f224f21f0c3e105f1135e01f8b4d11960a1c5b34475843e1c7a239c21f08120f22227c8ad06b239aa226c07f0b2511161d88394883b01fc59d405d810e2e42020c08b00b900fe0448041007e007c55b8041007e00841ffc583181d0f7e65b8941057630da1ebc08b010e2dda11bc2590309040e0438b7a808300fc11b80410996040c01f83d591e20aec5fd4303810e2dd211bc237024e00fc00f844f06050dde045807f165908de1bb83d5076208dc0f9834f02c2124c30086a9072a02842a380d719c618dc67284fd1a8d0f5602084c3003e0ddc0f9803f00fe11145ab8a6902b604bc3128b590c76137437f423786ee07cc1ef83b1069e058424983950726180435483d507ae027c0508545089a107411b83fe87bf00fc02a41a380fe068a020c3df008200fc0108c1c87bf051c1ef437780420dda237ccb7011e2eca227c583114e0aec57244459656160c53443df808200fc60e8583003e2b1a1bbc03f024e0ddc2638949187a0aec6604377824e010401f8923183a0aec64542ef9b26148215dc2bb01050b4e32b83de85130bbc264828884f302ac2648440845f022c0438bb8844f022c0438bae81b701fc13c40ab80fe2d6a02ac07f010e2c2a020c04101b600fc05583b303ea01540dc801f13e2160c0108a2683730cb423a8cee80ab010405581f507660154749824d03b218f431b865f0d1216fc16b40ab807e02ac03f8226815700fc2c1807f05a50156020853d01b6034416881d3007e015419f80ab012607d41048115031a285c19680eb0f1902ae01f80ab0b0606e400f8a948373))))) (q (q (q (ReplayFast.packedGroup 6 0x11ae043807f12fd06de2678001005612dc23581b70802021c46f41b7875e0b4426b8421036e1974338839307a61c342588501010e2eca26bc08717611346200807f118d12de03f84b688d700ac00083af04e611ac20081671c8e2222235c497075e0b442c1846b084206dc32e867107260f4c37c870d0962127c280836a884310844e844cf805607341d78087170a09cc266ca27120e3992139c02b000209ca13cc20f04f112de463850116b111ae65e89430a011086434850085130a241efc0ff08420f7c2354497875e1c4a1efc2d10aa615d41ef801d0923021c54243df8aea0b442a983df005600041d7801d08fa09ce0dc87c504e511f64578e6513ed11ce03f801d010e2972235c0ff08d601541d78713010e2ecc1b1801d14fd0176044805c88d7108423580fe88df01fc5af446b88d601fc5ac80fb003a29a220ec089083911ae237846b08de0ebc04980d1071a00ac00282d1097e1a8c29c83cd1232399419f8a33022a0cb407587b088df0ebc389801d08de33141b18aea88df154400e863f075e1c4c01580050d4634ac237821519d6366c1268cc10dfe2b9a237ccc306c62ba2235c08918e1117625f8d2b0a5631f2210c421071701fc1c542c5858a350a226cd2b097e14ac603442181fe1084226828700ae007444a444d875e1c4c1ac8db6884303fc1d7871317f60d8c00e8a94882b37d4143801910d506662af81990ab910066fb816702863a5c0a040ff85a203fc20084150bbe154c1a6441581fe036a200c0ff0056001404284011a1e23541438b6e8803343c5af438b91762c741438b20869b01fc5b140ff85a2022c07f834d0bbe154c1ea437188c60d121b0c01d11550d3607f808b197611bc5d78e3d01f606a4198cae1003a30da13bce65032209da0d9c01d15dd05a600e8ab881ff05a404580fe826f06cc09b40ff85a203fc143855311e503fe0158005097e3334601894d0a721a8c7328c73199603fc5284137826e38ea0b4c169011600ac00284bf197614e46344169811600ac0028cbb17ee25043518e651972292407fc3b303ea06e206bc38b01fe06cc71d848d1c55017e05a88a4805700fc015805f01ae01fc0448b3902d22c6c5a483310b5e0cde1d684d086630b440b484cf099a14f401f805f00fe00ac5a4833106c20074533834d06ba06bc3808066866300fc02f807f00562d3a152ca67031b005c4c34169807e017c03f802b01ae13245a88b490ad22d3c28c835d1652007453340d780fe022c5a5405f811200fc015805f02d2021c5c7803f0056017c06b8439174105a601f802b00be021c5b9802b007e017c5d384c91752035c2dd8ba10ad20d7408ec01d14f9035e043808b1745017e0448093005600fc16880d7122e022c62e83af00be176462f853d098a0f341048bdd03ee125c62d81b90cde15a42838a310b6a0e4c63386270d4e11ac25b841707a6351c2a3854506620cdc23e82a5030e15ec0618d4501e7335c26d841480bf00fc06b802b0116317462d82d1099e017c266853d087e318426e835d01e5017e267803f01ae00ac0458c5d0992316c21f8e8701260b441e683af01a2017c518811501d60cb413987b90f62140c1bc834508c61eea02fc03f0056022c62e843f01263a4c0c8818108ba108449d8c6100be1464079cab5003a303206bc0f3011604740b483af03e200ac01f84910872124c30085b50142035c2728ce3092e18da0b4c02b007e06342ea411d807e00ac20081f5011604741d781b902d213141b88a3e82d3022c08e83af007e00ac20081f5037223bc5f78a1517ea11346e68168889b00fc0158bcd007e36b2200c4df09921314655422783ea2fca079c08b01e6089c16884cf024e133429e802b007e10e465184dd1856007456b851b1951089e045822687ff18dc3448da0844f00fc01584cf05a204741d7843f044e13341ff81f503720dc45238a410a3614644f7801d14490ffe015803f195a14641ae8c31003a2b72113c02b007e14f4264852117e22f341ae8dae823b00fc0158bed099232941d981f503720dc451e40f3811603cc015803f192e047418389c281e7022c01f802b17d61324015803f192e32741d781f503720dc451d408381121132015c0890056020c000883d08e5020e0448227005603cc1d7808309ae1c4c1ff857506ae150400b8c77098210044dd45418802176a1ffc14707fe13e600b89b689af020c07983af0112089c01584d70aea10042ed801d1826130460b44d7875e089c0158c6b0982100463741b39c760e2c03080fe8107135c0d98017099e089c0938089010613e401589b88107089c093802b05a2020c63641b389ae133c0448227024e00ac0d9857509f22af20d9c4cf0112089c093802b156e06cc63644d789ae0224015801d181e23f41438c1489af022401584d70aea138644d82871579135e044802b156e03ec63642278056089c000883d011211ce4608b3b050e2cfa147c0890b2d089e044802b01e60ebc1138713051e1314635835718ed0a3e015808911d62f7c1438be0844f03cc1d7808900560b442678713044e14f4266828f0aea0d5c55e83d7802e26e2147c089075e1c4c0158c6d06c62adc00e8519181d089e07983af0e260224015822706ae31e42648be0844f31bc2648bde81e70224045802b18d200ac03cc91b050e31ca015c02b00f2) (q (ReplayFast.packedGroup 6 0x15c433a86610b6a0e4c16b82d5083610641b983f7126a24c424d860d039a027c01684ff018e08b467341cd8bfe1804312863d0c2506de02a81a3008210e44778bcd0a022fc2096c8a5041e04b202ac021036e068c1d78041126a24c45f581f10ae219d433085b507260b5c16a841b08320dcc1fb864f0d0e19cc33483db00aa11c40ac8308836f068c020843f08720074549835d17e1068e2b9841d069a06dc0d18291005600140e6833103c209e41d682d28663000426842ff921209a20d1c41d069a06dc2b983d9039a11040158005097e068c1d683f911ed0b4e69f80aa84f30bfc1ec8e9e836f0a4401580051a7e06da0dec35d035e0c946908067030210941c28d86836f10741a683d9036e06f42a183ad07260b4c33741bd8036103a0dbc585083a0d341ec8021036e00ac000857d003606f4200807f10b106f620e834d07b20eb4010847d003e1a940de8330836f162c0db83ad072619d42a7863f0352229413c8184869b10742b9856509b6007c26f890904d20d320d3c1af06ba06041928067008e1c020b5c909034e35bc383818104b205ac69c4585852200ac0028d3f066e15f62a1841c8ae7008420e428d8cea19841d6828c883b00ac020841d0aee0a44002856b0afa15cc2c0c1a91bee21cc0c28599097d15f6020801900fe261a2bbc07f16351076020841d00fe2d2220ec291008200ac00283371a7e10722b9c07f165115ae03f8b4e8ad32f344818e65144911ce48b84728acb0a442abc02b09b3001469542918522010426c801b010e267226cc0871759046e28384d88233021c5c7409d8232046c04e4555810e2dca2a9c087174115460438a7c8a47021c5c14505810e2e9a235c01b08d513be27881cf0a4512de043807f161111be00e8ade852313bc25b80d101120a4400f8afd01a20224237437f86fe09fa277c505005613bc5ed89150aaa0ebc1398e65145d141625b80890a0a00842aa83af03e215c4620853f8cc219d4146450580423062277c021096d13762b88674896f010401584b717ea24fc03f8b53075e09cc7328a46896f010425b807f16a512de044804118ce07c42b886750cc2020464f44978a5233ca239ca311cca2f72148c8a5093206a4148818488e3056c02a446f834e09c46b78d8905230a44130444980fe2ce220ec07f16a10fa6010850485172afc547828b13d50dde00c896e86c30e2418f4197802e276a0a5c087176d04b604981d3075e0b4429e81f51b360f34104863d104a180467c80b1014216d406a87d880ab0154675824d030606140c38197025a18ac0a540558c7218dc3168ce500aa052a1a6c07f16d90cc603f8a60861b001469f42c5810e2dc2064c3ad01910a561d78359115a348419584171a0616d2102c087170907760438b8c836712c425583c7040903fe1d6829481af0acc25582b904c20c3203cc07f010e035a02fc53f025d0156238812c8083022c04480550366017c0208c11003a15d455c4041808201540d980ff050e0d5c04484971235017e04481b300be015403c80ff8366015402080ff005600141d78c7b097e141c295815f18f106ce0458089036601540208c69181e125c28c8363003a2ada0d9c055005600140d984bf198a14e463641b380aa1404044891880ab022c02a4081875e0a3202ac04101fe07c402a80810aea15c42a881dd036631120eec28706c21782040c081196e015404080fb0661015602080ff03e200ac02a81dd19e6017c666852b0b5a332a0eec055196e2504280413789de15e2040c0410aa203fc0b0804080ab03fc2e3804180aa02041c6804081030154020805509ca015409b8505083a00ac00281dd1a7e020209bc055083a017c27240db86b2350a02ac05501b615d409b8377003a022c03f8a6a826f015406d808b069a017e1ab805f1a85015602a80d1071a03fc0158005026e0fa425f81a3089214ac1628359003a01fc53a41a3815614ac237413780aa00ac00284bf026e068c29581dd0ae6154c23e41dd850e0d5c389807f03b9068e068838d058a0d5c03f8b6e826f12dc0e64055826e01542ba8472810315d40028001050e0d5c251801d1a420c940408890826f04dc0d185530b0d04de0158005097e14ac09b8563034601542b5828706ae0acc25185c5046504de09b84dd026e155c03f80171325155e2ba84de826f03fc0158005097e14a409b83e9015611262ba801d00fe29c209bc02b000a12fc2988137075a11242aac07f166d04de0158005097e14a40558529026e01fc5994553875a112607f80c983e6032415183d3089104de043807f026d15364a58e65149d1506044807f168514860448c0e8a330224636450581121612272c0890b01137e03f8a7289bb01fc5ae44db80fe2cd2227c08701122e520efc0890a0906de03f8b1481ff06dc07f84db092e0d5c0ef844e89b7077c1c544cf810e2df21efcd231a562f8a144c90f1cca28aa0efc0ff036e0f7c0ef8288892301fc597447d80fe2cc20efc1df092e0d641ab83af04e600ac23e801710e239944b141df85a215d42a981de881f01fc4c641df881e005c0ef440f80fe263a144c40f092e0d5c14480871715103e0d182898512125c1ab83590922005c043899a851300ac0008289080237dc0b382c3096a0ae40a181a90a4633cc03f840e85130b442be856a836f0f7c07f81b70511) (ReplayFast.packedGroup 6 0x15c49d88b3111a01b443a405b85720afc10384ab09620f2c2518125023e04841618123075e026449686e50e2e004c35d82e90996081414f814501b21c9421d832100ae1c8402d88b281b3048c090811f0e2e036438e838f129205ec3918d7100b903560e982b9057e081c25584b107960494090812301a60ebc1d8892d10ea035438d80250dd903562518125023e04842558123012e03ac393888d01aa34a421d873e81a7047c090878f0fb203540698cfa836712c425583c70242048c053800f03650d36092886b07be047c47f834c87f30b2c69f43f7898e0fa669f80d78946035a1efc86b07b7006448543c98002128c08f8121095600cc06f843a860b047c091873886030c1418089208787007c00d88568783008448543058602249c1828864871b009c21d433184ce0cc2167c4b10946047c09182cb000a0b3c05c80bb04520fd21c1c2b90586362a1bac01711210dce00b889e86d3005c44d433b8a620cea1a6c01711550806007820101490cc600b801d10bd0c26015800686031524437830112710c0e20b824d00650b4e1e083c30581071e0e38176858b14bc6f9429f862205da14dc45f07950a460b28152851f130c27840ed83fe1324076428b82a607040aa4289853602f213cc3c91ba60f2a139c08b074509a623385b884cb0da40a840af815e001a128c5eb0bf9090e1d88d3319dd090611c84e906ea347a11fc0fb000d08b629781ea835b18741ca4133835a04ca109c0b7091a38ac0aa42118e3e0db2102c0131d29024629d8091074d07860ff84c9027d07760c78182839f14d40f641cd848634ac127823f098616520e5c6791a8a34820dec239047e15720d8c15709e5069e69a82e7080639820afc1bf02bd068e33c8465068906861668d2a833f1a9c37841638246048405388bc82bf039c14f81b482973a1c28941338342082a096c5cb0b4104a60e785268237121c43941198032270a081c35705ed03be0d7835d0302145419281cb0705027e262840080df0b34402405d859a001a02ac055013e01bc02e409f83460ebc0778565013e01bc02a84d704f2052a077c0ef075e159404f806f00aa0a44015809303a60014000814b07b20e4c337867519ca18fc0108613040a058c181409f8082015403785528107022404f406f80820154037810301060ebc148802b000a155c22783d91d3e1a94180832b0b7a348c4ca41038112046204fc0050002058a04ec087174901be077829100560154037809d020600141d7809303a60004168809f07b209e4693832b003e16f40b18bbd037a2a0a04fc0051a56160404f4103813a01bc077829100aa00ac000810304ee13640ee83d91a4e0cac2de832d1419040e010809c813f021c5e1409d80de0a4402a804105a202742918505037a06a42a88e3d002e265a04ec04100aa01bc14882d10a0a06f400e855080df00140158291025a34ac07783af0126074c02a838d05a204a408d84cf07b20e4c33786750bf61a2431f8d3f0482027408183cd03ea356c7048545087e349c050809f03b2083c10882130b9a114c2bf826502aa01bc128411b81de0ebc08d412d825a03bc02a8439058904b6010812981de015402084390aa903be02a804108d612da040c08917bd0156040819f00aa0a44020802b039a001428c801f1a462adc48c826881030a4401580051a4604a421f83af010209cc096802b00aa000400f827701dd04a6040812d000a00ac1488d2b00aa00042a083d904ee04cc19681290d490206002802b0522348c0d3812d003e00ac1488055025a020430183af0a0e189c0cf8005097e34fc0af83d91a4e0cac1968327051616746b7415f87be057c22e41a780aa00140158291051e069c094cd3f0251069e096800500560a440cf8d2b00aa15041ec85070d4a189c27f846d09c904b60208055018e0ebc0cf812d052200ac0028d23008201540638291075e141c002802b17ba057c69f8c62833f01540d381b1000a00ac14881a70042348c0cf843f034e015400f8e78833f067c0d3c0550082069c0e6c08918b5069e0208055018e0ebc01581a7024e09cc0448472834f001401582911a46010402a8c0d18c200740d38ab4836f2ad400b89b48363008429040818cea1984040419f80aa0fa2099c07f033d031e044844880ab068c04983af00aa031c0d8827303a60a44020802b000a000469581630a9a04cc13c8277149506c6063805503460ebc0d882730056008426641b1818e01540d183af008200ac0008273026709dc51d40c780020014015829103a6068c04980550362058c695843f075e09cc0638277036e09e409941b7911e007c4fd826914b106c60d182910056031c1d7805504e6000416882770042007c14481bd13d1058e20081671b9a0ae40a186a3040d031e0d18055018e0ebc096c273052210fc0158041000209dc0ba888708023a1c5208499036234f40b140c783460ebc1488055024e0104015800105a209dc1398569148200740de89ee80ab031c0db8443018e06dc02a8291034600ac002843f025a0f6400f8d270656006c19381cd134e06a425f859d03090736546835d17a904b60d18291018e06dc02a802b000a0e340e68d2b180a04b422641cd852200ac0028d2b17b106de0d183af03e207342b880a1013e19d43308d570d29031e02081b717d6068c1d7804103e2))) (q (ReplayFast.packedGroup 6 0x15c1e481e302f600dc25f82e10679020e01280890d6501ce0128089024a04840278071000d00ee00f82ed004a099c010889701e201cc1ae890e804b0094430803b0036245a01dc02510c200ec012891880e7128c092811f096a03c403181af06c901b6133805b8032225a01dc05706d100e63bd871901321dfa012c05b004a009c01c803b002e219a01dc125023e23fc4514039804a022c0e982bf023e0acc0918039017500de092812100761eac3858037103501a60f8813680b7009404581d3057e047c1598123017602e41f7822b12120f0a01cc0b907de08aa018c08b19c10096012803103a6016c1e0810700da035a018c05b004a074c0188005010e00fc69580d6806301cc02d8031004a074c08f8123007202e41148069010600440d94083857e0ae416182b3117d01a601280730072016c08f8123017208a4010816300d222f2039c0250062016c041810700e5020e012803100b6074c06b806d00e70084489406d823e048c1678229017200fc695405b8062009417681d30962128c08f84ab02460fd403980c5017e0b3c10780a9010e01fc01f83cb00b60d1c0418055014a256c49683d91a6a0bf417886650c7619c40ed830300d9029604184ab09620f2c0e980d7094602940ed8d9b049a230c0198d2f05d5029617684a3024a047c25a863d0c6e33e4672806d082e00cc47f836d035212fc0a881810b32055c0c3851301aa37dc7434083824a047c47f80d280b7009408f812500ca034c0e9802505da01cc02d8123023e12c425183f5017e02a404380d7007e01fc10782cf006201540528083064a348425f84170b3a01b433a863f03ae029c1c18182814b074c01282ed094602a403984ab010e035c01f82cf087612fc01985990466251202dc02505da049408f84b109460fd40548065095600c403f83cb007e031425a80a500b5035609588bb0e5623ea02dc05b00aa034e00f88aa814b0c7469a406d872e0e541ec895b0762234a018c02505da00c404380a90062041c01283c1023e048c04380b901760f4c107806c806300c416481d307ed00c60e980d7004a0bb401880a9096a12c401282ed01a60c6c0e980d7006214f415f811f0586048c05c80bb045215b405284bb099205c469d8301000e04940918121057212d425582c3000600d400a8345032a024c01d88490e8e211c40a84d30d0502960e980d70342047c09181d301ae00c405c82290149034e0e980d70062047c09180b90452074c06b84c10a5633cc052c0250042241a039c4b109460afc08f82b302460fd411580be806300c4012405b80362192018c03f0619009602d834d0062021c01281d3000a0fdc02a80731202248c00e8057113d01ce0e980d7000a12d416187a907d2130469d892912460d5c154405b83a600c4043834d00aa001401283f7124100c608f812301720294166805b00e62314012834d03a60afc08f82b90246083c054852901760f4c2b6806d01ae1a8c10188ef03e200c41d583af0abe131c49040a98962128c08f81231c050296499807380b600941a6811f024602e405d820f07a601cc10782cb03a6001c03680d7014a00cc1e4841700ae0e5c35186750c7e075c05380a91122005c42c40a9887e07c41ab88f4814f230c0f888ec814b083c29e84b1096a09340ed86a31a7e18f431b84c119f233941c98015006a0c7c00180a5118623b4432826f07c902961d78859060e232a036c11f024201b2039c2cb03a6047c09083f700db037c48280e080b700941a681d30962047c09084b5024601fc02d82cb092a02e405d8305041e0f4c03683ab078a00c41c981ef0cea029431f81db049a037c1e480d700de14ac18f854b020634b2036c2cb0402074c251811f024212d41618123014e02a400881ef03ae18f467c8397082e038406b8d3f0a5613042ac84050ab608c42cf405b80fe009410084b10946047c090812311de016c05380a9018a07bc05c83f510ce083c11484f302b2240a02dc07f004a0d341d583c51242016c0528009018a221c1e9832d0d49016e1d5807f00b500961a681d30242048c012807f036600440538069814a0eac02dc1ef0063047c09180b90176083c1e98cf0804b0d340e984b1057e049408f82b909560f2c1038031118a016c45c802500da1254034885880db0afc092811f0586000402a88c3040a01b442c817700d323fc1ba402591a2074c15c82bf040e04941618123117607cc06983ad11862164034800100da232c0bc815d0dfa0094397406d86222262034c12310b223440f9811f017202ec107822309e6055c0ae88cb06220a3a02dc8d103a6047c0918087092a02e405d8305041e0f4c11188d300b622ec0f980c903ae230c31c86210ace232c27983110986041202dc2cb00b60e4c1d68d731185016e08f81210cea18fc0ed824d01bd00c60188087069a074c02d893d092a242443a80171165016e0438039823e048c05c87cd017500c60e982b9057e081c25584b107960d3425181250246016c46e88e703ea0ec4382873d0072235c034843b006609340ec863719ca00c40974069824a048419b805711b6224c69480728073049438281210f1e12d4255893b10fa00e4415834110b6015c034405b869a049409080d503e207d447c893d00b603ac49d888c80b707d40f888f9095612c41e581d3024a048402d86f31292) (q (ReplayFast.packedGroup 6 0xc9a079c03f185d02fe0f8802b098e130c01f80bf186230b424981610d5203cc0458c2a81e70ec422284171b42151c61985a9067630d205fc0a903e200ac26384c3187230f40b086a9011630dc1d880bf1b4230fa05fc3b10cea1aa42228547082e16a419d8c40805702fc096801d005603cc01f8c1b184602a460e40f3835a03cc05f812d0056048411dc017138104860a383570241075600b89be835b02fc096802b007e04c600b89bc81e7051c079806d024300ac0908c8a81e700ac01f80d9190502fe05f85750056322c07d80bf805600fc63f80bf17ca131409840bf817e022407940bf805600fc63f80bf005600fc098c0ef190504b60158ac7005600fc56280a9159903ce01580f31566005c4d940f3805600fc62a857518ad01d625c807481870ec40508547105a140c09840a18c4a18ec3138601076206b405040bf83a61304262802b007e12e4642808b00fe07cc6408209079a2d141d88c870ae219d43548445072615142a3841707a615ec2d48c7f0b3e16946908327091609340ea8ce3146e18f431b80bf0c02339428e81310186061c07940758b7e17040968074847313bc2754231883e00ca0e1c55d0ac2102c71841bf837e070c02641e788b616e2099c08b0265073616481cc83af063c0eb40958016079a01cc0950071072e1d881ca820b130c08241dd84a60772029c08b00a5078e29981e2805b022c0164029811200a20cfc627033d08ae1648cfe823f000408f412181b23072032c00100d60194090822b1c4904860908e2684570e141734227844e07c40f98b50844f089c58d42298b4a12042d0422588b211fc697422388fe10941a58032843b138c0ec41d583e606246744099885600ca041c057065e0ccc04c80831a41002600480f103a9055e12d8e3702ae060a0e8c00103a20be207fc65f19f203fa013c1af0302009c033413f8306168c2318d5c823f0c4408f40d5828204fc00780d4842f07dc6d0815b0a161aa206fc32f006500ee71d83f30a66078c3be808b005a09ac01d80de84230d2c6dd420b858a38c4076420787ce0ee4019420386660cbc1aa807107c200ca100c04f0e2201420f7c08b018903a605080e9076a0392090c37b0712019208fc4c305f20bdc09084c303a1037e204870d0df23524045811f04d611ec06d82ab083e037a0f6c335064d053e0b2821d029d079e13b84bb0611079610b8290809314e402441e380020fac1d481db874a350c37c847f08ae102401941d7831639fc01741d1890a041a0e7c1091b75072e0fa83ff1c0d06ce02086b2834f19bc67c8ce5033d012612e81eb009207b2082cdab1b720c442428104809308e40c281831cfa01220cac2ad0215041600882e71a6a0de408240cb85f202ec065831e82ef271405489da82df10dc737411b8352046c452403783ca00dc0c14157811a07ac30a8048812308ec017407d88fe0daa030c3b902c6055c04884a7093a0bcc0b783391bae14dc299832709520d9c0d784a705e61274254836700c2074403e851305621712030c06100c505c600c89ca82df0ee425c8dd482c70b94171800109720e9a0abc3a1074612e46e8409b898633dc28882471b5236aa04bc259005d025604a8733012e205a04ac09b012a1cda09bc0cf006608f424280c0804f0e14013410f882609242c8410b8b5638f421b825f01590186087810b00c206141388260826719e41f680a906b20d541d1821f01bd04ae20380bc824b0a2408940d5856e0af4103403b88fe115c1db80d5006600ec6d8411f9a9209ac1f6805308a211fc08f86f9084600ca091c123137607dc4c1412383e607c44c840758a6201d2090c379062e0b9a08fc3a507fa0ea2016c4b904d60fb40164003800604ca083c003034d041600182d28207000c0e540f180060902070c00304c9037e0018210813f000c04f40d98006140206bc0031cc90356001835081a7000c23a40c58006118205fc003069102a60018286814f000c39840a580063a3204cc0030509020e001828280e7000c733407180060a02036c0031ce5016e001826c80af000c35e404980060122029c0030851011e00184b28077000c257403780060ca201ac003058d00ce00182c0805f000c105402d8006350c23f86f9074a103422a4029844a073a013c0470391009605d823d019d008e29c825d03d9002612e81e68007128c255802500a6000c004801d0042008c12e803310ae219c07883590719008e001887680130094133885f0007000c0128267024a048c016802f0052006c00c86e71206047c0918025011202e401382cb04ce014c25182bf09560b0c0b78177098a348c21e803303c612fa001c0250112049409080030046002402780710d81008e02b8017004a099c02b803b006a008c0128089059600da01ac02500da015a001c057004a099c039805b006a0b2c0018025011200de01b800680e7005c02b403580ae00ec01282670045000e02b803b004a099c00180238032240a001c123023e009404480bb006a0b2c003800305e603c400683d3004e015c133837506e601cc00b802280e70b5432e867107260f6a02bc03b00ae01cc0628009001a0f4c433885910ca009c04c886a80af00ec4338083006e015c42b4099875e3a7a02bc331004900de08f8123004a022405c80bb004e0b2c09284b5095603c403182f30006) (ReplayFast.packedGroup 6 0xfb404580248243033c11e8120818309d40a6401187da00441df808505d612e41d2409981820262090c08b19e9038e000802b05cd03061db830f01ee1034171409984220484063835501c5009601280c0811f023c097838105b20c3c04c83a2825704ac1df808508b211fc69b412f88b2117c1d1412b877e02141d1412987520e8c2968398807f00fc1f383dd01be0d2c1798207018e058a01fcdbb07ce0f7406f803e8243084401fc0c70645003601f800d00b90456005805c821f0c442618238821308442038033090a0fc46dc858e81ef00040158d3481e717b466d40df8666037a075c32504460c9a071c0610065034e1d881f512b103462738128818f109c11840c387a200ba05fc017133d02d6087812a816334d414d82e6815f03d401481fb04ae00ba055c19d04a600ba053c0210032257a050c01713f102760108a428127007401089ee8103121c14e8d4280f700ac25c830b02ad014613d8714807b180c075803c809f271400b8ad6807f00ac05340398056342c19a839d064d00ae01f804f007200ac26582bb00a100fe02780390056132c01f8bf0809f00e401584cb007e013c5fa8beb01b2146c6d78bcc809f00e401584c3099602a45fc80a9007200ac265808101b202a403d80390056131c2658bfd179e022c5fb81cb18022ffc02783f3039901ee01c802b099600fc1c5857680eb0c3c23c4051807200ac2658a9b0aea2fea01cc03900ea00fc063803900ea00fc028807b0112022c62e8093181a03646304093876207dc0ad8217033e39146328cf90c4a319c34880f318c101ee01c80750056131c01f808918c5014601c80750056130c01f808918bd00e60458051011200e405480750056130c63540518056132c04484c700fe082401c80a901b201d459d8c0f00ea022401c8001000a08fc0ad81690056130c265803901b205cc0448075098e014400c89ba80a300ac0fb83b100f201444054039811200e203cce451af636fa01cc03900ea00644dc405185ba37aa01cc03900ea022460a404f861e0f8201cc08900fe00e2026c2451d1d00e62c1809300720be406982f68073024c015808b0002073c2c1805b033a01e4068807b0996131c10684c300ea0b6c16e805102f207a415a804d022a1c5401c404d856a034403a802b098e12e4000804d009e08040bd80c30b4a31c2028c02b05b6022c00081cf0b06016c0ce807b034a054c10d802f013a064c028409d8b0600ac0458001039e024c03c80d102a602d46a1807d0162001405782dd00b6132c263820d00ea045404e80e302f600e601c8b3e812700ac0458001039e160c02d819d00f2034403d84c700ea024c16d8327082e080404e8c79167e31cc1218a34813b31e40fb8b3e812701b41aa802b02120be201cc039031228d203cc1df00eb048403a8079017e056c05581f3007e007409785710c4a19d431d8ce3049a024c04e86ff0aa2022c0508ad6813b141404580a11945024e24786ff0ad501d605f80ab00f207cc0ad84f3042a007400c812f0c4a18ec671824d00ea02a42ba897880eb27440028001047e2bac574808b010e01d203cc09d0056130c03c80930921027604e802b09860064207409d8056130c04e80190116276204ec0ab01ee36fc1e9809c81ef0ec40d3409d813a02ac0f9802b098600fc05084450af203dc20b815902ee32640f68a3e82ef00ac26182f905b60c9c4e7409d815607cc0e9802b098e130c265803f013a15bc1178093076208240bb8dbf07a60be416e81731016021c0ac899882ef02ac0f984dc815700ac26384c30156313401f802b098e130c6558cbf0aea007457b40ab817e02ac01584c7011600644ee40ab82b600ac263803f02ee06b41078215015632c4656824f196502ae0ad81770056132c0e984c700fe082426182f902e60bf416d80ab03e215e4404862309ee13520d6c07f035905de03f8177042a06b603480ab8056131c01f8b5116d602a4055417787a601fc01584c7099600fc25c8177044e2d4465885790c4e18946568cb319f218ec2e083970d3207620bbc02b098e0fcc66a80a9198d04b610a80688243051c05fc07f00f301e405f40d385e6034c242834282130484069407981b201e42c185d281a700ac00082e505ee0be4204839b04f2087c75040c384fa09a203cc0d90056131c03c8cc10056132c0e984c7041207c415186750d52036403c80c30986080c29280d3011632da069c3b11b7e151c1e982f905b60b7449b40c3807e326a03cc0d9025a07c415186a901b200ac261803f010e030c5d38bbd07aa01e41d88da11785030e04580d90b0600ac26581d3098e08240d6802b0002022c08484c301b2147c0f882a30d5219d426581d3098e082401f8177002e2bbc56d80c306aa034a101c1f102aa05440d8c20f036106b60f882a30d5219d401584c3007e01b41928ca305be0bbc0614177811607c415186a90cea036401584cb03a6131c10484c3007e000428f810902ee127424f83550796030c65141778056130c28f808b03e20a8c3548675007e0db406980c302ed04b601584c70b061742090c3e3066600ca079c3b11b7e15141e98446817f02fc079803f165202a459540f3966202fe05f802b098e313c01584c3189603cc090806d187504860798c3b03e200ac0458c450762058433a86a9088a368420b8c510406)))) (q (q (ReplayFast.packedGroup 6 0x48c4ea89d3005a273a01fc21100da037c187810c802b005402383130176005c05489a6806b00d406c8a9a806b036415d4015809e00d400a810f01bd00560278035008a016c0ce81a5007e05ec715805d002a0dbc0614035809e001c022806f006a22040388a6915ce2b844ba8ae30762057402f807910da01a2038c07103e2005c0bb89d080df0114027806f14d201f405e800715ce2b1c0648ae080fb001c4ba8ac715c2076c571406f809e01140378071802e2622037c017000e27342e389be809f0114027808b00de299c0f8817715b501be03e806f018a00fc0c6888100e2005c4e28997033e0d3a03ec1f1031901be00b82c919be257a027c0450116020406282a50872013a033c09915c10116078807d00de019c16586c1011a257406482cb0d82028c0bd805b007e38ac02280a112c9028e4f8801712c1023616586c1147229244f9817b0152016c01f8e2b01460114529406781160b34033408b9386005c56a406f80fa022c037808d01522b34054823a811b0754563406f811a05ec054805b007e38ac03780b3008a02a457d40b381922bba037c0a90146005c059804580de016c0ce81a500da0f44022802f07c609542d88223015902ce05489e0814703240cb408d813e2b844ba80c915ce02f40468ae2813f005c2104099802e2732045c08101162b5c56a833715ba01bc4b98ad9011b0c1c0ae80f68117022c13181a9030a09641e880e08117005c4e3408182622b1203ec007018a2b540628007002e270a038c0171391019e3608e00801b036c059800c80cb12b42c48319047100de12d808d044234540a981a5006d00361ac800d00c900d6084803480b3021c02e40479526005c4d04039818a00e40234051864e348433c8e8306d9012e1fd813e807f012c028403b80422faa01ac4c3059605ac69580bd010100b61d881610335009600e8aea800f0fb400380db004a001c1f682fb00322742012c02d1882160c0034011801618a2003c0110596022c02c800680230044012803b15d100960088563005a00940818aa8804b00fc012803480230044051403f80ce00fc0088066807f00fc04c82f91a860d54038406780ce02a405b807d013e2baa05dc017134502de03380a9014701f400e8017135501f606c8067816e016400083ed059601f202cc00107da1be46ee8d4906aa019c2198059018d01f60b486f91a9201f41b5814d091a028c094407d873e350c37c807c816f022c359409f9552010454a401180220fb41af809e80eb050c0e381448023022c1f686f91bba352404f807500223a84246812b026e02ea04fcd491bba022c1f680750022049409581210226033a02cc411024900d66a483ed0df200d43868059093e0daa012c4c502ce0c5470d8151013e003c0f18dcd1a9205640128591016e143427640458df20112047c2b7037d0196015806480cf04cc6a4406180560c2a022c07f019500d61f68d4305f20344008c3ed00ea023c0088025091a00d4211806080870b2c11f83631ac206bc28a806703020e1c02181c88083045c02081730326046401080fb02b601140968019034e2752022c019008903ee64c80fb197904660c98117003202244db4117804205cc08c81930032045c4e1814913a1046601081730082064c00c811903b227420edc1f1075e0a9a0a4c1af06c637940a441d9835e0bec1b18d6107c60d84033411983260462024c01913090106024819303b2010408f802103b501060ec80210081076e0458c968083022c02041d9804201540e8811f023101060208c88820b00644e640ff80420462029ccef04a2336a024c0210092064c08c801900a62732024c0ff009200840c981d909860b2408c8dab020a0f4c695801913a627544c482151ab507662958da682c700644f040ff804203fa0a4c27f00cd03fe024819303a2076408c80ff0032274a07fc1f302c603fc0a48d9c83b313041fc811883a7008471141d1803226fa0e7c0191311073600c89868363008470540498326012400c89b682bf097c71e815f1abd069e01584d8808301540208c968007000c11b802e8313079c2d0417f800605fa0b9c19302df0074081c01912e903de0c4832d1aa1011e29b84311a420c9c081833301ee011c1d0404b8b7a05bc0258d5e8213037c16688050211043601581d080a3021c02840eb803a0dda073c01d02e5014621b825f1c7a357c0738051021a042a013c35d004e3a7206fc17b01be03aa089c2af0225021604280c482070cbc22f84310205064e01081930aea069a0d6c019003a25c20d3c1930152006400e8978821f0f8c6fc4109895a1294054810f021236aa0c9c1930a3638520cfc6010905064e00e839082f70d542168d2082ab0074562411b803a2a12068c075025635240128263042502ae0aa8153034a02ac01b4081813636ac6dc837d090a03641b540598236016445281a905f20344040851282ef01640d888a481e301fc115402381e2008a095c01105920fb40958d4882e700644b4415987da0562078c0f1000a348a078c53904ba03c40f5416987da09ac04581da805b00b468840bd8596201205cc0b9091202f20b1c3ad03e60eec1e741598a5a022c0ed8cd8805309740144157864e19e41b8405f83e2017a081c537068a0d041de83b70206378a0a6c3ed04e504be4d4801f12d9049609280ba804b) (q (ReplayFast.packedGroup 6 0x3112003cdfb185d001600b8aac8007003c0038005000615d403e4007800a000c054801d003200244bc80a9000e0a544ed40098006006400e8005015227044bc80130019000e0028021000600640228009138d000e00280030992125a004c07706ba1bfc0d781f90a2d001607f80030d9a00644eb400380120044002800b0006003c02480a916d60eb400e829706b229ba008c005001602a4001800f0106036c2e9400b801e000c0e74009801e0014003800300e1001603c80038006013c01180d68007001402780030152058a002c0030022003c02780a9098a001402680690016051c2ba802f030e002401280eb03ea0ec40188032804b03ac0fa82cd035a0a3431f8a5b1c0e34ac52c4011805200440048003009e00941d880a9006215d402881f5030e060c12684fd043901460fa83b10067014c0d680330235009602780030012004401481f50aea003c00383cd076202a40a3802500a206040c1824d052608740da84f509fa071440f4051805604ec02e4025809e000c0048025005100c61958327082e13ec0694029802200240018005009e00a4075402f8302060c14981b503820352014c0a9052a3162008c0090006013c26580130106015c03983330656061c6ae80db002200941d881f500a600a402d80e6805302a402c8bc4804b02a452d81a114aa072c52c4011809e000c04180db0021002e2628007004a026a004c04f0006001c20a4003800a013c0018009098a008400580291486321419683af1a0a007420b8cad00ee2b72014c3b1005200bc01881f500a2017c28d806e80bf047400e81b91589014603180508063315400e8031087d00be1d88c6703ea01840324029859a28c451b81f5051a291c31f8d2b1c0e2912005c0211c1e013c0398057066635740c3832b0042000c1d880a7005207d4029800b00b600745d3802714f9002e1d8804f00e6061c02b832b005207d40298bad002601640274009805e000c004804f001607d4010805f00d601b4037c3b1174e06e4641406d809e000c004800b0042017c035806100a3097c2d584371c7a055c02881ab015901ae03181f5076201ac0dc8243003a105c03b8ac480d700740778a7c80cb2eb40dc8c8680c7012c030cc87065a00ca02fc1f50762013c02b80730656061c029805f174e013c02f807300ae0ccc6ae805b195d017e1d881f500ae0cac039818700a6132c166805f175a2e940e5806a80bf012c06e807e806331841ae8ab480130274001804f001210fc018835d012500c60108a408013000c02780091c2200c40108a3f03962912018c4cb059a34ac0108a468007000c01885c2805300147054003809e001400183b30052008451e8ca318ba07d40dc8ca900962e8a014ce17009e009c01081ef08dd000e01480031bb5012e2de85ab086e097c71e850f0095000e0018dfe80b710dc0ca4003809e01cc02b83331aba062c0c781870656132c1668005004228f462e8ca91a56000c65382af042a042c6cd8ba301e618f2014c04f004200a4641802702a9013e00c816f01fe010c4e8403383ea01541d982d71a0e198420b86030c7e03a2018c007005f00847074029802600c2012c01300ca0c44058402380560452008c00501d5002e00281b08013016c002c00904ba077400284c903fe08b411a8d1f00020a64031809108690016004853903ba0974027800b000a00442e48e91045100460148008800b14e40ee825d000a00ac0f581fb027205fa002c539097e0014011400b8542347a004c0090a5e132467980090016022403781ff099214bc162822d04ae094c01781bd0b1a0304076400b801207fc005808100aa08b412980f503fe08b416284c90a5e070c06085b7094a082a005c00903fe14bc0a381d10992004c356820500ea091c0cc4009807e00242ba807a80130094007800b00220b4419f8009079a07742d9806d020203e4234808903ba33140d786ff0302017c12b818b0222018401785c503f6086439a84bd0a2e33741a98135006602d4066824a80f70084033406d801e002c007825b03ba03f2030c0f503fa02ba008c08b0022004c0e9857503590046495808a8017002c0c881dd01ae00ac03d806103020044047806c8117323400982c919b90206004810480f3003c03c407f804211ba03ec01d0032259a03cc021039901c600c898a80df062c0b681e080db07ec017400980120084003817080d734ac5d5400d801a0172034cdc51b8e0c92033cc9f004e32ba031c18b028207040be40118022064425c84c5037604f202fc06b06fe018a02dc0211461003e00782cb19f9003e010807f001e006402e89c2805b097c016404f8312169a026c18b02da0352023c02102e1011600e844a807f007400c897c806f160c00a403588ee007405f8015802a00dc00a8089044234540a9828b017201340bc82211b9a02aa00fcd3b0551005600a801f01b2386200fc01f002b005401a8adf006a005400b89ca806b005401a850901522bf201ac09f002a005c05489e2805b10dc2de81a301c9005600a81b7002a00b455b84f9005b138405483d6802b00d400a802d01b2271c00b8ada805b00b400081b301b22b3406c802d000206cc11d402d800e00fc0338005005634ac08f8d3f007e00b45748ae315ce07cc15180f10d521ad4534402d80fe00140158d2b023e34fc01f80171312) (ReplayFast.packedGroup 4 0x640054021803e07bc0074017801e006400f81ef1889004600182d1001e006400f8055075e14fc2f78011000a2f5404a802d14562e2c196803c8023007c0018019000f02a4013801b000d003e00c801f002e003c0118002801f00840078010802f000c00d8029002e2bf2014c01f0aea019a010c0370352361424c8021030a39fc0eb81e504c1008e054801b1869007e00180170046006400180291552010c00f402981b2008e00c8c3b0006160c00b8ae4803f006c61440198032000a00ac01b0007000c0118015003e03646624021806e36140d481851d12052c119401f803e000c011401f802a00dc0ba80211b0a06a4008818509420d6c744801e804700544d84011802236140d481851d12008c73f81d7029e1712010c01513c5000e0018037002a26c400a8021007d00960028bd4804300dc0108027135e15d46da4021806e00544e889b10086011a00ac015006e005400ec01d02ca372a00ec1750041005600a8193135e005428d801c8047052c28b401d8152064c0974015802a108400e4021814a095404b401d800626aa00ac9d1002a010401a8043007500564d5801185fe0052007c35b085e3482006c017154d002e00d8c2a800b001409380371875001e6f88aa6800b049c01b8007135e15d40024007824e00dc0034009810a))) (q (ReplayFast.packedGroup 2 0x64611801f001e005461780df061e0844690810d000b007c00c80071846001401a801300b9002621b804b010e057a003c01f0032002400380028013007c0048055002200641668b311a26006401240098022003c00c801f00160024598400b8032007c00180a90042002a008c021003e004400b80030152) (q (ReplayFast.packedGroup 1 0x600c801f0006005400080a90019000600f800f001200540038019184630bc01c817b0422037c187800b000a000401580e3020e089417a400b800e) (ReplayFast.packedGroup 0 0x200dc00e800e8003000c00f8001004e00642ba801b185d))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21865 : (runProg 6 (evenMask 217) (s21865,get4 s21865 0) p21865).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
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
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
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
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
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
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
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
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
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
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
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
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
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
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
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
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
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
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 24] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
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
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [15] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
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
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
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
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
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
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  intro h3 h9 h50 h51 h53 h54 h57 h68 h69 h75 h85 h115 h117 h118
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u11 := (R u75 Z512 75)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u55 := (R u54 (R u53 (R u49 Z2682 49) 53) 54)
  have u61 := (R u54 (R u53 (R u49 Z2686 49) 53) 54)
  have u37 := (R u54 (R u53 (R u49 Z2687 49) 53) 54)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have good : Claims4 f s21865 := ⟨⟨⟨⟨⟨⟨(R u65 Z21 65),Z5304,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1353,Z6904,Z1353,Z1353⟩,⟨(R u48 Z2261 48),(R (R Z7545 u37 37) u61 61),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3418⟩,⟨⟨(R u65 Z437 65),Z6048,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u32 Z1574 32),Z7075,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2430 112),Z7734,(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3741⟩,⟨⟨Z739,Z6410,Z739,Z739⟩,⟨Z1822,(R Z7171 u61 61),Z1822,Z1822⟩,(R u54 Z2748 54),Z4803⟩,⟨⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R Z6750 u68 68),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨(R u112 Z2067 112),Z7413,(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3056,Z5097⟩⟩,⟨⟨⟨(R u3 (R u1 Z104 1) 3),Z5511,(R u3 (R u1 Z104 1) 3),(R u3 (R u1 Z104 1) 3)⟩,⟨(R u75 Z1400 75),Z6960,(R u75 Z1400 75),(R u75 Z1400 75)⟩,⟨Z2327,Z7591,Z2327,Z2327⟩,Z3488⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z6132,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u96 Z1607 96),(R Z7094 u61 61),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2474 112),Z7776,(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3832⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z6534,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1899,(R Z7211 u55 55),Z1899,Z1899⟩,(R Z2888 u118 118),Z4913⟩,⟨⟨(R u85 Z1178 85),(R Z6797 u68 68),(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨Z2130,(R Z7453 u37 37),Z2130,Z2130⟩,(R Z3153 u117 117),Z5143⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z5744,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨(R u96 Z1450 96),(R Z7005 u55 55),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2346,(R (R Z7611 u37 37) u61 61),Z2346,Z2346⟩,Z3566⟩,⟨⟨(R u75 (R Z564 u67 67) 75),Z6190,(R u75 (R Z564 u67 67) 75),(R u75 (R Z564 u67 67) 75)⟩,⟨(R u96 Z1654 96),Z7126,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u113 Z2550 113),(R (R Z7812 u37 37) u55 55),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3874⟩,⟨⟨(R Z932 u81 81),(R Z6602 u37 37),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R Z1974 u118 118),Z7245,(R Z1974 u118 118),(R Z1974 u118 118)⟩,Z2959,Z4992⟩,⟨⟨(R u96 Z1232 96),(R (R Z6844 u55 55) u68 68),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2177,(R Z7483 u55 55),Z2177,Z2177⟩,Z3248,Z5184⟩⟩,⟨⟨⟨Z346,(R Z5986 u68 68),Z346,Z346⟩,⟨Z1515,Z7040,Z1515,Z1515⟩,⟨(R u112 Z2386 112),(R Z7701 u55 55),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3641⟩,⟨⟨(R Z666 u69 69),Z6322,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1757,(R Z7145 u37 37),Z1757,Z1757⟩,Z2670,Z4236⟩,⟨⟨Z1015,(R (R Z6723 u37 37) u68 68),Z1015,Z1015⟩,⟨Z2021,Z7272,Z2021,Z2021⟩,Z2997,Z5063⟩,⟨⟨Z1292,(R (R Z6878 u55 55) u68 68),Z1292,Z1292⟩,⟨Z2223,(R Z7518 u55 55),Z2223,Z2223⟩,Z3333,Z5258⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z5343,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1357,Z6911,Z1357,Z1357⟩,⟨(R u112 Z2279 112),(R Z7566 u61 61),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3436⟩,⟨⟨(R u75 (R u65 Z446 65) 75),(R Z6070 u37 37),(R u75 (R u65 Z446 65) 75),(R u75 (R u65 Z446 65) 75)⟩,⟨(R u32 Z1579 32),Z7080,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2434 112),(R Z7741 u37 37),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3760⟩,⟨⟨(R Z749 u11 11),(R Z6420 u37 37),(R Z749 u11 11),(R Z749 u11 11)⟩,⟨Z1843,Z7193,Z1843,Z1843⟩,Z2821,Z4854⟩,⟨⟨(R u54 Z1114 54),(R (R Z6756 u37 37) u68 68),(R u54 Z1114 54),(R u54 Z1114 54)⟩,⟨(R u112 Z2074 112),Z7417,(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3086,Z5116⟩⟩,⟨⟨⟨(R u3 Z148 3),Z5610,(R u3 Z148 3),(R u3 Z148 3)⟩,⟨(R u75 Z1406 75),Z6964,(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨Z2333,(R Z7597 u37 37),Z2333,Z2333⟩,Z3496⟩,⟨⟨Z508,(R Z6140 u37 37),Z508,Z508⟩,⟨(R u32 Z1632 32),(R Z7099 u37 37),(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2479 112),(R Z7781 u61 61),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3849⟩,⟨⟨Z894,(R Z6554 u55 55),Z894,Z894⟩,⟨(R (R Z1923 u69 69) u117 117),Z7218,(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,(R u113 Z2921 113),Z4926⟩,⟨⟨(R u85 Z1187 85),(R Z6809 u68 68),(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨Z2135,Z7458,Z2135,Z2135⟩,Z3158,Z5147⟩⟩,⟨⟨⟨Z292,Z5758,Z292,Z292⟩,⟨(R u96 Z1458 96),(R Z7009 u37 37),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2350 48),Z7616,(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3614⟩,⟨⟨Z591,Z6206,Z591,Z591⟩,⟨(R u113 (R u65 Z1695 65) 113),Z7130,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2557 113),(R Z7819 u55 55),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3879⟩,⟨⟨(R u3 Z944 3),(R Z6618 u37 37),(R u3 Z944 3),(R u3 Z944 3)⟩,⟨(R Z2002 u55 55),(R Z7257 u37 37),(R Z2002 u55 55),(R Z2002 u55 55)⟩,Z2976,Z5013⟩,⟨⟨(R u96 Z1241 96),(R Z6853 u68 68),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2184,Z7490,Z2184,Z2184⟩,Z3262,Z5198⟩⟩,⟨⟨⟨(R Z351 u67 67),(R (R Z5998 u37 37) u68 68),(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u32 Z1531 32),(R Z7045 u37 37),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2399,(R Z7705 u37 37),Z2399,Z2399⟩,Z3656⟩,⟨⟨Z671,Z6350,Z671,Z671⟩,⟨Z1762,(R Z7150 u37 37),Z1762,Z1762⟩,Z2674,Z4741⟩,⟨⟨Z1022,(R Z6733 u68 68),Z1022,Z1022⟩,⟨Z2026,Z7280,Z2026,Z2026⟩,Z3031,Z5067⟩,⟨⟨(R Z1304 u81 81),Z6888,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R u75 Z2228 75),Z7528,(R u75 Z2228 75),(R u75 Z2228 75)⟩,Z3340,Z5262⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),Z5363,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1364,Z6940,Z1364,Z1364⟩,⟨(R u112 Z2286 112),Z7581,(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3452⟩,⟨⟨(R u65 Z452 65),Z6102,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u96 Z1599 96),Z7085,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2458 48),(R Z7763 u55 55),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3764⟩,⟨⟨(R u75 Z768 75),(R Z6436 u55 55),(R u75 Z768 75),(R u75 Z768 75)⟩,⟨Z1847,Z7199,Z1847,Z1847⟩,(R (R Z2834 u115 115) u117 117),Z4865⟩,⟨⟨(R u85 Z1127 85),(R Z6761 u68 68),(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R (R Z2105 u9 9) u33 33),(R Z7436 u37 37),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,Z3101,Z5122⟩⟩,⟨⟨⟨Z158,Z5658,Z158,Z158⟩,⟨(R u32 Z1426 32),Z6983,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2338,Z7602,Z2338,Z2338⟩,Z3512⟩,⟨⟨(R u75 Z550 75),(R Z6156 u55 55),(R u75 Z550 75),(R u75 Z550 75)⟩,⟨(R u96 Z1645 96),(R Z7106 u61 61),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2483 112),Z7794,(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3859⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),(R Z6569 u37 37),(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1954,(R Z7223 u55 55),Z1954,Z1954⟩,(R u113 Z2930 113),Z4942⟩,⟨⟨Z1192,(R (R Z6817 u61 61) u68 68),Z1192,Z1192⟩,⟨Z2146,(R Z7462 u37 37),Z2146,Z2146⟩,Z3191,Z5158⟩⟩,⟨⟨⟨(R Z296 u69 69),Z5887,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R (R Z1490 u21 21) u61 61),(R Z7018 u55 55),(R (R Z1490 u21 21) u61 61),(R (R Z1490 u21 21) u61 61)⟩,⟨(R u48 Z2361 48),(R Z7628 u55 55),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3618⟩,⟨⟨Z618,Z6222,Z618,Z618⟩,⟨Z1712,Z7135,Z1712,Z1712⟩,⟨Z2645,(R (R Z7839 u55 55) u61 61),Z2645,Z2645⟩,Z3883⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),(R Z6670 u61 61),(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨Z2010,Z7262,Z2010,Z2010⟩,Z2984,Z5019⟩,⟨⟨(R u96 Z1247 96),(R (R (R Z6859 u37 37) u55 55) u68 68),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2188,Z7494,Z2188,Z2188⟩,(R u48 (R u32 Z3284 32) 48),Z5224⟩⟩,⟨⟨⟨Z374,(R (R Z6014 u55 55) u68 68),Z374,Z374⟩,⟨(R u96 Z1547 96),Z7050,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2405 48),(R (R Z7711 u37 37) u61 61),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3703⟩,⟨⟨Z693,(R Z6370 u37 37),Z693,Z693⟩,⟨(R (R Z1786 u33 33) u51 51),Z7155,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,(R Z2678 u115 115),Z4758⟩,⟨⟨Z1037,(R Z6738 u68 68),Z1037,Z1037⟩,⟨(R u48 Z2039 48),Z7398,(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z3044,Z5071⟩,⟨⟨Z1315,(R Z6893 u37 37),Z1315,Z1315⟩,⟨Z2232,(R Z7535 u55 55),Z2232,Z2232⟩,Z3392,Z5266⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z91 1) 3),Z5459,(R u3 (R u1 Z91 1) 3),(R u3 (R u1 Z91 1) 3)⟩,⟨(R u75 Z1389 75),Z6952,(R u75 Z1389 75),(R u75 Z1389 75)⟩,⟨Z2302,(R Z7587 u61 61),Z2302,Z2302⟩,Z3460⟩,⟨⟨Z475,Z6120,Z475,Z475⟩,⟨(R u96 Z1603 96),Z7089,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2467 48),(R Z7770 u37 37),(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3823⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z6502 u37 37),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1858,Z7205,Z1858,Z1858⟩,Z2840,Z4906⟩,⟨⟨(R (R Z1172 u21 21) u55 55),(R Z6787 u68 68),(R (R Z1172 u21 21) u55 55),(R (R Z1172 u21 21) u55 55)⟩,⟨Z2110,(R Z7449 u55 55),Z2110,Z2110⟩,Z3144,Z5138⟩⟩,⟨⟨⟨Z262,Z5733,Z262,Z262⟩,⟨(R u96 Z1440 96),Z6994,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2342,(R Z7606 u37 37),Z2342,Z2342⟩,Z3555⟩,⟨⟨(R u75 (R Z559 u67 67) 75),Z6174,(R u75 (R Z559 u67 67) 75),(R u75 (R Z559 u67 67) 75)⟩,⟨(R u96 Z1650 96),Z7121,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u113 Z2508 113),(R Z7800 u37 37),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3864⟩,⟨⟨Z927,Z6578,Z927,Z927⟩,⟨Z1968,Z7239,Z1968,Z1968⟩,(R u113 Z2937 113),Z4969⟩,⟨⟨(R u32 Z1215 32),(R (R Z6835 u55 55) u68 68),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2167,Z7468,Z2167,Z2167⟩,(R Z3210 u118 118),Z5174⟩⟩,⟨⟨⟨Z308,(R Z5962 u68 68),Z308,Z308⟩,⟨(R u85 Z1507 85),(R Z7032 u55 55),(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨(R u112 Z2376 112),(R Z7693 u55 55),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3633⟩,⟨⟨Z634,Z6298,Z634,Z634⟩,⟨Z1749,Z7139,Z1749,Z1749⟩,Z2665,Z4124⟩,⟨⟨Z992,(R (R Z6700 u55 55) u61 61),Z992,Z992⟩,⟨Z2016,(R (R Z7268 u37 37) u55 55),Z2016,Z2016⟩,Z2990,Z5059⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R Z6863 u68 68),(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2203,Z7499,Z2203,Z2203⟩,(R u112 (R u96 Z3310 96) 112),Z5240⟩⟩,⟨⟨⟨Z403,Z6030,Z403,Z403⟩,⟨(R u96 Z1559 96),Z7071,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2410 48),(R Z7727 u55 55),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3710⟩,⟨⟨Z718,Z6390,Z718,Z718⟩,⟨(R (R Z1815 u67 67) u115 115),(R Z7162 u61 61),(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,(R u54 (R u53 Z2738 53) 54),Z4774⟩,⟨⟨(R Z1041 u68 68),(R (R Z6744 u55 55) u68 68),(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨(R u112 Z2058 112),(R Z7407 u55 55),(R u112 Z2058 112),(R u112 Z2058 112)⟩,(R Z3051 u115 115),Z5083⟩,⟨⟨Z1333,Z6898,Z1333,Z1333⟩,⟨(R u48 Z2249 48),(R Z7540 u37 37),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3399,Z5287⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z5305,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1354,Z6906,Z1354,Z1354⟩,⟨(R u112 Z2269 112),(R Z7548 u55 55),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3420⟩,⟨⟨(R u65 Z440 65),Z6050,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u32 Z1575 32),Z7076,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2431 112),(R Z7737 u55 55),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3756⟩,⟨⟨Z740,Z6414,Z740,Z740⟩,⟨Z1825,Z7189,Z1825,Z1825⟩,(R u54 Z2749 54),Z4828⟩,⟨⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R Z6753 u68 68),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨(R u112 Z2070 112),Z7414,(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z3075,Z5104⟩⟩,⟨⟨⟨(R (R u3 Z113 3) u11 11),Z5537,(R (R u3 Z113 3) u11 11),(R (R u3 Z113 3) u11 11)⟩,⟨Z1401,Z6961,Z1401,Z1401⟩,⟨Z2328,(R Z7593 u55 55),Z2328,Z2328⟩,Z3489⟩,⟨⟨Z500,Z6134,Z500,Z500⟩,⟨(R u32 Z1627 32),Z7096,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2476 112),(R Z7778 u55 55),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3842⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R Z6538 u37 37),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R Z1919 u69 69),Z7212,(R Z1919 u69 69),(R Z1919 u69 69)⟩,(R Z2890 u118 118),Z4915⟩,⟨⟨Z1181,(R (R Z6798 u37 37) u68 68),Z1181,Z1181⟩,⟨Z2131,Z7454,Z2131,Z2131⟩,(R Z3155 u117 117),Z5144⟩⟩,⟨⟨⟨Z285,Z5745,Z285,Z285⟩,⟨(R u96 Z1452 96),Z7006,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2347,Z7612,Z2347,Z2347⟩,Z3589⟩,⟨⟨Z565,Z6194,Z565,Z565⟩,⟨(R u96 Z1655 96),(R Z7127 u61 61),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u113 Z2551 113),(R (R Z7813 u37 37) u55 55),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3875⟩,⟨⟨(R Z933 u81 81),(R Z6606 u37 37),(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R Z1975 u118 118),Z7246,(R Z1975 u118 118),(R Z1975 u118 118)⟩,Z2965,Z5002⟩,⟨⟨(R u96 Z1235 96),(R (R Z6848 u37 37) u68 68),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2180,(R Z7484 u55 55),Z2180,Z2180⟩,Z3252,Z5185⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),(R Z5988 u68 68),(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R u32 Z1520 32),Z7042,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2388 112),Z7702,(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3644⟩,⟨⟨(R Z668 u69 69),Z6326,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1759,(R Z7146 u37 37),Z1759,Z1759⟩,Z2671,Z4536⟩,⟨⟨Z1016,(R (R Z6727 u55 55) u68 68),Z1016,Z1016⟩,⟨Z2022,(R Z7274 u55 55),Z2022,Z2022⟩,Z2999,Z5064⟩,⟨⟨Z1293,(R (R (R Z6880 u55 55) u61 61) u68 68),Z1293,Z1293⟩,⟨(R u75 Z2224 75),Z7520,(R u75 Z2224 75),(R u75 Z2224 75)⟩,Z3335,Z5259⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z5345,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1358,Z6914,Z1358,Z1358⟩,⟨(R u112 Z2280 112),Z7578,(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3437⟩,⟨⟨(R u75 (R u65 Z447 65) 75),Z6078,(R u75 (R u65 Z447 65) 75),(R u75 (R u65 Z447 65) 75)⟩,⟨(R u32 Z1580 32),(R Z7081 u61 61),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2435 112),(R (R Z7744 u37 37) u55 55),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3761⟩,⟨⟨(R u75 Z761 75),Z6422,(R u75 Z761 75),(R u75 Z761 75)⟩,⟨Z1844,(R Z7194 u37 37),Z1844,Z1844⟩,Z2822,Z4859⟩,⟨⟨(R u85 Z1122 85),(R Z6757 u68 68),(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u112 Z2076 112),(R Z7419 u55 55),(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3087,Z5117⟩⟩,⟨⟨⟨(R u3 Z149 3),Z5618,(R u3 Z149 3),(R u3 Z149 3)⟩,⟨Z1408,(R Z6967 u55 55),Z1408,Z1408⟩,⟨Z2334,Z7598,Z2334,Z2334⟩,Z3498⟩,⟨⟨Z510,Z6142,Z510,Z510⟩,⟨(R u32 Z1642 32),Z7100,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2480 112),Z7784,(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3852⟩,⟨⟨(R (R Z905 u17 17) u50 50),(R Z6556 u55 55),(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1924,(R Z7219 u37 37),Z1924,Z1924⟩,(R u113 Z2924 113),Z4927⟩,⟨⟨(R u85 Z1188 85),(R (R Z6810 u37 37) u68 68),(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨Z2136,Z7459,Z2136,Z2136⟩,(R u54 Z3175 54),Z5148⟩⟩,⟨⟨⟨Z293,Z5770,Z293,Z293⟩,⟨Z1463,(R Z7010 u37 37),Z1463,Z1463⟩,⟨(R u48 Z2351 48),(R Z7619 u55 55),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3615⟩,⟨⟨(R u75 Z595 75),Z6210,(R u75 Z595 75),(R u75 Z595 75)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z7131,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2558 113),(R Z7827 u55 55),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3880⟩,⟨⟨(R (R Z958 u17 17) u51 51),(R Z6622 u37 37),(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z2004,Z7258,Z2004,Z2004⟩,Z2978,Z5014⟩,⟨⟨(R u96 Z1242 96),(R (R Z6855 u61 61) u68 68),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2185,Z7491,Z2185,Z2185⟩,(R u48 (R u32 Z3274 32) 48),Z5203⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),(R Z6002 u68 68),(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R u32 Z1532 32),Z7046,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2402 48),(R Z7706 u37 37),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3680⟩,⟨⟨Z676,Z6358,Z676,Z676⟩,⟨Z1763,(R (R Z7151 u37 37) u61 61),Z1763,Z1763⟩,(R Z2675 u115 115),Z4751⟩,⟨⟨Z1024,(R Z6734 u68 68),Z1024,Z1024⟩,⟨Z2027,(R Z7287 u55 55),Z2027,Z2027⟩,Z3032,Z5068⟩,⟨⟨(R Z1305 u81 81),Z6890,(R Z1305 u81 81),(R Z1305 u81 81)⟩,⟨Z2229,(R Z7531 u37 37),Z2229,Z2229⟩,Z3375,Z5263⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z5368,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1373,Z6946,Z1373,Z1373⟩,⟨(R u112 Z2287 112),Z7582,(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3454⟩,⟨⟨Z459,Z6110,Z459,Z459⟩,⟨(R u96 Z1600 96),Z7086,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2461 48),(R (R Z7765 u55 55) u61 61),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3794⟩,⟨⟨Z774,Z6438,Z774,Z774⟩,⟨Z1850,(R Z7201 u61 61),Z1850,Z1850⟩,(R (R Z2835 u115 115) u117 117),Z4866⟩,⟨⟨(R u85 Z1129 85),(R Z6762 u68 68),(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z7440 u55 55),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,Z3103,Z5125⟩⟩,⟨⟨⟨Z159,Z5712,Z159,Z159⟩,⟨(R u32 Z1430 32),(R Z6984 u37 37),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2339,Z7603,Z2339,Z2339⟩,Z3514⟩,⟨⟨(R u75 Z551 75),Z6158,(R u75 Z551 75),(R u75 Z551 75)⟩,⟨(R u96 Z1646 96),Z7118,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2484 112),(R Z7795 u61 61),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3860⟩,⟨⟨Z920,(R Z6570 u37 37),Z920,Z920⟩,⟨Z1955,Z7224,Z1955,Z1955⟩,(R u113 Z2933 113),Z4953⟩,⟨⟨Z1193,(R Z6829 u68 68),Z1193,Z1193⟩,⟨Z2156,(R (R Z7464 u37 37) u55 55),Z2156,Z2156⟩,(R Z3206 u118 118),Z5160⟩⟩,⟨⟨⟨(R Z297 u69 69),(R Z5951 u61 61),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u85 Z1497 85),Z7019,(R u85 Z1497 85),(R u85 Z1497 85)⟩,⟨(R u48 Z2362 48),(R Z7631 u61 61),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3619⟩,⟨⟨Z621,Z6226,Z621,Z621⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R Z7136 u61 61),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨Z2646,Z7840,Z2646,Z2646⟩,Z3884⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),(R Z6690 u55 55),(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨Z2013,(R Z7264 u61 61),Z2013,Z2013⟩,Z2985,Z5020⟩,⟨⟨Z1254,(R (R Z6860 u37 37) u68 68),Z1254,Z1254⟩,⟨Z2189,Z7495,Z2189,Z2189⟩,(R u112 (R u96 Z3300 96) 112),Z5230⟩⟩,⟨⟨⟨Z377,(R (R Z6016 u55 55) u68 68),Z377,Z377⟩,⟨(R u96 Z1548 96),Z7051,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2407 48),(R Z7714 u55 55),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3704⟩,⟨⟨Z695,Z6374,Z695,Z695⟩,⟨Z1796,(R Z7157 u61 61),Z1796,Z1796⟩,(R Z2679 u115 115),Z4761⟩,⟨⟨(R Z1038 u68 68),(R Z6739 u68 68),(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨(R u48 Z2041 48),Z7402,(R u48 Z2041 48),(R u48 Z2041 48)⟩,(R Z3046 u115 115),Z5072⟩,⟨⟨Z1316,Z6894,Z1316,Z1316⟩,⟨(R u75 Z2235 75),Z7536,(R u75 Z2235 75),(R u75 Z2235 75)⟩,Z3394,Z5267⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z92 1) 3),Z5464,(R u3 (R u1 Z92 1) 3),(R u3 (R u1 Z92 1) 3)⟩,⟨(R u75 Z1394 75),Z6953,(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨Z2308,Z7588,Z2308,Z2308⟩,Z3462⟩,⟨⟨Z478,Z6126,Z478,Z478⟩,⟨(R u96 Z1604 96),(R Z7091 u55 55),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2471 48),(R (R Z7772 u37 37) u55 55),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3829⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z6506,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1865,Z7206,Z1865,Z1865⟩,(R Z2865 u55 55),Z4908⟩,⟨⟨(R Z1173 u55 55),(R (R Z6789 u55 55) u68 68),(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨Z2113,Z7450,Z2113,Z2113⟩,Z3147,Z5140⟩⟩,⟨⟨⟨Z263,Z5735,Z263,Z263⟩,⟨(R u96 Z1444 96),(R Z7001 u37 37),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2343,(R (R Z7608 u37 37) u55 55),Z2343,Z2343⟩,Z3559⟩,⟨⟨(R u75 (R Z560 u67 67) 75),Z6178,(R u75 (R Z560 u67 67) 75),(R u75 (R Z560 u67 67) 75)⟩,⟨(R u96 Z1651 96),Z7122,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u113 Z2509 113),(R (R Z7802 u37 37) u61 61),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3866⟩,⟨⟨Z928,(R Z6588 u55 55),Z928,Z928⟩,⟨(R Z1971 u118 118),(R Z7240 u37 37),(R Z1971 u118 118),(R Z1971 u118 118)⟩,(R u113 Z2939 113),Z4981⟩,⟨⟨(R u32 Z1218 32),(R Z6836 u68 68),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2169,(R Z7470 u55 55),Z2169,Z2169⟩,(R (R Z3233 u55 55) u61 61),Z5176⟩⟩,⟨⟨⟨Z309,(R Z5970 u68 68),Z309,Z309⟩,⟨(R u85 Z1509 85),(R (R Z7033 u55 55) u61 61),(R u85 Z1509 85),(R u85 Z1509 85)⟩,⟨(R u112 Z2377 112),(R Z7697 u37 37),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3635⟩,⟨⟨Z651,Z6310,Z651,Z651⟩,⟨Z1750,(R Z7141 u55 55),Z1750,Z1750⟩,Z2666,Z4148⟩,⟨⟨Z993,Z6702,Z993,Z993⟩,⟨Z2017,(R Z7269 u37 37),Z2017,Z2017⟩,Z2991,Z5060⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R Z6865 u55 55) u68 68),(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R Z2214 u11 11),(R Z7500 u61 61),(R Z2214 u11 11),(R Z2214 u11 11)⟩,Z3318,Z5242⟩⟩,⟨⟨⟨(R Z404 u68 68),Z6034,(R Z404 u68 68),(R Z404 u68 68)⟩,⟨(R u96 Z1560 96),Z7072,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2411 48),(R (R Z7729 u55 55) u61 61),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3716⟩,⟨⟨Z720,Z6394,Z720,Z720⟩,⟨(R (R Z1817 u67 67) u115 115),(R Z7167 u55 55),(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,(R u54 (R u53 Z2742 53) 54),Z4779⟩,⟨⟨(R u85 Z1070 85),(R Z6745 u68 68),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u112 Z2061 112),Z7408,(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3052,Z5089⟩,⟨⟨Z1335,Z6899,Z1335,Z1335⟩,⟨(R u48 Z2254 48),(R (R Z7542 u37 37) u55 55),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3412,Z5293⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),Z5306,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1355,Z6907,Z1355,Z1355⟩,⟨(R u112 Z2273 112),(R Z7562 u55 55),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3433⟩,⟨⟨(R u65 Z441 65),Z6058,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u32 Z1576 32),(R Z7078 u55 55),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2432 112),Z7738,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3758⟩,⟨⟨(R Z747 u11 11),Z6416,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨Z1828,Z7191,Z1828,Z1828⟩,(R u54 Z2750 54),Z4831⟩,⟨⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R Z6754 u68 68),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨(R u112 Z2071 112),(R Z7415 u37 37),(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3077,Z5105⟩⟩,⟨⟨⟨(R u3 Z146 3),Z5591,(R u3 Z146 3),(R u3 Z146 3)⟩,⟨(R u75 Z1402 75),Z6962,(R u75 Z1402 75),(R u75 Z1402 75)⟩,⟨Z2329,Z7594,Z2329,Z2329⟩,Z3493⟩,⟨⟨Z506,Z6136,Z506,Z506⟩,⟨(R u32 Z1628 32),Z7097,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2477 112),Z7779,(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3847⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z6542,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R Z1920 u69 69) u117 117),Z7216,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,Z2891,Z4916⟩,⟨⟨(R u85 Z1185 85),(R Z6799 u68 68),(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨Z2133,Z7455,Z2133,Z2133⟩,(R Z3156 u117 117),Z5145⟩⟩,⟨⟨⟨Z288,Z5746,Z288,Z288⟩,⟨(R u96 Z1456 96),Z7007,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2348,(R Z7614 u55 55),Z2348,Z2348⟩,Z3595⟩,⟨⟨(R Z588 u11 11),Z6198,(R Z588 u11 11),(R Z588 u11 11)⟩,⟨(R u96 Z1656 96),Z7128,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u113 Z2552 113),(R (R (R Z7814 u37 37) u55 55) u61 61),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3877⟩,⟨⟨(R Z934 u81 81),(R (R Z6614 u37 37) u55 55),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R Z1976 u118 118),Z7248,(R Z1976 u118 118),(R Z1976 u118 118)⟩,(R (R Z2970 u50 50) u57 57),Z5007⟩,⟨⟨(R u96 Z1236 96),(R Z6849 u68 68),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2182,(R (R Z7485 u55 55) u61 61),Z2182,Z2182⟩,Z3260,Z5186⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),(R Z5990 u68 68),(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨(R u32 Z1522 32),Z7043,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2389 112),Z7703,(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3647⟩,⟨⟨(R Z669 u69 69),(R Z6334 u55 55),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1760,(R (R Z7148 u37 37) u55 55),Z1760,Z1760⟩,Z2672,Z4733⟩,⟨⟨Z1017,(R Z6728 u68 68),Z1017,Z1017⟩,⟨Z2024,Z7275,Z2024,Z2024⟩,Z3009,Z5065⟩,⟨⟨(R Z1301 u81 81),Z6884,(R Z1301 u81 81),(R Z1301 u81 81)⟩,⟨(R u75 Z2225 75),Z7522,(R u75 Z2225 75),(R u75 Z2225 75)⟩,Z3337,Z5260⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z5349,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1359,Z6933,Z1359,Z1359⟩,⟨(R u112 Z2281 112),Z7579,(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3439⟩,⟨⟨(R u65 Z449 65),Z6090,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u32 Z1581 32),Z7082,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2436 112),(R (R Z7747 u37 37) u61 61),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3762⟩,⟨⟨(R u75 Z762 75),Z6424,(R u75 Z762 75),(R u75 Z762 75)⟩,⟨Z1845,Z7196,Z1845,Z1845⟩,Z2823,Z4861⟩,⟨⟨(R u85 Z1124 85),(R Z6758 u68 68),(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z2083,Z7421,Z2083,Z2083⟩,Z3093,Z5118⟩⟩,⟨⟨⟨(R u3 Z150 3),Z5634,(R u3 Z150 3),(R u3 Z150 3)⟩,⟨(R u32 Z1419 32),Z6968,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2335,Z7599,Z2335,Z2335⟩,Z3500⟩,⟨⟨Z511,Z6144,Z511,Z511⟩,⟨(R u96 Z1643 96),(R Z7103 u55 55),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2481 112),(R Z7791 u55 55),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3854⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z6558,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u54 Z1943 54),Z7220,(R u54 Z1943 54),(R u54 Z1943 54)⟩,(R u113 Z2927 113),Z4932⟩,⟨⟨(R u85 Z1189 85),(R Z6811 u68 68),(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨Z2144,(R Z7460 u61 61),Z2144,Z2144⟩,(R u54 Z3176 54),Z5150⟩⟩,⟨⟨⟨(R Z294 u69 69),Z5772,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1466,(R Z7013 u37 37),Z1466,Z1466⟩,⟨(R u48 Z2352 48),Z7620,(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3616⟩,⟨⟨(R u75 Z601 75),(R Z6218 u55 55),(R u75 Z601 75),(R u75 Z601 75)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z7133 u55 55),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2574 u118 118),(R (R Z7829 u55 55) u61 61),(R Z2574 u118 118),(R Z2574 u118 118)⟩,Z3881⟩,⟨⟨Z967,(R Z6638 u55 55),Z967,Z967⟩,⟨Z2006,Z7259,Z2006,Z2006⟩,Z2979,Z5016⟩,⟨⟨(R u96 Z1244 96),(R (R Z6856 u37 37) u68 68),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2186,Z7492,Z2186,Z2186⟩,(R u48 (R u32 Z3280 32) 48),Z5211⟩⟩,⟨⟨⟨Z354,(R Z6004 u68 68),Z354,Z354⟩,⟨(R u32 Z1535 32),Z7047,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2403 48),(R (R Z7708 u37 37) u55 55),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3688⟩,⟨⟨Z678,Z6362,Z678,Z678⟩,⟨Z1765,Z7152,Z1765,Z1765⟩,(R Z2676 u115 115),Z4755⟩,⟨⟨Z1028,(R Z6735 u68 68),Z1028,Z1028⟩,⟨Z2028,(R Z7288 u55 55),Z2028,Z2028⟩,Z3035,Z5069⟩,⟨⟨(R Z1306 u81 81),Z6891,(R Z1306 u81 81),(R Z1306 u81 81)⟩,⟨(R u75 Z2230 75),Z7532,(R u75 Z2230 75),(R u75 Z2230 75)⟩,Z3378,Z5264⟩⟩⟩,⟨⟨⟨⟨(R Z87 u68 68),Z5373,(R Z87 u68 68),(R Z87 u68 68)⟩,⟨Z1375,Z6950,Z1375,Z1375⟩,⟨Z2292,(R Z7584 u55 55),Z2292,Z2292⟩,Z3455⟩,⟨⟨Z471,Z6114,Z471,Z471⟩,⟨(R u96 Z1601 96),(R Z7087 u37 37),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2465 48),(R Z7768 u61 61),(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3799⟩,⟨⟨Z777,(R Z6446 u61 61),Z777,Z777⟩,⟨Z1852,Z7202,Z1852,Z1852⟩,(R (R Z2836 u115 115) u117 117),Z4867⟩,⟨⟨(R Z1147 u118 118),(R Z6782 u68 68),(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z7442,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,Z3104,Z5127⟩⟩,⟨⟨⟨Z247,Z5720,Z247,Z247⟩,⟨(R u32 Z1431 32),(R Z6988 u55 55),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2340,(R Z7604 u61 61),Z2340,Z2340⟩,Z3536⟩,⟨⟨(R u75 Z554 75),Z6162,(R u75 Z554 75),(R u75 Z554 75)⟩,⟨(R u96 Z1648 96),Z7119,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2485 112),(R Z7797 u37 37),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3861⟩,⟨⟨Z921,(R Z6571 u37 37),Z921,Z921⟩,⟨Z1957,Z7225,Z1957,Z1957⟩,(R u113 Z2934 113),Z4956⟩,⟨⟨Z1199,(R Z6830 u68 68),Z1199,Z1199⟩,⟨Z2159,(R Z7465 u37 37),Z2159,Z2159⟩,Z3207,Z5167⟩⟩,⟨⟨⟨(R Z298 u69 69),(R Z5954 u68 68),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u85 Z1501 85),(R Z7023 u55 55),(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨(R u48 Z2364 48),Z7688,(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3620⟩,⟨⟨Z622,(R Z6230 u61 61),Z622,Z622⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R Z7137 u37 37),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z7849 u55 55),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3885⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),(R Z6692 u55 55),(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨Z2014,(R Z7265 u37 37),Z2014,Z2014⟩,Z2988,Z5057⟩,⟨⟨Z1255,(R (R Z6861 u37 37) u68 68),Z1255,Z1255⟩,⟨Z2191,(R Z7497 u55 55),Z2191,Z2191⟩,(R u112 (R u96 Z3306 96) 112),Z5236⟩⟩,⟨⟨⟨Z378,(R Z6018 u68 68),Z378,Z378⟩,⟨(R u96 Z1549 96),(R Z7052 u61 61),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2408 48),Z7715,(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3706⟩,⟨⟨Z697,(R Z6386 u55 55),Z697,Z697⟩,⟨(R Z1812 u115 115),(R Z7159 u55 55),(R Z1812 u115 115),(R Z1812 u115 115)⟩,(R u54 (R u53 Z2736 53) 54),Z4763⟩,⟨⟨(R Z1039 u68 68),(R (R Z6740 u37 37) u68 68),(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨(R u48 Z2048 48),(R Z7403 u37 37),(R u48 Z2048 48),(R u48 Z2048 48)⟩,(R Z3047 u115 115),Z5077⟩,⟨⟨Z1317,Z6895,Z1317,Z1317⟩,⟨Z2236,(R Z7538 u61 61),Z2236,Z2236⟩,Z3395,Z5272⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z100 1) 3),Z5466,(R u3 (R u1 Z100 1) 3),(R u3 (R u1 Z100 1) 3)⟩,⟨Z1395,(R Z6955 u55 55),Z1395,Z1395⟩,⟨(R (R Z2319 u37 37) u61 61),(R Z7589 u37 37),(R (R Z2319 u37 37) u61 61),(R (R Z2319 u37 37) u61 61)⟩,Z3463⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z6128,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨(R u96 Z1605 96),Z7092,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2472 112),(R Z7773 u37 37),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3830⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z6518 u55 55),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R Z1869 u68 68),(R Z7207 u37 37),(R Z1869 u68 68),(R Z1869 u68 68)⟩,Z2872,Z4910⟩,⟨⟨(R u85 Z1175 85),(R (R Z6792 u61 61) u68 68),(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z2116,Z7451,Z2116,Z2116⟩,Z3150,Z5141⟩⟩,⟨⟨⟨Z267,Z5736,Z267,Z267⟩,⟨(R u96 Z1445 96),Z7002,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2344,(R Z7609 u37 37),Z2344,Z2344⟩,Z3560⟩,⟨⟨(R u75 (R Z562 u67 67) 75),Z6182,(R u75 (R Z562 u67 67) 75),(R u75 (R Z562 u67 67) 75)⟩,⟨(R u96 Z1652 96),(R Z7124 u55 55),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u113 Z2518 113),(R (R Z7804 u37 37) u55 55),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3868⟩,⟨⟨(R Z930 u81 81),Z6590,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1972,Z7241,Z1972,Z1972⟩,Z2946,Z4984⟩,⟨⟨(R u32 Z1221 32),(R Z6839 u68 68),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2170,(R Z7475 u55 55),Z2170,Z2170⟩,(R Z3234 u61 61),Z5178⟩⟩,⟨⟨⟨Z310,(R Z5974 u68 68),Z310,Z310⟩,⟨(R u85 Z1510 85),Z7038,(R u85 Z1510 85),(R u85 Z1510 85)⟩,⟨(R u112 Z2378 112),Z7698,(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3637⟩,⟨⟨Z660,Z6314,Z660,Z660⟩,⟨Z1752,Z7142,Z1752,Z1752⟩,Z2667,Z4172⟩,⟨⟨Z1005,(R Z6721 u68 68),Z1005,Z1005⟩,⟨Z2019,(R Z7270 u37 37),Z2019,Z2019⟩,Z2994,Z5061⟩,⟨⟨Z1281,(R Z6866 u68 68),Z1281,Z1281⟩,⟨Z2217,Z7513,Z2217,Z2217⟩,Z3326,Z5247⟩⟩,⟨⟨⟨(R Z405 u68 68),Z6042,(R Z405 u68 68),(R Z405 u68 68)⟩,⟨(R u96 Z1561 96),Z7073,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2428 112),Z7730,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3733⟩,⟨⟨Z723,Z6406,Z723,Z723⟩,⟨Z1818,(R (R Z7169 u55 55) u61 61),Z1818,Z1818⟩,(R u54 (R u53 Z2743 53) 54),Z4786⟩,⟨⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),(R (R Z6747 u61 61) u68 68),(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨(R u112 Z2064 112),Z7409,(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3054,Z5092⟩,⟨⟨Z1338,Z6902,Z1338,Z1338⟩,⟨(R u48 Z2255 48),(R Z7543 u37 37),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3415,Z5298⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81),Z5342,(R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81),(R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81)⟩,⟨Z1356,(R Z6909 u37 37),Z1356,Z1356⟩,⟨(R u112 Z2274 112),Z7564,(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3434⟩,⟨⟨(R u75 (R u65 Z443 65) 75),Z6066,(R u75 (R u65 Z443 65) 75),(R u75 (R u65 Z443 65) 75)⟩,⟨(R u32 Z1578 32),Z7079,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2433 112),(R Z7740 u61 61),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3759⟩,⟨⟨Z748,(R Z6418 u37 37),Z748,Z748⟩,⟨Z1834,Z7192,Z1834,Z1834⟩,(R u54 Z2754 54),Z4849⟩,⟨⟨Z1095,(R Z6755 u68 68),Z1095,Z1095⟩,⟨(R u112 Z2073 112),Z7416,(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3078,Z5110⟩⟩,⟨⟨⟨(R u3 Z147 3),Z5603,(R u3 Z147 3),(R u3 Z147 3)⟩,⟨(R u75 Z1403 75),(R Z6963 u37 37),(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨Z2332,(R Z7596 u61 61),Z2332,Z2332⟩,Z3495⟩,⟨⟨Z507,(R Z6138 u37 37),Z507,Z507⟩,⟨(R u32 Z1629 32),Z7098,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2478 112),Z7780,(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3848⟩,⟨⟨Z883,Z6546,Z883,Z883⟩,⟨(R (R Z1922 u69 69) u117 117),Z7217,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,(R Z2892 u118 118),Z4924⟩,⟨⟨(R u85 Z1186 85),(R (R Z6802 u55 55) u68 68),(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨Z2134,(R Z7457 u55 55),Z2134,Z2134⟩,(R Z3157 u117 117),Z5146⟩⟩,⟨⟨⟨Z289,Z5757,Z289,Z289⟩,⟨(R u96 Z1457 96),(R Z7008 u61 61),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2349 48),Z7615,(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3613⟩,⟨⟨(R Z590 u11 11),(R Z6202 u37 37),(R Z590 u11 11),(R Z590 u11 11)⟩,⟨(R u96 Z1658 96),(R Z7129 u37 37),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u113 Z2556 113),(R Z7815 u37 37),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3878⟩,⟨⟨Z936,(R (R Z6616 u37 37) u55 55),Z936,Z936⟩,⟨Z1977,(R Z7253 u55 55),Z1977,Z1977⟩,(R (R Z2971 u50 50) u57 57),Z5012⟩,⟨⟨(R u96 Z1238 96),(R (R Z6852 u55 55) u68 68),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2183,(R Z7487 u61 61),Z2183,Z2183⟩,Z3261,Z5197⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),(R Z5994 u68 68),(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R u32 Z1523 32),Z7044,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2390 112),(R Z7704 u61 61),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3654⟩,⟨⟨(R Z670 u69 69),Z6338,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1761,(R Z7149 u37 37),Z1761,Z1761⟩,Z2673,Z4735⟩,⟨⟨Z1019,(R Z6731 u68 68),Z1019,Z1019⟩,⟨Z2025,(R Z7279 u55 55),Z2025,Z2025⟩,(R (R Z3023 u51 51) u57 57),Z5066⟩,⟨⟨(R Z1302 u81 81),Z6887,(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨Z2226,Z7525,Z2226,Z2226⟩,Z3339,Z5261⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),Z5350,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1360,Z6936,Z1360,Z1360⟩,⟨(R u112 Z2285 112),(R Z7580 u37 37),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3451⟩,⟨⟨(R u65 Z450 65),Z6094,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u32 Z1582 32),Z7084,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2457 48),(R Z7750 u55 55),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3763⟩,⟨⟨(R u75 Z767 75),(R Z6434 u55 55),(R u75 Z767 75),(R u75 Z767 75)⟩,⟨Z1846,(R Z7198 u55 55),Z1846,Z1846⟩,Z2833,Z4863⟩,⟨⟨(R u85 Z1126 85),(R (R Z6760 u55 55) u68 68),(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z2084,Z7435,Z2084,Z2084⟩,Z3099,Z5120⟩⟩,⟨⟨⟨(R u3 Z151 3),Z5636,(R u3 Z151 3),(R u3 Z151 3)⟩,⟨(R u32 Z1425 32),(R Z6970 u61 61),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2336,(R Z7601 u55 55),Z2336,Z2336⟩,Z3510⟩,⟨⟨(R u75 Z541 75),(R Z6154 u55 55),(R u75 Z541 75),(R u75 Z541 75)⟩,⟨(R u96 Z1644 96),Z7104,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2482 112),(R (R Z7793 u55 55) u61 61),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3858⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),(R Z6566 u61 61),(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1951,Z7221,Z1951,Z1951⟩,(R u113 Z2928 113),Z4939⟩,⟨⟨(R u85 Z1190 85),(R (R Z6814 u55 55) u68 68),(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨Z2145,(R Z7461 u37 37),Z2145,Z2145⟩,(R Z3181 u61 61),Z5152⟩⟩,⟨⟨⟨(R Z295 u69 69),Z5883,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R (R Z1488 u21 21) u61 61),(R Z7014 u37 37),(R (R Z1488 u21 21) u61 61),(R (R Z1488 u21 21) u61 61)⟩,⟨(R u48 Z2360 48),(R Z7627 u55 55),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3617⟩,⟨⟨(R Z617 u68 68),(R Z6220 u55 55),(R Z617 u68 68),(R Z617 u68 68)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z7134,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2628,(R Z7837 u55 55),Z2628,Z2628⟩,Z3882⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z6642,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨Z2009,(R Z7261 u55 55),Z2009,Z2009⟩,Z2983,Z5017⟩,⟨⟨(R u96 Z1245 96),(R (R Z6857 u37 37) u68 68),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2187,(R Z7493 u37 37),Z2187,Z2187⟩,(R u48 (R u32 Z3283 32) 48),Z5217⟩⟩,⟨⟨⟨Z365,(R Z6006 u68 68),Z365,Z365⟩,⟨(R u96 Z1546 96),(R Z7049 u55 55),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2404 48),(R Z7709 u37 37),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3697⟩,⟨⟨Z688,Z6366,Z688,Z688⟩,⟨(R u3 Z1774 3),(R Z7154 u55 55),(R u3 Z1774 3),(R u3 Z1774 3)⟩,(R Z2677 u115 115),Z4757⟩,⟨⟨(R Z1036 u68 68),(R Z6737 u68 68),(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨Z2029,(R (R Z7289 u55 55) u61 61),Z2029,Z2029⟩,Z3037,Z5070⟩,⟨⟨Z1307,Z6892,Z1307,Z1307⟩,⟨(R u75 Z2231 75),Z7533,(R u75 Z2231 75),(R u75 Z2231 75)⟩,Z3380,Z5265⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z89 1) 3),Z5436,(R u3 (R u1 Z89 1) 3),(R u3 (R u1 Z89 1) 3)⟩,⟨Z1388,(R Z6951 u37 37),Z1388,Z1388⟩,⟨Z2295,Z7585,Z2295,Z2295⟩,Z3456⟩,⟨⟨Z472,Z6118,Z472,Z472⟩,⟨(R u96 Z1602 96),Z7088,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2466 48),(R Z7769 u37 37),(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3800⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z6498,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1856,Z7204,Z1856,Z1856⟩,(R (R Z2839 u115 115) u117 117),Z4904⟩,⟨⟨Z1148,(R Z6784 u68 68),Z1148,Z1148⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z7447,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,Z3141,Z5133⟩⟩,⟨⟨⟨Z261,Z5727,Z261,Z261⟩,⟨(R u32 Z1432 32),Z6992,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2341,(R Z7605 u37 37),Z2341,Z2341⟩,Z3553⟩,⟨⟨(R u75 Z557 75),(R Z6166 u61 61),(R u75 Z557 75),(R u75 Z557 75)⟩,⟨(R u96 Z1649 96),(R Z7120 u37 37),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2487 112),(R (R Z7799 u37 37) u55 55),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3863⟩,⟨⟨Z922,(R Z6572 u37 37),Z922,Z922⟩,⟨Z1959,(R Z7226 u61 61),Z1959,Z1959⟩,(R u113 Z2936 113),Z4959⟩,⟨⟨(R u32 Z1209 32),(R (R Z6831 u37 37) u68 68),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2164,(R Z7466 u37 37),Z2164,Z2164⟩,(R Z3208 u118 118),Z5173⟩⟩,⟨⟨⟨(R u3 Z305 3),(R Z5958 u68 68),(R u3 Z305 3),(R u3 Z305 3)⟩,⟨(R u85 Z1503 85),Z7024,(R u85 Z1503 85),(R u85 Z1503 85)⟩,⟨(R u112 Z2375 112),(R Z7689 u37 37),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3632⟩,⟨⟨Z628,Z6294,Z628,Z628⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z7138,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,(R (R Z2652 u50 50) u51 51),Z3886⟩,⟨⟨Z989,(R (R Z6698 u55 55) u61 61),Z989,Z989⟩,⟨Z2015,(R Z7266 u37 37),Z2015,Z2015⟩,Z2989,Z5058⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z6862 u37 37) u61 61) u68 68),(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2200,Z7498,Z2200,Z2200⟩,(R u112 (R u96 Z3309 96) 112),Z5237⟩⟩,⟨⟨⟨Z379,(R (R Z6026 u61 61) u68 68),Z379,Z379⟩,⟨(R u96 Z1556 96),Z7068,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2409 48),(R Z7719 u55 55),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3708⟩,⟨⟨Z715,(R Z6388 u55 55),Z715,Z715⟩,⟨(R (R Z1814 u67 67) u115 115),Z7160,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,(R u54 (R u53 Z2737 53) 54),Z4773⟩,⟨⟨(R Z1040 u68 68),(R Z6741 u68 68),(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨(R u48 Z2050 48),Z7404,(R u48 Z2050 48),(R u48 Z2050 48)⟩,(R Z3049 u115 115),Z5078⟩,⟨⟨Z1327,(R Z6897 u55 55),Z1327,Z1327⟩,⟨(R u48 Z2247 48),(R Z7539 u37 37),(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3397,Z5280⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z101 1) 3),Z5490,(R u3 (R u1 Z101 1) 3),(R u3 (R u1 Z101 1) 3)⟩,⟨(R u75 Z1396 75),(R Z6958 u61 61),(R u75 Z1396 75),(R u75 Z1396 75)⟩,⟨Z2326,Z7590,Z2326,Z2326⟩,Z3465⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z6130,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u96 Z1606 96),Z7093,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2473 112),(R (R Z7775 u37 37) u61 61),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3831⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R Z6520 u55 55),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R Z1870 u68 68),Z7208,(R Z1870 u68 68),(R Z1870 u68 68)⟩,(R Z2887 u118 118),Z4911⟩,⟨⟨(R u85 Z1177 85),(R Z6793 u68 68),(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨Z2121,(R Z7452 u61 61),Z2121,Z2121⟩,(R Z3152 u117 117),Z5142⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z5743,(R (R Z269 u2 2) u5 5),(R (R Z269 u2 2) u5 5)⟩,⟨(R u96 Z1446 96),Z7003,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2345,(R Z7610 u37 37),Z2345,Z2345⟩,Z3561⟩,⟨⟨(R u75 (R Z563 u67 67) 75),Z6184,(R u75 (R Z563 u67 67) 75),(R u75 (R Z563 u67 67) 75)⟩,⟨(R u96 Z1653 96),Z7125,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R (R (R u113 (R Z2521 u81 81) 113) u115 115) u117 117),(R Z7805 u37 37),(R (R (R u113 (R Z2521 u81 81) 113) u115 115) u117 117),(R (R (R u113 (R Z2521 u81 81) 113) u115 115) u117 117)⟩,Z3873⟩,⟨⟨(R Z931 u81 81),(R Z6598 u61 61),(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R Z1973 u118 118),(R Z7244 u55 55),(R Z1973 u118 118),(R Z1973 u118 118)⟩,Z2958,Z4986⟩,⟨⟨(R u96 Z1229 96),(R (R Z6840 u37 37) u68 68),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2171,Z7477,Z2171,Z2171⟩,(R (R Z3235 u55 55) u61 61),Z5183⟩⟩,⟨⟨⟨Z336,(R Z5978 u68 68),Z336,Z336⟩,⟨(R u85 Z1512 85),Z7039,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨(R u112 Z2385 112),Z7699,(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3639⟩,⟨⟨(R Z665 u69 69),(R Z6318 u37 37),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1755,(R Z7144 u61 61),Z1755,Z1755⟩,Z2669,Z4212⟩,⟨⟨Z1010,(R Z6722 u68 68),Z1010,Z1010⟩,⟨Z2020,(R (R Z7271 u37 37) u61 61),Z2020,Z2020⟩,Z2996,Z5062⟩,⟨⟨Z1286,(R (R Z6870 u55 55) u68 68),Z1286,Z1286⟩,⟨(R u75 Z2219 75),(R Z7514 u37 37),(R u75 Z2219 75),(R u75 Z2219 75)⟩,Z3328,Z5253⟩⟩,⟨⟨⟨(R u75 (R u65 Z434 65) 75),Z6046,(R u75 (R u65 Z434 65) 75),(R u75 (R u65 Z434 65) 75)⟩,⟨(R u32 Z1573 32),(R Z7074 u37 37),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2429 112),(R Z7733 u37 37),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3735⟩,⟨⟨Z738,Z6408,Z738,Z738⟩,⟨Z1821,Z7170,Z1821,Z1821⟩,(R u54 (R u53 Z2744 53) 54),Z4789⟩,⟨⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),(R Z6749 u68 68),(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,⟨(R u112 Z2065 112),Z7412,(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z3055,Z5095⟩,⟨⟨Z1342,Z6903,Z1342,Z1342⟩,⟨(R u48 Z2260 48),(R Z7544 u37 37),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3417,Z5303⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21865 ok21865)
