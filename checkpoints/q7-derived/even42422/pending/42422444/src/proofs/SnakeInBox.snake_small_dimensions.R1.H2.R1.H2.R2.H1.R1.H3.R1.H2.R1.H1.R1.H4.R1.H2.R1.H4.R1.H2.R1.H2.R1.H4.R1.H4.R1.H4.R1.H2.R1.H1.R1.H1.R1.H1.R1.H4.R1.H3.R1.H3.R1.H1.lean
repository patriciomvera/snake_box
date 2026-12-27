import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1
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
private def s27032 : Store4 := (node (node (node (node (node (node (lf 1138823) (lf 9150512904345811009594) (lf 1138823) (lf 1138823)) (node (lf 102266662445202) (lf 91268860657676) (lf 102266662445202) (lf 102266662445202)) (lf 64327403610133) (lf 2105593)) (node (node (lf 113811198713999) (lf 9372026973210245202010) (lf 113811198713999) (lf 113811198713999)) (node (lf 138001528610987) (lf 16509747220) (lf 138001528610987) (lf 138001528610987)) (lf 138003542139083) (lf 3391869)) (node (node (lf 1286173) (lf 10805788698) (lf 1286173) (lf 1286173)) (node (lf 14228750536) (lf 93469628776486) (lf 14228750536) (lf 14228750536)) (lf 2105553) (lf 8855364983772758523934)) (node (node (lf 103915460059277) (lf 1157562554328760358) (lf 103915460059277) (lf 103915460059277)) (node (lf 61028197556239) (lf 16778215540) (lf 61028197556239) (lf 61028197556239)) (lf 139654621749462) (lf 8855364991469339918380))) (node (node (node (lf 13490135175) (lf 8043708267617806041160) (lf 13490135175) (lf 13490135175)) (node (lf 65424633258023) (lf 7748398199865981878284) (lf 65424633258023) (lf 65424633258023)) (lf 135804250415315) (lf 3375385)) (node (node (lf 114908697059469) (lf 10805673996) (lf 114908697059469) (lf 114908697059469)) (node (lf 12685107381) (lf 13288128534) (lf 12685107381) (lf 12685107381)) (lf 9224371956382669815962) (lf 8855401004873196158992)) (node (node (lf 855771900802187406) (lf 1157562553523453978) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 57730333745223) (lf 11409391658) (lf 57730333745223) (lf 57730333745223)) (lf 68177238007852) (lf 7896026211044618059816)) (node (node (lf 91277957943850287122169870) (lf 1157560356110778418) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 122609439694991) (lf 7453376416366379712562) (lf 122609439694991) (lf 122609439694991)) (lf 140754200232120) (lf 8855364992568851546158))) (node (node (node (lf 11476885643) (lf 9298239989218691383372) (lf 11476885643) (lf 11476885643)) (node (lf 1107989974220161190) (lf 93468018163726) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 8120901717) (lf 3440961)) (node (node (lf 47830836387863) (lf 1157533965415399438) (lf 47830836387863) (lf 47830836387863)) (node (lf 8523341855) (lf 91269800181786) (lf 8523341855) (lf 8523341855)) (lf 16980353229) (lf 6862999529118679597084)) (node (node (lf 3624206375) (lf 13557309514) (lf 3624206375) (lf 3624206375)) (node (lf 120410416455883) (lf 13288407110) (lf 120410416455883) (lf 120410416455883)) (lf 131957436039342) (lf 8855364989270316662824)) (node (node (lf 8781505959783715651726) (lf 141301337882706) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 7583965261) (lf 2072701) (lf 9298239976024551850036))) (node (node (node (lf 918820095555379338) (lf 9372062995410194464846) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 33539064422427) (lf 9224317870850037137422) (lf 33539064422427) (lf 33539064422427)) (lf 51133398278219) (lf 3408225)) (node (node (lf 50031738740763) (lf 270358) (lf 50031738740763) (lf 50031738740763)) (node (lf 2105535) (lf 801725403315453978) (lf 2105535) (lf 2105535)) (lf 17114587343) (lf 8043564129339985739806)) (node (node (lf 3087368235) (lf 1056884) (lf 3087368235) (lf 3087368235)) (node (lf 114912724082829) (lf 14093811794) (lf 114912724082829) (lf 114912724082829)) (lf 66528305913909) (lf 9371729710346070769708)) (node (node (lf 11879686289) (lf 1157560360137310318) (lf 11879686289) (lf 11879686289)) (lf 6040485971) (lf 140204578889967) (lf 8043744286519220420662)))) (node (node (node (node (lf 172045) (lf 9150548933142830039098) (lf 172045) (lf 172045)) (node (lf 64325524299827) (lf 111060070252556) (lf 64325524299827) (lf 64325524299827)) (lf 14832804051) (lf 3449251)) (node (node (lf 113811198697607) (lf 9298276037806919712880) (lf 113811198697607) (lf 113811198697607)) (node (lf 138001260044443) (lf 801734195516096532) (lf 138001260044443) (lf 138001260044443)) (lf 122610245066907) (lf 3383707)) (node (node (lf 85837127663781805736230924) (lf 1157518573057687578) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 5771952199) (lf 115459861659686) (lf 5771952199) (lf 5771952199)) (lf 66528037642281) (lf 9298122870339612098590)) (node (node (lf 846773498580123788) (lf 141298653528106) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 100949364644900102929465358) (lf 765703203903062054) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 139654554370230) (lf 9372026947921477763116))) (node (node (node (lf 92369178460294) (lf 9371873840927309676616) (lf 92369178460294) (lf 92369178460294)) (node (lf 101717107957927) (lf 9076563773175485513740) (lf 101717107957927) (lf 101717107957927)) (lf 135804116164807) (lf 3522841)) (node (node (lf 12013756563) (lf 141296640294924) (lf 12013756563) (lf 12013756563)) (node (lf 12685058221) (lf 884758) (lf 12685058221) (lf 12685058221)) (lf 6241820749) (lf 9371765728147973521432)) (node (node (lf 999903581619609742) (lf 17248337958) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 14027399367) (lf 137450362978346) (lf 14027399367) (lf 14027399367)) (lf 69826572574799) (lf 7379535391378320605224)) (node (node (lf 131403519221927) (lf 141300532576326) (lf 131403519221927) (lf 131403519221927)) (node (lf 131405532684431) (lf 1071972167417921618) (lf 131405532684431) (lf 131405532684431)) (lf 68727731871803) (lf 9371909855430677545006))) (node (node (node (lf 1155085) (lf 8855392031758801862734) (lf 1155085) (lf 1155085)) (node (lf 12416639157) (lf 115458251046926) (lf 12416639157) (lf 12416639157)) (lf 4427619445341766090776) (lf 3547567)) (node (node (lf 47282624069655) (lf 141296774512654) (lf 47282624069655) (lf 47282624069655)) (node (lf 17114325179) (lf 111061009776666) (lf 17114325179) (lf 17114325179)) (lf 6376087631) (lf 9297996768450533867548)) (node (node (lf 100067236446375) (lf 14094180434) (lf 100067236446375) (lf 100067236446375)) (node (lf 119860593524939) (lf 135253218738246) (lf 119860593524939) (lf 119860593524939)) (lf 62129856946281) (lf 9150548923247225389096)) (node (node (lf 3288719401) (lf 1157560358258262098) (lf 3288719401) (lf 3288719401)) (lf 14027448525) (lf 114852675792889672658288700) (lf 8043618185729653817398))) (node (node (node (lf 1171471) (lf 9372081013107238862932) (lf 1171471) (lf 1171471)) (node (lf 67623924949035) (lf 747682203089190932) (lf 67623924949035) (lf 67623924949035)) (lf 52232909905995) (lf 3514795)) (node (node (lf 49481915809819) (lf 141298653020182) (lf 49481915809819) (lf 49481915809819)) (node (lf 2105533) (lf 7748524308352129875994) (lf 2105533) (lf 2105533)) (lf 106390194915959185433296928) (lf 7600869293167915466782)) (node (node (lf 102816082649227) (lf 17249026170) (lf 102816082649227) (lf 102816082649227)) (node (lf 14027432077) (lf 15972810856) (lf 14027432077) (lf 14027432077)) (lf 65978550091828) (lf 7527109346167288709164)) (node (node (lf 16174686353) (lf 1157562559697469558) (lf 16174686353) (lf 16174686353)) (lf 120410819158163) (lf 140204310388959) (lf 9298140897932261146678)))) (node (node (node (node (lf 1630343) (lf 9150566947541339553850) (lf 1630343) (lf 1630343)) (node (lf 103366442524850) (lf 130851279847436) (lf 103366442524850) (lf 103366442524850)) (lf 48934106488855) (lf 3547567)) (node (node (lf 7600842271574581174410) (lf 17247830049) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 9224227824150619963546) (lf 891797393312530454) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 120410684874907) (lf 8043492064049366286352)) (node (node (lf 990895282853224588) (lf 945844442769276954) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 118211393151111) (lf 11141021734) (lf 118211393151111) (lf 118211393151111)) (lf 65978214719528) (lf 9150666011339979096094)) (node (node (lf 26941189349415) (lf 1157560355573907498) (lf 26941189349415) (lf 26941189349415)) (node (lf 114912858300559) (lf 7748434245155675324458) (lf 114912858300559) (lf 114912858300559)) (lf 66528440295513) (lf 7600896323561772761134))) (node (node (node (lf 109962438312080) (lf 8855419050058031251528) (lf 109962438312080) (lf 109962438312080)) (node (lf 135802505322675) (lf 9529638926) (lf 135802505322675) (lf 135802505322675)) (lf 1108007568621101266) (lf 3408159)) (node (node (lf 1946361877) (lf 1157509776159227918) (lf 1946361877) (lf 1946361877)) (node (lf 16980091053) (lf 16778215446) (lf 16980091053) (lf 16980091053)) (lf 8389369885) (lf 6641539521041959993372)) (node (node (lf 270353) (lf 11945787425) (lf 270353) (lf 270353)) (node (lf 1712329) (lf 11946229810) (lf 1712329) (lf 1712329)) (lf 69276749652046) (lf 9150422822457658785832)) (node (node (lf 131404458746027) (lf 1157562556476244038) (lf 131404458746027) (lf 131404458746027)) (lf 8781587041621250719886) (lf 68177976049722) (lf 9372026949020989390894))) (node (node (node (lf 24740957921293) (lf 9298122896727891165262) (lf 24740957921293) (lf 24740957921293)) (node (lf 12416622761) (lf 9530408974) (lf 12416622761) (lf 12416622761)) (lf 14564384921) (lf 3359055)) (node (node (lf 10330573028833030774806) (lf 1157562552718147598) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 12819226783) (lf 130852219371546) (lf 12819226783) (lf 12819226783)) (lf 8523603999) (lf 9372026939125384740892)) (node (node (lf 1384489) (lf 1056872) (lf 1384489) (lf 1384489)) (node (lf 119860593516682) (lf 13556875338) (lf 119860593516682) (lf 119860593516682)) (lf 111225898279995991730552880) (lf 9371927866530652176424)) (node (node (lf 3288670225) (lf 17247928424) (lf 3288670225) (lf 3288670225)) (lf 14027432137) (lf 2089087) (lf 7896107283534492270646))) (node (node (node (lf 43433863667727) (lf 9371927891819419615318) (lf 43433863667727) (lf 43433863667727)) (node (lf 94905178124558541550665754) (lf 11945787412) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 67626072694859) (lf 3506545)) (node (node (lf 102814874558603) (lf 141301337702422) (lf 102814874558603) (lf 102814874558603)) (node (lf 1450145) (lf 8781596019677272358938) (lf 1450145) (lf 1450145)) (lf 2105567) (lf 7600878300367170224158)) (node (node (lf 102266259726474) (lf 1157533967026012198) (lf 102266259726474) (lf 102266259726474)) (node (lf 44535523139655) (lf 15972810860) (lf 44535523139655) (lf 44535523139655)) (lf 69827109511223) (lf 8855274919476792344620)) (node (node (lf 3892740147) (lf 765688905285681164) (lf 3892740147) (lf 3892740147)) (lf 117661972979858) (lf 9445881518900173848766) (lf 9372062982216054931510)))) (node (node (node (node (lf 10268844167) (lf 9372026955618059157562) (lf 10268844167) (lf 10268844167)) (node (lf 1499191) (lf 7748380185467472363532) (lf 1499191) (lf 1499191)) (lf 65426781003799) (lf 3440913)) (node (node (lf 10035389081661512728588) (lf 141296639590412) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 8389107771) (lf 1125984577425457174) (lf 8389107771) (lf 8389107771)) (lf 8191345281055680184474) (lf 7896044212248988041232)) (node (node (lf 52228882882575) (lf 1071941381091762202) (lf 52228882882575) (lf 52228882882575)) (node (lf 117661167575174) (lf 108863060230186) (lf 117661167575174) (lf 117661167575174)) (lf 68727060930605) (lf 7379481348182792060968)) (node (node (lf 61026049810471) (lf 141299190399026) (lf 61026049810471) (lf 61026049810471)) (node (lf 122609439695047) (lf 945849387216158762) (lf 122609439695047) (lf 122609439695047)) (lf 113643749955258445145505848) (lf 8855337970971087274030))) (node (node (node (lf 13624254603) (lf 9372081006510169096264) (lf 13624254603) (lf 13624254603)) (node (lf 9076653869361651925158) (lf 7748326143371455447054) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1777753) (lf 3457327)) (node (node (lf 46732801155093) (lf 17248141326) (lf 46732801155093) (lf 46732801155093)) (node (lf 8523341883) (lf 93466273333270) (lf 8523341883) (lf 8523341883)) (lf 14832853149) (lf 7600833263271384809500)) (node (node (lf 1319057) (lf 13288128545) (lf 1319057) (lf 1319057)) (node (lf 49483258363979) (lf 135251876560946) (lf 49483258363979) (lf 49483258363979)) (lf 132507191861423) (lf 7896107275837910876200)) (node (node (lf 131403384938639) (lf 1157555959674814538) (lf 131403384938639) (lf 131403384938639)) (lf 5436465229) (lf 139654890217658) (lf 9371864822732938641460))) (node (node (node (lf 112709673787531) (lf 9371927887421373104206) (lf 112709673787531) (lf 112709673787531)) (node (lf 16711622825) (lf 7748398200965493506062) (lf 16711622825) (lf 16711622825)) (lf 16711885001) (lf 3424599)) (node (node (lf 1269787) (lf 2105364) (lf 1269787) (lf 1269787)) (node (lf 1564861) (lf 747682208323780634) (lf 1564861) (lf 1564861)) (lf 14967070879) (lf 8855211861385427648542)) (node (node (lf 12416524455) (lf 15973228654) (lf 12416524455) (lf 12416524455)) (node (lf 59928551710733) (lf 137452510462026) (lf 59928551710733) (lf 59928551710733)) (lf 1153054011731607728) (lf 9372062974519473537064)) (node (node (lf 11879702697) (lf 17247928428) (lf 11879702697) (lf 11879702697)) (lf 16174948497) (lf 115457138711704186634747998) (lf 9371864823832450269238))) (node (node (node (lf 42884040736783) (lf 9372062999808240975958) (lf 42884040736783) (lf 42884040736783)) (node (lf 138001394393267) (lf 851988) (lf 138001394393267) (lf 138001394393267)) (lf 104576584825608357357895706) (lf 3424633)) (node (node (lf 6862900449933387776138) (lf 17247928342) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 14295867593) (lf 1071941381495046170) (lf 14295867593) (lf 14295867593)) (lf 2105565) (lf 8855274911780210950174)) (node (node (lf 59926403964941) (lf 141298385125414) (lf 59926403964941) (lf 59926403964941)) (node (lf 52232104534087) (lf 15972860014) (lf 52232104534087) (lf 52232104534087)) (lf 69277286588470) (lf 7600977387255553949740)) (node (node (lf 102816485367955) (lf 7748326142271943819276) (lf 102816485367955) (lf 102816485367955)) (lf 64327403610195) (lf 1056889) (lf 9371864826031473524794))))) (node (node (node (node (node (lf 1204359) (lf 9298086856935755857978) (lf 1204359) (lf 1204359)) (node (lf 102266796662930) (lf 93467883945996) (lf 102266796662930) (lf 102266796662930)) (lf 102762974726248130400632852) (lf 2105585)) (node (node (lf 113811198697611) (lf 9298276025712291807322) (lf 113811198697611) (lf 113811198697611)) (node (lf 102816351084699) (lf 16778215444) (lf 102816351084699) (lf 102816351084699)) (lf 138003542139035) (lf 3416479)) (node (node (lf 15944730714125) (lf 10335821850) (lf 15944730714125) (lf 15944730714125)) (node (lf 1630279) (lf 97867675353126) (lf 1630279) (lf 1630279)) (lf 1712289) (lf 9371873817837565493278)) (node (node (lf 846773498580123788) (lf 1157522972178006058) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 61029271330887) (lf 137455463252086) (lf 61029271330887) (lf 61029271330887)) (lf 139654621749430) (lf 9371873825534146887724))) (node (node (node (lf 13490266247) (lf 8855365006862502707272) (lf 13490266247) (lf 13490266247)) (node (lf 65424633258007) (lf 765688909446594572) (lf 65424633258007) (lf 65424633258007)) (lf 135804250415303) (lf 3408153)) (node (node (lf 14026940559) (lf 17248124940) (lf 14026940559) (lf 14026940559)) (node (lf 12685107373) (lf 13556596758) (lf 12685107373) (lf 12685107373)) (lf 6241869909) (lf 9372026932528314974224)) (node (node (lf 999887088878043278) (lf 11140382753) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 12101532535098593321030) (lf 130853293113386) (lf 12101532535098593321030) (lf 12101532535098593321030)) (lf 61579966644268) (lf 8855256902879259574312)) (node (node (lf 91277957943850287122137102) (lf 1157562555134066738) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 131405532717199) (lf 891810590002561074) (lf 131405532717199) (lf 131405532717199)) (lf 2056315) (lf 9150512897748741242926))) (node (node (node (lf 13624369291) (lf 9372026965513663807564) (lf 13624369291) (lf 13624369291)) (node (lf 3825639465) (lf 97866064740366) (lf 3825639465) (lf 3825639465)) (lf 5973385241) (lf 3473729)) (node (node (lf 47832447000599) (lf 1157536164438687758) (lf 47832447000599) (lf 47832447000599)) (node (lf 12819325111) (lf 93468823470106) (lf 12819325111) (lf 12819325111)) (lf 14832738461) (lf 8043591149838238384156)) (node (node (lf 3624255527) (lf 13557047370) (lf 3624255527) (lf 3624255527)) (node (lf 113813212455051) (lf 13288439878) (lf 113813212455051) (lf 113813212455051)) (lf 1144046262788145326) (lf 9150512894450206359592)) (node (node (lf 8781505959783715618958) (lf 141301337915474) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 5436448785) (lf 68727732084845) (lf 9372026952319524274228))) (node (node (node (lf 918828891648401546) (lf 9372081009808703979598) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 34638576115755) (lf 180244) (lf 34638576115755) (lf 34638576115755)) (lf 51133398278171) (lf 3440993)) (node (node (lf 31887850700827) (lf 1318934) (lf 31887850700827) (lf 31887850700827)) (node (lf 1548473) (lf 8781451904489196240922) (lf 1548473) (lf 1548473)) (lf 14966972575) (lf 8855220868584682405918)) (node (node (lf 3892674603) (lf 2105460) (lf 3892674603) (lf 3892674603)) (node (lf 14832738507) (lf 135254024044626) (lf 14832738507) (lf 14832738507)) (lf 68727329169461) (lf 6862999537914772619308)) (node (node (lf 16174686381) (lf 1157562559160598638) (lf 16174686381) (lf 16174686381)) (lf 6040502355) (lf 140204578889919) (lf 8855401025763917086774)))) (node (node (node (node (lf 17448468492) (lf 9298122885732774887482) (lf 17448468492) (lf 17448468492)) (node (lf 64324987412501) (lf 115458116829196) (lf 64324987412501) (lf 64324987412501)) (lf 120960776315090) (lf 3482023)) (node (node (lf 6420178585566483398790) (lf 9372063014101892137072) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 7010609527555859234970) (lf 891806189405683732) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 138003676356811) (lf 3408255)) (node (node (lf 846764701413228684) (lf 1157522971104264218) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 5772001351) (lf 11140923430) (lf 5772001351) (lf 5772001351)) (lf 62129453998121) (lf 8855419026968287068190)) (node (node (lf 103365704237196) (lf 141298653560874) (lf 103365704237196) (lf 103365704237196)) (node (lf 100949364644900102929432590) (lf 9076563787469136674854) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 2039929) (lf 9372080991117006307372))) (node (node (node (lf 109961364504710) (lf 8855401035659521736776) (lf 109961364504710) (lf 109961364504710)) (node (lf 135802102669491) (lf 7305712370893166362636) (lf 135802102669491) (lf 135802102669491)) (lf 135804653068487) (lf 3375389)) (node (node (lf 14161240211) (lf 1157555955514064908) (lf 14161240211) (lf 14161240211)) (node (lf 12685058205) (lf 15972810774) (lf 12685058205) (lf 12685058205)) (lf 8389369941) (lf 9371864807339775852568)) (node (node (lf 270367) (lf 11408850977) (lf 270367) (lf 270367)) (node (lf 14564270279) (lf 108863597101106) (lf 14564270279) (lf 14564270279)) (lf 69826572574767) (lf 7600896320263237877800)) (node (node (lf 105015105904807) (lf 141300532609094) (lf 105015105904807) (lf 105015105904807)) (node (lf 131406606491791) (lf 1071972167417954386) (lf 131406606491791) (lf 131406606491791)) (lf 69827243499579) (lf 8855419035764380090414))) (node (node (node (lf 1946296333) (lf 8043744299713359953998) (lf 1946296333) (lf 1946296333)) (node (lf 12416639145) (lf 9530310670) (lf 12416639145) (lf 12416639145)) (lf 14564384981) (lf 3457353)) (node (node (lf 47282624118807) (lf 1157555955648282638) (lf 47282624118807) (lf 47282624118807)) (node (lf 12819292335) (lf 115459056353306) (lf 12819292335) (lf 12819292335)) (lf 6376087583) (lf 9371783744745506291740)) (node (node (lf 95668787273862) (lf 14093918290) (lf 95668787273862) (lf 95668787273862)) (node (lf 981897982156300426) (lf 137452242026566) (lf 981897982156300426) (lf 981897982156300426)) (lf 62129856946257) (lf 9371909852132142661672)) (node (node (lf 3288719377) (lf 1157562557281550418) (lf 3288719377) (lf 3288719377)) (lf 14027448521) (lf 140754468946140) (lf 8855274924974350483510))) (node (node (node (lf 25840603766799) (lf 8855419057754612645974) (lf 25840603766799) (lf 25840603766799)) (node (lf 67623924949019) (lf 1125984577425457172) (lf 67623924949019) (lf 67623924949019)) (lf 52232909905947) (lf 3539297)) (node (node (lf 87421711769747) (lf 141299189956630) (lf 87421711769747) (lf 87421711769747)) (node (lf 1515697) (lf 9076689881661633511450) (lf 1515697) (lf 1515697)) (lf 1827037) (lf 8043591150937750011934)) (node (node (lf 102266259734699) (lf 765703206922960934) (lf 102266259734699) (lf 102266259734699)) (node (lf 14832738445) (lf 950376) (lf 14832738445) (lf 14832738445)) (lf 68177573347380) (lf 7600896322462261133356)) (node (node (lf 1466419) (lf 78074720927756) (lf 1466419) (lf 1466419)) (lf 120410953375891) (lf 9445881521099734106334) (lf 9150666024534118629430)))) (node (node (node (node (lf 11208351879) (lf 9371927876426256826426) (lf 11208351879) (lf 11208351879)) (node (lf 12349513906) (lf 9396191244) (lf 12349513906) (lf 12349513906)) (lf 65427317907539) (lf 3383707)) (node (node (lf 7600842271574581174406) (lf 17247862817) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 9224218816401005428890) (lf 945840589646282774) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 138003407855771) (lf 6862963493724590800912)) (node (node (lf 1302559) (lf 1157540563290570778) (lf 1302559) (lf 1302559)) (node (lf 117661570236615) (lf 135251071254566) (lf 117661570236615) (lf 117661570236615)) (lf 61579698176040) (lf 9298239963929923944478)) (node (node (lf 61026184060971) (lf 1157562554597195818) (lf 61026184060971) (lf 61026184060971)) (node (lf 131405666967751) (lf 9076599818465178959914) (lf 131405666967751) (lf 131405666967751)) (lf 66528440295481) (lf 8043618181331607306286))) (node (node (node (lf 9597722763) (lf 9298239987019668127816) (lf 9597722763) (lf 9597722763)) (node (lf 135801968418983) (lf 84671925010446) (lf 135801968418983) (lf 135801968418983)) (lf 1108004270019068102) (lf 3424553)) (node (node (lf 29139004497941) (lf 9529729038) (lf 29139004497941) (lf 29139004497941)) (node (lf 16980091037) (lf 1071947978161569814) (lf 16980091037) (lf 16980091037)) (lf 14832853205) (lf 9371657643955939688476)) (node (node (lf 1319071) (lf 11946696754) (lf 1319071) (lf 1319071)) (node (lf 1777865) (lf 11946262578) (lf 1777865) (lf 1777865)) (lf 69276749652014) (lf 9297996775047603634216)) (node (node (lf 131403384971407) (lf 1157540566511796298) (lf 131403384971407) (lf 131403384971407)) (lf 8781650092566125297806) (lf 69277487677498) (lf 9372080992216517935150))) (node (node (node (lf 42333143965709) (lf 9371909873022863589454) (lf 42333143965709) (lf 42333143965709)) (node (lf 12416622745) (lf 135249460641806) (lf 12416622745) (lf 12416622745)) (lf 14564368585) (lf 3457359)) (node (node (lf 10330573028833030774804) (lf 141297579147284) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 17114325167) (lf 10335715354) (lf 17114325167) (lf 17114325167)) (lf 14967070935) (lf 9372080982320913285148)) (node (node (lf 57727649128487) (lf 2105448) (lf 57727649128487) (lf 57727649128487)) (node (lf 1679437) (lf 130855440597066) (lf 1679437) (lf 1679437)) (lf 132507191877809) (lf 9298239969427482083368)) (node (node (lf 7583703081) (lf 141303753916520) (lf 7583703081) (lf 7583703081)) (lf 16174948557) (lf 69827243729007) (lf 8855337975369133785142))) (node (node (node (lf 25290780835855) (lf 9150666042126304673878) (lf 25290780835855) (lf 25290780835855)) (node (lf 94905178115550791936065562) (lf 13288128532) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 50033349713947) (lf 3539313)) (node (node (lf 102815008776339) (lf 17247830038) (lf 102815008776339) (lf 102815008776339)) (node (lf 2105521) (lf 945840591928442906) (lf 2105521) (lf 2105521)) (lf 1826977) (lf 7896026205547059920926)) (node (node (lf 1417261) (lf 1157536166049300518) (lf 1417261) (lf 1417261)) (node (lf 61028331806795) (lf 950380) (lf 61028331806795) (lf 61028331806795)) (lf 66528440148023) (lf 9150422824656682041388)) (node (node (lf 3892756531) (lf 84671790792716) (lf 3892756531) (lf 3892756531)) (lf 119860996235410) (lf 2105473) (lf 9372080996614564446262)))) (node (node (node (node (lf 11342585991) (lf 9298276008120105762874) (lf 11342585991) (lf 11342585991)) (node (lf 31339772796951) (lf 747674511205515276) (lf 31339772796951) (lf 31339772796951)) (lf 65426780905495) (lf 3457297)) (node (node (lf 10035389090458612408334) (lf 693631310643806220) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 8389107765) (lf 11140382742) (lf 8389107765) (lf 8389107765)) (lf 9224371956933029675162) (lf 9298077826646756917264)) (node (node (lf 86441664369572614550798358) (lf 1157555956453589018) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 117661570228358) (lf 111062083518506) (lf 117661570228358) (lf 117661570228358)) (lf 62129722466349) (lf 8855220874082240544808)) (node (node (lf 61027123585067) (lf 141299190431794) (lf 61027123585067) (lf 61027123585067)) (node (lf 131405532717255) (lf 945849387484594218) (lf 131405532717255) (lf 131405532717255)) (lf 113643749955257345633878072) (lf 9150485876150976970798))) (node (node (node (lf 10403045515) (lf 8855365009061525962828) (lf 10403045515) (lf 10403045515)) (node (lf 1107989974287311026) (lf 8781343811501069385742) (lf 1107989974287311026) (lf 1107989974287311026)) (lf 5973401673) (lf 3359035)) (node (node (lf 46732801187861) (lf 1157516373229092878) (lf 46732801187861) (lf 46732801187861)) (node (lf 4228309039) (lf 945853783786012694) (lf 4228309039) (lf 4228309039)) (lf 14832804045) (lf 8855211860285916020764)) (node (node (lf 1368103) (lf 13288874054) (lf 1368103) (lf 1368103)) (node (lf 5235114059) (lf 137450899849266) (lf 5235114059) (lf 5235114059)) (lf 140203773255855) (lf 9371846801737359360040)) (node (node (lf 7010555477762724118670) (lf 141300801110090) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 7583965263) (lf 1144052860663316666) (lf 8855364995867386429492))) (node (node (node (lf 112711552868493) (lf 9150666037728258162766) (lf 112711552868493) (lf 112711552868493)) (node (lf 16711622809) (lf 7748542316153569624078) (lf 16711622809) (lf 16711622809)) (lf 14564270233) (lf 3359067)) (node (node (lf 32437673631771) (lf 141300532297748) (lf 32437673631771) (lf 32437673631771)) (node (lf 1564857) (lf 7305712378589747757082) (lf 1564857) (lf 1564857)) (lf 14967038159) (lf 9297933719155262193694)) (node (node (lf 101166882300070) (lf 17248927854) (lf 101166882300070) (lf 101166882300070)) (node (lf 59928820162573) (lf 14093713490) (lf 59928820162573) (lf 59928820162573)) (lf 140753663295664) (lf 9372080988917983051816)) (node (node (lf 11879702673) (lf 141303753916524) (lf 11879702673) (lf 11879702673)) (lf 1728595) (lf 115457138711704186634616894) (lf 7896134305132256542774))) (node (node (node (lf 96216999387275) (lf 9372081014206750490710) (lf 96216999387275) (lf 96216999387275)) (node (lf 138001394393259) (lf 884756) (lf 138001394393259) (lf 138001394393259)) (lf 121510733439179) (lf 3449251)) (node (node (lf 8043492070650799079562) (lf 141303753916438) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1679561) (lf 9224443978236673507354) (lf 1679561) (lf 1679561)) (lf 1810593) (lf 9297996769550045495326)) (node (node (lf 59927477723149) (lf 1157555957258895398) (lf 59927477723149) (lf 59927477723149)) (node (lf 61028197556295) (lf 135255903092846) (lf 61028197556295) (lf 61028197556295)) (lf 65978684325942) (lf 9150503889449974857772)) (node (node (lf 102816619585683) (lf 693631315408535564) (lf 102816619585683) (lf 102816619585683)) (lf 48933972369429) (lf 1056881) (lf 7896134307331279798330))))) (node (node (node (node (node (lf 1204363) (lf 9371873833230728282170) (lf 1204363) (lf 1204363)) (node (lf 1482805) (lf 97865930522636) (lf 1482805) (lf 1482805)) (lf 12544308438262711230484) (lf 3375365)) (node (node (lf 96217938911367) (lf 9372063002007264231514) (lf 96217938911367) (lf 96217938911367)) (node (lf 138001260109995) (lf 765703198936973332) (lf 138001260109995) (lf 138001260109995)) (lf 122610245066955) (lf 3441021)) (node (node (lf 51131384569877) (lf 17248239642) (lf 51131384569877) (lf 51131384569877)) (node (lf 47284235075655) (lf 108862791794726) (lf 47284235075655) (lf 47284235075655)) (lf 9445732885817342951584) (lf 8043744273325080887326)) (node (node (lf 103365905588394) (lf 1157533967294447658) (lf 103365905588394) (lf 103365905588394)) (node (lf 52232104501263) (lf 6567806593440074252326) (lf 52232104501263) (lf 52232104501263)) (lf 1144050661371592886) (lf 9298140892434703007788))) (node (node (node (lf 13490266257) (lf 9150512912042392404040) (lf 13490266257) (lf 13490266257)) (node (lf 65425170161703) (lf 8781415867995595816972) (lf 65425170161703) (lf 65425170161703)) (lf 122609976631495) (lf 3424537)) (node (node (lf 14026940557) (lf 1157533965281181708) (lf 14026940557) (lf 14026940557)) (node (lf 12685107357) (lf 14093533206) (lf 12685107357) (lf 12685107357)) (lf 6241869901) (lf 9372080975723843518480)) (node (node (lf 999903581619609754) (lf 11141390374) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 1477229061658452038) (lf 11409457194) (lf 1477229061658452038) (lf 1477229061658452038)) (lf 68177036410924) (lf 9150404808059149271080)) (node (node (lf 97318524510375) (lf 1157536168196784198) (lf 97318524510375) (lf 97318524510375)) (node (lf 131406606491847) (lf 9224263847445717893170) (lf 131406606491847) (lf 131406606491847)) (lf 69827377979483) (lf 9298086850338686091310))) (node (node (node (lf 13624500363) (lf 9372062994310682837068) (lf 13624500363) (lf 13624500363)) (node (lf 8120639529) (lf 108861181181966) (lf 8120639529) (lf 8120639529)) (lf 8120901705) (lf 3506497)) (node (node (lf 47832447049751) (lf 1157540562485264398) (lf 47832447049751) (lf 47832447049751)) (node (lf 12819325103) (lf 97866870046746) (lf 12819325103) (lf 12819325103)) (lf 16980353181) (lf 9371765730346996776988)) (node (node (lf 100617059377319) (lf 17248632906) (lf 100617059377319) (lf 100617059377319)) (node (lf 120410282221707) (lf 130855172161606) (lf 120410282221707) (lf 120410282221707)) (lf 139654017433774) (lf 9298086847040151207976)) (node (node (lf 8781505959233624260750) (lf 1157555960211685458) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 7583965257) (lf 68727329366109) (lf 9372080995515052818484))) (node (node (node (lf 918828892453707914) (lf 9298239993616737894484) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 67624193450027) (lf 93461307113492) (lf 67624193450027) (lf 67624193450027)) (lf 67626206978123) (lf 3473761)) (node (node (lf 49480036745243) (lf 2105366) (lf 49480036745243) (lf 49480036745243)) (node (lf 1548465) (lf 9076599809669085937690) (lf 1548465) (lf 1548465)) (lf 17114587295) (lf 6715425577628246376478)) (node (node (lf 3892690987) (lf 17248993398) (lf 3892690987) (lf 3892690987)) (node (lf 13758980237) (lf 137453047332946) (lf 13758980237) (lf 13758980237)) (lf 68177774944340) (lf 8855247897879028072492)) (node (node (lf 11879653521) (lf 141303753916532) (lf 11879653521) (lf 11879653521)) (lf 120410953392339) (lf 140204578824415) (lf 9150548930943806783542)))) (node (node (node (node (lf 1171591) (lf 9371909862027747311674) (lf 1171591) (lf 1171591)) (node (lf 103366442524850) (lf 9396092940) (lf 103366442524850) (lf 103366442524850)) (lf 1761367) (lf 3514795)) (node (node (lf 7600770206283894702214) (lf 9372081028500401651824) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 9224227824150620029098) (lf 10334978070) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 122610245001371) (lf 3506559)) (node (node (lf 990895282853224602) (lf 1157533966220705818) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 118211393167559) (lf 11140956198) (lf 118211393167559) (lf 118211393167559)) (lf 66527500509225) (lf 9298140884738121613342)) (node (node (lf 103365905588364) (lf 1157555957527330858) (lf 103365905588364) (lf 103365905588364)) (node (lf 114912858300615) (lf 945847188461338662) (lf 114912858300615) (lf 114912858300615)) (lf 66528440393833) (lf 7600869301964008489006))) (node (node (node (lf 109962438246534) (lf 9150548940839411433544) (lf 109962438246534) (lf 109962438246534)) (node (lf 135802102669479) (lf 8781596011980690964492) (lf 135802102669479) (lf 135802102669479)) (lf 9076798002144061571270) (lf 3391773)) (node (node (lf 14161436819) (lf 141296773791758) (lf 14161436819) (lf 14161436819)) (node (lf 16980091061) (lf 950294) (lf 16980091061) (lf 16980091061)) (lf 6241820701) (lf 9372026936926361485336)) (node (node (lf 270365) (lf 11409563690) (lf 270365) (lf 270365)) (node (lf 1646791) (lf 111062620389426) (lf 1646791) (lf 1646791)) (lf 62129856700463) (lf 8043618178033072422952)) (node (node (lf 96218744414351) (lf 1157555959406379078) (lf 96218744414351) (lf 96218744414351)) (node (lf 8781650092566125297862) (lf 1126015363751706706) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 69277555056730) (lf 9150666020136072118318))) (node (node (node (lf 3020038157) (lf 8855401038958056620110) (lf 3020038157) (lf 3020038157)) (node (lf 12416639129) (lf 9530343438) (lf 12416639129) (lf 12416639129)) (lf 14564384969) (lf 3391821)) (node (node (lf 48929945346069) (lf 141296774578190) (lf 48929945346069) (lf 48929945346069)) (node (lf 12819292319) (lf 10335617050) (lf 12819292319) (lf 12819292319)) (lf 8523604055) (lf 9371864809538799108124)) (node (node (lf 100066833784966) (lf 17248698450) (lf 100066833784966) (lf 100066833784966)) (node (lf 113263389532298) (lf 115462277578826) (lf 113263389532298) (lf 113263389532298)) (lf 62129722695761) (lf 8855419032465845207080)) (node (node (lf 3288703017) (lf 17247862888) (lf 3288703017) (lf 3288703017)) (lf 16174948559) (lf 140754468946108) (lf 9150422830154240180278))) (node (node (node (lf 43432789811215) (lf 9150566962934502342742) (lf 43432789811215) (lf 43432789811215)) (node (lf 67623924883483) (lf 11140382740) (lf 67623924883483) (lf 67623924883483)) (lf 67626341195851) (lf 3457393)) (node (node (lf 102814874558611) (lf 141300532297750) (lf 102814874558611) (lf 102814874558611)) (node (lf 1515681) (lf 9224263834251578359834) (lf 1515681) (lf 1515681)) (lf 1827033) (lf 8855247890182446678046)) (node (node (lf 95669055742090) (lf 1157518573862993958) (lf 95669055742090) (lf 95669055742090)) (node (lf 990906280989769868) (lf 16509747304) (lf 990906280989769868) (lf 990906280989769868)) (lf 2023543) (lf 7896044227642150830124)) (node (node (lf 32439284441139) (lf 9395404812) (lf 32439284441139) (lf 32439284441139)) (lf 119861130461395) (lf 9445881521099733975230) (lf 9372026953419035902006)))) (node (node (node (node (lf 13355835527) (lf 9150666026733141884986) (lf 13355835527) (lf 13355835527)) (node (lf 12617949362) (lf 135249326424076) (lf 12617949362) (lf 12617949362)) (lf 65426781003847) (lf 3375377)) (node (node (lf 7600842271574514024582) (lf 141303216980001) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 9224227823600260169882) (lf 1071941381091704854) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 138003407790235) (lf 8043564121643404345360)) (node (node (lf 17044242358287) (lf 141297579786266) (lf 17044242358287) (lf 17044242358287)) (node (lf 963883583378350214) (lf 137450094542886) (lf 963883583378350214) (lf 963883583378350214)) (lf 65977744687144) (lf 9372026940224896368670)) (node (node (lf 34637770743847) (lf 1157533967831318578) (lf 34637770743847) (lf 34637770743847)) (node (lf 114912858267791) (lf 7748524317148222898218) (lf 114912858267791) (lf 114912858267791)) (lf 66528306077785) (lf 8855274920576303972398))) (node (node (node (lf 10403029131) (lf 9372026963314640552008) (lf 10403029131) (lf 10403029131)) (node (lf 135802505322663) (lf 6272586617472006963214) (lf 135802505322663) (lf 135802505322663)) (lf 1108007568621101254) (lf 3522857)) (node (node (lf 46731190542357) (lf 10805690382) (lf 46731190542357) (lf 46731190542357)) (node (lf 4228341807) (lf 801734195516096534) (lf 4228341807) (lf 4228341807)) (lf 14832853197) (lf 6420241642551826022428)) (node (node (lf 1319069) (lf 11946434610) (lf 1319069) (lf 1319069)) (node (lf 1663051) (lf 130853829984306) (lf 1663051) (lf 1663051)) (lf 61580100878382) (lf 9371783751342576058408)) (node (node (lf 105015105872015) (lf 141300801011786) (lf 105015105872015) (lf 105015105872015)) (lf 8781650092566125265038) (lf 140204578660539) (lf 9371765743541136310324))) (node (node (node (lf 3020136461) (lf 9150566958536455831630) (lf 3020136461) (lf 3020136461)) (node (lf 16711622837) (lf 137448483930126) (lf 16711622837) (lf 16711622837)) (lf 16711885013) (lf 3391829)) (node (node (lf 14564139161) (lf 1318932) (lf 14564139161) (lf 14564139161)) (node (lf 17114325151) (lf 135250265948186) (lf 17114325151) (lf 17114325151)) (lf 14967070927) (lf 9297915704756752678942)) (node (node (lf 1333122668064800809) (lf 2105452) (lf 1333122668064800809) (lf 1333122668064800809)) (node (lf 59928820162635) (lf 13556940874) (lf 59928820162635) (lf 59928820162635)) (lf 140753663541456) (lf 9372026945722454507560)) (node (node (lf 7583703057) (lf 141304022384744) (lf 7583703057) (lf 7583703057)) (lf 16174948553) (lf 69826975227999) (lf 9150485880549023481910))) (node (node (node (lf 42882966880271) (lf 9372026971011221946454) (lf 42882966880271) (lf 42882966880271)) (node (lf 103916399648939) (lf 13556596756) (lf 103916399648939) (lf 103916399648939)) (lf 67626072694811) (lf 3375481)) (node (node (lf 120407194820755) (lf 17247862806) (lf 120407194820755) (lf 120407194820755)) (node (lf 2105505) (lf 9076743924857162055706) (lf 2105505) (lf 2105505)) (lf 1810649) (lf 7896044219945569435678)) (node (node (lf 59926672416811) (lf 1157540564095877158) (lf 59926672416811) (lf 59926672416811)) (node (lf 61028331806791) (lf 16509747308) (lf 61028331806791) (lf 61028331806791)) (lf 69826975031351) (lf 9297996777246626889772)) (node (node (lf 102816619602099) (lf 6272586616372495335436) (lf 102816619602099) (lf 102816619602099)) (lf 119861130453138) (lf 1056895) (lf 8855337977568157040698)))) (node (node (node (node (lf 13490069639) (lf 9372062984415078187066) (lf 13490069639) (lf 13490069639)) (node (lf 65424767508519) (lf 6567806579146423091212) (lf 65424767508519) (lf 65424767508519)) (lf 103367511432038939215151126) (lf 3490065)) (node (node (lf 10035389090458612408332) (lf 1157509776025010188) (lf 10035389090458612408332) (lf 10035389090458612408332)) (node (lf 8389107757) (lf 11408850966) (lf 8389107757) (lf 8389107757)) (lf 9224371956933029609626) (lf 9371864802941729341456)) (node (node (lf 86441664369572614550765582) (lf 141297579884570) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1646665) (lf 115460130095146) (lf 1646665) (lf 1646665)) (lf 68726792233005) (lf 9150368779262130241576)) (node (node (lf 61026049810447) (lf 1157555958064201778) (lf 61026049810447) (lf 61026049810447)) (node (lf 113813078204559) (lf 945849388021465130) (lf 113813078204559) (lf 113813078204559)) (lf 140754200477912) (lf 7896134300734210031662))) (node (node (node (lf 11476787339) (lf 9298086866831360507980) (lf 11476787339) (lf 11476787339)) (node (lf 1107986675685277862) (lf 9076491716680959082510) (lf 1107986675685277862) (lf 1107986675685277862)) (lf 8120901719) (lf 3391803)) (node (node (lf 5704687637) (lf 1157518572252381198) (lf 5704687637) (lf 5704687637)) (node (lf 8523341879) (lf 108858631045142) (lf 8523341879) (lf 8523341879)) (lf 16980353237) (lf 9371720694350722990108)) (node (node (lf 30239724216359) (lf 17248600134) (lf 30239724216359) (lf 30239724216359)) (node (lf 6040420427) (lf 111063962566726) (lf 6040420427) (lf 6040420427)) (lf 139654084813006) (lf 9371864816135868874792)) (node (node (lf 8781505959783715651750) (lf 1157560357721391178) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 5436465169) (lf 138555311210682) (lf 8855392017465150701620))) (node (node (node (lf 112711552966797) (lf 9298239990318203011150) (lf 112711552966797) (lf 112711552966797)) (node (lf 1531963) (lf 945833994053369870) (lf 1531963) (lf 1531963)) (lf 16711884953) (lf 3391835)) (node (node (lf 50029859676187) (lf 17247830036) (lf 50029859676187) (lf 50029859676187)) (node (lf 1564849) (lf 7748434236359582302234) (lf 1564849) (lf 1564849)) (lf 17114587351) (lf 9371720695450234617886)) (node (node (lf 1400875) (lf 950305) (lf 1400875) (lf 1400875)) (node (lf 12249124504285802504204) (lf 14093746258) (lf 12249124504285802504204) (lf 12249124504285802504204)) (lf 68727597867093) (lf 7600842279266732589100)) (node (node (lf 16174686383) (lf 141304022384748) (lf 16174686383) (lf 16174686383)) (lf 50033618231379) (lf 115457138711704186097745982) (lf 8855364996966898057270))) (node (node (node (lf 113809185431691) (lf 9150666044325327929434) (lf 113809185431691) (lf 113809185431691)) (node (lf 105015911276715) (lf 15972810772) (lf 105015911276715) (lf 105015911276715)) (lf 138003542139091) (lf 3473785)) (node (node (lf 8043618171440365453450) (lf 141304022384662) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1745097) (lf 1125984577426194458) (lf 1745097) (lf 1745097)) (lf 1777873) (lf 9371783745845017919518)) (node (node (lf 11068532865974057410572) (lf 141298385190950) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 43435743043599) (lf 137454926381166) (lf 43435743043599) (lf 43435743043599)) (lf 69277219209270) (lf 9298077842039919706156)) (node (node (lf 102266796671155) (lf 693631316213841932) (lf 102266796671155) (lf 102266796671155)) (lf 64327672045651) (lf 2105599) (lf 8043708259921224646714))))) (node (node (node (node (node (lf 9799024774) (lf 8043744288718243676218) (lf 9799024774) (lf 9799024774)) (node (lf 64325255864371) (lf 108861046964236) (lf 64325255864371) (lf 64325255864371)) (lf 14564368595) (lf 3416479)) (node (node (lf 113810124955783) (lf 9372081016405773746266) (lf 113810124955783) (lf 113810124955783)) (node (lf 138001260109979) (lf 91266713174036) (lf 138001260109979) (lf 138001260109979)) (lf 138003676356819) (lf 3359103)) (node (node (lf 85837127663781805736280084) (lf 1157516374034399258) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 5235081287) (lf 111061815083046) (lf 5235081287) (lf 5235081287)) (lf 66528037642313) (lf 9150548917749667250206)) (node (node (lf 96768634470540) (lf 1157540564364312618) (lf 96768634470540) (lf 96768634470540)) (node (lf 61028197523471) (lf 7748398214159633039398) (lf 61028197523471) (lf 61028197523471)) (lf 136356019486902) (lf 9150666019036560490540))) (node (node (node (lf 13490266265) (lf 9298086864632337252424) (lf 13490266265) (lf 13490266265)) (node (lf 65424633159703) (lf 765688910251900940) (lf 65424633159703) (lf 65424633159703)) (lf 135804653068499) (lf 3473689)) (node (node (lf 7674638256168252850316) (lf 141296640262156) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 16980091067) (lf 851990) (lf 16980091067) (lf 16980091067)) (lf 8389369947) (lf 7600878297068635340824)) (node (node (lf 8191210140627843104910) (lf 11141128230) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1477237858288402505) (lf 135251339690026) (lf 1477237858288402505) (lf 1477237858288402505)) (lf 1957999) (lf 9371765736944066543656)) (node (node (lf 131403519221931) (lf 1157540566243360838) (lf 131403519221931) (lf 131403519221931)) (node (lf 122609439662223) (lf 115455969525842) (lf 122609439662223) (lf 122609439662223)) (lf 69827377979451) (lf 9371873826633658515502))) (node (node (node (lf 7453250302387237781643) (lf 9372081008709192351820) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8120639513) (lf 111060204470286) (lf 8120639513) (lf 8120639513)) (lf 8120901657) (lf 3522881)) (node (node (lf 47281013456919) (lf 141296774479886) (lf 47281013456919) (lf 47281013456919)) (node (lf 12819325087) (lf 108861986488346) (lf 12819325087) (lf 12819325087)) (lf 6376087639) (lf 8855274910680699322396)) (node (node (lf 100617059360903) (lf 14093533217) (lf 100617059360903) (lf 100617059360903)) (node (lf 120410416439435) (lf 13288505414) (lf 120410416439435) (lf 120410416439435)) (lf 1974385) (lf 8855401018067335692328)) (node (node (lf 3288719405) (lf 141301337981010) (lf 3288719405) (lf 3288719405)) (lf 7583965201) (lf 114852675792889672658419772) (lf 7896044233139708969014))) (node (node (node (lf 918828892453732493) (lf 9372026969911710318676) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 32439015923739) (lf 10334978068) (lf 32439015923739) (lf 32439015923739)) (lf 51133398212635) (lf 3490145)) (node (node (lf 49481915793435) (lf 141298384551958) (lf 49481915793435) (lf 49481915793435)) (node (lf 1548449) (lf 9224173762259030786074) (lf 1548449) (lf 1548449)) (lf 778273) (lf 6862999530218191224862)) (node (node (lf 102816082665643) (lf 16778535034) (lf 102816082665643) (lf 102816082665643)) (node (lf 121509793849485) (lf 884840) (lf 121509793849485) (lf 121509793849485)) (lf 68177774944308) (lf 9371756731943835041836)) (node (node (lf 16174686377) (lf 141304022384756) (lf 16174686377) (lf 16174686377)) (lf 118211795902611) (lf 140204578824383) (lf 9298122883533751631926)))) (node (node (node (node (lf 1368199) (lf 8855419042361449857082) (lf 1368199) (lf 1368199)) (node (lf 103366442524850) (lf 9396125708) (lf 103366442524850) (lf 103366442524850)) (lf 65426915254355) (lf 3522821)) (node (node (lf 7600842263877932630150) (lf 9372081032898448162936) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 9224227824150620029082) (lf 801725399422943254) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 138003407855819) (lf 6346382602065745772560)) (node (node (lf 8117414157133615939724) (lf 1157536165243994138) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 113812943986823) (lf 130853024677926) (lf 113812943986823) (lf 113812943986823)) (lf 65978214719560) (lf 9371927861033094037534)) (node (node (lf 1433647) (lf 141298653626410) (lf 1433647) (lf 1433647)) (node (lf 131405666967755) (lf 8781596026274342125606) (lf 131405666967755) (lf 131405666967755)) (lf 66528440393785) (lf 6863008546213539004462))) (node (node (node (lf 109962438312070) (lf 9371909869724328706120) (lf 109962438312070) (lf 109962438312070)) (node (lf 105015642841255) (lf 9529622542) (lf 105015642841255) (lf 105015642841255)) (lf 999917878962176198) (lf 3359007)) (node (node (lf 115460667555987) (lf 141296773808142) (lf 115460667555987) (lf 115460667555987)) (node (lf 12684992669) (lf 16509747222) (lf 12684992669) (lf 12684992669)) (lf 8389369933) (lf 9372080980121890029592)) (node (node (lf 270361) (lf 17248370730) (lf 270361) (lf 270361)) (node (lf 14564270279) (lf 115460666966066) (lf 14564270279) (lf 14564270279)) (lf 69826438094895) (lf 8855274917277769089064)) (node (node (lf 131403384971431) (lf 1157560357452955718) (lf 131403384971431) (lf 131403384971431)) (node (lf 8191291231262545068174) (lf 9224480053213180903534) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 69277555056698) (lf 9298239972726016966702))) (node (node (node (lf 5167521805) (lf 9150548944137946316878) (lf 5167521805) (lf 5167521805)) (node (lf 16711622839) (lf 130851414065166) (lf 16711622839) (lf 16711622839)) (lf 16711885015) (lf 3490125)) (node (node (lf 84628054252200188107210772) (lf 1157560353694859278) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 17114325175) (lf 10335649818) (lf 17114325175) (lf 17114325175)) (lf 8523604047) (lf 9371927859933582409756)) (node (node (lf 100067236438150) (lf 852001) (lf 100067236438150) (lf 100067236438150)) (node (lf 119860459298954) (lf 13556842570) (lf 119860459298954) (lf 119860459298954)) (lf 62129722695729) (lf 9298140890235679752232)) (node (node (lf 7583703085) (lf 141303216980072) (lf 7583703085) (lf 7583703085)) (lf 14027448465) (lf 140754468700348) (lf 9297996782744185028662))) (node (node (node (lf 43433863553039) (lf 9298140915524447191126) (lf 43433863553039) (lf 43433863553039)) (node (lf 94902964506261946789871642) (lf 11408850964) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (lf 52232909840411) (lf 3482023)) (node (node (lf 120407060603027) (lf 141300800765974) (lf 120407060603027) (lf 120407060603027)) (node (lf 2105529) (lf 945840591123136538) (lf 2105529) (lf 2105529)) (lf 1827025) (lf 9150395795362336374814)) (node (node (lf 102266125508746) (lf 1157522971909570598) (lf 102266125508746) (lf 102266125508746)) (node (lf 1695823) (lf 16778215528) (lf 1695823) (lf 1695823)) (lf 69827109511255) (lf 8043618180232095678508)) (node (node (lf 3624304691) (lf 9395421196) (lf 3624304691) (lf 3624304691)) (lf 981902380739747986) (lf 9445881521099197104318) (lf 9298276005921082507318)))) (node (node (node (node (lf 13356032135) (lf 9298239979323086733370) (lf 13356032135) (lf 13356032135)) (node (lf 12617973941) (lf 137448349712396) (lf 12617973941) (lf 12617973941)) (lf 47834326425623) (lf 3408145)) (node (node (lf 1187857) (lf 1157503178955145228) (lf 1187857) (lf 1187857)) (node (lf 4094124085) (lf 1107970178647539734) (lf 4094124085) (lf 4094124085)) (lf 9224371956933029675210) (lf 9371765723749927010320)) (node (node (lf 34636696838159) (lf 141297579819034) (lf 34636696838159) (lf 34636696838159)) (node (lf 113263121064070) (lf 97867943788586) (lf 113263121064070) (lf 113263121064070)) (lf 68727060930637) (lf 9372080983420424912926)) (node (node (lf 25841409253391) (lf 1157540564901183538) (lf 25841409253391) (lf 25841409253391)) (node (lf 131405666967695) (lf 7748542331546732412970) (lf 131405666967695) (lf 131405666967695)) (lf 113643749955258445950812216) (lf 7600959373956556062766))) (node (node (node (lf 11476770955) (lf 9372062992111659581512) (lf 11476770955) (lf 11476770955)) (node (lf 855785096552530086) (lf 6567734522651896659982) (lf 855785096552530086) (lf 855785096552530086)) (lf 1108007568553951430) (lf 3506477)) (node (node (lf 5704458261) (lf 9530515470) (lf 5704458261) (lf 5704458261)) (node (lf 4228341791) (lf 945849385739436054) (lf 4228341791) (lf 4228341791)) (lf 16980353243) (lf 6862963500321660567580)) (node (node (lf 1319065) (lf 17248436274) (lf 1319065) (lf 1319065)) (node (lf 50033081294923) (lf 11946328114) (lf 50033081294923) (lf 50033081294923)) (lf 69276682272814) (lf 7600959370658021179432)) (node (node (lf 131404458746023) (lf 141300801044554) (lf 131404458746023) (lf 131404458746023)) (lf 8781650092016033906830) (lf 139654890217690) (lf 8043618184630142189620))) (node (node (node (lf 5167751181) (lf 9298140911126400680014) (lf 5167751181) (lf 5167751181)) (node (lf 12416524441) (lf 7748380186566983991310) (lf 12416524441) (lf 12416524441)) (lf 14564368537) (lf 3424597)) (node (node (lf 118759605141657) (lf 1056788) (lf 118759605141657) (lf 118759605141657)) (node (lf 96718788214909369626001440) (lf 137449289236506) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 17114587355) (lf 6862963501421172195358)) (node (node (lf 11879653543) (lf 15972810785) (lf 11879653543) (lf 11879653543)) (node (lf 59929625469003) (lf 135253487173706) (lf 59929625469003) (lf 59929625469003)) (lf 140753663541424) (lf 9298275998224501112872)) (node (node (lf 11879702701) (lf 141303216980076) (lf 11879702701) (lf 11879702701)) (lf 14027399313) (lf 69826975227967) (lf 9371846809433940754486))) (node (node (node (lf 42884040622095) (lf 9298276023513268551766) (lf 42884040622095) (lf 42884040622095)) (node (lf 103916399648923) (lf 14093533204) (lf 103916399648923) (lf 103916399648923)) (lf 67626072629275) (lf 3408249)) (node (node (lf 120409073868947) (lf 141303216979990) (lf 120409073868947) (lf 120409073868947)) (node (lf 9445588753034933305504) (lf 1071941381092343834) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 1810641) (lf 8043618172535514284062)) (node (node (lf 59927477723179) (lf 141298385092646) (lf 59927477723179) (lf 59927477723179)) (node (lf 44535523106831) (lf 16778215532) (lf 44535523106831) (lf 44535523106831)) (lf 69277286588502) (lf 9371783753541599313964)) (node (node (lf 100617462112403) (lf 6567734521552385032204) (lf 100617462112403) (lf 100617462112403)) (lf 1744981) (lf 1056893) (lf 8855355991966666555450)))) (node (node (node (node (lf 11342651527) (lf 9371864833728054919240) (lf 11342651527) (lf 11342651527)) (node (lf 30239992635415) (lf 7305676342096147333132) (lf 30239992635415) (lf 30239992635415)) (lf 119311441748167) (lf 3522833)) (node (node (lf 9731956877) (lf 9395511308) (lf 9731956877) (lf 9731956877)) (node (lf 8389107741) (lf 11945787414) (lf 8389107741) (lf 8389107741)) (lf 9224362949183415074970) (lf 8043708236831480463376)) (node (node (lf 105014032031887) (lf 1157560354500165658) (lf 105014032031887) (lf 105014032031887)) (node (lf 57729796874311) (lf 11409358890) (lf 57729796874311) (lf 57729796874311)) (lf 68177238007884) (lf 7379517376979811090472)) (node (node (lf 61026049777679) (lf 141299190497330) (lf 61026049777679) (lf 61026049777679)) (node (lf 131406606491851) (lf 9076743933653255077930) (lf 131406606491851) (lf 131406606491851)) (lf 140754200477880) (lf 8043708253324154880046))) (node (node (node (lf 13624270987) (lf 9371927886321861476428) (lf 13624270987) (lf 13624270987)) (node (lf 1107989974287311014) (lf 91268994875406) (lf 1107989974287311014) (lf 1107989974287311014)) (lf 5973385289) (lf 3375425)) (node (node (lf 30238650343447) (lf 1157522970298957838) (lf 30238650343447) (lf 30238650343447)) (node (lf 8523341871) (lf 1108016358136594454) (lf 8523341871) (lf 8523341871)) (lf 14832803997) (lf 7600842270470639566876)) (node (node (lf 3087335463) (lf 13556596769) (lf 3087335463) (lf 3087335463)) (node (lf 6040436811) (lf 115462009143366) (lf 6040436811) (lf 6040436811)) (lf 139654084812974) (lf 7896134297435675148328)) (node (node (lf 8781442908838841073806) (lf 1157562556744679498) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 5436448841) (lf 139654822838458) (lf 9150666023434607001652))) (node (node (node (lf 774704907479523466) (lf 9372026966613175435342) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 33539064487979) (lf 8781596013080202592270) (lf 33539064487979) (lf 33539064487979)) (lf 1794139) (lf 3375457)) (node (node (lf 50031738724379) (lf 17247928340) (lf 50031738724379) (lf 50031738724379)) (node (lf 1564833) (lf 801725403047018522) (lf 1564833) (lf 1564833)) (lf 14967038111) (lf 7600842271570151194654)) (node (node (lf 32438747504683) (lf 1319028) (lf 32438747504683) (lf 32438747504683)) (node (lf 14027432139) (lf 130855977467986) (lf 14027432139) (lf 14027432139)) (lf 68727597867061) (lf 8855220876281263800364)) (node (node (lf 11879686313) (lf 141303217029230) (lf 11879686313) (lf 11879686313)) (lf 5772050515) (lf 115457138711701987074490430) (lf 9150512902146787754038))) (node (node (node (lf 113809185431687) (lf 9298239996915272777818) (lf 113809185431687) (lf 113809185431687)) (node (lf 138001528610995) (lf 950292) (lf 138001528610995) (lf 138001528610995)) (lf 121510733439131) (lf 3375485)) (node (node (lf 8043618172539877081226) (lf 10335035418) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1745101) (lf 9224480007033692536858) (lf 1745101) (lf 1745101)) (lf 2105561) (lf 8043708244528061857822)) (node (node (lf 97318390292621) (lf 1157560355305472038) (lf 97318390292621) (lf 97318390292621)) (node (lf 61029271330891) (lf 16509747316) (lf 61029271330891) (lf 61029271330891)) (lf 140204310192311) (lf 9371864818334892130348)) (node (node (lf 100067639189650) (lf 9076491715581447454732) (lf 100067639189650) (lf 100067639189650)) (lf 64327135158293) (lf 2105597) (lf 8855364999165921312826))))))
set_option maxRecDepth 524288 in
private def p27032 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x5741418819053209ba018c00f05e600c41dec2ef02b5074630185fd0a0230dc2a140318bfa180c351875503a231743568003000218044458247088e04bc02485ff111a17cc27f84f909e20bd417782e905c20034008800f006204a438a83bd013a186430486250cf2034406180c1017e15b443a835d0b2e10bc11b855d0abe219c3e182f907ca07d403080ff02190ef62fe86030a020ef21e1c12f01a60274312867b0c31030e30185fd09fe13c417782e1086a08fc43a80c306b90ef627883bd0786217c33381ce8ff300fc34b47ed8c0617f40dc853e8faf26a44da837b139d1c9e14f81088b8f267c4be82ef05c223e411b85c68d9b180c2fe86cd0a0e1c9a366c6030bfa1b3441a460b8c16186a3dcc6030bfe17f438b85170e291e2e10c857c8f1309ac0f9477f91ea266c17782e10476276c39ec22306b91b1601a80f08d571b14003469d8c0617fc2fe869d0d56223239dc99b13b60bbc17087ec8e4f14343aa46cd8a121cea355c51b0f151a7630185fd0d391aa64d08bdd12fd1a7628b851d0f111a0605f857311f5185e17782e1047518562af8be28c230bbc174820c8b8f087c1ae42738c22187a0e7c6010bfa21143018843039e1cf42848952839f18042fe88450c06210c0e782f305de056c0078273103e0a76283895284e70ba4179818d0d8a17f400380490fae06140ae8601108a17fc4238603108617cc27c82f505de0b8401280270d3a0184355813103aa0f1c04e8447048e185430c86130c1218ec33c85970ada043406c80a901da03bc106823b0ff220fc3dc835d053207b42d48272839f17f430088450bfe211c30188430efe14644e685070a12207c39e80250d3a1aa43668c5b0c0617f4421869d078e17fc423877f0a32224c14e81cf0be6012403187d7013a00dc01c80350c2e1c9c30386810b8d1fce2ff85fd044227a43f8c5b9051202223f6c97904721f66110835c8faf18042fe88450bfe211c17782e90abe085c3dc47b58c5a1a0c31147278b4617f42ff884709f213c417482e1052212743fc85a9107d1b1617982e9031a00dc0c246a9820205cc28c805100ce22a2325c66f0c951a5e00980068b370bbc174821686bb17f430087f10bfe1fcc17782e90d2e17f430087f118ba1aa412386030fda0d743eb8507088a0f142f9859b064f19f4305864b064d1a5e2af82170f6919362ae89d886bb17f430187ed0c021fc463285090e4e17fc3f98c63004e00943548697025e0f1c17d87d9095e145c3628049013a185c303864d06b91b162fe86030fda17fc3f985171152014c62d86c498cf010c0034c658bfa17fc3f986030fda273428b82fb0fb1318e0e981d50e4e009434b49b388ee26ca630c67718bf1a0c3404c5d89fe0bd417780d698b713e417a82e902213166055800698af0ba41708089051d31561438c3e98a7262c4eb819912f131464d8837b13c5313e01d80fe989b17fc2fe85b709260222625c21f028531260558c478076001a622c5fd09c2141221ec5f9087a131c2744c3789e217f461b40f185c213c409340ed81e203b40034c43806a018a620c135021930fe05482028cbf00140b7464f89d2193c20245df89d2177c616865e8b4318042d04c3d826a0a9416182f68ab7180c1ea855a9877180c2ad4305882e0c1261cc5490a6930be61782d6986f14fc1da462b985a18aa61ac26903e530ce308866a9863051411b466786ca0eba32ac13509860174087464f8cc21a0c32a460d8c1a199c274417d853a05f231bc4ed075d05f6257851d02fa0d7431b86690c9d30be31f8c2d8d121a1a615cb6508e62d62614c3db015d309e0d58170984b09fc11782029847228c45082f692cf259c4b482f698430aa40ef82f6824304cc090496d86fa0c1a260c4c10b9d25ae4b5896d05ed307e161828a983b005c0034c1b8432063c0a74c1984ba03a25fcc21917f1305e09982c70241305620b8308982710a41fa4c118d1218ea607c0ad14ed30361428170981717842c445df8bea177a604c6830c59301e1a9833a980b065c0b04c0380720d940304bf984ba080a49bc25d17fd1cc630185ff0bfa218c295885c8e5f13e427880ad0152126a02dc50105ea0bcc02d80a68e53180c30087310e52141c39740898276180c2ff85fd09f213c417982e1126e2fe42db85b9050a14f429f81bb010602241d18499180302b40034bff832e05925fec50d06112fee1b7833e90e7180c300887297f304ec5f289370c0617fc2fe82e905c214fc2db85b908be097414581b312ca2f6c48588bf11d62fde08a80e897d70df419f47eb8c061804285850d0fd521ce285850d10e52f3e20a830a926f2fac2ff85fd0b722f3c142893697eb040c07347dd8a5e14ac3ee4bf3881a0f8a5f8c41507c52fbe2b183e097db06640b04beb8c0217fc2fe85b904ba07cc10c82210b0625925f4c40d0b012f9e0cf814297cb18042fe82ef05c208dc2c14be38172237a5f0c35906792f7e11081ee97bb087c47d4bdb844207ca5ecc20b03e12f5e04f800d17ab00cc0474bd38ae621825e8c03317992f3e12e895b176624ba5e6c015000d2f2e10c8142979318042fe84290b012f1e13381f2978b00cc5e1c09f011d2f060568202977f00cc5dec00d000d2eee0198006977310bc2c04bb786f60c2a5dac6030bfa06bc29f4bb3833205925d8c2330b05) (q (ReplayFast.packedGroup 6 0x17cc27f84f1048e030443d84350ada0c9c2cc40218ada106c265401d8c0e171c293830f003617f42ff801d0d4a0f1c0ea81310c02223c2f982f509fe13c41708023004204a43ad86af0e2e142412284470aa219b4337867d0c4e1664068856d0b2d181e2ff85fd10c6181c00d83bb0bfa17fc00e86a503aa04c4300888f0be60bd427882e1004604a43ad87170a1201b42a8809b0ce219a430e46078bfe17f400d82f305c2149c29687b3001e070a2e3c50109e20c3c1da45978182132e21a887a896318042fe8580894f12441a74405865a00ba083c1070d9e1b2c07086b2820f041c37e80dd1025100e48d854912290ade45389150206237214fc5ff0bfa16e2137c26f053e09ac1368982853f264c13389a285370384490426f92122484134890a841b0cb401641f7803618042fe881d0a121cd2083c0df01b61c3a080c26d02c502fe30185fd0a7902c64bb89d30442266200dc6030bfa13e417a82e9003602c408886d0816317f430180bf10ce317435685ff111a12c414f81010c02222c2238247016209ba080c6030bfa13fc27882f505de0b8406c81250e2a036c06e8819094e220205fc0bf0bfe17f4301888d053e12c4300888b0be613fc27c84f105ea0bbc170855d0882040406c81250e2a0374440849d0932168c1ed85c90d0a182432b8403016a1012080c5fd0c02180c44585ff111a0a7c25884ff05ea0bbc08340bf8bfe17f4301888d053e12c4300888b09fe0bd417780bf01b204044338107880a11040968247016a041a080c0bf0c0617f40808881092213fc27c840a8203117c05f81f7015213c417082f5017e010c08080fb02520d44043800683ef02fc06c81f70c0617f427f82f505de035c14d86ac83ef180c2fe84ff05ea0bbc17480d70d5a02cc10687c2817f239430185ff0bfa13c417a82e1024a1c540fb888101ba317435680bf06ba0a6c05987c3056e16dc49042b78bfe17f4301888d05d20b842d185a9103207d4147429b8bfa1804301888b048e111c2ff888d053e12c4137c12d020f041c31686070c46034a0fbc5fd0c0613fc17a82ef080a07dc2fe860305c213c447282f5024a1c542ff84f9018221d414d826f10ce0f942dc849a853717f430181f7056e219c137c0b511a507de2fe860305c213c417a81250e2a0ba406d881903ee132c4338c5d0d5a02d414d85a30522011413744cb8bfa180c17084f105ea049438a80db103213fc17784a7856e101606b86ac84df09bc00342b78bfa180c17084f111ca0bd409287150bfe2234300888b0be613fc27c8447048e030405f887506ba0f94218849b0ada168c15b855f0f8607d430842b7853e12c42e48c610b2d07de2fe860305c213c447282f5024a1c5406d881905d207dc147848f015d0a6e2ff85fd0c06223414f84b10c02222c2f9855d0882172434286090cae10120fbc6030bfa13fc17a82ef03f60d7406b81f684df17f430182e109e2239417a81250e2a045400688b883ef02fc356411b801a00c2067c045000d00c601e8006803717fc2fe8603111a1804445804918ba1ab40978447048e07dc3e18031019e00c42fe860304de1c5400d8c5d0d5a04bc27c82f505d2043406c803501da0a6c00388190cfe03bc15b8613110218bc265811a853717fc2fe8603111a180444581f70f86157c14d801b0be600d40768007103203bc44084a70b521722018c5ff0bfa180c4468601111607dc3e1855f04de1c5400d8c5d0d5a091c22380490be60bbc17080bf06ba00c411d856d0b2e19dc303862d0cea1b4430c80350b8e001a33ac12f096202cc393461989f20bd4174810c8063180c2fe8c5d0d5a09bc38a80c110ea07dc3e18031003613fc27c84f105ea0ba43128431015a001c01980350cea02cc4698115115907de30885fd0c0609bc38a801b18ba1ab434086a3000e07dc30c88f88d4717f4301826f0e2a00cc01a88cd123a045447c46818062184431285fd0c0609bc38a801b18ba1ab42ff888d0c02222c27f84f905ea0ba42ae8867081602b40038035021a1b4433c80db01ba206444081f507ca0d7434088748cf324542c6891e8c4b18042fe8bb08c2b00d4003426f84de006c30a800709e20bd417080a902491856137801b000e17f430182e109e20bd40928c5d0d5a171e05585ff0bfa180c4468601111613fc27c82ef05d208442058614819f1b4425880b30e4e1ed4067426f85ea00cc36240eb89f20bd417480eb021900c62fe860318ba1ab4472803104de006c00385ff111a180444584f905ea0ba431287c30abe237c2e380b3015219d608686d08c4b180c2fe84f105ea0bbc17482e1041a07dc054835d024a02fc38a4619817e0d7230ac8670c2a1f0a137c5ff0bfa180c44684f909e20ba41708037006600d401c88bb01120a4424e88d1103216a4440403191ca006c2fe860318ba1ab427882f505de0b8403481290e2a02fc08a835d046e09bc0038037006a2424018890684df180c2fe84f905ea0ba40fb80a90f86043446980b30da1030e0ad80288063180c2fe82f305c201a40cb81bb0f61006e2fe860300623174356800d0bfa1804301888b048e111c2f984f105ea0bcc17782e10022003c00e801b02521b3438a88f3118e25dc06180bf022e04542b6835d122a166411b86750c2618ec13781bb1312065c3d8426f83d617fc2fe8603111a) (ReplayFast.packedGroup 6 0x1b4e3a2850b104d0a76317890d136226b4300850109f213c424e83ad134a11dc3698529053a2082394c5c30b611c9e36581708e4b14ac0a147238bfe17f442888530b4a212a30dc5ff0bfa186c2d5880d0b4a202a390c47310951c7e11384190fc11c5e38b8c51137d1c6e5e789748e2f27a45e789ca8e2b174c2d9470388ee0cfa30dc5ff0bfa186c40347018f122432370c47507c51b4e3018601106221f4286874c8d0b180c30086848da30b8417782390bfe278c4bd89e1133a2714110841506ba1f9c2d283e28d9b0b8417782390ce22784366897e8cff0b841778239135a26c44d789710cfe2652359c14312fd1abe4f0841b11ed1a8e35186b3135d1a8e35786a28d9b180c36646cf8a56216a30fc6030bfa187c3ce46cd82861f741ae46cb831e050a362c6010bfa006c43c8507105d1ade3ed8571109d1ace4d3841911d91abe20a841b11e11a5630186948d5b063c0b246a9936a1f5c19f46718ce2239c354822312dd1a9631786030c0218242d38729102a14343fa46098c0618042ff86088d47272420b88fa8d2b1d1c439882a8d2713c427f843511a2232c46388cf118222bc2e9841b0ced18be30085fd00361b34317850b106d1a46284850b0f351a163d6871b0a1a1e62340c41b061519fe2e987d88c47188c4e946778c0217f400d88790a121d2a33ac9e91362180c27f84f1086a23f420d82230fc519ce10c81f28cdb180c300866d0fd61f4c28487d48ce31aa4110822711d519b630186010e461c94283871e8cd3230446786030c0213fc27888af086a089c20d87e50fc614240a046678fc61c8428487e48cb726f44d285fd09fe13c4477843508361ea232bc7950b4e1eba322c5ff0bfa1e9c3d285a5067d18d63a087430a0e1cda317c6010bfa1b343ac462d843e07ca29bc5d30a6d18a630186010f461e8428387968c4f106c4794623939e23cc4cc85d30e79188627884ff086a180c2fe89e313d226c462888fd0836187e429852b109902c617782e1047202c41ae461d8a0e1d2230dc86f0b4e21c230cc25d02c9184e11081428c231034185460991121d4c28688328c0f17fc1ae87c90b4a1f3a2d5c5ab0b5200622e3c45f067d165e22388590b4e215a2a8c9d706f626aa265c26d02c9111e2ff85fd0ffa20142d2880288831d7c294875c80a71da435b80530d250f06179806905c2070419a84f909e20ba4148849d0882111c3c887fd033a0f02223c33509f213c424e82f500d203c41c083c10dee01c43c94441866a13e4278849d05ea01a407885ff0bfa0eec0ce8381056e1e9c3d2879f0b4e0a6a21ec5a50ee90f46455817913ad0f1e455835913ad0f163b785a70f090f0e297852d00350f0648d847713c50eee48d826d13c50c9e193869100e21a52193c06d00de1b8215bc6030bfa1c0c380852b0dbd0a762838854842311dc19e41d5839e180c2ff883b0a521de428c883c83a717d431086290d121924343865b0cd6177423c837309d104660f080a68223135c2f8410d81fe0fd426f812881a30f4425a850481730f5c05340b5826a044204dc0ad07e9009e126801e804713ac277836c8043113426d83cb0a09007e22880d68033006403485ff0bfa1804447801b05ea13e417782e90042007c434844112a6141c28488390eb6008c012802703a6001c35286af02620f1c04d82470c3619bc31380d3017202d43e286d3042202a4086401f804200640688bbd11ba27442ff85fd09fe13e417782e9081602b400f40d18042006403485ff0bfa1804447801b09fe13e4283850910721d6c17c8023004a074c42380070d4a0f04098809b0c3e1924335840b07ce0fa443d8887094a10f2010c01900d217fc2fe8601111e006c17a84f905d200cc01d810f0da604b406885070a1220e43ad802503a6009c35286af078e091c223809b0c3619bc313802101a503462ff85fd09f2006401982e905ea0342082c36d0601034601d810f056e1b4a059c1ad02e1007e108899904161f1200ec037000d006600e832d003100762ff85fd0c02223c00d829d1071006600c85ff0bfa1804447801b05ea13fc27c84f105d20b8400e85070a1220e43ad81d3004e009435786a5025e091c22383c7016602741e1861d0c3e186c33486490cde1914335862701a204a438b80c110f610bc082801f021a045e0558614803f17fc2fe82ef05d2007a082c5ff0bfa13c417082f502521c5c2f984f905d2225c088811702321b4c16b810509d102ce024801b0bfa17fc300888f003a141c41c85090eb6009c35788d9004317fc2fe82f509f20bbc1748111003f085c36980b30f89007600e81d3003617fc2fe85f305ea140427882f3118e26a400f80210aa20f1c1dd83c10d4a218c4238667014d008600e81d30bfe17f4300888f0cda19cc33786490c6a008435780270eb609140aa40218c4e19f444889a90bfe17f4300888f0be613fc2788247088e166401080d083a7006c2ff85fd03a607543ad80250d49007e2ff85fd0a0213c42938387076a218a00ec5ff0bfa20e417a84f105c204a438b8c5d0d5e0c9c47940198bfe17f4300888f003617cc17a850109fe13c4170801d10720f142838445002204a438b88c7135223cc19386af0032007c352875b03aa01b41228863076a149c2a8866d0cde19f40108598864f17fc2fe8601111e111400d8507078a))) (q (q (ReplayFast.packedGroup 6 0x1b2c35285830432160414e804509fe13c421780ad01e226b45f38bbd11811b2e09d86cb17ca1d1a3abc1f313391d1e365829d008a1d1c3ab81708e8f1b2c14e8c570da202ac24887468e8b0d940c646cb8c0217f436585830b02103410c87450c47188c185474581e2256a366c669069d1b2e14e80450d9a1d1412e8bc10d9605c23a2c6cd015a1d1c22f813b01e213fc27882ef05c210d411f83f105fa0ef43da89cf0e8a274a3dac79b13ca1ca44ed474789fe13c4393c43507e91b3609d82ef05c21ed427f84f1085a0a7402285a309f2126c1a8834f06de0bec39386a30d991c9e3a389d28d9b04ec17982ef0c0f056c30e429d8276181c352829d17c918be23883e2853b18042fe86070d4a160c10c8581027613fc278842f015a0a741de862f00821c9a14ec4ff0c0217f430386a50b0213c421780ad01e226a42d1813b09f20bcc1778283093a0fcc17e815b05391a9607885a30f61181e09d860717ca13fc30085fd0c0e16042788583085e02b4206821901e20c2c34887c70c470f0c0a146078d4a181c36680f10d4a04ec05586228d9b1a942d184ff09f213c421684970da21a8c30d462f8a0203c427883ad0b4613e424e844707e61a443eb82fd0c5e1f1a352c13b0f861a92311c2e105de08e428084f1075a180c30084ff0ce210d4366862306ba0fc42e982fd0d5e1f443f185070fc91f1e08d88ca8e3f08640ff46a581e204ec27c85a309e2127427f8435013613c427f843509f2168c24e8501075a180c2fe87430d461c7c39188710a5221aa2cbc08905120a7a223c4470b56165a33fc01b0c0617fc33f462f8c5e14a4352473b8b8627422cbc5ff0bfa165a058c01b0162152439d467f8ffe169c42e4607827603c4044867f05c20bbc11c850109e20eb430389bf13d231443d4830a8c0f13e404484f1093a04ec62b82e105de08e433886068f8b00f404a47c385de0b843dac28301521ece11f82028f6326b44d789a913621e9c2e9801a8eaf063c09d87568da303c462b8289027619fc27f84f1085a1b44285c13b05c20bbc11c84ff09e210b430186710d461d5c1ae852b0fc503c628580f08e5717fc2fe872a81e32ed44b885fd0c0603c429e836f0c021c6e30885808de719cc2c1450b8bfa180c29f86f301e317f4301853f03662ed438d897112fe03c4280853d09e20ebc1b785ff0f0a124428585b713011e164b8871d06151c6e2fe86030a7e1c6c0c78bb50eaf19c40a14755842e080238dc5fd0c0614fc0788283031e02a45e582028d6709ac5ec40f181e22ed45f286b28de7063c30085fd1796160a359c5010bfa180c29e84f10a7e06cc1d7836f176a1acc4bf89710bfe17f437985b7091e1c6a359c5fd0c0614f429f8bb5031e03c41b786b28ea314f4384c36f06151ace62b80890ce21c2435989af13622654486826b0f5d1ace17082ef047219c41ae8c57011218042ff86b30f5e15bc20d87ef0b4e23f2078c5fd0c0614f429f818f06de2ed430080f10b06160410c840d0e13050c18589708de725c44c0850b92ee180c30085ff05e60bbc4be815b12f216342e188890eae142c183466985fe0fca078c5fd0c0613c429f81b30de602b43a58bb509fe0bbc1708435047e0fd41f8820308be097417a80f10cd20bf41de8709123e2fdc47d470989e213fc21a879b0e110ef617983bc8e1317fc4d489d5122a23cc4e889cd022a106c2e187088cd30bbc170823f117619a446346f38c0217f427f84f117722ed42fe86030a7a0dbc29f818f05ea06cc078874b0de61d42365c2190d951c163c2862e8de713fc278842d09f2126c35186f3139227a447d891f022a1c123a8c8c1118a2f3c467474b8bfe17f43ac46f38d460bbc170823f09fe13c421786f30e961c6a379c90d11da1d4408a86f28e971d540a1466785de0b8411f84f909e2126c30d89e913aa1d2c33347af85c20bbc11c860109fe13c4338843506ba1f1c2b787cc8f5b004400347a98c0217f43d48bd306b91ea62b785750fbd1e9e4d6854913551e96357841b0a9223d23d1c00f000d1e862c6857a8c6b180c31a87a10a1a142441147a18c06180442d850b10491e6e31784ff09e20bbc1708435047e1e163c2861c8f3312441a847978bfe17f43c9c48f0b6d1e162ba866c8ef31254044470588ea1c12369c6a50c5e14a4369475b8c0618042ff85fd0ff62134429884f10a21cfc28485a713a91ade35b88528d2b1a544f0474d8a5627823a4c61f0ede278a342c6010d0918d630186010c69199e30186010ccd1cae24a85b68da71a9430085ff0da6169c395850910011ce64d8874d13d11c7639c897e8e331fcc4d146918eb61d244d646858d0a1a4438e85070e311dbe2ff85fd09f213c442988510e46169c24d82830ff51ce64b8841512e91876300861d0e711d762e180188eb70e041c389a48eb30a142dc4755844e2f3c478475192e2089c476474d882a272a3a5c981044e23f234ac9ad082a271230ec6010d2a21cc30e474986fa26e23a3c9a9179e270239cc695105a142439c47458ba60d743178977044e23ca3a1c7431366244a3a1c47508e2243a3a0c6010bfa006c44285090ea11c7e4e289e112f613fc27882ef05c208fc218871f11ed1cf627c84f1093a02ac24b46078c0e16ac2ff835d0c0e169c3f447378c0617fc00d887f0b4e203a39ac45f07c5) (ReplayFast.packedGroup 6 0x18042fe8581081a160c17482e10d6e01143cc834d051e0bec0b881450da61a5c31a46b781e2187630e830a8d5f0ba4170803d002602cc62c828e8d47016c28382b717ca18042fe8583043203c428084f113c6267435180b3076a232c35780450f321e2448d46af93721a9634881f30b560cfa059c03d01651a8e4ce869984ba07ca15bc50700b60a7407882f50a0213c417982e10c4a02b44bd88e702360ed40e188bb02520e1c15b8115120e1a56020828302e119de02281708c53105c185450b8c0217f42c182190e8d141e02d83bd8c0217f427f84f11771016e2ff85fd077a141c3c985070a160ef4022805b053a03c428084f105d20b8433b89808a0f03c434a895b0a0e274c4e088c70c3f0e1c5e7450781e20ef4022861f06a2117c34a895b0a0e0e1c4628bf1119d141e07883bd0c3e18a44ad84f109fe10b44b28045069a0bec2834697870e234234ac50b0c2e18a61de80450c3e0d4422f829d0e3a0f8c4ba461f81e2142c2788501076a0dbc30b861e8c43117c2db461f853a1e12285c3bd008a016c14e80f10a0213fc278874b13d2278c4ea89810a1602b434b83b511a20d341c382fb086a141a285c29d00b61d2c4c080f113c60ef428084f10a160ed446883870c41142e0228447835a19d40b881fb0d2d0ef602d829d01e217fc2fe850109fe13c41d684470a160ef430b861d0d4616dc22f8695086a1a62283c06d0c06180431a8507028a187c314856f0d9d1a8e4f486110d330bbc170823b00d91a5619f89bc8cff11cc19f462189fe13c421686030c0227a44ea873900da213c30f884d0a12051439f43bd853a016c223850101e213c41d684ff0e9627a44df867f18a202b41de8203086a23f4310841b0f3a05143ad467f80b61d2c4f4850b053a111c28080f109e20eb427f842d0cfe187439c87490d2a01b40a282830eb51a5627884f9093213fc21689bf13961ce439089208cff13fc278842d0a0203c41d6803d035a30344df873918a21d22285c29d00b6111c07885ff0bfa278c4dc874b0b6e117c30b8beb1195111e07885ff0bfa25ec4b9898106f602c62e385b680db1ea430085fd0d6d016e078850109e20ba417085a30162016c0368045088e142c33bc677051e05c40b781ad076a0d34313c2f305d21d12285c05b00da111c02280b101e2140427f84f1015a1a5c1da834d086a02b417f83f08a0f18042fe801b10c2141c4144447853a25dc4bf85d3003615244bc406d80b60a74078850109e20eb4036850b0c2e187430885a309e219fc28080f1075a016c058829d00da142c30b861d088e1cf4313467f89e213fc21a80f100b60a74058850109e20eb4036850b0b460ba4170828f0c2e1874055862786160bbc170823b0f5226f419f845f07e9142e14e80b100b6140407884f1075a01b42d184ff09f202b41de843507ea127402086970c3a19fc28586950c4e274a34ac5490f4a276a349c8cf083622ba30ec69106f6230a285c5ff0bfa21443fd85a710a501b630085fd12ee25fc4b985d306f621842c6897c80b713fc2788435053a03c44bd80b10a16187402285a305d20b8433b828f02e206b40b784f10a020ed41a6805b05ea049c465899d123609ac35786f50ff601b434c4677808a03c428084f10f32185c1da461d81e2185c46586910d5e0c2a285c0b10a1613fc2788435015a0fc402280f1053a25ec28084f10d2e0ed430dc2ff0699142e05880ad01e2168c27f84f909e20ef4101843507ea0fc424e80410d5e03c44e7829d12f605c417e81450c390ef605684ff09f213c4141849d0e4d02c635183bd0a1602c430d804509fe13c421680f10a021a4c0b881ad076a0d3433b85fd10a60e1c46382fb0d891a4e02284f101e2140412e8617076a0d4422f85b30cef174c467865b870e0c2a30bc6170ce902c614e897f0ba602c230dc50b09fe13c421685a3053a03c428084f9075a125c30d86a30a0203c427883ad0e461a441e1837b118626f40d685d30cb5186e27c84f10b46125c27f842d0e3a25cc1bd87228a170ef414e80f112f6271434a850b05de0b8411d804501e214042788675076a165e39a83508a17271431789b8877b1a8c1de850b0b2e011427f84f1085a168c07885010cee186c0b8872f035a080c1da81450ede0e1c3494677808a168c078850109f213c4141849b06a20ed40d6801302da053c0fd86aa8ceb06b4009814e8b2f13fc278842d01e214041d686a30b2d181e14182028b2f13e427885a3092e17f4391861b06f60a0c4de87430ba621c2285c4ff09e210b414e82f305de25dc4bf871d0ba6056c33b43bd89fe13c421680f1139e278434a83bd0b1a277a1dec5a30c0217fc2fe84f909e221dc43c85a70b4a2024436828309350a762ff85fd053a0ef43f889b0877b0ef414e85970c0217f42c182190b021034078862313c50ef614e813b01e20bbc17083bd0472142c62689e313461c641ae87250ce9142e1de850b0c0d199e020828902e1181e1de829d01e217fc2fe89e30da216e21dec4ff09e210d409d8607015a0a743a589e9077a27541f882fd0f35181e14e874b027613fc27882ef05c210b439c86a50c0e08fc10180a9077a199a303c045053a1d2c4ea813b09f213c417982ef0506126c1a782fb0c0d1a960788716853b04ec36586a5053a2f923a3c1f30b560f8a14ec6010bfa)) (q (ReplayFast.packedGroup 6 0xf7a15fc50702ea0f743918639057e0592391c3dd043205240a887230a8d0afe2d1857d0af617442fa82bf0b2615141b7830b067e24e4258450782c6058412e818f0a0d198651984cf158d141e1ee8507043205240a886610e4716345a384cf14a11986391857687bb105420c8aa083db1c041ee86490cc21d0c0c781650c7208640a681510a8e16340f68ad28a8f15dc28885d10a8e146c341c6830a791d0e0a7814b043215f42e885450a7e14e61e685388cc30f74330468b86de15f42e885448c7b15ec10c814d02a21454288831d0a36139e341831683db05e40f642718afa15ec2fa82b90b2609c4608863d076e1a2c27385d883db07b405483df0e7e2cdc1ff8a708e7f1cfc2c683ff0af6088c531473f955a29fc111866e83db1854398858d0af6086462a814d140a05440f6869d8a2214642b3453983ce30ea1eec41508322a8420c840d06320c6c18e836f07260e9419f833b07ba1cfc0b9851b0a3a143c289858d0ade054434e814b0a7614e4433888d08a612f44af85048e7f058c0b0825d031e053c32e82190ba215e439cc58d15591cc630a8a128e5f17443c547258af21c8e28885d104c51c8600b831a8e3b105438cc3df16d60ffc53c466182c6058412e818f0cc11c5e10c814e8e0329e438083df07fe2daa380c419154d1986330814e8d5f103435746f5882a106455e46f38c920cfc369c40d0d111b465fd83168d9f06e40a5461d82c20cec291818f0c391b2e1ff83de8d8b0d4c35bc3f706011abe196831883a705440c7814a81a7074c069454f8a9e05d429146a58c1a1a3231cc25d0a0d0b5e31c82d68d4717042dd46918aee143c2e885470a791a261b7831a8d0f05e41ac85248c0b16342b285170a1d171e1ed86050b8e2b0425486488b8f0a1c62a82190b8d1a0e1b7833a8cf702a4100466f817a07ba335c32d002200aa332c3590675198e1438c550cc30864283465d8b7e19662a2845f17f5192623983e2899f0df418541d3899e074a086c0ab02190f060ae83c08bf3010c3cc45dd84a230822ccc24b186104b62fc8598821304b408445db8bea176a2ecc5f50bb904c62fa85d8813304c404c409d82620272069c12f01a517262fb85c88017192400546538cde194a31cc66f0c71195633d86588ca31a0c32e463d8d0618f2274c66b09d1191e33284e88c87198c274460f8cc213a216bc64305ad002e307800a823b04ac08e41118bfa044208cc139023102e609c80b8803f04dc00f44c18bfe1302320c3c30e61029e09c80a6821704d4085410f826a043a094c1330251049609981248ab3180c2ac45578c06155a2aac6030aa9035e09b80d68b9f17fc2e745f18bfa17c22cfc6010b3d1676300859c824704cc09141278266049a2f7c5fd0bdd17b62fe85ec8bd717f42f545cd8bfe17322e5c5ff0b95009e09b80268c7f0abc32a463b808a0d42319c05b130918762a3836f0a81185e16b84e91866191a302cb09160618141118a9a8c0b07cc12e85c78a0e12a620c8a9a84bf097c5968613032e08845a98b4d148e2f6c12e84a90a0f15f41f185d108be16fa254c40d082a10b459e425f82aa2ccc597825f126224d40b0816502ea05dc0a18225043a0b5c31f86470d12192431d866b04e211cc1f183e1067a104c20784a906aa13a212fc19503222cc412f83e30a0e089c54f4507926a24c42be857b0b2612c62e8845f08d216fc2ee825d0d0e058c3448177076f18fc16b425f88322a7a0aac15516ba08845ed825d04be117c55484190afa17442df425f87c6106455441558442055412f8b5f17b6099c565814304ba065c52483b708be16fc55285d10afa103420d8b3f085b0ea400a831a876f065c524803b031e0cf419f835906de282c0068bc284bf08845ed825f02be050a1d8c033013e018a12fcbdb04ba08840f7816104be117c2df85d10af205042848521071717042de42638a8e14fa12fc19707c60f8419e833f082610541dc8359071619443448605017a002a0aac22117b6097c13181ef028606440a0894f12a2090c16b86410cf618cc0aa42b7813e022a0e2c3b709de0ec20dfc1bf05ba071214ec147000d07ee0c7817081e3045436f40bb97e612c2036c1fb000d016e30085ff0bfa016c15b874b132a16e412e86f301e2016c05d82b70bfa17fc2db848f0e96265428084f1075a0a744b884ff135e185c460843500d90ade078805b136202ec14e89710c0217f428084f1056e0ed4460861d0c4a26542c18219085a01143cc8700885b1a944d242b781760a7402d89710c3a189435740bb8c0217f427f84f117721a8c02d8507118213c428080f1076a269c15b899509fe26bc216806d008a0d4422f8495121a0f8405d825d053d02ee0f880e70176236a036c5ff0bfa2694348806d043207cc12e85c70b751a8e02d8507118213c428080f1076a269c30085fd13621874351804506a2117c5f483e28d472694348869988e20cfa30ec05b01e21ec2283c29d00b625c433a8219056e265434c80b2856f016c078829d12e21d2c31287b080b7141c02d86010bfa160420680f10bfe0bd428084f105c20adc3a5829f0b6e2f94144848f024a0eb434b861d11961a441854697807a06b40098094856f016c28386010bfa160420682b717ca1a8c35786970cb6231a34bc4f10a0203c4283805b056e2f9435783b50d46) (ReplayFast.packedGroup 6 0xdce3a484a906e627ac3028a0d0d4608641108a05040607fc12e82050d3a284a351c8a1189a05042868151081a0fc41fa802d080e028c2074605863a0c2420683f107ea0fdc22f8a13067a1814506437389521abc1b9821904421a8c10181ff177609741028a510d3b058c0b2858d027a1a72351cbbb14850dce0ae86a3189a050c286818f081a0fc41fa840708be0cf419f835306de0afc2a08373081d143628681428d5f2eec52546a3863a0c2420682fd07e11a4603081d7055e0612331c227178d0eae2f38175075602ac0568b47158e2cac32eca730c7b099c5ec43ab8e92281c1d58aa1044e05040a18151032e1d6c52243ab927631342b68aa1044e050c0c78197148a0ccc1988bc5081e0eac393461d8bce05d405b8b3f16b62d842c68aa5044e106c2bd461781c201e2286c18f0a19179e0ba8b05016e2c242a785e70952003451f45e7816e2c242a7874914022c2c2f3845f07ea0fcc20683f7162216342b285770b8217442db45e797d62eec51f454f815602b42a78ac08baf088c0f9454f95362c0c12fc223178d05d60ba801104be153c1968319081a2da45bc8aab0b1a089c2bd454f8a9e16ee19d859386de064a2a7cc4d06a60cb418b836f0a9e065c09f807702a2163e04b820c8a9f0c5c1d488b50a25097e05b825f002a29242a5c6631549097e05b8b5f04be0cec1b7831706360c742068b5b0d2216345b0425f816e0d64505835316be0cd42d18b5b04be2d842c6854b0a3614742878565063a1ada2a5c16302c209740c781970cba29242f285e7075200cc5dd8095015204920bacb0f002202dc5848b0b02ea153c19d836f062e0c6c18e840d0a961a422a7c92512520d4c28d8513063a143c2a5c58d1621144e18b83a50a2505d605b8b0912522494585816302c2187412e818f06a619742f28513063a0cac194840f02ea2c44206830d0b1a1a42289c301062e102420383930a0912a61be8beb0616118622f840d07e9110e2268434881f11f4243850486e70f642a9802d0056095c0ad42bf85e20b9c09a8139030a019a138c5bd0b9e0b642f84193865a0c5a0bac2fd07d9032620483ec816f02dc00780c902ea0f740c980b704e20cec0aa852f031e1c5c2be4193816e003c064817507ba02dc0c9851b04e20d4c1ef83e307ee0cdc29a818f029605440c88299863a0c02138cb4106f61a04553417584e205d405b801701920cec1b78317063a1c642a4815503a6144a0bac271016e005c064819302ea05dc28d85d705320afc2eb851b06aa0d5c00b83df07c60fe419b85310a6a17d40c7814f043215ec2c7858d129e185a15fc017060608745b585910c79064e0b08163031e09740a782190afa1744297852b03260cfa138c0b7002e103418d836f067602dc00b840d06320c7418d836f08320324138851b0a6215bc2878aa684e3005c2068319063a106400b8161031e052c553824782a2064210ecb6b12ba258425741ed867a05840b1852508be063c12e85c1029e1cbc2dd419388be16ec2e085208323152428940c983da02de0c88193019202da0aac5490a660cf40b2851f0ba2117c12e86a281a70ca418b40c9819206640b2825d01a60cec19e845f02aa1524294857d032b089c55341558a3e14cc2e085d10b75034e0cc81610a36091c29a40c9833205840ba81770826103c06485fb0a92152c28d894f043a0cf2064c5330aea050a05bc5a302aa2d1420a83e3082a0c2c324895708c22aac11380c9028615f42bd814107be110c05b8195048a034a0aac2bf07b619240aa8015149e198c555415595a20cd42d18b6904be05540548c550c2a0864508817906b21a1c0b1854f04e10c960ce8160832706445878193160a0dec3408a9a832712a41818b0b03222c3c2eb89271246152414c8593032612bc0ba817706760cf41b984610649175e234837f067d164e2c8850f087e0f7a257c54903260a640ba817706ae164a14cc19b0bae14ca0c9c54902c605842908523056a064c25782990b270d54192c6170c8e164c32583250a1d14b619d852d0a451a2e00a8a30843b118410e81428cc7065c2e3c22702851436345830a844b065c0a1421d844a087430b44b187ee0f7a123c33707c5064629383db066a168c2e3825f0d5e091c25886490322143410c8c551519143600884b1028215ec28683091541064629385a3044e032c0648191028512c600883dc848f1bd433141918afa15ec1f1812b0582091c0c885f509611bd600886f48d5f1dbc293833507b6168c12f87490d5e192439847998af614340a047318e622b4c2c6857b044e2a32398cc55015208643d087308d5f1abc1ee4793948a1e2e0cb8bff0f0b2fe40a1476f8ede149c19a83db0b46097c37a86628edf149c19a83db0b46097c35786638c92198a3a4c17906b21d2422f833c8cc7198c56642bd8af615dc2fa82bd0d4a17623adc09f00591d260b1852504ba0e2a138c29904e1151e2bd8547043205440a647478b1a15a23a2c37d06751cfe13c8200823f053c0a5811f0477092c11d4723841607ba283c2cd025107b60f6800f0a0d1c061be86808a0f2da42838b45082a19861ef8a7d07fe2de2283c661057e141c31e466182c2063c0a78219057e15ec283c58d16f10afe20c8aaa83db1c040f68013002e0f743248661057e051c62a85071656133c52145078e7e)))) (q (q (ReplayFast.packedGroup 6 0x5e40e7837106f21df43bd85c30b8a16342ca86a502610f0e30185ff05e60ba42a4837b10ba14740c2878082ab180c2ff86330f4e26b4420883b0b860f0c0aa8c508faf10541ef47d5802e0c623e9c2230af51f4617982ef05d20b844b347cf92aa24bc0bc88a28f9b14042788bb5035a0eca3e4cbbf11951f1e00883168e9f005418b4737801a3122399c26902c90836008820c816317fc2fe80b08cdb26240fb89928a13004c623423985de0b8411c830f0ce219b20fbc50903ee16ac3a0472d800613e417480ed1881142630186010bfe1cb42d585a5102e206c28487328e5b17fc39b87c70a121d3c2d3872c8f8f18042ff88830b4e20423e1c2f305c207040de801302991d6e3ad898c8f6b180c2fe82f305c206f40dd83a30a790a7e17482e1053e1cac14545778b1a15da3d8c11500f11ea630185fd073614f23d2c2f305c2005400b81c28f3b004418c479b82ca0f0c19f46578c0617fc32b4783806a1eb23b7cc5f0c1d14560548c46816f02dc28a47618332050a3adc9930ba626423a4c9d50ba6274a220c6030bfa1d0c22087608e870f0c30185fd0f0214ac3c14739801e052a342c685078618d22afc55f13bd1cc6006802c81d70bcc177815b001e027c030800701d6022a392c001014e0794017471f8966127237ac03f000d1bce00b814e8da306fc0e0801703b20532291c5490a451a8e24980ab07e51a2e2e885308cc71634288454b831e057c2a5460586f60cea2f3c31d063117561c085bb833a087610e81608b2305e40b1454f844205022a5c673029d14b6206809a8a37124c289c0ab07e9143615481d705ed139e2df85b9096e198a257c91312220bda221c58d0acd0f4e1e98c3a8757115c06b437f882a0c220f6c3cd062d065661785d882eb11cc37940b7863a103418c40a18142000c0ba80b7032a0dcc1bf8161043a0e040f68a4500262c142e38aa083db07b42e3868a86ff06640ce81ed148a004c58241ed802e005451f41958bce2c240cc8143044e2a92050c1750142110c0ca816102f207b410ec33b0a3614d20f6c37b070207b20cac1750142110c0ce8195067614b41bd817903db29145038bbb015602b41d5419582ea02842218195015602b41d5837b0d0218120cac35902ea06740508443032a2eec1b98a06832b0dcc52240a18b7605d405081610a36164c29a40a182ea02840c7814f0432065419d836f0a5e0c6c206857c832b110c0508175031e052c0f68151033a0c0c1ac81950a920644288831d088a163418b836f0a62175410e419594962eec50640a182ea02841bf8155161606540a1437f82ea02840b081790886149c0ae851b0a6a14cc1b7837f07020cdc2fa84e70a2612bc05580ad0b8e1a8a257cbbb141a110c5dd88a3113e22840ba8303095e10e4069850c8a2706fc45a88b9062e0cac1948555081e1eaa286c72f08121c92273c1750142058428d85350702110c51f854f09cd02860ba8443031e06640ce8a3f125224942a784e706760cf4296836f08be05e41f98a010812101c5ea80a10e49139e1ac8bbb1401110e0ba80b708862cfc243c37b0d022a92221c175016e0c0c4a3894b08862d6c2a481550a6a0dbc1bf8317095e0c742c8850e888705d405b844316120c0c4a3894b031e052c0a781510432121c206857b0afa14bc2ea833b16b61644257448786322d6c18e8190888702dc0ba819902c205e4505854b149200cc0b9832d013e018c1a984e686e70dec19f845f07ea0afe2068bb683db0cb41b983e7063105d60ba82bf03da004c00b8a4f168a1c0455541ed857e143424382bf08862d1428681750952293c5dd8a1102f20d640f684610679110e15f850d0886121e05580ad15a22aac12f8b348887256c4ac8b6908860fdc204840714fa1c945bc83290b1a0c642b4840d040a082c2bd871f1669110e1f9872f08be0ca436842bf82ea003c15f43ab87562a8215fc1750a1a121c15f80ab015a18141d5841b0d021d0c1be818f0372290c0b2826714650eae563825f16550afe24381750a1a0cd40ae856d0e92110c20382ff05fa001c1d586f507ea117c249833f008e0dbc15f80bf081e0294016802b02b2035a1d5c1b91776284c506858d0755110e28684870ada0fcc22f833d06a6110a243c50d0e9205741b98409080e0bfc17e8487062e144c15f88a08e5f0fcc1f8841f081d1c9e1c980d28e4b103c282842507e91c662de85b9059e044237ac3e5089610d427585e50d5f16fc2db82a70b9d198e15685ce890f117c1f28689067d110e1f983f10602121c22145138726144c62285ff0b6d187605682008a1b05d405b8b5f016e2d845ad85e70b1a14322f3c013002e292459f85478e022a92286c3ab031e05842a3840d0a1a2cfc20d8aa48a1b0c6c18c836f063a0cec28d850e8757052c0a7815104321c921b9c32d062e0dbc19d824186a60c0211ec24105b608f20bac61d0bce05d41b9800307562d14254800d149d0eae00183ab09521434113800d1461143600181430a1a063c206841b07ea117c19f836f0a8a17442bc8739154d0eae1d5822715410eae0a18197001a29121b9c5e706e60eac05580ad15a22aac3318b3487570dcc0ba8b450952293c3a48bbb14210dce2f3837307551a8e5468a9f0d3b08845e3437386e602ac0568605044e106c286460594c62ab4546863d153d) (q (ReplayFast.packedGroup 6 0x51c0af85d304da243438d891e82bf074405f810d068e1e5c170810705d20a4413780ad1782051c1b786010bfa26c438d805309e2140405f8527076a0d74003414785c20bbc5e48c1d047d043e30185ff05e60ba440b87f70a3a06143b8410d8f2e0b8408382e903a20a4400d86030bfe13e4086810f015a09bc6208817101e1b1c2d280dd124104363cb82e1020e0ba40e882910036014c29380bf0c060bcc5e4839d0eb60704086819d0cae1e5414d87aa821f0fcc0298527017e140427883b5007e0bfc1a740ed817e13c4170810f028e083c0af810700a602fc1b787970c0617fc27f84f105d20b84389829d0086124405580ff01da1c2c1fa828d073a169421a8625136223f44c989810332073a14ec6030bfe1c4c17482e1052224842d386f8841f043c02985270806074624880ab0cd20bd20a3c107017e13c4170814702bf04a409280871891051e00d80190a3217f417982e9028d043e08385fd09e20bcc17482e101b20494087801b003214640a3c1850db9043e3cb82e1020e0ba406c829109e204940298527017e0dbc30185ff05e6043c0a387130df209bc2d38623136223f40e7815f030a1b620e7c6030dc60c2c3da841b0c4a27a20a3c52b0a9227542658988821f1e5c170810701b213c409280530a4e02fc1b7860305e62f241ce875b038204340ce810f0dc5041e02980bf06de1e5c301860109e20b8402d8bc9073a04a408680ed028e23f44f48921022a041c08787110ae215bc06541078f2e014c02d8bc9017e0e74086814711fa03b4490811513ba13c417081290bfa006c00c87b90a32073c36e83410c7e083c0834147817e016c1ce80ed0f2e014c5e4810d008a0dbc0a389db11ea245c2e981150efe02b403c819f000e003c4bc4147817e016c1ce80ed0f2e014c5e4810d09e20b8409485fd028e174c00d80190a2e14642e181cf11f224741a081150e1e1b742d5820f0df9051e05f805b073a03b43cb80531792043427882e102520dbc30185ff11f6247c08a89e50b860064389810f8a5601e2076c0ed05e9043646488d1119e174c00d8549118d014e05f810f0c4e014c05f84a7068e043417a82f305d2051a087c053017e129c1a3810d05ea0bcc174810f028f061427c82e918820192087c10f094e117c08682f500b61ea447b8bf71235043e034810d05ea1e5c12e810f00b618cc33b87a90f4a278c48d826b133a02b4355410f84ba02fc2538347021a0bd43cb86030a020bbc170826f0ec602b45e0823f000e051c00b8c3680a702fc253834708be043417a879705d20b842af80690cda0a441dd839b03a21ed4029826f015a0a745e0405385e60ba40c4850100d2029c27c810f07a22fdc48b889d00a624221e8c2f305d2062447a88e91132014e0bc805287770bcc174818905c20a44278812511ee246c4c683d1022a0eec36b466d8abe129c22f810d05ea016c3d488f71236045460c82f305d20634319455f817e157c313c05b0f520e74465455f821a0bd405f879709fe13c417982e905c20a440c4855f12b60e8c1cd88b1117a230446488d1112e10d4136869302f21db22afc2f305d206243cb82e1021a0bd414886030bfe17f43b186270f6a14fc4eb898d07a2157a313c6010bfa160c10c8797021a0bd43b186030c4a189c29f87568c4f18042fe8583094e16041f580bf068e0a72253c10d05ea02fc3cb86010bfa13fc27882f305d20b841a78005007e00e402283f503120a44253839b03a210d40c787b50b061d8c0a281650cd9129e27882e1024a23dc48d88cb022a1bea17ac043094d043605f83410c4e02ac33440ed8a0202fc1a080ab07ea0d0c30186010bfa0bd427f84f105c204a408680fb01da0c4402d8435186e160c0a387b48c4f02fc1a087970c0617fc2fe850109e20ba417081250c4e016c14886a50ec61d740348c37031e05944c9890911d2045437b47638c0617f413786250f6a14fc1dd898c8ebb1a943cb82e105d2189c02d82910bfe0bcc3ae89d713c626341b2818513be0f442e187748ebb18042fe85830432016c05f83a303a21ed431281f3117d1a9631384f1017e0d0427f843505fe0fb2313c4f105c2049405f834306821e5c17487a9073a23dc48d88cb022a189c37d8291051e05b405686a48df7278c2ff85fd0c6626341dd86f78dee1bec2d286fc841f0ba4170828f015a0fd418886aa817f1e5c17482e10bf2083c148828f008a0d34313805b015a02fc0b686a58f4a001a107c5f9017e1e5c17982ef05d219c40c6820f0c6701140b746238c0217f417982ef05d20b844c6826f178208643528bc90b021894319840d0c4625aa352c6a513151d3601c80068d4b264c3ad875d131d157e3b887750a2e1da2107c7cf041e14a610b861c841f0ba4179818505c20a4430186010bfe17f4177826f041e1dac3bb87710ee61dd43b185290abd19c601c8365069917ce0c2805e86bb000c3cb805b0c0617f427f84f105de0ba417080130f6a08fc21a853f07ea12441488bc10ce209bc3d7835d0f961d343c7455d8aba17161bd893c8abb149c19a850109e20eb42a4805b0c0618042ff82f305d2217442d855d109230e40c7818508820bfc28e883a878f1d0c0b04155878e05541ac88a4878f016c17982e903120f1c1bd83c303a90f1e17982e9031218042ff85f311560f1c4c688950676) (ReplayFast.packedGroup 6 0x140427883ad020e0752036c01905e60bbc0ad800f00a6140427882e912aa256c4b189530aba1f1c1b783b301ce24bc03680bb0319039e4aa82f305de0ba4170821d0676063c1a98359184600cc07540bb80a6140427f84f105de1f1c1d9809f01ae00aa036c0530a0213c402d87c707661f3401e816c803711cc1f0401980da0064076895a8033006c08680e70606180c30085ff0bfa222442e8753048a00642b68581061a20cc3048445025a19f432580f70176210207bc3bf06450066280805309e217fc301801b021a21741d980e700da256c02986030bfe02ec420801906b2251200cc32d002a00642ff85fd0c120c644538749177603dc2db40bb8c0617fc17d82ff0c1205dc432401b80a6251408e801b021a039c4ad8189017602c44f340bb8ba616944f28bc90176271a0c4c06d021a170c0588968823b0434036805312b617fc2fe85490a2e26d44e885c313aa16dc22f8338821b0dbc073810d002a064a086c95b023a0e041b780e7021a231a07bc0530bfe17f427c84f107d61cf424c80f70b7105de2ff86010c0622244e885610b361f0208ec05306de039c4ad89b5021b0cb418b87a50d09039e029895b01ce041e2e2894481cf014c28084f1075a01b44ad86030bfe039c42e80ed8a92254a073c2e905e6016c0c280530a0213c41d6806d12b6039c28e81d505f618d44a940e78bfa17fc07385b708be0ba4179805b030a014c28084f1075a01b44ad86030f02152435440e780a625144ad85c505d20bcc02d818500a6140427883ad00da256c07387430c821f4428e85c303aa0bec31a89d081cf016c036895b043a30e44c4406d80a6256c28084f105e60b844db806d00b60eb42a8898b01ce02c44ee86450f8606f410c853713b6189461a899a81cf262c0c7819d18a62324009814a80db256c07389db01da01b44ee40ed92b6039c4ed8053136e13e427885a30ba603b4083810d092e1d044e6410d81ce276c02989b7020e1c5412e85d305de0ba4294877e820f117c23884771386144c48b40ed92b6039c4ed8053136e174c206857d043203b423884771386245c05588f50efe089c101828312f21f0c00b814a81db276c2e9840d0afa086438a825d07c6270c5e0877e81cf014c4db86010bfa16045e4840d1386039c31789dc81cf270c2ff85fd021901b602989b70bfe17f42db85b908be09743cd898b0e96266c2eb88f480a7014c03687a912b5014e49e80e700a60ef4076841512c903b630185fd0ea2256c036c06d01cf014c4a6406d81da01b40738173023a041c2a4851f06a6057c0bb87cf00720d3c22f80ba82bf01140af417781da041c2a4806d0036174c4b2415f82de0d3c0a3c25d08be16c208ec06d01da041c2a4801b0ba6170c4f285490036169405d4109808a05b2083c06d01da014c30085fd13a2170c08385d313a616042c1840d0432142c4cc8625077a25dc5f38143118e0e7432040e780da03b4083805301da01b407389c10a9214842e189c681cf039c084806d01da02ec2d28524821301b42fe860101ce160420683530e6a168c2ff82f305d20b841a78043007201141488189078a16ac21e40e780da03b407381090ba627942e189d30a921482084c01b0a2e0062073c0e70ba6041e00d80190a921cea073c52313a501b603685fd0bfe16dc4b4406d828e057c083845f01da014c2ff85fd09f213c424d85b90ef21d2c073898712ea09740298165031e0674462803f002601b40a740e784ba073c12e8527041e039c48a8403123a19e4331850f02a20c742ff86010c0622241f18bef081a1efc0fa870481cf0f8c0b283e102c603a40738419082606740cd84ad02ee05e408e8631181204241ff8962841f180c30085ff131e26242a4858d003622245f787bf0cc6143c1f181f50aea1faa0e7c91f132227944e98549003603a407383e102c60b0426883ff07fa05dc0bc85db0c5604220afc10708be03b402985ff0bfa13e427882e905c2051c24d85b90ef20974145805b02be07cc0f88219039e27244ba89c1138e005c0a6854902a2198a0e7c6030c0217fc1f183e1039e152400d857513ca2fbc2b08888839f27444e98bef0aea00620afc96f1342265c4cc899f002e0f8c2a4858d081a179c2874147820e117c029872b139627a41f1841911f9041e22f80530c0217f42c0840d020e0f8c4e541078c0217f42c18581081a117c02985ff09fe13c417085b90ef21cac12e842f024a041c3a586250f6a241c4738bf711760e7401f80150129041e27882e1024a0bcc17782e9053e08dc083814707c623145fb84ae828f0e7434b410787c623c2076c8f500a6270c30085fd09fe13c40768107122e051c21889db0e5627742e9801910f219341ef4147820e245c0218053138603b430085fd0b061cac10c89dd028e142c4cd41478a4e18944bc80cb07c6050c089845f18a602a414180fe820f014c4e180ed0bfe17f408389dd021b1cd42db41078dc2270a076c6010bfa103420c858113b502fe20c83e280a725540e88053017e152407681070f2e0ba41708291021a275448a854913a20ba42ff84f90b861ca406e8c410d91043e0ce8164821b1e5c170810705d20a4402985270c4602fc2a489d504da245205fc0ed00a6041c29380bf06de1e5c30085fd05d20b8400d81d1052204341a38341021e09bc31180ad1782))) (q (q (ReplayFast.packedGroup 6 0xf461e886f28c57004c315424d849a035a24bc4970a010bde01e82f68cdb05e40b042f3807a0bca326c1af0a89101600884048b330b2c2cc46258592193221bc03d0c490b5601f843682530b5409440f9808203e2044c0410111096e05683f08427096c10946698056197e12b80d68caf0f3c0534655808a0d3a073c4f709fa0f2c07344a1806a0d94077cc0301de0d3a24fc4a109d6127a0c1c2a305ba09f40c1464d8b6a135c2f740db81b61b0a325c039069d01ae09c81330dfe1a7c035879e8c8b0e8c1a846438ba615f2320c17302dd06160c28066883b190c32a841c830b04e409a82e705e206140c6803700c1096611985e10b0619140ff8003029a09643204645846617842c18c0b09a309542684641846617842c184d1181518fe20a86ca8c6b176c0cd45f385e20b9c09a81390be518c60eb818c84df12e413741fd8152138c09282d905b60b34163821703f904be13a865f040104ae269842e818f04bc0958417018d18ae0d6814a8a6b067429a462789be0492312c1b302e1188e18c83cb063518861a783c906a11826196879c8c0702a4100824904050b061e4820f07ea0b041f9423184fe08c45e04601850215d42df45ff827204d4030453d8bc214f22fec1af0a81179e20b86ca89cb105c1f14437827204cc00a839d011903e605480f881870bb409c82f1026e030a219c5c30a4902061e7808081770944124814c812712cc26980ba81230244000809283170a845e04187830e0b940c543d7805e00a422683d703350f0621b84ed086504a62728128824f02b40938c170405049e05682cd0782049c26c83f48bbb11d41f045db88a6112c18c45d989d613dc1d9455b807e0e741a641ed8ab607b461d45c980261b3a2e2c3a3069916ae20b83de8b4f0f342aa45a5849a05322cdc24f0311163e22c85808103076c04080a68aeb0b4c16486768ae30b2c16186768adf0a9c0b7455f89c20b3c2f6455d8a7a15462a281dd187514e627f863b0a570c5c18d80d189a60342294c5c30ad514763b785c88a3311c41f045178c6605b416281d90311130e26180b48a2712fc05a450d889610d2285c5c30b5d141600b83168a03004c0dc814e89ff01141a644f987920eca278c5830b12134622785a0895f13842f744ad89aa129e26d83f4892f00f40d683c780260f1c059445d891e0fd2222c171054605b2220c005008a01041f8871f07e910f60d281e703c6052c000816c882706bc0b640d1889a03421e2c0170789103e13d816e878b052c1e2817088070d8c195819a87a3011400b8677078f052c1e2c16d0586092c19143c382e20c8c0b643c1859a0ef626f812887770e0419f4339835e0d1c19c835d858e04a219cc1af068e0bbc0b882cd06710d1e27184e50a890ce602081268647077c151818885e7004c17940f9826604d414180f885ef04e409982f3835a022a177c1af02e200040a742e987aa1552170c4df02450b06225829f89b6066a14ec5e10b010a6e29f85450a72052a14ac48f069d0a4e019809f07620a36030826f855e3102122c03f069d08fe12c85a0842b137410a42398126023c26f82cd0076049210ac2cf0afe17b20f0c17102da0a8c0f0818c842711742d0420f896a12ec1f941f780f21b4c0654019803214320eac0190e5d073e00c840e81a300640684021803200820dec0190bb906ee00c8c3c83370064282418980320bda0bbc29305b20a520aac21505c6084a096c52302e605b408ec18f1871043613481f0820f0ffc1f040f7881a1b2a076cc2d0bb102ee1f284988163027c0154089851205ba036c41907bd016e19f836f17e60c6a029c21f03dd0066029894500b617f42ff85b900321f4202dc01901620bcc17782e905c2259c0ae82890111006603680b10032016c2fe86030a7a180427f84f9017616045e4830d01cd02ee03680ed003202c45da82f305de056c30185fd0a7e06cc02d818f0a7a0dbc05d88c700ee00442c740bb8b4600640588bb500b602ec2fe86030a7a014c17782e103ee1cf407b87b3047103b605d80b1006e016c30185fd003214fc0b380650e5a1eb2036c35300d902c630185fd003214f41b78c070bfa180c00c853d06de02c417982ef05d20b844b385fd0c06006429e836f0e0602ec076890481ef014c27c84f10e7a185424e40ed85d20bcc0c286030bfa006429f853d00a6140427f84f909e20b84621808103760ebc007832d022e039e2058300811317f42ff85b904ba16dc22f801905e60bbc17482e10112039c484896b0fda22f45fb88e881cf17f42ff85b7011216e412e845f0c06006429f8bb50366241c45d8bf711cd02ee036895506b20b8417482ef05e6308a036c5fd0c061a0c00cc06d00320bec27c82f305d20094076818501761f3c0338c43188102ee280806d003203dc02984f1075a0ba417980ed030a009417d85ff0bfa02ec1d880631886039c00289b9131a26b43e48beb0c420f0205dc50100da006407b805309e20eb417482f301da0614177815b05f618042fe8107088205142c180bb078e262a05dc1070a0213c41d682e905e606143018601017604344da89bb137a15242c68786821b0d6445383c31149041e28084f1075a26e44eb89cf02aa277a07bc32d00d903b6036832d00b503ae01b806280db014c036894481cf140427882f305c20ecc0e084408177) (ReplayFast.packedGroup 6 0x1ff65aa86cb14e91c6e0c7830586f630e2062c37d099e031403c41df86fa0c1419d85ab063a1b120ddc003000a0df408a833b00ea01e41a98097031e05b40b88445029e052c0ef818d049606ec03046858a920e1c3dd464f81b207ac61441298e36305c09485be8bf710f42ab45f7882e193c2fd85f70a3e0f8c19b8628851b1a14146464f882e0f7c06383e3182a18a426484a306420c7c32747fb969a02ac56447d9843e2c223e8c21f14d9165e0558a76825b2d740558ace80bb01742cb80ad0fbe165c055805d025a1fcc3ec80090fa11f6653387d913d904b602e812d0fef29ec3fac009141d04b602e85970fe602ac002812d0012082c4f789f311421a0c50b8295091e0d7c1b182ff06a20fb4357836f188a1a042108a14825b298c53787ab0b2e017453c89ed14c602ac53380050f8e29b408a828d025a29f23f9ca13001229fa3f8caad14c618f454647ef843227bc5018a11043e0bbc50047a9822a1ea22cbc05d0b2e1fb6505800914ed04b61c3812d009e01d23f5cb1d1612128452447e9952602a455d47e789c604923f2c36f0c211f8e4f7800914c51f862f085be8fbf28143eec00914e11f6e1b186ae811302241448667092a18c415885bc8fb3099c2c88a7a8fa318f44f947cf9406002453747cd84120b5a3e5c1b90535165e3e580090b2d0a3600180050519165e2cb8a628f9701742cb89ee8f3b0f843ce8bd88f932b042508a328f8f29b42508a2e8f8729442508b108f83292c2508b0a8f7f280c4f584a114011e960f18c3a8bff05640c443e98bc206bc14d42af84321db2146c1af0e1205b40a581df031901761b285ff00ba02ac146405d8ce20d941f4836f055e01743d283e9055e000c3df826702ca058c5ff854b16111efe1b2864b16c22b2c24a8a7716ca1ede1348bd88f4b19c41b283e906de0abc3d2805d8f6e01745528097022a01d23d2c7a501b21ee60f580ae8f4b19c41b2864b09aa0fa4034830301ce0ed41578b61163a1e9456547b7965e02a456543e986060fa23daca6715822a343d9c20b00a51ebe0cb8c4a8f57087c3d347a98836032a3d3c0050d491e9605482af129229dc5978aa50d0a082c0298b088f3f12541a8479d84ba0e2e22f838b0ad51a2e1b7868a8943000c00284a0855f0d94157479b89160ed2077c67106ca03ba342c0030d0a06bc3cbc14f0496052a2cbc417000a165c3144795843e032a3c7c3870c5101c631480cb00e2050a3c3c18f0ef3178429f476984ce058a35bc45f07c119ce339814c8d2309a40b144b9845a053a250c2f7078f06b41e38674855f00141a680ef86de192c22f8307063a1adc1f0405d800a03bc0318061055e01721f4c3e90972027c25040ef800a03ba25cc3e901561da21f4c4b90d220fa22ffc0050bfd0fa652488b5051b0d94325848508f60fa4146819b0ed70ccc18046918d2212e61b2809f000a192c25c82928d2329443bc8a2e83fb1dac05481fd01190a661a98298811b023427584ed05260bec32fc09f0006197a1a0c28502dd07f60fe8341015202b40018005013e022c3c3869107920bec058802d04ae07640ad80d7037213b41d647878006001404f808b0366039c3bd83ad052613b417d865f8162197c0164691813e001434883b08ef713ac27b83ac89371d8c01443418ce202a41b283410ef6192a1a0c64b0742027c05480ad000a0d0424d84b989720182260c4c10b791e061198674811b000c002808c8aa317842a8853c8eff06cc0b6477d882e1b3a3bdc4810525023604f8bd7011a0b44092477986ca1dd6325877388be041a3b8c4170c91006e1ff801a8ed71dac05680a9149228bc5238a3308e61dbe0838a508edb06bc0a7476b815a1da65248a450d8f28c41b284170d8d0176620805d0972192a3b1c0d708b600b2097c181025d1d7627584f5085d1d6e0bf816e8eaf135438f4753881a1c820fcc00503f10b2e13e8203059605c23a8c275055205ba3a5c351069a134c25a849a80bf04d409c805e8e930e7c2f64743846605220fcc155000607e405d816f0552085a3a0c155042e0a141248bc08e7b02b40aa473b85960062375c42b07651b9e2bf85bf0b6e0a9c60f46858006001438481af0cf2053c0b882c303110d861b086848d83053c11d814a851b00e41b0834d079e0a32358c2c30e75037e2c687d281b71b0406d86b101be1baa06dc0e101b51b0636087b701ba1b9a39dc2c50de51cbe20f85db07e10a7e1a88621053d1cb62f085b68e57003c0ac814c8e3713640914713801e045a151c37b0e05019e1518066881f00dc20747118b9e307c2dc470f896e172a384c1af088916be2e885ae8df702b437d470582e6097431946ff8bc2160a37ec1af02951bee11981fe8df30e6c1a8852b06991bde05681fe8dc709b45d9428d851a018a36ec19914b11b6625984bb069d1b5e22f864a8da700e41c7836106991b3e185859786de165a364c2850c391b1e01c870906990b06247829505820d42361c4b30335166e01b8c0b081e166c14e46ab88be026a33dc2830cf51aa65ec8a2e8d4b07cc0fdc14304ba07ea2b4c569081a08642c585868d3f08646054697843217442c4440f8302103a349c4170dc11a161b3819a8d0709ac0f8467d81a20d4233cc17f034e05b228bc0450a2d100e194840283c301140f043c5878a1bca073c3c901cd)) (q (ReplayFast.packedGroup 6 0xf425c475b806e1d6a33cc0370cf102c600680b0858f010c163449780861e7a17bc49700260bda398c09f0e611f0600a86f48063004c01847bf80262eea33ac0370f4518ae33a862b016612e4161823a834f069c0c447bb843e185a3dac5e105de0cbe2df832f0b711e760f381ec8c0b005c17b803d0c091c6e10a829a8973004c0d682f709721c6a0f1c04503660e8c0b6854109fe078c1e946178c2e07ca3b3c39b0635185e30b8142878f004c17b803d078d1c6e31581ad036a0f0a388c0390f450b5601f839d002a0b52139c01504e508d60cc8a7c836b08d40da814e8e1b105c5db46ed86f619fa356c37b179d1a9620a86e08d1b13742f541fb83f62f6a342c221044907de08a81f68cfb000c0ba4673843e1d82337c26d17fd19a626e85ee8c6b09b438a42d5862e0b5418d41bb83761602313c1990b8d156e20c86e085ab0b541ce867d0ab5185e0c7825d0ced14a610585288c1b0b242f84605835a0f122ffc223186917ee133826b165117de21480ae8b33082c5a3454b951a02a454f452b87020a9a274c2a5021512be0bc8a148943099c0874499833a30e2237c55d0aa213742184467870230e20ebc25d17b103ce07981d68763170c38643a78a921bb2028c17300a205b40c78072872b0e9c1ca819a86e31eac3d78a6e865f12dc24c43058cd200b2177c42b074a0c6a163c495069d01d6001800500e90a9e0cf8c38847329c40548a66804b10b41d481b90a02172411c8025062d03ce001843703660ea407987c48527099c5d9428d88460cbc18c428b8b1a10643e940758ab60e7416a807484e70e7416a8538849f000c3394213843e2f9a0fec00303f3099c3b4854b02c904761b7811c83af000c00283a9086e10b40d98095058e189a0e5c21f0d4902360018005011906ee2c382cf095d023636c863480eb14ac1a8405d954a02b454f400b801601d4554400b80ea017400580ad16b9002e03a800b1665017603a800b00ba0c0c5998b510c520df40fe87f680eb0174181808d015a02a403a8aa515462a34239833f067a0df41ac81fd13dd01d604680ad0606072c607807503fa04c60048a0a80eb023405681cb128e04c40dd8c0f1296002403a41cb826206ec0468303082e11cc26781fd0396041c04681310606105c26781fd0fe5072e2398be113d906ee04680a9015a2b2c533841703571b2c569413180ba023405687fd16990236005808d153d03260838b36811b01740058b2d02622cbc0558a71001228140d58a43011a0dbc19f833b08be0d4c1858293081a03220d5c00b02622cbc538800900ba2cb40558ac5126224d403a41818aae0ba40b0c1e903ce00b2098c00b082e29c41ef83ff166d027612785a080eb04541be8beb0676119c2378355099e01d403c84110396027413984e880cb1fa405580ad151d002e0328aa900ca002c5ae80ab159e2dcc0988a7b0c7a2c82098c06500162d740558acf00ba2d443d58b0d094206ec52640658016019406280d902621fc454e413180160194062805d15462ab4531800517b209740b8818f154e04c451881b3060a2aaa098c37d0c2e2faa063c40d099d031655280ab1519019600581eb00ba000c0638065030203140b081ab04162f6434181ef00a6099c594821904462c0458f8b270262053c38d8b228357000c53782670ed205940f9854b0fa105860018b1d04ce1da40b281f30a961f62062c05d0016031c032818103d6000c0d580c501562b0c3da8a6704162f640f782690432088c56b814f15aa063c098830515a103160058003163a2b2c2cb820b001207bc0298a0b04322c240a7818f02c203140b98a49076214041a9860516bd06ae56680ab16b5060653a8b1b0c7a1fea032c0c7000a05740fc821305161eac032828d04162f6400481ef04ba08640b7817103ae063c06287bf03021f040d58305161d06ae00184a1029a06ac45a85fe851b29b40dd87c680cb0574293828d04162f64004868303de09743f7821904460bbc589892500ca2c52146ca6d11aa0a32145c1f90e7a031c02e8a7504161a143d58b06842707e405580c70016017400287fb14ce082c5ec87ab03de09743e48171031e03120fcc15d018e002c02e830316b62d344a487ab16121fac25081f9051a17ec1be81bb038a2d7c56585490b2e082c3dd40c780162d840558ad305162c9413380c6826302ac00185e102620fac23e829d1816084c388824f05b2168411b83330536166401740c7800607cc3568219043e053c5884065800a178415386790502166c1f580c70b6e13dc1b584c5187601940b3853e854f00140b8816f03ae17840d885bf07d6166a145c00b16c202ac569805d16aa1eac58881bb0f8504c62f085bf0b6e0a9c2e7828b183e13d416d85a10dfd031e2df85b704f6173a005c00b1552002c5b985e714f5002e005805d0f3a2a8a005c05d0ffe1ff420b83df0c5230545db84cf018e0f8c1b88379094611c400583ff017a19bc5288b7900a608642808b10801710fc0f58a790bee29bc53e88d702aa2a0c274860d0142002c3468a81009205e434381310bc2061c2b187668ffb105c3fe47ff90021ffc3cecaad14c6041c3ce84711561200602e87ff15451e7610583ff0f391a1602e8b4f12820c0c250828d148e2d4c2fd81c50d091ffe20b87ff0f560f7c26787c307fe1f1a3ffc41700ba) (ReplayFast.packedGroup 6 0x17c0b8486b90560d04364460380820a0c34a860302dd21a60cf85c690cf123c1a4486593d605e452645f39426082c4f6445588520e641c681670be6115418c80030985218e1ac85228a3f152428f486181520a0c00c43b789de0eda1dec00d0066027c04542d1850a30340028200810b01041448667000e03fc04282d10779217e5b0820b165d21765568a9f0416298a407c80f02b517d60db85448bbf17d42ef43b7873e15720cac5f5032903b62fa82b901da0eda42dc66903fd216627784fd085d215e1af816690ab1bdc334c6a7178104661c6811883a7074c61c45878b0e160c16486688d4f20340a780bb0d4d214e01f82c090a30fd41f9826f884a018e2048166804b004c012406180c209bc031484f846631522a6c6a301560a9416343558a9a0d5428f484d87220d32405c31910160c5a41ac0391069166e1d2859a909712ec0b3484986de1f1a423c1f3108b306c0b241b5802606d2421c1b705360b3c0a745bb86fa16ea3c2c1990f0a059201ac03501fd18de27e86368fcf088c3f34841809a01da1a1c00106020d0c18b483f885204d20ecc1d905d60b74178445780720b02129c0d708ae09341294719850a006610080190405130e1f983f108f610840b342a589220d941af83630086101c0b380fb09c617e207dc0ff01f60a942614019849219dc31985710031154e0fa87188a7b178429e855d0aa60f4a41ec0450581057e0b9815e86bb03ec1ae80fc8fb7125416385e10fb520ee2e18442826b04d41fa471b835e1c6c3b64839891e0fca41bc001106b0d941a7483387e211ec0104827853a11543ec43d181360f443f847d186de19c2301c0a90402180c00c467b808231541a0867a8f9309fc2df82cf04051f1e00881928ef7076c053475789aa0eca2e6c28f02ee0b140b6456f8b9a0ac42b7475585a617b2397c2dd0bd90ebe20483ed06020c343f884f709ea13ac1f980050006002c1a784350ef60ebc3978b050e7729cc5958aa1043e1c8c5a3472f8a0206e42bf829a85870b0c17346f993e62b0c0bc8ace80cf0a9403346f19686281c0bc8b188d87002c37a4427884e0fd2358ca570f8a2e1a353c2a1058a04e2328c40702cd19160bc86870b52058a2f9c4590796059a2cdc39302cd14e61058a7a8a2f29ec0bc89ec899312041a7438989920ee419b838889bf1c8431184d502cd136626c84df013505660ab815902710f5e17e83d70631140e1f8875707e913ee1be869889e70f2c1ea853c88071b4c2408166834f080c0ff86b1054204e202fc05f034d0f5e02f865087a3017c3e843c580be1f1a14fc05f053d0d0602f83408787017c3e4439580be0e52046c05f01190b0602f82c086c3017c1b0432380be166a17dc05f0df10bce02f83d681a3017c06842f180be0f0a176c05f0a2d0b9e02f832285bf017c201423780be14e20eac05f07a1073e02f83c48033017c00c41bd80be07520cdc05f039d008602f80208313017c622418580be06f20b3c05f033504e602f8188826f139c100413580be0c6c26a862307e21cbc3614133901a070208cc32906be0d34000831681f300fc32240c3814e046439d40c18bc21bfc0a2853e80d710a4390405f80be209c09c8185026e003c17d802a80bf0bb417382df0186000c035823700be1d52035c0c300060304101805f8be603e409a8139104e300c179806909e6140c09b866b075e00dc02f84fb02ce0a1424e82f100d5030637881350272209c60182f300d213cc28181370cd60ebc4718133124a24ec499837d099e087c06086a682671bc409a8139104e300c179806909e6140c09b866b075e04ca378c1350272209c60189408267238c0998925127624cc1be821f0de10bc609a8139104e300c17682e705e20b7c4a0890108ee259a2f9c8270be6000406142f3904e22d401982f30be5209e17682e705e20b7c4138c22830b04e409a81849063123c1cd82591025171601f85c4905f0dbc2fc42f3801a04e409982f3018520b6142820290570a145e04829870219fa413c00911a9209610c82249047086412e8bc090430884391481f84ba1ca240ec35902f210ca193c19d0a6d01ae09c8133064e01aa02dc00300b51bd600686f490370b2414848198ba614c240bc257003d202e26d843081af202c06b418b8466062c37d481589ae026a409c09b0fe2112c26d8434902317342e7847d097a1fc204ac03f0129203e007814e901b05340ec814e822317c408884dd0135094e12986f69017114422b83f08fdf160c26887ee901309b41348ac48ca3112c25e819a8c1f11cc2388aec88f3183c3288478900f002c00344c5898a173a39dc1db02d9144e1558512868309241a0873b18191e6620a82210f320dfa097c0370ea204ba079c03d01e6001a0d8ca3914b611dc53041a78362069a402c43d0a7d200e4008ad7159611c45644801985611dc23a8b4c8fff2df4568847716a51ff61ee841716911fee022827d184d1fc605683f28fa31b643e847ef846616223f5ca51155a045456947e78832032a2accacf0b862b4a047cad50ba62b42045c08b0fce023a1dbc297076d0f661ec85588fd312fc62043b784860eda3ecc29d013a302a3e8c44b053d1f26259844b09a6066a3e3c621188a0d423e2c197033a2e3a299c5d10a651f0e01c804313e5021e04380fe8f3f010c0228ac28973))))) (q (q (q (ReplayFast.packedGroup 6 0x88c0a7872b1692063c29984f080db002c02981eb0e75014e029806d023b0cb43a7406d80da02ac08e8ad314a2014c14c8b110f2e07f4592411d80da02ac08e822d03221ecc560419180da0474116820b000602ac091873d0c1210341f584290d0606440eb80db056616f20c8cb6f01be2e0a08ec06d015604745668609081a10a406f8ad4823b014c3cb806d03fa2c7c304840d0852037c593406d800a000c02982fb0f7204740c9819100a61ee408e8193045a01b45888a510533087c3d38225164908b65368371145d01b61ff85190f660ffc0368b13162a1c8c0fbc21905dd064e5848b610f66165a08ec7b900a61e5c08e8b61163a165c10582e316c603040868b64823b0474029800500060bec0c8cb5501ee29d208ec0530f2e0474592812d81ee29ba08ec0810f72014c08e80c101422a0407b8b7e823b047407b805b170104760408a7f150609a43ab408d893e200c3854053823a01d4029808d025a03441b78191010200145288c39031e06740e78b24823b07dc08e8b6101562b4c029800303f22c941e3819283ef0234096805303230534046812d010204742cb80530006001453381f914de0f1c0e781f7145d0536040820b112104b608e808d00a6000c53c8b6b16b6082c055873d159a04b45a7814d02460bf4525811507021ba20a6c11d16b602ac566805301020f1c58f876902f2138c506412d81562b345b58075023218f42d28b1e823b014c046812d023a053407b8a78829b02044488549032215842b183f70a1e0a6428f411d80060a340408b6b0a92047410c822d029a16841f1840d06361a2c2c0414d81022dac2a4800503e609740a68b81186a16a459286410a41053622f85490b7a16fc2e085d10a3e14c41a98337069e2d52096c08d0b3204b45bf82230c8607cc31c8b80825b1664096808d00a602040018219044605345b68151112215240c885610a2104b63658a8100da1f4c2b081ee811b02345bd822316f21c8c53e408d811a0e4c5af408d8c9e2de453e8ad1015603dc5af405380060ba409680530dde0e9c03a811901a20e642fb808d042607ac0408b1115822c2c055854902aa29b4584820b07fe1ef2377c6ef16222b040558a6d1612082c5ec83ff0a3209741c58b148ddf087c37787ab0ec22c92377c21f0e461eac3b08a6e8bef294451f821f0b3b1c8c51743a7960e2d5410f872314e904b6029812d022a0e9a096c053025a0e9e1d382930b3a1eac592459d843e1c8c3d58a6e874f29b451f800909c62802096c0d900060ba40f5808100d2048c0aa805304262c445368b0b04160e9a029ca7d161e21f4029408194f6002c5a18b73000a16745268aa90bee2d7409680ad1666082c0f7821f0c7a2c345908081039d17de005889716851676554889901b201a40058b4316e6000c08a8123112a2d740568b330416182439e80ad00162d0c5b98b670bee107c5ba859d0ddd225644c80d9112a2c84034800b1686000c00283db111a02bc19686090b4a0c5c26d82fb06de2d44197869916ed22660058b43025a225e07b8b72912b002c5a18b73112a03dc096489596e6225431e8b32912b002c5a18b73015a03dc5ae46ef8b1a1bba449c3650b890e7e1cf8166816313d422880b10209222620c87a080b711c402d475788e21ca22edc5db0601197e393831b062e0cac237432f981a0a1429d832e8b4b000c002832d0c120c5c26d83b3011a0c041b280c30b490206001832d09c60c5c04085a591120832271c32d0c12197c22880b085c30cb404f88890e61048e170812309c60c6a211c475020d095e12b85a48327064c17ec00308461f5431182fd0eae0fb2362c317081a0dbc36248918006120a362c3df0d8a0cea447c36b0601166620686088b1f002c2cc438b87160f82211c30d0846136c27c44c588a219aa241c1ef043204760a7811d0f8d108e001800506020c5c3ea85db07ce102c36c85d885670acc26242e985d2169c18b40f781ee18221c9c4290c110bbe07b8c0a85c7088c3918b608183178406084230b1e1f520fbc18f000630e40fb836f04320c5c0a6831d048d074e1ff819180060f7c206831906360c741b781d30321093e0bc8862847f066461c40c180060bbc060848302ce0e4c27983168183178400187e1053609740d4824f03da08fc06041fb844207ea068c003062e000c002831b06a203441a6416f85d60b8c0c685cd02dd1a9e23d8166816f163405b87a089bf1a9c10144b5859a0492011c4b500461272259c4b30bb6137a446c0e701a5021624980848fdf08cc3f740f3802a03ca315c03d0c550c8e33c8322854b02ac15244df802e137a201c48b0805181e0548606900b0694402474f87521d3a445c01105190ce617b83389113004418c88170055221e00880ce910b1bd4003802b00721c921e1c85907851e5e001800505871db40d7841302961e5c16181709107099c0b2488189b613742a242f385e600aa43fc3cd0a8921f61058b7890f708841118ab290f3108c0b342f382ce114405381e505e521de0bc8bec87b3166459541e983d20f6243ac3a3092d16662cc8a7290e7066c1fa42d385a60b142dc460d89ba1832438c5bd09ae16e226ac4d509020e340b34327870e0c9a437c42906252146428848902cd19a637d82330cd121b62f0881a8ea3134c21a84f50939017e12481f50ea2) (q (ReplayFast.packedGroup 6 0xc44338433196ba0bb60bc8a0a80431d741b286710c9600841e1830085cf006c3a642758032092413a827d05ce0bb2058c44d089602c2051c00d0662028c015455f879e1f1a107c32d01a6006c180820f020914ce20f8425065a144c0b380a5102e19aa289c409111d034e194801106020f2406942718d5e1834138450f885621e2278c33102cd139e1b1885689ab13fc26a8654896709a408744ad89a6136c1a444a3807e21321d7c3af02cd11e6251847887cf0a14101820109ce08641f3439b84da0e6a229c3f109660fd220ccc13085212cc1f843d587aa07b4397855c873711d42d942cf87360d440008767062e0b3c1a443d384060a840ff43ad890a1a9a154c2a90ab90b3e16f84dd076d0aa63aa85ed0a820b741e9427f89ae0eda131c39b0f8d08e613f8bc10c3a0b3c27341e7803608e41d681e710660fca11cc01b0959079e36c845302cd051613a8144829714fc2a084e10bd90516154816a8173006c3d6407b941e006c00782e3043208bc119807b029605640a281f51452288c51381e70b8608e4100825d034e02e42e8829a8473081422141e7845e079a0fac01b04ea08e20f3c01b1406285c13a816b030a1cfa0a2c00f00f60b8c1178159141e08cc00d815d0f46051410281f5055a098c50a8a17142627b42de855308be028408384191412282c06c81e684c70b8c1198263141910663e18a0884c7283c50a883b1425051617182330296054410c801b0e7e283450a8a171426069c13185d3142101ee00782e30452051400d807a8173006c51489f1144a190c05c871480f701ec3d141a5834a09d409c40b988be103420c83f5144101ee05c824d0ec613f403d877a8327006c10181ff0b6a064a259c017096511ee242847b0ca2096a271c21905c5098e0d385d104c6198a26fc04507a113461b885b687d7095410b43e78ba2069a1d8c01b0f450e9e00d883e81730004017802900f6076c05c43a5815a0b64172827901810dc60568811055a1cfa19bc7e10e5a09e4408431b842a0c6a128c1af003608cc3a1876d03fe080c128800104fa0bc218dc55f063503f63f880ab0c3a144c07e432f86fa2f3a17ec01b000d0bee08a84170195079e0a7814b0036117441c848f1102112c0f3839b10621b9c21a41e790ce15040f383d285df006c02082cb0c050ba61b4830085c7006c14cc4df03fd092e2a086248493092c12886f682b3056439c423982d60614100422d887a30ea0fbc25d08be2fda0e9c55109fa1f620e7c2330175069e2c685788177005c406801b034e02ec0ff419389a2160a0a6c3870d01034639f81ff045204e2060c2030b7a08041568249027102360048a6c80db01b45394081942a002454040758012281202ec3a102cd016e53680538012280200dc01b154e073c00d814d0a96017402d80c1039e03441b780750036053402e805301022ab45188193054e02320a6c01b03a62a9404081d300b6006c06280530006073c0028aad0e462f640a6825d04ce2a6c54e822102e22abc0c784290d1230e202dc05b00362aaa0e9c1eb00362174029808103a6006c55641d383e209741ff8747032215ac1c585c31705073e00d800b1541016e005805b00362a8202dc00500060bec00d805b0a960174060c67d1545023600d8a9a80b7014c00d805b011a030455680c515360ffc41085190e462abc0fb8ab08183016c0f580030e4e014c00d80c1154a2a6c42e8aad03ae1a0c3918bd91562088412e819b0fc22aba060c67d011b001400182fb00362a8a02dc00500060bec00d8aa30f2e006c040808d153a031402d8ab101422abc0608a8c811b1e5c029801b011a099c07bcbd91559023600d8a9c80a7298c00dc01b011a014c53a80d106de01d40e98a790102001453e8a2f18720a9c0c7819d14da073c537405380a6023411c801b000603dc029808d14e1074e029808d14e2014c046801b000a000c17d8a75047203de0ba8c0e811b006c04681d3015202b456980f71595074e0298b37011a2b1405581d3165d023600d80530006036404680af03ae0cb4304831709b60f9c1b7830106a60f240b3836306762cb20ebc32b083e0c62046c1d7015a02345248299169a006c0408003065a138c18b8a0b06de1992046c1d7015a0a6406c801b000601a408a8123011a08b458e859305c508b600d80d9015a0a6408a800300d2048c0468053045a020400282e90cbe0e9419742e981b22d942b78801093e0ec2171c0ad169a0364040800305c62d8c17482590f6a24dc58442e996ca200413680e885c70284159c801067d02360568b4d16b60204001800505d22d7c2a48381187202340c7819d181a2c7214ccb5b00360204001800505f601d40688b5f14920dbc61c818f033a067c58e81cf161108b659b80ad16c1075e00d8081000600140eb82fb00ea03441b781d316d629445bc8c39031e06740cf8b25039e2c420ebc01b0006074c0ba8b5483a703dc00d419383a6020200dc05300162d1c5958a73015202b45638b3f0326006c59e4193801629cc0c9800b000a2d1c0298a73165602b459f8773069d064e005836500db002450340538016014c0368b3f168e2d041458b4914e6064610583ff0e4615a4365406d8016014c5a380ab158e29cc0368b0503221e5c31e8b188323002c0298b41168a02042a4806d160a163c00181ef0432) (ReplayFast.packedGroup 6 0x2ec062808f016f005c38d8608811f0f1403280c5011e02ea032c065078a02ec06280b70f2e06bc007871b05361e8c2f48440816f031405d8065078e01ac05b8ac883130df4267833f0036118205bcac715a228cc00d86e680d7005c1e381d7083210a403587970c4602742ec8188811f2b241e3880314660eec568406580ca023c56a8a8d044613e2047c065078a02ec062801715ae2b545668ad3151a088c05b81a702a21bf40474065878a02ec0628ac9098607d45738ae515b62b7c1e68a3706fa1a0419780650ad10f3617b8ae30ca20dec40c41f589860f1405d80c51592161c1e381f515d62bfc57a84fb147907d600783cd0eda08bc0fa43cd879a2a442998ae88b0f031426180ad001e216c10c84f883eb003c0fa44f995aa2b1c5468acd15a6106c3d0414b887a052a261c3c50176031456483c709f22b9c51b85870636130c1dd8ae28b0f005c0eb832d0c121414212830506361a9a27cc0c501760f141e380170b0e0c6c19686090a0a202c26d84f90ad5161e01780c4879b0f345788a9503be28ea1e6c37b176e1a0420a8a92845b17840d7864d0ef20f34116456995b628dc570874506b219d44fb4483802e120a1e2c0bb018a2b241e284b900362b3c5198569158e180c5f58acb08be031c1fa4569803612e4519801707d22b441c086650df2001a1e2c0bb018a2b2456a83c503d615a4563862b151a1c045194569959a2b541e281eb15a6005c54686b10516103409a8aca878b2b4c56283e7159902fe20b862e817702ec0628ac915862a3405f8ac5078a2b5c062800f08a709a44228c34878b2b2406280bb078a2b2c3018ac9018a02ec1e285f715950f165678ac3049a2b1c2e08ad106f6175432f86651466063c4f981b50066027c007808a849b005c2b440bf846602fc56b86ef1596073c563870d15a21a64280837d146502fe12c8ad1078a2b2c0e7870d158d02ee56a824d01762b0c5628ad70bfe2a3205dc24d0176114c56a8ac9017e10543178586817f183c05f8a908a67183c05f445395aa02ec0628acb158e2b4c0568a8d0836003c42d86c5159902ee564824d018a02ec57f802f0c1a2bd205dc24d0c9e031430480bb081a08640178af30f422bba126cac90c4a2b52017c017015a216c22981d7065a30041268505005600bc0f2807d0a66195a37cc03713e509ee13d81588c1b1a64306862e8ddf003c33446e786fa196c230833e8dbb004c3e546d9846620b218dc0170dfa1db40d7879d063614fa362c2190f411ac65668ad3151a037c5624185830a05aa353c3cf07650d061a0882c818b0314560464f87b62b4c401864e827f17840a0813f0432063c60587e50a891a2e1d984b101a51946570854915c5031606286510c072b1c3018ad28b831704563467d8332197e1bd821c8ca3031456485f78c120cb400886c4818b2b2c2fb865f15922b3456380c5159e194456885c1023612a451940c5958a2b4c06287b314cd17de33e85f68d13006c2148c1307e2101c331871e8ad310a40eb8623033615a233ec3931595197e32f85f68cc7135c04e465f95922b2c56680ad07262b1c3318ad7159e156432f8ac3023628cc296cbeb0a5a133a331c0ad15922b3c331865115a1198e2f086410b8119461bd82a70cca19422c3caed14d62a642f38afc8597161c101412f806e19e409782cb027119061b887588bef2b0456a864115922b5c2fb847115a6193e0838a668bef1904565864f158a08842fb464f959a2b5c569858d0ab2110c2b2820507ee1bdc12d82190c9d197e343878b0ca327cc5df8a328c832b2456a8acd159e02845618ad30c820f9e00d83e68c831904562410589e204122fbc5f715a5193e20687a085431bdc5e082a105220b6c10b452d88be14b21a0c28506820802320c82114cd18963128ac28c73006c416462581422b3a14cc233053118361b787528b13026c12d8bc10b12135c31285e10e3d07d60d786fd03ea0562301c6030d96299a301c417151917de3918a668bb710543d045c1959e2b0c56985c1066a006c2e58a3306fa1d142678beb060e0d4c206845f063a0fd41808acb1006209c20a8ad48b97006c5df45c193e61be41ac843315ae0cf429280a108be17043968ad4868b122c24084f10602006c1a2800689e30ccc27845b78012299a2d4c79f0df230122d2ca67001227ca1e2c233178209743348013146609644158ad1021e2b0a1b6c36d080e0f1435745978792212a2c9c26917fd163e2fd8ac2898711c423b8adc890b172c38784090fe102762c0809d0b110e363e3832d0022182400d838d004e22121cfc2e503850e3e261848507e50d261a4838f073d0e4601c81d10722158403083cf06990e462038409053e026a0f3c3010796079a02ec39100b90f0e00d8bba875f0f0c1d745418a4e1ac40cf86dc826b006c09a4453815a114a1eac3a90e9e00541ea8540875b10241d68167069e12b400283f48af3101c3b5456f869a0d3c1c783ac8ad70cac00885da86271024137887310a2140c18943c3880e0cac18043af82320f0c1d68399075d15a600d8c1287db066c1f64563815a00622b0c4070759115622a81ba829306bc0a440fb86ca010c05580fa80c7112c031444d85e205b422282dd0319107e20f842509ce0f0c212841f09ce0e34186826f06010f0e08c83ad06910c4601c801b000e))) (q (q (ReplayFast.packedGroup 6 0x54c0ca417f85ae2cbc552821f028607cc0c7817e843b1e2c524409f967e006c04f8b5f043a2c741bd811b1492067c1b4421d86f6066410e8b5c813f027c5978b3f00360d845b18375163a046c5248b5d0e8a0d640fd803714150dd60508b5c86c3027c597801b00522d741ba811b06c22c721bacb3f018e29221b0cbbd177e00ec176876900c9027e59f82d716be0dec00d8361013e2c721b4cc3916b90d860f6882d14920cae10c8be685af0b5c5b18b6116ba02841f38b1c85af006c2f0813704ba0a1458e8bff149229dc0048bbf14150216055808482ff09740bf42cf97a228b214fc0a302cd0a761448064849711cc03241a185ae0682123c03b177908fe5108bd1172907b601e834083a70ddc1c2843f08f10216042851a82ff178432c87e082f71024357416189260a1c1b885bc827b0e0419d40ff8bc221fc3bc4061814a0da401b8060818f031c05740eb881a02be3ec863703a502262f087e10b7212dc2e7408782c207b2016c01102e900a601480af003600a424783f507e60b04225800103b2219c1d683cb079e0c12014c089005200b45ad80871596125c43a836f16be027e11f8b5c810f0b3c016808700520224449829316bd00b61678089005a05ec565402d81120b3c524802d0052065c13381430d0a08645b1829f021e2d7a043c089165e13540438aca805b0224597829d01fe2b2a014c08902762c7416780eb04962d7c5ad836116ba0114006809f005a0c7422d8247005103ae0448b1d059e0224338836506562cfc09d813d159613545248aa5004205fc0758b6286570bc4167c0890fd908d600d8852815f006c22b4089811202bc0bdc365058d04f624a84970512199c300875b0b7e14ec0e140af811202bc09e8ac70ce20dbc3148a8c827b0bc4044c32b011204f443a8087059e05ec0048a63043e08d40a142cf940a2cd40cc83cc82f7284433989ee827b02bc2d24089859e04f424b80890ad104f6195803f059e02bc48188ff13e62b0c20c8ac50b822b545668acf08c22b442a486170432299c0bd8c39061614c409e840d0ba214442c5858482f7168c1b7838306ea13fc1a8835306be0d8c22f848b0a46147c0b3810707c205ec25584390a390cae057832b079227ac4f98197092e03fc1b78a05141e184c50a8a0d18721f6c50843c989920f2407f832b059e065c1e68613080613745ba87db16e1100e0cb8c4b06450f363368b32879302bc2db432b865602243e7432b815e100c1678a33158a1f8c038c417043e01c2167c3cd089e125c1b782cf13d6161c50782a714190b3e195844f092a13041e482cf00d913062cb886517d90f2609d832b02ba06fc22782c7092e0f240cb84c300d9113e19580af146627cc26e8ace865702bc19582d5158e022458c432b8656125c044836f09810cae09d80af0f3e2b1c1958ac28807106407f8ac2810f02a424a8497007e0a1c043851481ff010c24a80ff092d0b2616486ae81ff02a414380ff09c216fa07fcc55050e141c07f42398442185a057c3db0472036426a81eb015e1bd21e6c2d500d908e626a83cd047219c41b78bcf0c520c2c2068a310bd20d943388aaf060604ec0758a9c847313441e684d504721f8a191caa903ea2a9a075c32301d50d9e1058a80853f00e460586ff089e100c3258367053d17060228532879b13541e6867106de0bc452285c1098217a61338bfe8b830f34178867106de17045a286d3148a19e461d8aa1043e04543f381430f0e2d222e0ca450b6b2d0c1538b40898315d458f8a41054e2c821e6c13b0982161c2cb85b5079a15d22dac4dd0b6a2dc2260c13b079a0a4c3e743cd808a01b4195c11901860f34195801100590f361e684c08b6b098c5a14597948a098c5274587940e098c50845759632098c59145719422002453e4533882a1b3a26ac3ed053b1354299829d0d8e292222cc62914610a7629984d50ae22cbc59883650ce2192c1b78b33179e07d41858b39166a10344138403053a116418045718a6613542b8867106de106458e81970f622a922b8c00b08321e2c338856986de18a454e453389aa00e429980b9148914ce26a85331656098c59a8b310ce20dbc1538b328a67135427c867106de10645908b19163e098c1538b2289ab1f7c26884d509f3006c3c544e794f613760bc8c0489ab10643e744d193d613260048a2e89871f3c131800914f229f40c38a7b0a2e15542a4875e8983139c26a4361807213041a6835109160d82260c039074201741b084c882ff087c3d440eb8c96122c01c83b509fa0f3c04e80eb0aea16d40bf81c302e101fe01c83650ce2192c03f83c28977003440344618b8a0e8c29e436d803620f211cc417022a1e520fac387054d0446247823909a2117441c8111089607d20ecc35f0976123c0ec800506d90766247845d00c61374357415b844e1ea206ac01b019d00b6015802d01aa07640ad44418036046a21ac30107ee1ada191c3230ae2302a03fc07f00c1106600d871887db006c37a424b8da619e41d180f9086e06cc61d824b0a850f361cc848b0c750b262f882d9059213021e2c597086a0fb21a4c01b110d0bc601c80b8859720e422e844b091e07d617f84090691069601e877e818b0d4c29140bb80360fd2047c233053207fc10182cb0002095413e81a505e21d0a032c08f00ca180c565408f878a) (ReplayFast.packedGroup 6 0x36a0b4c32d004e054c5648011160e1f54282801b16a2136c30a80071412010401d8b1b148e05e41928b530e4e007e03e801e82a717dc0a940d9865a0044017860901b20c5a00fc011005e006c003832d0faa2234182801f0e49054e0a9832d00220c5c1b7802f06760d645ae41538036009c0328011005e185450540db80820bf206cc4db101613f403e40d380760ec2043c381064a015c19d408384161d1a03ec45109ea0bca013c027165a036c2208011005e020c06d860908561034196831700fa0364345808710060f8a041c027010601f419680110c120c5c20684db07be1b841fb80d30766149c5ab893f169e054c5aa40db8106009c0b4832d0e9e036a0b4c07d01b20cb40088168810706c422081b1004e2c1c196802f0106094a0d8c027002202dc5834135862e006c09a800682ef0cb401787d50a0a136c058843082d3182418b801b081a001c02384b109b60cb4069830107660dac02c84c50b35048e53a809d80122822043c01b0022001c017888b0f6a17840b48545013a14fc186808681b72c6c1498b52816f07e458d407d804e00bc5a64027805a00bc5978027065a004418b836f005e01f40418b0903ae0aca041c011016e1db437e884307d208ea03ec011065a009c393801b000e0c643a780d9005e011c03e81d7093e05dc58e826717b62d8c287812306d60c0425f815501b6217c53b407d805e01f41d68b0880fb00bc58e4027805e2cbc0d8802708820cb4008802f00360c5c111836f0cca08fa013c32d0faa141400d8bbd010601f437980270cd5075e0278b5a836300bc5af81d704f6083c19680d9005e06c41a9856b0f8e0c042ec840a836304f40d8833c841f00bc15c824d0b46004401783810036083c00e866514150ae652e804f14ad075e017827b163a099c0eb81650a82297a13dc02f04bf0cb4129c7d50a0a136c07383b2847f2f440178303047e0b3c1498a18849b2e3c0278ba8844f05e43b44223971a2eac1498b9a841f2e345d3804f1759075e13387c502c907263cb801c82cf0a040d7827a81db0074505406b839203b2017c02f002a0e9c03580ad005e00545dd8167041e0cb4204840704120e5405182530629069e23b8be080d701ac220802e82a30284599406b80d60f2c017842d084a0ea400a87270aba1d541ea406b80d62cd40358a9f034e01ac0a88b030c4e2ce20a8c06b156a069c5c28b93044e00bc54481410012054450e832d0e6101ae01780151892075c0d3806b1646088c1268abf175e087c61a424d90f60ae2111c1d700d62c8c5bd85a30d3a246457b815315f101ae03581d704460664126867311062a5a126c69d00c9088e0eb8b27044209341628ab883af00bc00a8c49034e2a6c0d381d71626088c12f81ef15b2082c53441d79716088c0eb8b88858b1c8c53242b9986a2f6c1338afa83af1c8c54241a7805e00540eb832d034e006c5de424d844606f653787231649069e00a8505026b01f418240a7808a042431982c5073e1732017c06b014e00bc1c98b56805f00bc0538b4f16aa0f24551406b883e004409a402f814e01ac0b3802f160d059e08c841f08f6026a035c06b02ce107c1d782b905be2c4a0b3c0a7160e2d5c126816680d701ac20f83af06ca0b7c02d406b814e2cb458381bd169e2d545ac8b2d1546088c61a8b1b00d62d4c2e981a6837b005c05381bd169e29d45a88b5316aa082c24142b9883e0ebc1e6836302320ae400d886f05f20e3a16fc7d50e420e6416f43cd803611721e5c01103790eb600b81f886531a3440a85ea8627124402183d0856b0674265425788a62c6a121c21f0ce618b41358617146908f620683ee822f2ca42fd810e803f095c00f40a7866a029c056823d022e0044196820f0e4e075c1894117865a045a11ec32d056a045e0088335026a075c18b84250d4e0c12053c393014e045c54f8117079a0ad458183cb1485045e0538117079a0ad45188aab154e2aa42958a9a822f045c053c33500220cb41078407060a157c05382eb03ca0eac2024117879a08f419a8011056a045c0aa812300ca090c10f82231625090e1d681150dca06ec1098242837729b41058b1082cf1a2421480ab107e304c1f8800108fe12242038167013a0ca4437859b0bde06ec16d85a0879b0cb400883350faa14140eb842500360c141e7831307660ad410743cb966a21a459c43c9844e16643d042b580220cb40eb83170a26166a074c47701d10a5e1348bb2848721f453e41a183920ad414b824303410b5e55782d715510eb62ce8a5083f707ec521438396fe170c5ba437788ee0eea0d4c139035205621b4ca5314820d860508a4c837b1c9c00d813504a606f218dc82700360fc20bfc17f081a1aac1dd43118ae6159a16bc0a115390ae61318454813f13ac04f4111815a0442010c311004103063e480c084eb005c0ba41d986ca0762097c01b025d09be1b8848484a7101c13740b189fa02c207dc49101f5034661280d0841302b41294195815a09d2035c06b0635017e01b805e82ff190c411810e813f02b423f809f0fe1059e0b380ab08fe0fbc04fc4bf06b9013e0bf8b5f032a29241c0819f013e006c0148aa500ee1ec409e8065009e081e3c18a0a832b027c00d8bd10fd905fe4a385a30a4e0b5c597817f16c62d840a9c22103de07cc3d081a70282082410382b9099a)) (q (ReplayFast.packedGroup 6 0x1bbc088823e80bb1fdc2d186ef00ba061c19480ad013e09b405a8b69141a29e45b685d3020605e435e84e90eed02d613680b5020205e407140fd8072079a071ca111426174c28540b584da02b45bd85490706043c529852100262eec257409f96462c7c59385490ba614c41c38a4100262eec3e7405d95a22b0c0568ad5064e014637a8a32809b02b4021849100ba079c3f8809b01fa027c1528277016a0d2c26d835c803300dc09140038006006459e8b2b160a00a45a5804d167e014400d80e3168e2d0c2e183e30b6216b4206825d0ba208042c082050b16159a071c0291696006c22f847501f22b1c52288610f162c62028cb05165601345398b4100522d2c59f8b49168e16341ff85650b862d0a026cb05062601440718b188033000c00c8b2d009a2d3453a8b550bce2a8a064ca750c7e2d52026cb07169e01345ab8a7516a202b45aa826f01922a8c05680690f16002458d8a0905de00dc0978ac9024e21ac124822b022a2d6437b85890b86081420686d517fa159a026cb0714ea02b402680c9948e2efc04e404d815a1e2c58d82ef1592056c5514019809a0064538801b001228143a6883708be032200cc019009a29b402acb110bce2a6a00cc04d0036006401481f700aa078c1778a5514a228bc2118a3283ef00a40fb8a2f150629ec53f85c51126170c1a985170a4907de00481f711261d3441b877314a107de4f58a130ee603e20c1c63f0a6600fc5284109970609b456a401980321e2c02a401980520424541886114ce11d453d8019103e29fa084c029001204240c18a170ce20dbc0f0c6291561060e37085dd082e0ffc556410982120d9432a845f05de041c569410990c227ca02aca6f164a179c54e404d809a2c0c59780551486224c3ef405580aa0014084405580522cec02a8ac50cde2c5c022810994e2002450283650af215ba02ac4910bf20bd41b782a5047a0c2a026c04d16120c4c056805100aa115c02d4055960202b437a8a3f06262b0458a826d00aa00e402d405586260f4422f80e480a302b438c8108809b0134028805501c62b2c0c18a490dea224c0988c0e830700a43378b6481c700a405686f50f1628cc52a826d01c600e426840e3815a1bd452883d108be060a028c04d0052042402881e314910146026802902122b2c0228aa516ca04545ae800b16c2201c00c825d17ee038c22f8655106e0d4c505805108650426056856309be1bd412e845f0212039452a8a5103071ca452640e581ca2fdc55487291561042656b85590b6103965698bf7155901ce00489ea80ab013458e8ac3015a1bd45208127153a04541078b2500522ca459085c304de0f44039845f063a03940848a03030e015436d410986ca0e44180407386120c1c206836f0c36096a026c3130152218458e86f50439000e001814700962cf40268b53165a006c3c2404d96362d4c0268441148d01361c386291545012e0a3800303ee012c5a0802916de2b343498aa6809707dc0018029028e012c5a28b7d15a21a4c555404b83ee000c0a3804d00522d2c563847515420fb4522819f022a2d0c61c836f0ce201cc072804b140d01360018147009a0fb4129404d800607dc0a383ed0099022e01f81090cee07840c1808a847f2a0c0afc009142d013601483db02be011411f836f070e1d2c33884ff146229344f5835306be105c2a485230186155402686a0847f08fc0fa8458841f00e43e741f78006051c0fb8b2b166a2cc41f6820f148507de0fb827505de2c7a13dc353086509d6054878516d107de0fb8b45015209d41778b2284eb1bd45278aab16e2137431487d1142107de05481f704ea0bbc58c42758dea1e4a0fbc1f704a60bbc0af4253833209345268c3906de19c433689ea849b0e1c0fa823f8c522aa20afca4103ea2c820a3c003028e057c11f8b2d16a609341778b1a849b02ac3c2423f828e000c0af831316562cd411f8a4301561bd202ec4910fe2026c225804308120a9402e415f967e2cbc5a68b5b16be057c0fbc0a90de9051e0018147167a2cb45a78b53169a07dc52381f516a107de0568b5302361e1458d41478006051c5958b45167e2b1c1268a45015a2a845f3878b04322c640fb8bc0849b02b437a41e786ca0e440f38670828f000c0a38b5f16b61b0c0afca4903ea2d720a3c003028e2cd40af8a43047f2cc4107c1f51665057e562803f00522cec59a87dd140a0d943718b170caa19c4251856103cd051e01480ad028e057c1078a4f15a22df400380450cde2c8a107c0ad028e1d3406780ad0f0a1f3a0afc15f028f02b4014800d041e293c5be8b7916e2170c3c581471645083e1078acd14960e1c0cf87b1154d083e014820f14aa07d45bb420f841e28c40fa8aa8841f02b43c2823f03ea2c841078ace847f29445268a410477170c0a3c563028e137a107c56303ef07dc26f400380062c1a02ec05d0695000e1f6800282bf00fc6004003961e2c1451f8387041e08ec0018001160a28fc1c38b0b05822c545868b110a92170c28f8c3906a60674290815f1601083e5828b0f147e0e1c581820f04772c24111c6291535083e5828a3f070e2c2c05680cf1602067461c8b0c8363025c621416984ea019206dc33503d6054a041c3ff0105009e0138153159205a406d8b1b0036009c56480110c2a001c504803b148e13745a840db8022) (ReplayFast.packedGroup 6 0x2c8c0268b5306060144555813300ca01745878571177e07145278127037e0df408a81970dbd0176555805d06fa293c5df857082671cdc527837d00ba1e2c587405d801e19a43408b7a80a32d4c59a8aab00a201941338133001e211a028c737149e0144389805c826718b45874087803600ec591804d16a6021c5af815115a211cc0998beb149d04ce5af8ad108e62efc0994151848e293c1be869916fa315410c8151044a2c3a0a8c247149e003c30a8050810f00ec5af8b23009a2d4c59a808715a21dc4555413394222f845b84087848e293c02886151556003c02ec7af161d0146508837d06760d645b8403b809a014401d8b1b162e0dec02e80ad0152043458e405d809a00ec02e813316390176026805d0077006c01d83730076021c0268151160e29d40048a09177e1e2c523415196aa003c3348b4f16ae2a8c20d86810f4215dc10c852f0c322f02043c04d00a22cb45388009140a2efc04340c582a22ce2043ca43033a197c599406f86f60cfc22f82bf013500ee00d806f06f60144026803b165e021c03280c516121c0c0a740c5801e0a642438b62810f091c52480870f162c22043c00f0c2a1fb201dc03b0306091c0c0870d154e0934518403b83061e8c00786150076021c35682990189021e50280871485060e376806483031c3454d406f80a2013400d8b4d165a0c0c001800f05322d3c5ab8b5509c6176a028c04d00a201bc00d813386e62c6a037c01b009a04cc032806f03b206ac1bd830303062efc0e281bf052606020ecc00f03f106ae1498a6c826701bc1bd805103d601341818737038a055409981bf030206643c6867310b906060f58155147e06ec0c041338e6e003c38980ab0265061e31e8b10830700241498a00830306743c64133826627b453c824f14f504ce30a800913d6067432f8a0e80df0144026806f0265040e53a872316a901be007810318921c4c523806f1411040e007810282b7004c624410383f22b22028c05102062c2458e86731549053e0eb8b6482070134081805d80ba2c6a081c051029e1c34081414f80a20134099cb070ce62a8a081ca9b0cfa2aa2028c04d00a22c6c58e805d8e1a2a72028c04d00a22d345ae837b0b760cec524835900b90146026805116a21c34554405180a20dec2dd867f00ca034c081410d84960cfa081c70d146103163868aae80a3003c5a7854903f2019402880d3148d017600d87bf141501565aa8bd914e9013602e8055009a2cd459180c502062df42a68a7d15a2099c5ec8b78820709a403f8b78818b2d7c5bc800f018a2df408181f915a1040e24b836f0c522aaa062c26900ff2f6453e405d8306056c02a805d00fe283c1b2803916e603145bb82c7159e07f43d140c584d214e40f8407f801e01bc526803f100d01be1c3819d10820c9202ec05d0306056c181810300de0d9433882c70c96039c03f879a80df0434037825d04ce04cc0a78a790a2e0314533414f84160ffc1c5413395960bb45ad80c5818a0b1a086cb6b142605e4291876906a60b1c5694103809a055402e818302b60154081810d035609a42598bd9145e006c3fc410d807204340994103830e0774037800f030209a45b78a83142e152410581790ec901760c1815b00ba2dcc53d820b0c7a07c456782690a9a2dda037cbd90a2e058a02ec18302b6015402e803906ca0a54081813300de09a425986a880df2dbc0378a5482672e042598a50820700e4086405d8306056c02e8a7914fe145c2a487690206299c2a68a8280bb006c02a805d079a123c160883910a600040ec8409095a09c4357857f0bc604cc0a7405d83ba2f64134826700ba2b5a0eeca13170205e4348418382b629bc3e78b2506ca00e45ec8775163a0a54594826b03a22b0a0adc04d00aa29c458b8b3300ea00e4598854900a2290c086c013100d040e2e1852080ab0c0c19a8003020601545878a7d10fa00a40868b7c80ab056c0c18a6d00aa2c220c1c15b06060cd4001802903060a5c0d5ca8316ca179c558418383321ccc5c0415b86060cd4001815b14da2c445ec826904ce2c542a68ac082b700a414b8a8316de2ddc149800915ae07d450b80ab177e295207bc0f714c5040e0268b1702062c02085c3ff0a51040e5378b250e46040610f8a9c809b0404181804c820307ac19a80d18606000a04fc3fd07f20c7c23582bc80df0e1c24c4051870e14d2026c15b013e006c02680510e3a2d6a028c0b5009a01bc20a81010cc21054081805114f600240688a0e80a3105432d805107c61f5c22f88350dea0f8c231846b0a9228bc45b88b310ca27ac36583fb0a46058c290835b04c21472081c65b0dea2952080c415164629bc32d818280df2d7c5b28b5d0a9201bc068c03906ca01fc338834f01ce1e6a037cacb14ee2c740c38a0b0662040c037855701a21aec155810a80df2b2c53b8a0b02060b9408586bb03d2169c2aa81dd0d1e1ae41af84a30d6a01bc524409f82b602d4026801b013e04040d586a515a106ae08084150ba60e6c0d58a6682032d7c5ae8acb064e2924080801317760bb20adc04d02b6078e00d80e282b72d8c540815b06ca192c3b98b7e82b72db45bd8b7515022c9c50a817916fe041c291832508be0d4c1228a5281c7003c14c40b5808602a43d1409f96462c7420a865b0dea290202ec0430f45013607e804d00ba)))) (q (q (q (ReplayFast.packedGroup 6 0x3c06184cb158d030e0548c66810b2c645a58b3f002614545638b4304da11d43948b46803f030c017805d01da29145958a73003e035458c808506da2b1c59e81c5070204a40aa83d91542045437440d580ba00bc06a80e716790356017854d01a903b6061802f00ba03b45828b2b0e6e2b1c149811988822c62076c0c3005e01745398b2b005e01740768b19016612e412e8b490bae2a82076c05d005e1cdc06acac70c7a2d1a061c01f0186009c008808701aa004401382e7005203945808b03161a28041138ac081cb04641f6832d00221f5428284db07620d0c1c683d70de60b4c36840c380ba2cfc0618b3d01ca1104522838101da16d458240ed81da045e4148ac681db01041d840e580ba030c59e8b1901ca2914073c05d0baa2d0a072c05d16322cac0538b050332006c1238883158d030e02e801f00522c1400780d500ba007c5958b1901ca29142508ac701860c92072c05d003e00a40538b04810728bc5288a4b0106294a061c2c706ca1bc2053c05d00260f0c036401f80ba007c0178b2b0186017401780a714e5030e02e801f005e2cac0618a4501ca01040738b05005e084c55040e781561e8a072c02f01c9030e39b801e814f01740178146811f010401780ec803f023c0a680c31676007c58180e7162e009c02283ed014d039e4048bb28187053401380c301ce045c00f834900220b9c0c1816f149212cc58e418394de28bc53684e713d905be23a826b17ea05ba00fc14d01ce007c013416f94060ad44f5401f80220cb408c82e70c12141426d801e822f039c061814d004e023c08b816f008a029a0b7cb150bf62ecc59441178186039c52a814d004e045c087c0450761039e073814c81870534013808f15ae060c0878ac30f3e0ec4053c1f7014e009c008811905ce05bc31880c3089a0832087ca331012043a0c1c02704e62b0c0c18ac10ce62a320c1c027073a0cb4282415381b62d320a6c08f00ba29cc595814796962b1c3598b4681cf0b54013408f811e021c013408f811e01745a58b3f00da039c59e8471023605161dd8a448237006c12340e786ca19c432a80e7091a0fb41da40f7861e10d2047c05d01ee023a07ec01b179903de19a815314e62d2c59f851907fe2d1a047c05d011e0fb404380e596562d2c58c84b31489023e0138b3c810f004403fc04305f901760258051015a00ec02e882b0d921d04037c1ed05b20b940a282ad03861b642a9405d803207745278051009600ec181857101fa2d4c17787ff17d50066028804b00de012c02880ad007601741a087190031017602881eb0606000c028804b03ba02b401d81e700ba2a8c523814d16ad0176056808e80a3006c028803b00ba014459a807f161e00ec0e58aaa80ff014401d805d0f450186028805516a62cd4025803b16fa0184055857115a22aac381836f06fa293c5eb818f035a312c587406180a22df459a806115a209ac02a87ff16f21ca45b8406180a200ec02087a3161e2cd45bc8a7d0f662aaa02ac04b00760db4028803b00962de45be8045166a01fc0a3826b15a1014601d804b00a2006c1b9836d0236291c1b680850cb610341fa83f114ea101c004887300c22822028c04b00a2006c1b94051809607740438b59165a291c028806504d60152028ca750012282438980511545021e025803b060601140d5800b0f46000c0ec87a30d9a021c22f826b0306039412180f683bb00ec01e84ba835701040a34087950606ac04341d994662a341098ac100161e8a0d5cb15043e2ac20c1cb0d0e522c420a3c0ab09221b32076c0ab092217e431084a70769021e3918b80809f18a4557404b8036012c5af804f16a62aac0fe81df149d017601b8570809f012c5af81e91555012e00d80ed0076012c10e8b2f03da20b433d8719149208640328b4d154a0454065841b16c6038c027404b80ba2cbc0258b4d16ca021c1518064810f0bbc01d404b80ba2cbc18183350096021c0a3803b011e29241c3868116c5021e01d833500ba0c0c1e3814680bb060c20b8bb701a2021c0c181ab007601743c0820483571c34596405d8306021c01d803100ba07620c1c08700762ac4551847117d6046c518408b8d962d52043c303066a012c0438003007612e40fa4087866a0c0c001803b0096060c59c81ab0f7e02cc0d680130506022a025c3350606000c025803b011e2a7a025c03b066a0c0c043804a81db006c0764133831a19dc16e828e81db07f40ee803b043a29241c38245169a04cc0eb8b0916ba0cec1ac800f01d904ce524823d169a292401d83bb0266200a122c1fd043a077401d804514921e8c11ec213161108760fe81dd043a081620b870d0409087601d821d0052079c3c78a3e843b00ec0fac1f50c51083e5848151805205420f4c1e906de18a20f4c03b082e1cd431d41dd83d207f455281dd007628c4553820f15360a9c554420f954620a40998064840b196c523404f96b6013c58441fd823600ea0f4c1e90dea28c41918a9a83ef011416c82e5038611120fac36f070e13fc31d8a5506a6117c5268a510e521c1421941e98076079e02287a283bb0dec1c38a4683b31c345ab41ab882e196c52941838b8200ea0c0cb0902a3075c5a6413380821e8a043c0cf00262a94557861f1461017620a865b0d5a291a028c213160d01363f8850d013500ee00d80870076) (ReplayFast.packedGroup 6 0x73c013409d802a0b540bb408b801a2d4a00fc1eb004d005600a801f035a00f4606862a803f022c00a809d003e140412c821901c22e5455b8b9f08362e643d08b9c81c3007c04e808b002a006c3fc825901c22d3200fc08b003d03d62e8857c8117027400a808b00362c64009829916921fe4073c14d1679022e00a809d00ba140412c821901162c9c58f85db1649022e00a809d00ba002c3fc825902d2105c0458a8114f6028453a408b80ba002c12c87f90116002407380a10f7e2852073c7bf141d027600d809c81c30dd45b1409d813a1fe400a801301c206e406d80dd1679038604e808481bb055458c40db8bc20a6a059c1b90026047a053c4150af902760258015012f004c0dc829b0bc2210c3604095809602160068b4480f300345be401580360052037c0130372140407c83a3012a03d41a384b480cf2e4406d8b96804b054c597401f80962cfa00ac015003e00f4223401f8c56005600a8025003e00b60068b5e803f0054012800d16462df453e801f0f822d4c23880b300ca09b45fa8bd11421007e00a8025001a2df4591801308a62cd200ac01f002600b414c8b4b163200545958501043230d2016c01f167e1fe400f8b4916962cf41ee862e803f007c01640338d262a7200fc5090ff2004c032880300ce007c003803300de002405f8a6280df1dc44f7406796b21dc4558402d94ee004c00380330261007e2728aa2803309ac0f986970b6500560428b44801b149c00c801f001a00bc016801510d600dc03640158a4e0064006802f003e00b40b08ac7163201bc582819900522cf400a8a45024e06fc0e283810dbe01dc1dd813d01ba0384036809708be0d4c35f879100ce1fa43f8406f8a4e0064006802f1632007c0168161158e02b46128015148a049c0ce806f167a07141c08aa1022a1b7c00781c103b60bac0ab849a80df02b40718110805b149c00c800d005e007c5a58015148a01bc0168ac706ee0072016c00d005e149c00c8015148a01bc582802d003e0cac303406f805a003401785270032007c056805b8cea01b2016c527003e00340178019002a291402d80ad005a2c6202dc00d005e149c00c8015148a2c645a5801f015a038c5a4817f02322cf2016c78b1609007601780e6802b003401785270032007c0568bbf00d9003600e800d1612054400e805b169a00b440180150776292200ac441002900b600e8a770a4e045a006c0150a4e007c00682850c7208a400d820100de085a006c01d0a4e007c00680150c0a292453b8b65005a2d341c080ed0e062b2a016c01d0a4e007c0068015002e075411b81cf031e0dbc29b8b62803b149c00f8015005a19ec03c8065014e00744148473010f1dbc517401d8a4e0034008801500f229d400d801d013901e6293801f002a1064016c0790a4e051402d8065005a003203cc527028a016c0328147001a2d6403c8b570ab62a8a02dc0150a4e0d24006403581422d8a00ac05b0a4e021c0b7818100b600540b780351602290458d8b1f033e119c59040358a4e003402d801500f205bc00f80870162044c0c1801b006a03620c1ca310c4e294a09ac36114a5044e293800d003e016c0b78015016213e452340b18bee2c1a03cc32d0022182444686eb062d00d61c08199067e117c239807900ca044c1438034802b149c006801501620a3419681348163016c293800d065a005430480b1101505be02d8527001a097c293801f001a016c0e7817682d30b5c551405b8a4e003404382f10052016c293800d01ca021a0a3c00d010e03f601e80fc828b021c177801e810f021c58e8b65028a2b2c0a382b51491051e043814515962d9400683ed169a21243814145810e29dc08bc00d003e03b60548009040d021e0068117010e03b45948a41158611d41dd8b1b05e21f3a076c08701da045c0a28147066a0194401816f077605a20b7c82914a9051e0a3801f01da045c043814509f205a63718a32828f00345418b5900120bc450b4145962a2b0415a8a3e810f045c043801f001a05142388147077628ba0a3c01f001a051423880a900120eec3c189ea828b02a454180090f06285a043c01f015200340438a7500121e0c5044087810e003208bc00d022e051419a802d00c9051608b80ed028a0fb458d4145801a05141f68b070dc601920a2c01515062d64173815e822f003400a8515003d03b600680ed066a051408b8168828b03b419a800d02d2007c059800c81db03b40a28147148e2d6458d82b500c9051e076800d003e073c00b82e701b10516076800d022f005c00f80a90532005c30a80d881db003400f80b30036005c14c87c116b22c6c5ab8065100618d2059c0170a29003600f805d167e03b40a38b3d001a19ec5638473028a029e00d81ec801b01740538b05028e2cf400f80ed167e2c640598ac708e6051400d800d00ba2eec03640b383322f2c62a40a780ba051c59e80ed167e007c0538b19050a19ec0598ac710522912053c05d028e2cf40768b3f003e029c522811700ba213c0aacb49029b02845a14147803601740768029160a0466388806c81db017459f8b4b010a2c140768147158e04641bb8a4482331b8c08c414788e201740a2801f0152091a076c01f010a039e0f58002810b01740428b3f01ab2d2c59e80c388e229cc0838b46810b017400f810f16962c640428a45033a)) (q (ReplayFast.packedGroup 6 0x156c5a540a7802e0f0402c80190036309409480c900fa029a064c7fd158e2d045a381151112163410c870703fe09542cf40b3843203d409b408f80ba021202cc05d002e0212023c0210106023c01080b280570dc40568c25001e1e8c42a8047045206a406b8279074a21c423e84f10056016405285790335030612880b784662f0437d818b10da0fac2c140b3815a00bc0d780ab0ea2096c281871f09ae1932055c02f01362204026408f832a05240d780450e121fec114814b0271020e0d7869480ff00dc01d407d801e006c171822903520b9413c873f055a03044388481068a13c420583ab09fa221203dc3650dad01561a8834d04fe0d7c154403f80361c4403d4035808a00d200bc01701b20cb430480b9101615ac22880590cd500ee00d8340806b00640d7817104fa104c384808f031a10f440287490bf9008600d83410002006c61281af050a1bf40c282d08033008400c8a43007600d40c48b2c807700645218b2f004200d4596837d00761a6459d403b804200645218035165a2cbc02e8303065e02cc59c4035801e006417387de8033003c00c803b148200fc02a8019006a291c010805d0606002c526807d1482028452980af00660f94210845f03360cf4279824080fb0064010805d149629441168a531462106c06f4055801e006401d8a41007e006401a8a490042292c02e830314a228c414580b314a500ee010801900ba1e5c33a84d0806b003c00c803b1482008402e8035013a00fa01ac00f003200ec5208035007f114c52a403580322924010805d060600d201dc02100ba00fc00c802100ba00ec524809d011e015201dc021003200043be8a30806b01f404140338bc2033c1f94019806a00cc01d80190042062403f800f04ad01fe0c48b588077008402e8033006a003c06e803b047d006601a80330032003c010807f08a62d9455881df16b101fe58d8b2909f62c7200cc035001e00cc010805d01b61bf4032815700ba036c401805d035e072438d8843053600642f684ef09c230ec2fe401980320442019c03500420174019800f011e00fc05580b70f9d00ce0108035011e0174007803f00fe02dc5948b1d00662b0a05bc1f900a32b3c56b89f31012164201ac021006a014402e809d001e002c25480b700ca027e389812280a3003c02e809d108607240d7816702b205ac15885bd08be2fac0914035804201742d1800f0a4e0c0c028809f016600d4064810d127e2d545a780fb16ad0326028809f006a0084053802106060174059810f16ae039450a40a7865e032201ac0351639027e007807f00420c0c02e807d011e014400785a30a4e027c00487cf03f2299a03ec08f001e01f2028c02100ba003c01f81c9035e1db414d82190ba201441be80a703de0cec1ac85f2814f00845ae80a7021d01460288a748223285c5ac80e516ed0156010805d008a01540d787090266104a01acb4d004201741818b5d016600d2087c02100ba0c0c0598b748077008402e80db0eda00ec032410d86fa006c30a810c813f027c08781f913fd043e0fc89f913f6226c4fe80fb8fae0dfc5e784150b1a0ff41fc831f070a0af204fc92b144228a44fa8a23144e2fc43eb841506fe163404f40e586fa199206ec7970ce901f62f080dd076e13d427e833300fa1abc4138344815702ac63340dd8fb2216421784db08dd036e02082c2819f1cb425e86ae813b002c165405b86fa1c0a010c021013a016c5958b4b163209a400788471631031600d811880b702740078a73010a002402d82c2813b005c04e82e7004d0276013800d04c615c2047c0390761015617a80fb0672023a01fc797019d0086010803f1655008601f809d167e021401f805502ba008459e80dd0bc20314249817b0d450316563865d168d027601f805500420f6c59e815d01ba0274059c5e1015e1d7442c86af0aa218dc095409d807e0212010c03f148a006c02a803f013a115c59f8b4706ca2d041638aa100422b1c250828b04ce07cc5a2869f1691027650387a300862b1c1338591168500fe02a815d007d015600d805480c300342ba405580aa00fc58c405b806e281a02ac05b021e009a028c00d16aa2d4c1578722807f009c13180e48063002c01887bf0fbd00c6002803100a2004e00981b901b500c600281b5002a01740dc806f006202ac032803f15060ef40af403f8a0200ee10c87888063017417b8501043201bc1238054800b006c018803b162e00ec00280c5007d00ee01d803f066a0054017801301a601940fc8b18807700fc009803b0a020864069833500ca07e40de4005802a01840178b2b013a0014030801300ba29c40dc850100121b0450282cd056d0276030803f066a2ccc59d87bf048e28140d3806480c300540178061007e0cd404e85010432034c02a406185ee018202ac0650bf607ca01fc01b022200fc5968113002a0154088850104320bdc01f8013163607e40f9806504ba124c0598c4e8227044401f805505ee140410c8b2d16b230d458d4055822200fc00a802f01c100fe00a802f007e01bc089806f002a00bc3158055005e045a02ac0551655045e02a8b4516962d0c5a48b190ba609a4285411182222d52089c48f052a0d4431083a1078a13d41644111802a00bc0378055168d03860288b3c80df01bc3fc409d802a00bc030c0610109005600a809d05aa) (ReplayFast.packedGroup 6 0x2c440c88a6c8087005c02180d10096005c01080290086034402e8303018d010e010805d00860df4022804b86fa0cbc02740438052168c4a1893f1546087c021404580520c0c30880ae8087105c3148c1505f60f7c0e983e2805700a409140218056008400c801700862c245b285931639010e01580210032005c0218045162a13ec5834045809601145948b59032e30141be833f0e8a01dc0b9880306a606c2025c111008b164c27d8b1a8087005c021808d01de2802021c0ef004200ac3e78593047d00ae015804301de010c0158045002e012c3be8a9a8097008402180710042010c3f9823f14c6042c3fa4043803200ac00b8b090042185c10f8aa480570084015805b00862d645a8810b14e9010e015837d0d320782015c01700320084015856d1612252c4a38b4d06fa012c19d84cf067e010425284c712da0efc21d81cb083900ae021802b160e2d5c3cc8b4e80570df4197802a80872d8c2a38b4c806b2c443c58b24804300841818017008600d402a8b3b09f62cb202ac055160e13e458d405586fa1a64314867f162a2ca42a5878a8087008400c801700862c22010c3030032005c02a80350606000c1be8699067e008459d405b970213ec5aa405586062cbc5b282ef0006016c565404b969a200c5f54043965e13e458e4035866a000a015c699170500861778802803300bc0158b4700322cac0178017160a0f6c01a4019805e00ac00b8b050032010c58c804b1692065c02a81bf00410156017802b0032005c58280431632012c5a48029015e0cdc4128192809700bc01480e6808700ac0178017160a2d1c1ed804b005e00ac00c8017160a00a459e804316822d0c32085e10a562d12021c02f160a2d240218051965608841ec81ee808721ac01b803f805e01b200cc02f0056005c5828b4b003200fc02185931631010e00b802b003200fc0178b4b168e06ac563826b17b229ca01fc33500850066015802f1696005c582803f1632065c00c873316550066017802b002e0064582403f805600bc5a38017160a0f6c01f804b965600d65398723043e00d201fc03f005600bc59e8b4b005600bc5a3808514e60bbc563847700122d0c3948a0704ba04bc1158bc0807f00bc0158b49168e2d2c5a185c3005e00ac5a38a73168200e62c68443017a1592015c01700aa012c01580290a9a0db45808a6d030e2b02015c04b00ba015400b802b0016074401f8045007207ac3e780510ed2099c28b8bff030d00fe01f838f09fa0d7c2b7403f880e0bfc2b7402b8056005c025803f16022c5458887b714d900fe015804b007e2c9c2c98b82807f015402581d10d0a163c5ed402b8096005c02a803f16262c3458a8b1114da06ec2e1872317b20c44135802b061500fe025805500f6074401f407b80aa08e4025403f807e2b5202cc0170005015600b804b03122c1c081821f154500fe5c1803f16fd012e00b81890085011e58d859316b1010e0178002807f0d9c341402b905e2b02010c05d005e2d1400b8b0500522cf41c081c507b608c40b08035024203c45634019815a065c399878b1655005e00c80210056290401f8017039e09440258a44807f00840158a41003200bc522805d04a2011a015c0190056078c00b402b804200640178a4500ba293401582330df609645e08a5504ba29442e185af0fdd00ae0108019005e291402e8a4d015a294c01582cb0142291a015c021005628cc00c8a4d14aa09b40218591007d010e0108a551466293452384770e522942015c021003229340b081d114aa291c52885c30d0e1c4c4f54021803200ac00b81cf012a00ac00b80190086006c01040438056005c00c80a901c500ae017808f005e006401580550182011c58c8055008e2c9c54e8059013a010a02ccb270836133c58d4055815a020c0e880e3163600bc58c8a9d0e022c9a015c019015a0f6c03e802b006a2aa45468055154602745588aad04da1644394807b13dd01561ed84a9006900ae00c815d00fa02dc017802b168603140178b49167a02840178b3d158e04545a5826d01d100ae03e815d003202b40438055059600aa02ac15d013e010c5c18ad502122dd45bf84cb00b21ca2021c0ad0836010c3408ad3159a0dbc3d0805504320004171409f95922d5c5ac826d02ca063c3d4800f0e2d021e296801880fb01f4017871300d901f600c81d10a5a027a02cc18f08be02aa021c6810f520dbc10c820307a6206c2fa8290806b2a940178aa0804308cc1e9820304a2096414882db05ba06dc4078742802f016400b8a49006a291c0108a5508e2021a010c01900420da201ac0171492294c02c8a510a4e165c20a86cb145d005e00b804316c600d45528b3f0e022d3201ac04316c6005c02c801900fa00d45528019014e02d456540a7967e106c00c807d16ca2c745b0826d001e2d6c42287a08087005c0218b49014e02cc05a8018814f005c0218b49014e02ce5ab837d009d029e0218ad5002e2d2402c801900fa2e0c3498aae80fb006c612807c8087005c00c80a7008602cc054800f0c2a032406a40cb88e2041a064c32f0245010e00b80a7003202a40218533023102ce0548c55050e0f7405940a7802e016405380c915422a343528ab08193149c2d18aad1542238407d8aa6814f005c053800f0ffa032400c82e30432032c17d857b0fd6163456640c9958e))) (q (q (ReplayFast.packedGroup 6 0x174007802f1655006e00780228033006402040158036005a001c1eb008600bc1ed8b19000600e2007c1eb0042002c0078021005e005c00d8a06801f003c024802103d6010c0178b41002e00ac11a801501c22d0c3788862805700840f58097002d003e0248043005e00ac0178b4b0042003c22980218066008401dc5cb0001008601f802100862c04010804303d600ea010c04b0012000410f81f304ce0082025c05d0a4e00245888b07031228fc01082670ed205940f981f1124e248c0e382bb0346086c3e64047960e08d458a400994c6000400485cb13dd006601787510031011626c812480871104000401b80361efa020c01b0a0500f600d80d680772c6c00f8b16807300440178b04806b056c00b403387da0002018c06f002d00a650d8009150d00960038b00803f007c5948025163a29bc0658b24804b007c5948001066a29bc592820b0d06008639b8064803f007c0108025163a0174496892b0a4e000403485a300622c9c09f810103e600a40f7403184422fc420a8bdb0a9e2f7c0a1846900d615f2012c01f004224b4495805d0a4e00040348025164e08845ed81ef028200a60d08142804b007c18180290001008602e8001034a06cc010805d000206cc33384370502000421b825d03662f6c00083bd0101007e00f800101fa023c000843704ba03cc01e802517b62d2200fc00103d60cd458c801f001a2c8c216840d14de1b2c592402d88821f3a011c00300460b540004023800600b4011800d0bee2d4a016c003005e00b4011c003023a0002001c00100361bd40018bbf048e019403681230046075c23987f307c6041c20b8a628047048c3f98801004608fc05f826d0e522aa2011cb6516c22d745a6881d1415000e00d800314e22efc03a40038dea008c09d8247177e00c40018bbf010202843fb403182ba0a8410c8065024608fc13684770282084419f81630772015c0e6803080470fb40118029811e009e00d803306360f9401340238b96008c5028b3b165a00d45994023815a00a439b80370fe2096c011840d06020c74184806c806f08242048407053d00d61ac8645067900a60148426806305f42d8402b9516002450f402989da134c33140278842066c1cb84f30a7a0c02012c1b302da00863bc80ff0f49007e0178066803b00bc0264019805e204a00ac05d168900460038b08801700c400b4005800a005a003c015002d000600b8007147e29445178001003a290a000c007149a005c51f80110052291c0008a49001621ac1428371006e16f44f5845f17c1002e0038001149200440178a4500ba290400b8a3f0052291c52680a114a6002c019849308be02bc0498421033613cc1748be113d500460038011148200645238a55000e00045248a51002e28fc526823b14861eec5184019800e29540088a41000e294400b8a3f149a00645218a2f003b1c8c10f8a308033001c0008a49005e291402e82ef146611dc3948be104ba27ac30e805f178100460038a55000e294400880070002292400b8a2f003a1edc5214011800e29440088a4304d21aa2008c00714a229342e18001149209bc517801114a600e45254011800e28bc2e18687000e0004524802f148a28c402e856d015a27ac2e18527116e22cc52583550022006422f846508da1fc404d84270c8e0bfc20680630c16194c18580a501320e2434d40198b861ca419e833f0b5a09941ab83790bbd004619084010822165406684488003005c0038a3f0002291400c8029148e004400f8a53082a1924519867b008207ea00fc007002e28fc0008a45003200a4523805d0022010c01a4001802e001c51f80190052291c00080108033001c5268011000e29445178a55020e11d4519810b05de290a008c007145e29445208017147e00640148a470022291402e801f026900660038a55002229145288a2f0196291c07780728023001c5208017147e00440148a4714a200345178a4f020e117c2398a33004e005c0038a3f0052291c14387e1026900460038a55060600345178597148e11c43b74007800e00640108011163a2cfc53b8009009e282a008c019000e008459f802d04c62d3400b8b09029e001c00c8021167e00b413180171612065c0128a77099603b403240078042005c003800d161e2c1413180b0800f00840088085000e00ac010801100da01fc0288b4900762b1c2078289011100ee0148b3d08e600d65f980ae8057008400880850042004458c8197000e00a45a38a731542171c5a4801f81d61b2a008c0070022007c0154011800e005c01480110003009c014867b007601940008174803f013c00380170023004401480268023006c3c5812d0069001e00385f7000e00840618b4a800f007c023800716b22c6c596819702ca0974136822500ca086461f4007808e012c0228263000e2df45948b7710ee285a003c011065a006c633800706860fdc2ee85a88097007c02c40478042011c59e804b009f00dc05c404b8246011e00f834900b1011617383650ce203dc325401f803e011402380790042164c0304045803e022c1a480210109007e0108045003e2cf2022c02104c62d2c0108b47168600840858a728087117c239829d0fc100860108019002e083c181801700860114001837d0445011600b8043162200840228b13124601742d1852701f62c2a022c043002e) (ReplayFast.packedGroup 3 0x2e01d806c800f008c2e5802c800b001c001c0010086172c3e7801b0b9600140148043000a2c0400285cb0006003c58a80a100162c4a007c0051402207458840038b96001450081791622000c583804704f61712005c0270005001600a80190016000c00b806f001e00640178ba314562e840028ba5034e034c56d4005800a004c0014005800a006601a802b045e000c37780450062005c2e481b9003a006404881e5004230ec2a182150bda135c05d401d8006005c018802b04521bbc01e80150dba179400e847d014600dc082402b8006140400b402189ee13bc24e801c8007008402e8003005e017400a806c8043)) (q (ReplayFast.packedGroup 1 0x14536800305c2014a001c003000a29b40088b1107fe002c2d58a9a800f010c0018b1d00060094000800d164a2c8c537810708be03e458d801f000d) (ReplayFast.packedGroup 0 0x41f6811b000e000c011806504ce18b400440038002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27032 : (runProg 6 (evenMask 217) (s27032,get4 s27032 0) p27032).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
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
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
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
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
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
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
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
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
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
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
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
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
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
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 12] [15] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [63] 0 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6237 := (m.poolC false [10, 17] [15] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6295 := (m.poolC false [12, 17] [63] 0 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6333 := (m.poolC false [12, 54] [15] 0 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6355 := (m.poolC false [17, 20] [63] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 36] [15] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 36] [63] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 40] [63] 0 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 51] [63] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6385 := (m.poolC false [17, 54] [15] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6391 := (m.poolC false [17, 57] [63] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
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
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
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
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h18 h50 h51 h53 h57 h68 h74 h75 h98 h114
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u2 (R u1 Z4 1) 2)
  have u17 := (R u2 (R u1 Z6 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
  have u66 := (R u2 Z35 2)
  have u4 := (R u68 Z141 68)
  have u32 := Z1625
  have u96 := Z1626
  have u34 := (R u98 Z1712 98)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u177 := (R (R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53) u57 57)
  have u115 := (R u114 (R u113 Z2506 113) 114)
  have u117 := (R u114 (R u113 Z2507 113) 114)
  have u121 := (R u114 (R u113 Z2508 113) 114)
  have u97 := (R u114 (R u113 Z2509 113) 114)
  have u81 := (R u114 (R u113 Z2510 113) 114)
  have u116 := (R u114 (R u113 (R u98 Z2551 98) 113) 114)
  have u118 := (R u114 (R u113 (R u98 Z2554 98) 113) 114)
  have u122 := (R u114 (R u113 (R u98 Z2556 98) 113) 114)
  have u82 := (R u114 (R u113 (R u98 Z2558 98) 113) 114)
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
  have u135 := (R Z3384 u196 196)
  have u139 := (R Z3424 u196 196)
  have u141 := (R Z3445 u198 198)
  have u147 := (R Z3500 u196 196)
  have u149 := (R Z3521 u198 198)
  have u153 := (R Z3559 u200 200)
  have u163 := (R Z3644 u196 196)
  have u165 := (R Z3665 u198 198)
  have u169 := (R Z3703 u200 200)
  have u172 := (R Z3725 u194 194)
  have u180 := (R Z3793 u194 194)
  have u182 := (R Z3810 u194 194)
  have u183 := (R Z3820 u196 196)
  have good : Claims4 f s27032 := ⟨⟨⟨⟨⟨⟨(R u65 Z24 65),Z5729,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z1305 u81 81) u121 121),(R (R Z6946 u18 18) u82 82),(R (R Z1305 u81 81) u121 121),(R (R Z1305 u81 81) u121 121)⟩,Z2152,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨Z336,Z5865,Z336,Z336⟩,⟨Z1507,(R (R (R Z7213 u18 18) u74 74) u82 82),Z1507,Z1507⟩,Z2329,Z3874⟩,⟨⟨Z671,(R (R Z6294 u18 18) u82 82),Z671,Z671⟩,⟨(R u98 (R (R Z1760 u66 66) u97 97) 98),(R (R Z7489 u18 18) u82 82),(R u98 (R (R Z1760 u66 66) u97 97) 98),(R u98 (R (R Z1760 u66 66) u97 97) 98)⟩,(R u112 Z2484 112),Z5288⟩,⟨⟨Z1129,Z6448,Z1129,Z1129⟩,⟨Z1993,(R (R (R Z7565 u18 18) u82 82) u122 122),Z1993,Z1993⟩,(R (R Z3046 u115 115) u121 121),Z5484⟩⟩,⟨⟨⟨(R u68 Z176 68),Z5763,(R u68 Z176 68),(R u68 Z176 68)⟩,⟨Z1375,Z6975,Z1375,Z1375⟩,Z2218,Z3432⟩,⟨⟨Z383,(R (R Z6046 u18 18) u82 82),Z383,Z383⟩,⟨(R u96 Z1546 96),(R (R (R Z7311 u18 18) u75 75) u82 82),(R u96 Z1546 96),(R u96 Z1546 96)⟩,Z2347,Z4890⟩,⟨⟨(R Z771 u75 75),Z6348,(R Z771 u75 75),(R Z771 u75 75)⟩,⟨Z1826,(R (R (R Z7507 u18 18) u82 82) u118 118),Z1826,Z1826⟩,(R (R (R Z2756 u50 50) u53 53) u182 182),Z5357⟩,⟨⟨Z1172,Z6528,Z1172,Z1172⟩,⟨Z2018,Z7697,Z2018,Z2018⟩,(R (R Z3104 u116 116) u122 122),Z5562⟩⟩,⟨⟨⟨(R u65 Z237 65),Z5812,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1412 u75 75),(R (R Z7083 u18 18) u82 82),(R Z1412 u75 75),(R Z1412 u75 75)⟩,(R u48 Z2254 48),Z3616⟩,⟨⟨Z519,Z6136,Z519,Z519⟩,⟨(R u32 Z1582 32),(R (R Z7398 u18 18) u82 82),(R u32 Z1582 32),(R u32 Z1582 32)⟩,(R u112 Z2388 112),Z5116⟩,⟨⟨(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),(R (R Z6370 u18 18) u82 82),(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147)⟩,⟨Z1899,(R (R (R Z7533 u18 18) u82 82) u116 116),Z1899,Z1899⟩,(R (R Z2836 u115 115) u117 117),Z5393⟩,⟨⟨Z1198,(R Z6632 u116 116),Z1198,Z1198⟩,(R u48 Z2044 48),Z3158,Z5648⟩⟩,⟨⟨⟨(R Z295 u66 66),Z5836,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨Z1474,Z7157,Z1474,Z1474⟩,Z2300,Z3759⟩,⟨⟨Z634,(R (R (R Z6237 u18 18) u75 75) u82 82),Z634,Z634⟩,⟨(R u96 Z1647 96),(R Z7439 u118 118),(R u96 Z1647 96),(R u96 Z1647 96)⟩,(R u112 Z2435 112),Z5230⟩,⟨⟨(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149),(R (R (R Z6391 u18 18) u82 82) u122 122),(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149)⟩,⟨Z1954,(R (R (R Z7549 u18 18) u82 82) u122 122),Z1954,Z1954⟩,Z2962,Z5430⟩,⟨⟨(R u96 Z1241 96),Z6696,(R u96 Z1241 96),(R u96 Z1241 96)⟩,(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),Z3248,Z5693⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z40 1) 2),Z5740,(R u2 (R u1 Z40 1) 2),(R u2 (R u1 Z40 1) 2)⟩,⟨Z1314,(R (R Z6951 u18 18) u82 82),Z1314,Z1314⟩,(R u98 Z2167 98),Z3333⟩,⟨⟨Z345,Z5869,Z345,Z345⟩,⟨Z1512,(R Z7227 u74 74),Z1512,Z1512⟩,Z2334,Z3881⟩,⟨⟨Z697,Z6304,Z697,Z697⟩,⟨(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),(R (R Z7494 u18 18) u82 82),(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163)⟩,Z2646,Z5301⟩,⟨⟨(R Z1145 u118 118),(R Z6472 u116 116),(R Z1145 u118 118),(R Z1145 u118 118)⟩,⟨Z2001,(R Z7575 u122 122),Z2001,Z2001⟩,(R (R Z3051 u115 115) u121 121),Z5505⟩⟩,⟨⟨⟨(R u68 (R Z188 u66 66) 68),Z5767,(R u68 (R Z188 u66 66) 68),(R u68 (R Z188 u66 66) 68)⟩,⟨Z1388,Z6980,Z1388,Z1388⟩,Z2229,Z3439⟩,⟨⟨(R u65 Z449 65),(R Z6084 u118 118),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u96 Z1556 96),(R (R (R (R Z7315 u18 18) u75 75) u82 82) u118 118),(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R u48 Z2359 48),Z5001⟩,⟨⟨(R Z775 u75 75),(R (R Z6352 u18 18) u82 82),(R Z775 u75 75),(R Z775 u75 75)⟩,⟨(R u98 Z1845 98),(R (R Z7511 u18 18) u82 82),(R u98 Z1845 98),(R u98 Z1845 98)⟩,Z2795,Z5363⟩,⟨⟨Z1181,(R Z6580 u116 116),Z1181,Z1181⟩,⟨Z2022,(R Z7819 u116 116),Z2022,Z2022⟩,Z3115,Z5576⟩⟩,⟨⟨⟨Z247,Z5819,Z247,Z247⟩,⟨(R u96 Z1440 96),(R (R Z7088 u18 18) u82 82),(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R Z2266 u172 172),Z3620⟩,⟨⟨(R (R (R Z536 u3 3) u9 9) u139 139),(R Z6152 u118 118),(R (R (R Z536 u3 3) u9 9) u139 139),(R (R (R Z536 u3 3) u9 9) u139 139)⟩,⟨(R u96 Z1602 96),(R (R Z7403 u18 18) u82 82),(R u96 Z1602 96),(R u96 Z1602 96)⟩,(R u48 Z2403 48),Z5146⟩,⟨⟨(R (R Z984 u81 81) u115 115),(R (R Z6374 u18 18) u82 82),(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨(R (R Z1918 u97 97) u117 117),(R (R Z7537 u18 18) u82 82),(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,Z2841,Z5405⟩,⟨⟨(R u32 Z1206 32),Z6648,(R u32 Z1206 32),(R u32 Z1206 32)⟩,(R u112 Z2058 112),Z3181,Z5658⟩⟩,⟨⟨⟨Z300,Z5852,Z300,Z300⟩,⟨Z1484,(R Z7189 u74 74),Z1484,Z1484⟩,Z2306,Z3763⟩,⟨⟨(R (R (R Z644 u5 5) u9 9) u141 141),(R Z6248 u75 75),(R (R (R Z644 u5 5) u9 9) u141 141),(R (R (R Z644 u5 5) u9 9) u141 141)⟩,⟨(R u96 Z1651 96),Z7454,(R u96 Z1651 96),(R u96 Z1651 96)⟩,(R u48 Z2471 48),Z5239⟩,⟨⟨Z1082,(R (R Z6400 u18 18) u82 82),Z1082,Z1082⟩,⟨(R u98 Z1963 98),(R (R (R Z7553 u18 18) u82 82) u116 116),(R u98 Z1963 98),(R u98 Z1963 98)⟩,(R (R (R Z2970 u50 50) u57 57) u186 186),Z5455⟩,⟨⟨(R u96 Z1247 96),Z6712,(R u96 Z1247 96),(R u96 Z1247 96)⟩,Z2116,Z3254,Z5700⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z5744,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R (R Z1356 u74 74) u122 122),(R (R Z6955 u18 18) u82 82),(R (R Z1356 u74 74) u122 122),(R (R Z1356 u74 74) u122 122)⟩,Z2198,Z3339⟩,⟨⟨Z350,(R Z5930 u116 116),Z350,Z350⟩,⟨Z1516,(R Z7298 u75 75),Z1516,Z1516⟩,Z2339,Z4779⟩,⟨⟨(R Z723 u74 74),Z6322,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1809,(R (R (R Z7498 u18 18) u82 82) u122 122),Z1809,Z1809⟩,(R (R (R Z2650 u50 50) u51 51) u180 180),Z5307⟩,⟨⟨Z1149,Z6488,Z1149,Z1149⟩,⟨Z2007,Z7636,Z2007,Z2007⟩,Z3060,Z5534⟩⟩,⟨⟨⟨(R u68 (R Z193 u66 66) 68),Z5779,(R u68 (R Z193 u66 66) 68),(R u68 (R Z193 u66 66) 68)⟩,⟨Z1399,(R (R (R Z7054 u18 18) u75 75) u82 82),Z1399,Z1399⟩,(R Z2238 u75 75),Z3462⟩,⟨⟨(R u2 Z470 2),Z6112,(R u2 Z470 2),(R u2 Z470 2)⟩,⟨(R u96 Z1560 96),(R (R (R Z7319 u18 18) u75 75) u82 82),(R u96 Z1560 96),(R u96 Z1560 96)⟩,(R u48 Z2364 48),Z5060⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R (R Z6357 u18 18) u82 82),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u98 (R u68 Z1857 68) 98),(R (R (R Z7516 u18 18) u82 82) u116 116),(R u98 (R u68 Z1857 68) 98),(R u98 (R u68 Z1857 68) 98)⟩,(R (R (R Z2808 u51 51) u53 53) u183 183),Z5370⟩,⟨⟨Z1189,Z6600,Z1189,Z1189⟩,Z2026,(R (R (R Z3130 u53 53) u57 57) u189 189),Z5583⟩⟩,⟨⟨⟨Z261,Z5826,Z261,Z261⟩,⟨(R u96 Z1450 96),(R (R (R Z7092 u18 18) u82 82) u122 122),(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R u112 Z2275 112),Z3680⟩,⟨⟨(R Z590 u4 4),Z6168,(R Z590 u4 4),(R Z590 u4 4)⟩,⟨(R u96 Z1606 96),(R (R Z7407 u18 18) u82 82),(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R u48 Z2411 48),Z5189⟩,⟨⟨Z989,(R (R (R Z6379 u18 18) u82 82) u116 116),Z989,Z989⟩,⟨(R (R Z1923 u97 97) u117 117),(R (R (R Z7541 u18 18) u82 82) u118 118),(R (R Z1923 u97 97) u117 117),(R (R Z1923 u97 97) u117 117)⟩,Z2865,Z5411⟩,⟨⟨(R u32 Z1218 32),(R (R Z6664 u116 116) u122 122),(R u32 Z1218 32),(R u32 Z1218 32)⟩,(R u112 Z2067 112),Z3211,Z5666⟩⟩,⟨⟨⟨Z320,Z5856,Z320,Z320⟩,⟨Z1489,(R (R (R Z7204 u18 18) u74 74) u82 82),Z1489,Z1489⟩,Z2312,Z3831⟩,⟨⟨Z652,(R Z6268 u75 75),Z652,Z652⟩,⟨(R u96 Z1655 96),Z7470,(R u96 Z1655 96),(R u96 Z1655 96)⟩,(R u112 Z2475 112),Z5250⟩,⟨⟨(R (R Z1094 u81 81) u117 117),Z6416,(R (R Z1094 u81 81) u117 117),(R (R Z1094 u81 81) u117 117)⟩,⟨Z1978,(R (R (R Z7557 u18 18) u82 82) u118 118),Z1978,Z1978⟩,Z3006,Z5460⟩,⟨⟨(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),(R Z6920 u75 75),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153)⟩,(R (R Z2133 u97 97) u121 121),Z3262,Z5706⟩⟩⟩,⟨⟨⟨⟨(R u68 Z172 68),Z5749,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1360,Z6964,Z1360,Z1360⟩,Z2205,Z3394⟩,⟨⟨(R Z375 u4 4),(R Z6040 u75 75),(R Z375 u4 4),(R Z375 u4 4)⟩,⟨(R u32 Z1523 32),(R Z7306 u75 75),(R u32 Z1523 32),(R u32 Z1523 32)⟩,Z2343,Z4853⟩,⟨⟨Z742,Z6333,Z742,Z742⟩,⟨(R (R Z1815 u97 97) u115 115),(R (R Z7503 u18 18) u82 82),(R (R Z1815 u97 97) u115 115),(R (R Z1815 u97 97) u115 115)⟩,Z2749,Z5330⟩,⟨⟨Z1161,(R Z6512 u116 116),Z1161,Z1161⟩,⟨Z2014,(R Z7667 u116 116),Z2014,Z2014⟩,Z3077,Z5547⟩⟩,⟨⟨⟨(R u65 Z227 65),Z5788,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1408,Z7075,Z1408,Z1408⟩,Z2242,Z3540⟩,⟨⟨Z475,(R (R Z6116 u18 18) u82 82),Z475,Z475⟩,⟨(R u32 Z1576 32),(R (R Z7340 u75 75) u122 122),(R u32 Z1576 32),(R u32 Z1576 32)⟩,(R u112 Z2378 112),Z5094⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R (R Z6365 u18 18) u82 82),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R (R Z1892 u33 33) u53 53) u165 165),(R (R Z7520 u18 18) u82 82),(R (R (R Z1892 u33 33) u53 53) u165 165),(R (R (R Z1892 u33 33) u53 53) u165 165)⟩,Z2823,Z5376⟩,⟨⟨Z1193,Z6616,Z1193,Z1193⟩,(R u48 Z2032 48),(R (R Z3153 u117 117) u121 121),Z5624⟩⟩,⟨⟨⟨Z277,Z5831,Z277,Z277⟩,⟨(R u96 Z1457 96),Z7111,(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R u112 Z2285 112),Z3719⟩,⟨⟨Z618,(R (R (R Z6180 u18 18) u74 74) u82 82),Z618,Z618⟩,⟨(R u96 Z1643 96),(R Z7420 u122 122),(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R u112 Z2431 112),Z5218⟩,⟨⟨(R u68 Z1023 68),(R (R Z6386 u18 18) u82 82),(R u68 Z1023 68),(R u68 Z1023 68)⟩,⟨Z1934,(R (R Z7545 u18 18) u82 82),Z1934,Z1934⟩,(R Z2890 u118 118),Z5416⟩,⟨⟨(R u96 Z1232 96),(R (R Z6680 u118 118) u122 122),(R u96 Z1232 96),(R u96 Z1232 96)⟩,(R u112 Z2076 112),Z3232,Z5679⟩⟩,⟨⟨⟨(R (R (R Z326 u3 3) u5 5) u135 135),Z5861,(R (R (R Z326 u3 3) u5 5) u135 135),(R (R (R Z326 u3 3) u5 5) u135 135)⟩,⟨Z1499,(R (R (R (R Z7209 u18 18) u74 74) u82 82) u116 116),Z1499,Z1499⟩,Z2319,Z3860⟩,⟨⟨Z665,(R (R Z6284 u75 75) u122 122),Z665,Z665⟩,⟨(R u98 Z1749 98),(R Z7483 u122 122),(R u98 Z1749 98),(R u98 Z1749 98)⟩,(R u112 Z2479 112),Z5264⟩,⟨⟨Z1105,(R Z6432 u118 118),Z1105,Z1105⟩,⟨Z1988,(R (R (R Z7561 u18 18) u82 82) u122 122),Z1988,Z1988⟩,(R (R (R Z3021 u51 51) u57 57) u187 187),Z5473⟩,⟨⟨Z1286,Z6939,Z1286,Z1286⟩,Z2139,(R u48 (R u32 Z3283 32) 48),Z5724⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z5730,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1306 u81 81) u121 121),(R (R Z6947 u18 18) u82 82),(R (R Z1306 u81 81) u121 121),(R (R Z1306 u81 81) u121 121)⟩,Z2159,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨Z342,Z5866,Z342,Z342⟩,⟨Z1509,(R (R (R Z7214 u18 18) u74 74) u82 82),Z1509,Z1509⟩,Z2331,Z3875⟩,⟨⟨Z676,(R (R Z6295 u18 18) u82 82),Z676,Z676⟩,⟨Z1765,(R (R Z7490 u18 18) u82 82),Z1765,Z1765⟩,(R u112 Z2485 112),Z5291⟩,⟨⟨(R Z1142 u82 82),Z6452,(R Z1142 u82 82),(R Z1142 u82 82)⟩,⟨Z1994,(R (R Z7566 u18 18) u82 82),Z1994,Z1994⟩,(R (R Z3047 u115 115) u121 121),Z5487⟩⟩,⟨⟨⟨(R u68 Z177 68),Z5764,(R u68 Z177 68),(R u68 Z177 68)⟩,⟨Z1376,(R Z6976 u116 116),Z1376,Z1376⟩,Z2223,Z3433⟩,⟨⟨(R u68 Z386 68),(R (R Z6048 u18 18) u82 82),(R u68 Z386 68),(R u68 Z386 68)⟩,⟨(R u96 Z1547 96),(R (R (R Z7312 u18 18) u75 75) u82 82),(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R u48 Z2349 48),Z4900⟩,⟨⟨(R Z772 u75 75),(R (R Z6349 u18 18) u82 82),(R Z772 u75 75),(R Z772 u75 75)⟩,⟨(R Z1839 u34 34),(R (R Z7508 u18 18) u82 82),(R Z1839 u34 34),(R Z1839 u34 34)⟩,(R (R (R Z2757 u50 50) u53 53) u182 182),Z5359⟩,⟨⟨Z1173,Z6532,Z1173,Z1173⟩,⟨Z2019,(R Z7700 u118 118),Z2019,Z2019⟩,Z3105,Z5563⟩⟩,⟨⟨⟨(R u65 Z238 65),Z5813,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u32 Z1424 32),(R (R Z7084 u18 18) u82 82),(R u32 Z1424 32),(R u32 Z1424 32)⟩,(R u48 Z2255 48),Z3617⟩,⟨⟨Z522,Z6140,Z522,Z522⟩,⟨(R u96 Z1599 96),(R (R Z7399 u18 18) u82 82),(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R u112 Z2389 112),Z5122⟩,⟨⟨(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),(R (R Z6371 u18 18) u82 82),(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147)⟩,⟨Z1901,(R (R (R Z7534 u18 18) u82 82) u118 118),Z1901,Z1901⟩,(R Z2838 u115 115),Z5394⟩,⟨⟨Z1199,(R Z6636 u118 118),Z1199,Z1199⟩,(R u48 Z2045 48),Z3163,Z5649⟩⟩,⟨⟨⟨(R Z296 u66 66),Z5837,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨Z1477,(R (R (R (R Z7174 u18 18) u74 74) u75 75) u82 82),Z1477,Z1477⟩,Z2302,Z3760⟩,⟨⟨(R (R (R Z639 u5 5) u9 9) u141 141),(R (R (R Z6238 u18 18) u75 75) u82 82),(R (R (R Z639 u5 5) u9 9) u141 141),(R (R (R Z639 u5 5) u9 9) u141 141)⟩,⟨(R u96 Z1648 96),Z7440,(R u96 Z1648 96),(R u96 Z1648 96)⟩,(R u112 Z2436 112),Z5231⟩,⟨⟨(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149),(R (R (R Z6392 u18 18) u82 82) u122 122),(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149)⟩,⟨(R u98 Z1955 98),(R (R Z7550 u18 18) u82 82),(R u98 Z1955 98),(R u98 Z1955 98)⟩,Z2965,Z5432⟩,⟨⟨(R u96 Z1242 96),Z6700,(R u96 Z1242 96),(R u96 Z1242 96)⟩,(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),Z3250,Z5694⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u2 Z61 2) u4 4) u18 18) u34 34),Z5741,(R (R (R (R u2 Z61 2) u4 4) u18 18) u34 34),(R (R (R (R u2 Z61 2) u4 4) u18 18) u34 34)⟩,⟨Z1317,(R (R Z6952 u18 18) u82 82),Z1317,Z1317⟩,(R (R Z2185 u74 74) u122 122),Z3335⟩,⟨⟨Z347,Z5870,Z347,Z347⟩,⟨Z1513,(R Z7229 u74 74),Z1513,Z1513⟩,Z2335,Z3882⟩,⟨⟨(R Z718 u74 74),Z6308,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),(R (R (R Z7495 u18 18) u82 82) u116 116),(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163)⟩,Z2647,Z5303⟩,⟨⟨(R (R Z1146 u82 82) u118 118),(R Z6476 u118 118),(R (R Z1146 u82 82) u118 118),(R (R Z1146 u82 82) u118 118)⟩,⟨Z2002,Z7576,Z2002,Z2002⟩,Z3052,Z5508⟩⟩,⟨⟨⟨(R u68 (R Z189 u66 66) 68),Z5775,(R u68 (R Z189 u66 66) 68),(R u68 (R Z189 u66 66) 68)⟩,⟨Z1390,Z6983,Z1390,Z1390⟩,Z2232,Z3451⟩,⟨⟨(R u65 Z450 65),Z6088,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u96 Z1557 96),(R (R (R Z7316 u18 18) u75 75) u82 82),(R u96 Z1557 96),(R u96 Z1557 96)⟩,(R u48 Z2360 48),Z5028⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R (R Z6353 u18 18) u82 82),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u98 Z1846 98),(R (R Z7513 u18 18) u82 82),(R u98 Z1846 98),(R u98 Z1846 98)⟩,Z2796,Z5365⟩,⟨⟨Z1185,(R Z6584 u118 118),Z1185,Z1185⟩,⟨Z2023,(R Z7823 u118 118),Z2023,Z2023⟩,Z3121,Z5577⟩⟩,⟨⟨⟨(R u2 Z258 2),Z5823,(R u2 Z258 2),(R u2 Z258 2)⟩,⟨(R u96 Z1444 96),(R (R (R Z7089 u18 18) u82 82) u116 116),(R u96 Z1444 96),(R u96 Z1444 96)⟩,(R u112 Z2269 112),Z3656⟩,⟨⟨(R (R (R Z538 u3 3) u9 9) u139 139),Z6156,(R (R (R Z538 u3 3) u9 9) u139 139),(R (R (R Z538 u3 3) u9 9) u139 139)⟩,⟨(R u96 Z1603 96),(R (R Z7404 u18 18) u82 82),(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R u48 Z2405 48),Z5147⟩,⟨⟨(R (R Z985 u81 81) u115 115),(R (R Z6375 u18 18) u82 82),(R (R Z985 u81 81) u115 115),(R (R Z985 u81 81) u115 115)⟩,⟨(R Z1919 u97 97),(R (R Z7538 u18 18) u82 82),(R Z1919 u97 97),(R Z1919 u97 97)⟩,Z2843,Z5407⟩,⟨⟨(R u32 Z1209 32),Z6652,(R u32 Z1209 32),(R u32 Z1209 32)⟩,(R u112 Z2061 112),(R (R Z3205 u118 118) u122 122),Z5659⟩⟩,⟨⟨⟨Z308,Z5853,Z308,Z308⟩,⟨Z1485,(R Z7201 u74 74),Z1485,Z1485⟩,Z2308,Z3764⟩,⟨⟨Z645,(R Z6252 u75 75),Z645,Z645⟩,⟨(R u96 Z1652 96),Z7459,(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R u112 Z2472 112),Z5242⟩,⟨⟨(R (R Z1090 u81 81) u117 117),Z6402,(R (R Z1090 u81 81) u117 117),(R (R Z1090 u81 81) u117 117)⟩,⟨(R u98 Z1968 98),(R (R (R (R Z7554 u18 18) u82 82) u116 116) u122 122),(R u98 Z1968 98),(R u98 Z1968 98)⟩,(R (R (R Z2971 u50 50) u57 57) u186 186),Z5456⟩,⟨⟨Z1254,(R (R Z6887 u18 18) u82 82),Z1254,Z1254⟩,Z2122,Z3258,Z5702⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z5746,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R (R Z1357 u74 74) u82 82) u122 122),(R (R (R Z6956 u18 18) u82 82) u122 122),(R (R (R Z1357 u74 74) u82 82) u122 122),(R (R (R Z1357 u74 74) u82 82) u122 122)⟩,Z2201,Z3341⟩,⟨⟨Z351,(R Z5934 u118 118),Z351,Z351⟩,⟨Z1517,(R Z7300 u75 75),Z1517,Z1517⟩,Z2340,Z4802⟩,⟨⟨Z724,Z6324,Z724,Z724⟩,⟨(R (R Z1812 u97 97) u115 115),(R (R Z7499 u18 18) u82 82),(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,(R (R (R Z2651 u50 50) u51 51) u180 180),Z5308⟩,⟨⟨Z1152,Z6492,Z1152,Z1152⟩,⟨Z2009,Z7641,Z2009,Z2009⟩,Z3061,Z5537⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5784,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1401,(R (R Z7068 u18 18) u82 82),Z1401,Z1401⟩,(R Z2239 u75 75),Z3510⟩,⟨⟨Z471,(R (R Z6113 u18 18) u82 82),Z471,Z471⟩,⟨(R u96 Z1561 96),(R Z7328 u75 75),(R u96 Z1561 96),(R u96 Z1561 96)⟩,(R u112 Z2375 112),Z5072⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R (R Z6358 u18 18) u82 82),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u98 (R u68 Z1859 68) 98),(R (R (R Z7517 u18 18) u82 82) u118 118),(R u98 (R u68 Z1859 68) 98),(R u98 (R u68 Z1859 68) 98)⟩,(R (R (R Z2809 u51 51) u53 53) u183 183),Z5371⟩,⟨⟨Z1190,Z6604,Z1190,Z1190⟩,Z2027,(R (R (R Z3131 u53 53) u57 57) u189 189),Z5586⟩⟩,⟨⟨⟨Z262,Z5827,Z262,Z262⟩,⟨(R u96 Z1451 96),(R (R Z7093 u18 18) u82 82),(R u96 Z1451 96),(R u96 Z1451 96)⟩,(R u112 Z2279 112),Z3684⟩,⟨⟨(R Z591 u4 4),(R Z6176 u74 74),(R Z591 u4 4),(R Z591 u4 4)⟩,⟨(R u96 Z1607 96),(R (R (R Z7408 u18 18) u82 82) u122 122),(R u96 Z1607 96),(R u96 Z1607 96)⟩,(R u112 Z2428 112),Z5192⟩,⟨⟨Z996,(R (R (R Z6380 u18 18) u82 82) u116 116),Z996,Z996⟩,⟨Z1924,(R (R Z7542 u18 18) u82 82),Z1924,Z1924⟩,Z2876,Z5413⟩,⟨⟨(R u32 Z1219 32),(R Z6668 u116 116),(R u32 Z1219 32),(R u32 Z1219 32)⟩,(R u112 Z2070 112),Z3222,Z5668⟩⟩,⟨⟨⟨(R (R (R Z321 u3 3) u5 5) u135 135),Z5857,(R (R (R Z321 u3 3) u5 5) u135 135),(R (R (R Z321 u3 3) u5 5) u135 135)⟩,⟨Z1491,(R (R (R Z7206 u18 18) u74 74) u82 82),Z1491,Z1491⟩,Z2313,Z3832⟩,⟨⟨Z656,(R (R Z6272 u75 75) u116 116),Z656,Z656⟩,⟨(R u96 Z1656 96),(R Z7471 u122 122),(R u96 Z1656 96),(R u96 Z1656 96)⟩,(R u112 Z2476 112),Z5252⟩,⟨⟨Z1095,Z6420,Z1095,Z1095⟩,⟨Z1980,(R (R (R (R Z7558 u18 18) u82 82) u118 118) u122 122),Z1980,Z1980⟩,Z3009,Z5461⟩,⟨⟨(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),(R (R Z6932 u18 18) u82 82),(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153)⟩,(R (R Z2134 u97 97) u121 121),Z3264,Z5707⟩⟩⟩,⟨⟨⟨⟨(R u68 Z173 68),Z5750,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1363,(R Z6966 u118 118),Z1363,Z1363⟩,Z2209,Z3395⟩,⟨⟨(R Z378 u4 4),Z6041,(R Z378 u4 4),(R Z378 u4 4)⟩,⟨(R u32 Z1532 32),(R (R (R Z7307 u18 18) u75 75) u82 82),(R u32 Z1532 32),(R u32 Z1532 32)⟩,Z2344,Z4874⟩,⟨⟨Z747,Z6336,Z747,Z747⟩,⟨(R (R Z1817 u97 97) u115 115),(R (R Z7504 u18 18) u82 82),(R (R Z1817 u97 97) u115 115),(R (R Z1817 u97 97) u115 115)⟩,Z2750,Z5336⟩,⟨⟨Z1163,(R Z6516 u118 118),Z1163,Z1163⟩,⟨Z2015,(R Z7668 u118 118),Z2015,Z2015⟩,Z3078,Z5548⟩⟩,⟨⟨⟨(R u65 Z231 65),Z5792,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R Z1409 u75 75),Z7078,(R Z1409 u75 75),(R Z1409 u75 75)⟩,(R u48 Z2247 48),Z3589⟩,⟨⟨Z478,Z6120,Z478,Z478⟩,⟨(R u32 Z1577 32),(R Z7346 u75 75),(R u32 Z1577 32),(R u32 Z1577 32)⟩,(R u112 Z2385 112),Z5098⟩,⟨⟨Z936,(R (R Z6366 u18 18) u82 82),Z936,Z936⟩,⟨(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R (R Z7521 u18 18) u82 82),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165)⟩,Z2833,Z5381⟩,⟨⟨Z1195,(R Z6620 u122 122),Z1195,Z1195⟩,(R u48 Z2038 48),(R Z3155 u117 117),Z5628⟩⟩,⟨⟨⟨Z289,Z5832,Z289,Z289⟩,⟨(R u96 Z1458 96),Z7145,(R u96 Z1458 96),(R u96 Z1458 96)⟩,(R u112 Z2286 112),Z3733⟩,⟨⟨Z621,(R Z6200 u74 74),Z621,Z621⟩,⟨(R u96 Z1644 96),Z7435,(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R u112 Z2432 112),Z5220⟩,⟨⟨(R (R Z1037 u82 82) u116 116),(R (R Z6388 u18 18) u82 82),(R (R Z1037 u82 82) u116 116),(R (R Z1037 u82 82) u116 116)⟩,⟨Z1940,(R (R (R Z7546 u18 18) u82 82) u116 116),Z1940,Z1940⟩,(R (R Z2892 u116 116) u118 118),Z5417⟩,⟨⟨(R u96 Z1235 96),(R Z6684 u118 118),(R u96 Z1235 96),(R u96 Z1235 96)⟩,Z2083,Z3234,Z5681⟩⟩,⟨⟨⟨Z329,Z5862,Z329,Z329⟩,⟨Z1501,(R (R (R (R Z7210 u18 18) u74 74) u82 82) u118 118),Z1501,Z1501⟩,Z2326,Z3861⟩,⟨⟨Z666,(R Z6288 u75 75),Z666,Z666⟩,⟨(R u114 (R u98 Z1750 98) 114),Z7485,(R u114 (R u98 Z1750 98) 114),(R u114 (R u98 Z1750 98) 114)⟩,(R u112 Z2480 112),Z5266⟩,⟨⟨Z1115,Z6436,Z1115,Z1115⟩,⟨Z1989,(R (R Z7562 u18 18) u82 82),Z1989,Z1989⟩,(R (R (R Z3023 u51 51) u57 57) u187 187),Z5478⟩,⟨⟨Z1292,(R Z6940 u116 116),Z1292,Z1292⟩,Z2140,(R u48 (R u32 Z3284 32) 48),Z5726⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z5731,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1307,(R (R Z6948 u18 18) u82 82),Z1307,Z1307⟩,(R Z2162 u34 34),Z3329⟩,⟨⟨Z343,Z5867,Z343,Z343⟩,⟨Z1510,(R Z7215 u74 74),Z1510,Z1510⟩,Z2332,Z3876⟩,⟨⟨Z690,(R (R Z6296 u18 18) u82 82),Z690,Z690⟩,⟨(R (R (R Z1787 u3 3) u33 33) u163 163),(R (R Z7492 u18 18) u82 82),(R (R (R Z1787 u3 3) u33 33) u163 163),(R (R (R Z1787 u3 3) u33 33) u163 163)⟩,(R u112 Z2487 112),Z5298⟩,⟨⟨(R (R Z1143 u82 82) u118 118),Z6460,(R (R Z1143 u82 82) u118 118),(R (R Z1143 u82 82) u118 118)⟩,⟨Z1995,Z7567,Z1995,Z1995⟩,(R Z3048 u121 121),Z5501⟩⟩,⟨⟨⟨(R u68 Z186 68),Z5765,(R u68 Z186 68),(R u68 Z186 68)⟩,⟨Z1378,Z6978,Z1378,Z1378⟩,Z2226,Z3434⟩,⟨⟨(R u68 Z392 68),Z6068,(R u68 Z392 68),(R u68 Z392 68)⟩,⟨(R u96 Z1548 96),(R (R (R Z7313 u18 18) u75 75) u82 82),(R u96 Z1548 96),(R u96 Z1548 96)⟩,(R u48 Z2350 48),Z4903⟩,⟨⟨(R Z773 u75 75),(R (R Z6350 u18 18) u82 82),(R Z773 u75 75),(R Z773 u75 75)⟩,⟨(R (R Z1840 u4 4) u34 34),(R (R (R Z7509 u18 18) u82 82) u122 122),(R (R Z1840 u4 4) u34 34),(R (R Z1840 u4 4) u34 34)⟩,(R (R (R Z2759 u50 50) u53 53) u182 182),Z5360⟩,⟨⟨Z1175,Z6572,Z1175,Z1175⟩,⟨Z2020,Z7704,Z2020,Z2020⟩,Z3108,Z5564⟩⟩,⟨⟨⟨(R u65 Z239 65),Z5815,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u32 Z1431 32),(R (R Z7086 u18 18) u82 82),(R u32 Z1431 32),(R u32 Z1431 32)⟩,(R u48 Z2259 48),Z3618⟩,⟨⟨Z531,Z6144,Z531,Z531⟩,⟨(R u96 Z1600 96),(R (R Z7400 u18 18) u82 82),(R u96 Z1600 96),(R u96 Z1600 96)⟩,(R u112 Z2390 112),Z5137⟩,⟨⟨Z967,(R (R Z6372 u18 18) u82 82),Z967,Z967⟩,⟨Z1906,(R (R Z7535 u18 18) u82 82),Z1906,Z1906⟩,(R (R Z2839 u115 115) u117 117),Z5395⟩,⟨⟨Z1200,Z6640,Z1200,Z1200⟩,(R u48 Z2047 48),Z3175,Z5652⟩⟩,⟨⟨⟨(R Z298 u66 66),Z5848,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨Z1481,(R (R Z7176 u74 74) u75 75),Z1481,Z1481⟩,Z2303,Z3761⟩,⟨⟨(R (R (R Z640 u5 5) u9 9) u141 141),(R (R (R Z6240 u18 18) u75 75) u82 82),(R (R (R Z640 u5 5) u9 9) u141 141),(R (R (R Z640 u5 5) u9 9) u141 141)⟩,⟨(R u96 Z1649 96),Z7442,(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R u112 Z2437 112),Z5235⟩,⟨⟨(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149),(R (R Z6396 u18 18) u82 82),(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149)⟩,⟨(R u98 Z1957 98),(R (R Z7551 u18 18) u82 82),(R u98 Z1957 98),(R u98 Z1957 98)⟩,(R (R (R Z2967 u50 50) u57 57) u186 186),Z5439⟩,⟨⟨(R u96 Z1244 96),(R Z6704 u122 122),(R u96 Z1244 96),(R u96 Z1244 96)⟩,Z2110,Z3251,Z5695⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z5742,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R (R Z1354 u74 74) u82 82),(R (R (R Z6953 u18 18) u82 82) u116 116),(R (R Z1354 u74 74) u82 82),(R (R Z1354 u74 74) u82 82)⟩,Z2189,Z3337⟩,⟨⟨Z348,Z5871,Z348,Z348⟩,⟨Z1514,(R (R (R Z7293 u18 18) u75 75) u82 82),Z1514,Z1514⟩,Z2336,Z3885⟩,⟨⟨(R Z720 u74 74),Z6316,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1796,(R (R (R Z7496 u18 18) u82 82) u118 118),Z1796,Z1796⟩,Z2648,Z5305⟩,⟨⟨(R (R Z1147 u82 82) u118 118),Z6480,(R (R Z1147 u82 82) u118 118),(R (R Z1147 u82 82) u118 118)⟩,⟨Z2004,(R Z7613 u118 118),Z2004,Z2004⟩,Z3054,Z5513⟩⟩,⟨⟨⟨(R u68 (R Z190 u66 66) 68),Z5776,(R u68 (R Z190 u66 66) 68),(R u68 (R Z190 u66 66) 68)⟩,⟨Z1395,Z7018,Z1395,Z1395⟩,Z2236,Z3452⟩,⟨⟨(R u65 Z452 65),(R Z6104 u74 74),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u96 Z1558 96),(R (R (R (R Z7317 u18 18) u75 75) u82 82) u122 122),(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R u48 Z2361 48),Z5053⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R (R Z6355 u18 18) u82 82),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u98 (R u68 Z1848 68) 98),(R (R Z7514 u18 18) u82 82),(R u98 (R u68 Z1848 68) 98),(R u98 (R u68 Z1848 68) 98)⟩,Z2797,Z5368⟩,⟨⟨Z1186,Z6588,Z1186,Z1186⟩,⟨Z2024,(R Z7826 u118 118),Z2024,Z2024⟩,(R (R (R Z3126 u53 53) u57 57) u189 189),Z5581⟩⟩,⟨⟨⟨(R u2 Z259 2),Z5824,(R u2 Z259 2),(R u2 Z259 2)⟩,⟨(R u96 Z1445 96),(R (R (R Z7090 u18 18) u82 82) u118 118),(R u96 Z1445 96),(R u96 Z1445 96)⟩,(R u112 Z2273 112),Z3672⟩,⟨⟨Z569,(R Z6160 u122 122),Z569,Z569⟩,⟨(R u96 Z1604 96),(R (R (R Z7405 u18 18) u82 82) u116 116),(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R u48 Z2407 48),Z5164⟩,⟨⟨(R (R Z986 u81 81) u115 115),(R (R Z6376 u18 18) u82 82),(R (R Z986 u81 81) u115 115),(R (R Z986 u81 81) u115 115)⟩,⟨(R (R Z1920 u97 97) u117 117),(R (R Z7539 u18 18) u82 82),(R (R Z1920 u97 97) u117 117),(R (R Z1920 u97 97) u117 117)⟩,Z2852,Z5408⟩,⟨⟨(R u32 Z1212 32),(R (R Z6656 u116 116) u118 118),(R u32 Z1212 32),(R u32 Z1212 32)⟩,(R u112 Z2064 112),(R (R Z3206 u118 118) u122 122),Z5660⟩⟩,⟨⟨⟨Z309,Z5854,Z309,Z309⟩,⟨Z1486,(R (R (R Z7202 u18 18) u74 74) u82 82),Z1486,Z1486⟩,Z2309,Z3829⟩,⟨⟨Z650,(R Z6260 u75 75),Z650,Z650⟩,⟨(R u96 Z1653 96),Z7460,(R u96 Z1653 96),(R u96 Z1653 96)⟩,(R u112 Z2473 112),Z5243⟩,⟨⟨(R (R Z1091 u81 81) u117 117),Z6404,(R (R Z1091 u81 81) u117 117),(R (R Z1091 u81 81) u117 117)⟩,⟨(R Z1974 u118 118),(R (R (R Z7555 u18 18) u82 82) u116 116),(R Z1974 u118 118),(R Z1974 u118 118)⟩,Z2999,Z5458⟩,⟨⟨Z1255,(R (R (R Z6903 u18 18) u74 74) u82 82),Z1255,Z1255⟩,(R (R Z2130 u97 97) u121 121),Z3260,Z5704⟩⟩⟩,⟨⟨⟨⟨(R u65 Z127 65),Z5747,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R (R Z1358 u74 74) u82 82) u122 122),(R (R Z6957 u18 18) u82 82),(R (R (R Z1358 u74 74) u82 82) u122 122),(R (R (R Z1358 u74 74) u82 82) u122 122)⟩,Z2203,Z3392⟩,⟨⟨Z352,Z5938,Z352,Z352⟩,⟨Z1518,(R Z7303 u75 75),Z1518,Z1518⟩,Z2341,Z4821⟩,⟨⟨Z735,(R Z6328 u116 116),Z735,Z735⟩,⟨(R Z1813 u97 97),(R (R Z7500 u18 18) u82 82),(R Z1813 u97 97),(R Z1813 u97 97)⟩,(R (R (R Z2652 u50 50) u51 51) u180 180),Z5309⟩,⟨⟨Z1159,Z6500,Z1159,Z1159⟩,⟨Z2010,Z7653,Z2010,Z2010⟩,Z3066,Z5538⟩⟩,⟨⟨⟨(R u65 Z225 65),Z5785,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1404,Z7070,Z1404,Z1404⟩,(R Z2240 u75 75),Z3515⟩,⟨⟨Z472,(R (R Z6114 u18 18) u82 82),Z472,Z472⟩,⟨(R u32 Z1574 32),(R Z7332 u75 75),(R u32 Z1574 32),(R u32 Z1574 32)⟩,(R u112 Z2376 112),Z5088⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R (R Z6359 u18 18) u82 82),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1871,(R (R Z7518 u18 18) u82 82),Z1871,Z1871⟩,(R (R (R Z2810 u51 51) u53 53) u183 183),Z5372⟩,⟨⟨Z1191,(R Z6608 u116 116),Z1191,Z1191⟩,Z2028,Z3147,Z5597⟩⟩,⟨⟨⟨(R u2 Z264 2),Z5829,(R u2 Z264 2),(R u2 Z264 2)⟩,⟨(R u96 Z1452 96),(R (R Z7094 u18 18) u82 82),(R u96 Z1452 96),(R u96 Z1452 96)⟩,(R u112 Z2280 112),Z3708⟩,⟨⟨(R u68 Z611 68),(R (R (R Z6178 u18 18) u74 74) u82 82),(R u68 Z611 68),(R u68 Z611 68)⟩,⟨(R u96 Z1608 96),(R (R Z7409 u18 18) u82 82),(R u96 Z1608 96),(R u96 Z1608 96)⟩,(R u112 Z2429 112),Z5206⟩,⟨⟨(R (R Z1015 u4 4) u18 18),(R (R (R Z6384 u18 18) u82 82) u118 118),(R (R Z1015 u4 4) u18 18),(R (R Z1015 u4 4) u18 18)⟩,⟨Z1927,(R (R (R Z7543 u18 18) u82 82) u122 122),Z1927,Z1927⟩,(R (R Z2887 u116 116) u118 118),Z5414⟩,⟨⟨(R u32 Z1221 32),(R Z6672 u116 116),(R u32 Z1221 32),(R u32 Z1221 32)⟩,(R u112 Z2073 112),Z3228,Z5669⟩⟩,⟨⟨⟨(R (R (R Z322 u3 3) u5 5) u135 135),Z5859,(R (R (R Z322 u3 3) u5 5) u135 135),(R (R (R Z322 u3 3) u5 5) u135 135)⟩,⟨Z1497,(R (R (R Z7207 u18 18) u74 74) u82 82),Z1497,Z1497⟩,Z2314,Z3858⟩,⟨⟨Z657,(R (R Z6276 u75 75) u118 118),Z657,Z657⟩,⟨(R u96 Z1657 96),Z7472,(R u96 Z1657 96),(R u96 Z1657 96)⟩,(R u112 Z2477 112),Z5262⟩,⟨⟨Z1099,Z6424,Z1099,Z1099⟩,⟨Z1983,(R (R (R Z7559 u18 18) u82 82) u118 118),Z1983,Z1983⟩,Z3018,Z5462⟩,⟨⟨Z1281,Z6934,Z1281,Z1281⟩,(R (R Z2135 u97 97) u121 121),(R u48 (R u32 Z3274 32) 48),Z5713⟩⟩⟩,⟨⟨⟨⟨(R u68 Z174 68),Z5751,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1369,Z6971,Z1369,Z1369⟩,Z2212,Z3397⟩,⟨⟨(R Z379 u4 4),Z6044,(R Z379 u4 4),(R Z379 u4 4)⟩,⟨(R u32 Z1534 32),(R (R (R Z7308 u18 18) u75 75) u82 82),(R u32 Z1534 32),(R u32 Z1534 32)⟩,Z2345,Z4875⟩,⟨⟨Z749,(R Z6340 u122 122),Z749,Z749⟩,⟨Z1818,(R (R Z7505 u18 18) u82 82),Z1818,Z1818⟩,Z2754,Z5337⟩,⟨⟨Z1164,Z6520,Z1164,Z1164⟩,⟨Z2016,(R Z7670 u122 122),Z2016,Z2016⟩,(R (R Z3099 u116 116) u122 122),Z5560⟩⟩,⟨⟨⟨(R u65 Z232 65),Z5794,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1410 u75 75),Z7080,(R Z1410 u75 75),(R Z1410 u75 75)⟩,(R u48 Z2248 48),Z3591⟩,⟨⟨(R u2 Z479 2),Z6124,(R u2 Z479 2),(R u2 Z479 2)⟩,⟨(R u32 Z1579 32),(R (R Z7364 u75 75) u116 116),(R u32 Z1579 32),(R u32 Z1579 32)⟩,(R u112 Z2386 112),Z5101⟩,⟨⟨Z941,(R (R Z6368 u18 18) u82 82),Z941,Z941⟩,⟨(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R (R Z7531 u18 18) u82 82),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165)⟩,(R (R Z2834 u115 115) u117 117),Z5389⟩,⟨⟨Z1196,Z6624,Z1196,Z1196⟩,(R u48 Z2039 48),(R (R Z3156 u117 117) u121 121),Z5634⟩⟩,⟨⟨⟨Z293,Z5833,Z293,Z293⟩,⟨Z1466,(R Z7152 u116 116),Z1466,Z1466⟩,(R u112 Z2287 112),Z3735⟩,⟨⟨Z622,(R (R Z6212 u74 74) u116 116),Z622,Z622⟩,⟨(R u96 Z1645 96),Z7437,(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R u112 Z2433 112),Z5221⟩,⟨⟨Z1042,(R (R (R Z6389 u18 18) u82 82) u122 122),Z1042,Z1042⟩,⟨(R Z1950 u34 34),(R (R (R Z7547 u18 18) u82 82) u118 118),(R Z1950 u34 34),(R Z1950 u34 34)⟩,Z2958,Z5423⟩,⟨⟨(R u96 Z1236 96),(R Z6688 u118 118),(R u96 Z1236 96),(R u96 Z1236 96)⟩,Z2084,Z3235,Z5683⟩⟩,⟨⟨⟨Z330,Z5863,Z330,Z330⟩,⟨Z1503,(R (R (R Z7211 u18 18) u74 74) u82 82),Z1503,Z1503⟩,Z2327,Z3862⟩,⟨⟨Z669,(R Z6292 u75 75),Z669,Z669⟩,⟨(R u114 (R u98 Z1752 98) 114),(R Z7487 u122 122),(R u114 (R u98 Z1752 98) 114),(R u114 (R u98 Z1752 98) 114)⟩,(R u112 Z2481 112),Z5267⟩,⟨⟨(R Z1121 u18 18),(R Z6440 u122 122),(R Z1121 u18 18),(R Z1121 u18 18)⟩,⟨Z1990,(R (R Z7563 u18 18) u82 82),Z1990,Z1990⟩,(R (R (R Z3025 u51 51) u57 57) u187 187),Z5479⟩,⟨⟨(R (R Z1302 u81 81) u121 121),(R Z6943 u122 122),(R (R Z1302 u81 81) u121 121),(R (R Z1302 u81 81) u121 121)⟩,Z2142,(R u112 (R u96 Z3300 96) 112),Z5727⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z5738,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨Z1311,(R (R Z6950 u18 18) u82 82),Z1311,Z1311⟩,(R u98 Z2164 98),Z3331⟩,⟨⟨Z344,Z5868,Z344,Z344⟩,⟨Z1511,(R (R Z7222 u74 74) u118 118),Z1511,Z1511⟩,Z2333,Z3880⟩,⟨⟨Z694,Z6300,Z694,Z694⟩,⟨(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),(R (R Z7493 u18 18) u82 82),(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163)⟩,Z2645,Z5300⟩,⟨⟨(R (R Z1144 u82 82) u118 118),Z6468,(R (R Z1144 u82 82) u118 118),(R (R Z1144 u82 82) u118 118)⟩,⟨Z1996,Z7571,Z1996,Z1996⟩,(R (R Z3049 u115 115) u121 121),Z5503⟩⟩,⟨⟨⟨(R u68 Z187 68),Z5766,(R u68 Z187 68),(R u68 Z187 68)⟩,⟨Z1380,(R Z6979 u122 122),Z1380,Z1380⟩,Z2227,Z3436⟩,⟨⟨Z403,(R Z6080 u116 116),Z403,Z403⟩,⟨(R u96 Z1549 96),(R (R (R (R Z7314 u18 18) u75 75) u82 82) u116 116),(R u96 Z1549 96),(R u96 Z1549 96)⟩,(R u48 Z2351 48),Z4994⟩,⟨⟨Z774,(R (R Z6351 u18 18) u82 82),Z774,Z774⟩,⟨(R (R Z1844 u4 4) u34 34),(R (R Z7510 u18 18) u82 82),(R (R Z1844 u4 4) u34 34),(R (R Z1844 u4 4) u34 34)⟩,Z2787,Z5362⟩,⟨⟨Z1178,Z6576,Z1178,Z1178⟩,⟨Z2021,(R (R Z7818 u116 116) u118 118),Z2021,Z2021⟩,Z3109,Z5565⟩⟩,⟨⟨⟨Z244,Z5816,Z244,Z244⟩,⟨(R u32 Z1432 32),(R (R Z7087 u18 18) u82 82),(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R u48 Z2261 48),Z3619⟩,⟨⟨(R (R (R Z534 u3 3) u9 9) u139 139),(R Z6148 u116 116),(R (R (R Z534 u3 3) u9 9) u139 139),(R (R (R Z534 u3 3) u9 9) u139 139)⟩,⟨(R u96 Z1601 96),(R (R Z7402 u18 18) u82 82),(R u96 Z1601 96),(R u96 Z1601 96)⟩,(R u48 Z2402 48),Z5144⟩,⟨⟨Z979,(R (R Z6373 u18 18) u82 82),Z979,Z979⟩,⟨Z1912,(R (R (R Z7536 u18 18) u82 82) u122 122),Z1912,Z1912⟩,Z2840,Z5404⟩,⟨⟨(R u32 Z1203 32),(R Z6644 u122 122),(R u32 Z1203 32),(R u32 Z1203 32)⟩,(R u48 Z2050 48),Z3180,Z5657⟩⟩,⟨⟨⟨(R Z299 u66 66),Z5849,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨Z1483,(R (R (R Z7188 u18 18) u74 74) u82 82),Z1483,Z1483⟩,Z2304,Z3762⟩,⟨⟨(R (R (R Z643 u5 5) u9 9) u141 141),(R Z6244 u75 75),(R (R (R Z643 u5 5) u9 9) u141 141),(R (R (R Z643 u5 5) u9 9) u141 141)⟩,⟨(R u96 Z1650 96),Z7443,(R u96 Z1650 96),(R u96 Z1650 96)⟩,(R u48 Z2460 48),Z5236⟩,⟨⟨Z1070,(R (R Z6398 u18 18) u82 82),Z1070,Z1070⟩,⟨Z1959,(R (R (R (R Z7552 u18 18) u82 82) u116 116) u118 118),Z1959,Z1959⟩,(R (R (R Z2968 u50 50) u57 57) u186 186),Z5442⟩,⟨⟨(R u96 Z1245 96),(R Z6708 u122 122),(R u96 Z1245 96),(R u96 Z1245 96)⟩,Z2113,Z3252,Z5696⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z5743,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R (R Z1355 u82 82) u122 122),(R (R (R Z6954 u18 18) u82 82) u118 118),(R (R Z1355 u82 82) u122 122),(R (R Z1355 u82 82) u122 122)⟩,Z2192,Z3338⟩,⟨⟨Z349,Z5872,Z349,Z349⟩,⟨Z1515,(R Z7296 u75 75),Z1515,Z1515⟩,Z2338,Z4753⟩,⟨⟨Z721,Z6320,Z721,Z721⟩,⟨Z1798,(R (R Z7497 u18 18) u82 82),Z1798,Z1798⟩,(R (R (R Z2649 u50 50) u51 51) u180 180),Z5306⟩,⟨⟨Z1148,(R Z6484 u122 122),Z1148,Z1148⟩,⟨Z2006,Z7614,Z2006,Z2006⟩,Z3056,Z5521⟩⟩,⟨⟨⟨(R u68 (R Z191 u66 66) 68),Z5778,(R u68 (R Z191 u66 66) 68),(R u68 (R Z191 u66 66) 68)⟩,⟨Z1397,(R (R (R Z7039 u18 18) u74 74) u82 82),Z1397,Z1397⟩,(R Z2237 u75 75),Z3460⟩,⟨⟨(R (R Z455 u74 74) u75 75),(R Z6108 u75 75),(R (R Z455 u74 74) u75 75),(R (R Z455 u74 74) u75 75)⟩,⟨(R u96 Z1559 96),(R (R (R Z7318 u18 18) u75 75) u82 82),(R u96 Z1559 96),(R u96 Z1559 96)⟩,(R u48 Z2362 48),Z5056⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R (R Z6356 u18 18) u82 82),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u68 Z1853 68),(R (R Z7515 u18 18) u82 82),(R u68 Z1853 68),(R u68 Z1853 68)⟩,Z2807,Z5369⟩,⟨⟨Z1187,Z6596,Z1187,Z1187⟩,⟨Z2025,Z7851,Z2025,Z2025⟩,(R (R (R Z3127 u53 53) u57 57) u189 189),Z5582⟩⟩,⟨⟨⟨(R u2 Z260 2),Z5825,(R u2 Z260 2),(R u2 Z260 2)⟩,⟨(R u96 Z1446 96),(R (R Z7091 u18 18) u82 82),(R u96 Z1446 96),(R u96 Z1446 96)⟩,(R u112 Z2274 112),Z3677⟩,⟨⟨Z588,Z6164,Z588,Z588⟩,⟨(R u96 Z1605 96),(R (R (R Z7406 u18 18) u82 82) u118 118),(R u96 Z1605 96),(R u96 Z1605 96)⟩,(R u48 Z2409 48),Z5186⟩,⟨⟨(R (R Z988 u81 81) u115 115),(R (R (R Z6377 u18 18) u82 82) u116 116),(R (R Z988 u81 81) u115 115),(R (R Z988 u81 81) u115 115)⟩,⟨(R (R Z1922 u97 97) u117 117),(R (R (R Z7540 u18 18) u82 82) u116 116),(R (R Z1922 u97 97) u117 117),(R (R Z1922 u97 97) u117 117)⟩,Z2853,Z5410⟩,⟨⟨(R u32 Z1216 32),(R Z6660 u116 116),(R u32 Z1216 32),(R u32 Z1216 32)⟩,(R u112 Z2065 112),(R (R Z3210 u118 118) u122 122),Z5661⟩⟩,⟨⟨⟨Z310,Z5855,Z310,Z310⟩,⟨Z1487,(R (R (R Z7203 u18 18) u74 74) u82 82),Z1487,Z1487⟩,Z2310,Z3830⟩,⟨⟨Z651,(R Z6264 u75 75),Z651,Z651⟩,⟨(R u96 Z1654 96),(R Z7468 u116 116),(R u96 Z1654 96),(R u96 Z1654 96)⟩,(R u112 Z2474 112),Z5244⟩,⟨⟨(R (R Z1093 u81 81) u117 117),Z6408,(R (R Z1093 u81 81) u117 117),(R (R Z1093 u81 81) u117 117)⟩,⟨Z1977,(R (R (R Z7556 u18 18) u82 82) u116 116),Z1977,Z1977⟩,Z3005,Z5459⟩,⟨⟨(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),(R (R (R Z6918 u18 18) u75 75) u82 82),(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153)⟩,(R Z2131 u97 97),Z3261,Z5705⟩⟩⟩,⟨⟨⟨⟨(R u65 Z130 65),Z5748,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R (R Z1359 u74 74) u82 82) u122 122),(R (R Z6958 u18 18) u82 82),(R (R (R Z1359 u74 74) u82 82) u122 122),(R (R (R Z1359 u74 74) u82 82) u122 122)⟩,Z2204,Z3393⟩,⟨⟨Z353,Z6032,Z353,Z353⟩,⟨(R u32 Z1520 32),(R Z7305 u75 75),(R u32 Z1520 32),(R u32 Z1520 32)⟩,Z2342,Z4848⟩,⟨⟨Z741,(R Z6332 u118 118),Z741,Z741⟩,⟨(R (R Z1814 u97 97) u115 115),(R (R Z7501 u18 18) u82 82),(R (R Z1814 u97 97) u115 115),(R (R Z1814 u97 97) u115 115)⟩,Z2748,Z5312⟩,⟨⟨Z1160,Z6508,Z1160,Z1160⟩,⟨Z2013,Z7660,Z2013,Z2013⟩,Z3075,Z5543⟩⟩,⟨⟨⟨(R u65 Z226 65),Z5787,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1407 u75 75),Z7071,(R Z1407 u75 75),(R Z1407 u75 75)⟩,(R Z2241 u75 75),Z3533⟩,⟨⟨(R u2 Z474 2),(R (R Z6115 u18 18) u82 82),(R u2 Z474 2),(R u2 Z474 2)⟩,⟨(R u32 Z1575 32),(R Z7336 u75 75),(R u32 Z1575 32),(R u32 Z1575 32)⟩,(R u112 Z2377 112),Z5091⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R (R Z6360 u18 18) u82 82),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1873,(R (R (R Z7519 u18 18) u82 82) u122 122),Z1873,Z1873⟩,(R (R (R Z2813 u51 51) u53 53) u183 183),Z5374⟩,⟨⟨Z1192,(R Z6612 u118 118),Z1192,Z1192⟩,Z2029,(R (R Z3152 u117 117) u121 121),Z5603⟩⟩,⟨⟨⟨(R u2 Z266 2),Z5830,(R u2 Z266 2),(R u2 Z266 2)⟩,⟨(R u96 Z1456 96),Z7100,(R u96 Z1456 96),(R u96 Z1456 96)⟩,(R u112 Z2281 112),Z3710⟩,⟨⟨(R (R Z614 u74 74) u75 75),(R (R (R Z6179 u18 18) u74 74) u82 82),(R (R Z614 u74 74) u75 75),(R (R Z614 u74 74) u75 75)⟩,⟨(R u32 Z1642 32),(R (R Z7410 u18 18) u82 82),(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R u112 Z2430 112),Z5211⟩,⟨⟨(R u68 Z1021 68),(R (R Z6385 u18 18) u82 82),(R u68 Z1021 68),(R u68 Z1021 68)⟩,⟨Z1932,(R (R Z7544 u18 18) u82 82),Z1932,Z1932⟩,(R (R Z2888 u116 116) u118 118),Z5415⟩,⟨⟨(R u96 Z1229 96),(R Z6676 u118 118),(R u96 Z1229 96),(R u96 Z1229 96)⟩,(R u112 Z2074 112),Z3229,Z5671⟩⟩,⟨⟨⟨(R (R (R Z323 u3 3) u5 5) u135 135),Z5860,(R (R (R Z323 u3 3) u5 5) u135 135),(R (R (R Z323 u3 3) u5 5) u135 135)⟩,⟨Z1498,(R (R (R Z7208 u18 18) u74 74) u82 82),Z1498,Z1498⟩,Z2315,Z3859⟩,⟨⟨Z663,(R Z6280 u75 75),Z663,Z663⟩,⟨(R u96 Z1658 96),(R Z7475 u116 116),(R u96 Z1658 96),(R u96 Z1658 96)⟩,(R u112 Z2478 112),Z5263⟩,⟨⟨Z1104,(R Z6428 u116 116),Z1104,Z1104⟩,⟨Z1984,(R (R (R Z7560 u18 18) u82 82) u118 118),Z1984,Z1984⟩,(R (R (R Z3020 u51 51) u57 57) u187 187),Z5463⟩,⟨⟨Z1283,Z6935,Z1283,Z1283⟩,Z2136,(R u48 (R u32 Z3280 32) 48),Z5721⟩⟩⟩,⟨⟨⟨⟨(R u68 Z175 68),Z5760,(R u68 Z175 68),(R u68 Z175 68)⟩,⟨Z1374,Z6973,Z1374,Z1374⟩,Z2217,Z3399⟩,⟨⟨(R u68 Z380 68),(R (R Z6045 u18 18) u82 82),(R u68 Z380 68),(R u68 Z380 68)⟩,⟨(R u32 Z1535 32),(R (R (R Z7309 u18 18) u75 75) u82 82),(R u32 Z1535 32),(R u32 Z1535 32)⟩,Z2346,Z4878⟩,⟨⟨Z764,Z6344,Z764,Z764⟩,⟨Z1824,(R (R (R Z7506 u18 18) u82 82) u116 116),Z1824,Z1824⟩,(R (R (R Z2755 u50 50) u53 53) u182 182),Z5353⟩,⟨⟨Z1167,(R Z6524 u122 122),Z1167,Z1167⟩,⟨Z2017,Z7671,Z2017,Z2017⟩,(R (R Z3100 u116 116) u122 122),Z5561⟩⟩,⟨⟨⟨(R u65 Z233 65),Z5810,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1411 u75 75),(R (R Z7082 u18 18) u82 82),(R Z1411 u75 75),(R Z1411 u75 75)⟩,(R u48 Z2253 48),Z3614⟩,⟨⟨Z518,Z6128,Z518,Z518⟩,⟨(R u32 Z1581 32),(R Z7393 u75 75),(R u32 Z1581 32),(R u32 Z1581 32)⟩,(R u112 Z2387 112),Z5107⟩,⟨⟨(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),(R (R Z6369 u18 18) u82 82),(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147)⟩,⟨(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R (R Z7532 u18 18) u82 82),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165)⟩,(R (R Z2835 u115 115) u117 117),Z5391⟩,⟨⟨Z1197,Z6628,Z1197,Z1197⟩,(R u48 Z2041 48),(R (R Z3157 u117 117) u121 121),Z5647⟩⟩,⟨⟨⟨(R Z294 u66 66),Z5834,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨Z1471,Z7154,Z1471,Z1471⟩,Z2295,Z3758⟩,⟨⟨Z628,(R (R Z6224 u74 74) u122 122),Z628,Z628⟩,⟨(R u96 Z1646 96),(R Z7438 u116 116),(R u96 Z1646 96),(R u96 Z1646 96)⟩,(R u112 Z2434 112),Z5227⟩,⟨⟨Z1044,(R (R (R Z6390 u18 18) u82 82) u122 122),Z1044,Z1044⟩,⟨(R u98 Z1951 98),(R (R Z7548 u18 18) u82 82),(R u98 Z1951 98),(R u98 Z1951 98)⟩,Z2959,Z5427⟩,⟨⟨(R u96 Z1238 96),(R Z6692 u122 122),(R u96 Z1238 96),(R u96 Z1238 96)⟩,(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),Z3236,Z5684⟩⟩,⟨⟨⟨Z333,Z5864,Z333,Z333⟩,⟨Z1505,(R (R (R (R Z7212 u18 18) u74 74) u82 82) u122 122),Z1505,Z1505⟩,Z2328,Z3873⟩,⟨⟨Z670,(R (R Z6293 u18 18) u82 82),Z670,Z670⟩,⟨(R u114 (R u98 Z1755 98) 114),Z7488,(R u114 (R u98 Z1755 98) 114),(R u114 (R u98 Z1755 98) 114)⟩,(R u112 Z2482 112),Z5287⟩,⟨⟨Z1124,Z6444,Z1124,Z1124⟩,⟨Z1991,(R (R (R Z7564 u18 18) u82 82) u122 122),Z1991,Z1991⟩,Z3044,Z5480⟩,⟨⟨(R (R Z1304 u81 81) u121 121),Z6944,(R (R Z1304 u81 81) u121 121),(R (R Z1304 u81 81) u121 121)⟩,Z2146,(R u112 (R u96 Z3306 96) 112),Z5728⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27032 ok27032)
