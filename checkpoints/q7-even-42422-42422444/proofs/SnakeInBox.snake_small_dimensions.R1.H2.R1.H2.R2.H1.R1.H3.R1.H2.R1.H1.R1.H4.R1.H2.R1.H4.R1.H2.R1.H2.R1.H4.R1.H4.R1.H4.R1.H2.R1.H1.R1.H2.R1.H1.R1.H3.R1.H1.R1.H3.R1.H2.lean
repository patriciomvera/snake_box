import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s20923 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 9150512902146787754038) (lf 90117) (lf 90117)) (node (lf 16711622825) (lf 1062924286098554888) (lf 16711622825) (lf 16711622825)) (lf 778329) (lf 3260741)) (node (node (lf 81605370651179753903570950) (lf 134151224172660) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 1613893) (lf 15838576662) (lf 1613893) (lf 1613893)) (lf 132507057873069) (lf 3408255)) (node (node (lf 122058542678175) (lf 2105454) (lf 122058542678175) (lf 122058542678175)) (node (lf 130306155323533) (lf 137455463252086) (lf 130306155323533) (lf 130306155323533)) (lf 136356019486902) (lf 8043555121041219354652)) (node (node (lf 3154436111) (lf 1157554859894734918) (lf 3154436111) (lf 3154436111)) (node (lf 1108007568621101254) (lf 7453376409769309945894) (lf 1108007568621101254) (lf 1108007568621101254)) (lf 3326211) (lf 8043735266125826129950))) (node (node (node (lf 2617434119) (lf 9298239979323086733370) (lf 2617434119) (lf 2617434119)) (node (lf 4094009373) (lf 9076680866765797359628) (lf 4094009373) (lf 4094009373)) (lf 1810593) (lf 3227987)) (node (node (lf 79724190736521) (lf 1157554855733985288) (lf 79724190736521) (lf 79724190736521)) (node (lf 13826064583) (lf 91270471270436) (lf 13826064583) (lf 13826064583)) (lf 9298240007368015970476) (lf 9371720687753653223440)) (node (node (lf 1315079681179164676) (lf 141298384551962) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 122609439695047) (lf 7382646806) (lf 122609439695047) (lf 122609439695047)) (lf 140204713140459) (lf 8043618171436002656284)) (node (node (lf 3288702993) (lf 10805428306) (lf 3288702993) (lf 3288702993)) (node (lf 1794139) (lf 9076707919149887209540) (lf 1794139) (lf 1794139)) (lf 3522833) (lf 9371765739143089799212))) (node (node (node (lf 900812294652559497) (lf 9372026965513663807564) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 8523341855) (lf 9530359822) (lf 8523341855) (lf 8523341855)) (lf 16443547813) (lf 3342701)) (node (node (lf 972878685320454280) (lf 1062938032141598732) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 13490495625) (lf 134151559610406) (lf 13490495625) (lf 13490495625)) (lf 1153054011597390000) (lf 6862891440528599253016)) (node (node (lf 12215238823) (lf 1157554857613033508) (lf 12215238823) (lf 12215238823)) (node (lf 14027432137) (lf 108857154650138) (lf 14027432137) (lf 14027432137)) (lf 114852675792886373586534460) (lf 6862945487022662680606)) (node (node (lf 1532087) (lf 1126035157578367094) (lf 1532087) (lf 1532087)) (node (lf 137453853434058) (lf 9224281872839343685702) (lf 137453853434058) (lf 137453853434058)) (lf 3522847) (lf 9298239971626505338924))) (node (node (node (lf 81000834017446539126980612) (lf 9372081013107238862932) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1564861) (lf 9076689875064563744782) (lf 1564861) (lf 1564861)) (lf 131956697792680) (lf 3539321)) (node (node (lf 51129237069837) (lf 1125988427059118094) (lf 51129237069837) (lf 51129237069837)) (node (lf 1679437) (lf 13556662346) (lf 1679437) (lf 1679437)) (lf 1117027413064843444) (lf 6641539521041959993372)) (node (node (lf 163831125229578) (lf 1157559255793827878) (lf 163831125229578) (lf 163831125229578)) (node (lf 1098999269854716100) (lf 882795694300626980) (lf 1098999269854716100) (lf 1098999269854716100)) (lf 1153061708849987774) (lf 7822257243650597011486)) (node (node (lf 16577388711) (lf 74772293795848) (lf 16577388711) (lf 16577388711)) (node (lf 14832803997) (lf 137447141654610) (lf 14832803997) (lf 14832803997)) (lf 3506477) (lf 9150666020136072118318)))) (node (node (node (node (lf 2483101701) (lf 9372026953419035902006) (lf 2483101701) (lf 2483101701)) (node (lf 67624059232283) (lf 1125974681821495304) (lf 67624059232283) (lf 67624059232283)) (lf 1056857) (lf 3457353)) (node (node (lf 113811198828687) (lf 10805641224) (lf 113811198828687) (lf 113811198828687)) (node (lf 1459212463588810756) (lf 16778215446) (lf 1459212463588810756) (lf 1459212463588810756)) (lf 139104396091621) (lf 5829873768000938803216)) (node (node (lf 270367) (lf 17248993398) (lf 270367) (lf 270367)) (node (lf 8117504253868195217548) (lf 891820483057057814) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 13872528070710259286072) (lf 7527055294175667142684)) (node (node (lf 61026049777679) (lf 1107994370789785670) (lf 61026049777679) (lf 61026049777679)) (node (lf 8120901717) (lf 909818391576526886) (lf 8120901717) (lf 8120901717)) (lf 3482023) (lf 9298140884738121613342))) (node (node (node (lf 13745036271621) (lf 8855365009061525962828) (lf 13745036271621) (lf 13745036271621)) (node (lf 12685058221) (lf 76973196591116) (lf 12685058221) (lf 12685058221)) (lf 2105553) (lf 3391829)) (node (node (lf 17044108140551) (lf 1157559253780561928) (lf 17044108140551) (lf 17044108140551)) (node (lf 40136939708425) (lf 11006525476) (lf 40136939708425) (lf 40136939708425)) (lf 7584210991) (lf 8043618164838932889616)) (node (node (lf 125906229502117) (lf 17247649818) (lf 125906229502117) (lf 125906229502117)) (node (lf 8191291231262545068174) (lf 882795691481792538) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 1144052860663447738) (lf 9371783744745506291740)) (node (node (lf 7583703057) (lf 141304022384722) (lf 7583703057) (lf 7583703057)) (node (lf 67626341195851) (lf 1107993268392181828) (lf 67626341195851) (lf 67626341195851)) (lf 3473689) (lf 8043699245025388494892))) (node (node (node (lf 5033271307) (lf 8855392031758801862734) (lf 5033271307) (lf 5033271307)) (node (lf 17114325179) (lf 7305649321597894688782) (lf 17114325179) (lf 17114325179)) (lf 909351) (lf 3441009)) (node (node (lf 32437539397643) (lf 1125988426924900364) (lf 32437539397643) (lf 32437539397643)) (node (lf 1486237360290627659) (lf 13154009156) (lf 1486237360290627659) (lf 1486237360290627659)) (lf 66528305913909) (lf 7527046284777389129752)) (node (node (lf 10920724719606218129416) (lf 1125990077601628196) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 1522266157846528083) (lf 1126008766681628698) (lf 1522266157846528083) (lf 1522266157846528083)) (lf 9445872513899808129212) (lf 8043555122140730982430)) (node (node (lf 1387172460931514421) (lf 9126985736) (lf 1387172460931514421) (lf 1387172460931514421)) (node (lf 6241869853) (lf 1062958371093446726) (lf 6241869853) (lf 6241869853)) (lf 3326245) (lf 8043618181331607306286))) (node (node (node (lf 112711552966797) (lf 9298276023513268551766) (lf 112711552966797) (lf 112711552966797)) (node (lf 2105535) (lf 1107963581578231822) (lf 2105535) (lf 2105535)) (lf 16846266603) (lf 3277179)) (node (node (lf 121508719730829) (lf 1318938) (lf 121508719730829) (lf 121508719730829)) (node (lf 42336231399437) (lf 135253487173706) (lf 42336231399437) (lf 42336231399437)) (lf 8523817079) (lf 7526983236581629083676)) (node (node (lf 7315234853) (lf 909834887673495620) (lf 7315234853) (lf 7315234853)) (node (lf 134155184283844) (lf 891802891676336164) (lf 134155184283844) (lf 134155184283844)) (lf 1056889) (lf 9150422816960100646942)) (node (node (lf 3825639465) (lf 738665111182671880) (lf 3825639465) (lf 3825639465)) (node (lf 8523604059) (lf 1126035154961088622) (lf 8523604059) (lf 8523604059)) (lf 3359031) (lf 9372062977818008420398)))) (node (node (node (node (lf 4630814725) (lf 8043699252721969889338) (lf 4630814725) (lf 4630814725)) (node (lf 16845889723) (lf 111060070252556) (lf 16845889723) (lf 16845889723)) (lf 1827037) (lf 3260747)) (node (node (lf 927837191354318991) (lf 738678858701897736) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 125908377247941) (lf 13288128538) (lf 125908377247941) (lf 125908377247941)) (lf 132507057627309) (lf 8043483056850111528976)) (node (node (lf 1319071) (lf 107762944606230) (lf 1319071) (lf 1319071)) (node (lf 61028197556295) (lf 107759522054166) (lf 61028197556295) (lf 61028197556295)) (lf 9445854497302812229816) (lf 8043591149838238384156)) (node (node (lf 104465417232550) (lf 141300800831562) (lf 104465417232550) (lf 104465417232550)) (node (lf 8120901657) (lf 891820483862380612) (lf 8120901657) (lf 8120901657)) (lf 3244301) (lf 9372080983420424912926))) (node (node (node (lf 79791760605864921497911300) (lf 8855401037858544992332) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 16980091053) (lf 9529671694) (lf 16980091053) (lf 16980091053)) (lf 1917156) (lf 3408225)) (node (node (lf 47830836371463) (lf 10805673996) (lf 47830836371463) (lf 47830836371463)) (node (lf 119310502125765) (lf 135250937036836) (lf 119310502125765) (lf 119310502125765)) (lf 8523735119) (lf 8043708236831480463376)) (node (node (lf 1368103) (lf 141304022384666) (lf 1368103) (lf 1368103)) (node (lf 7583965261) (lf 91266847391770) (lf 7583965261) (lf 7583965261)) (lf 2072701) (lf 8043735265026314502172)) (node (node (lf 16174686383) (lf 1157560360003092588) (lf 16174686383) (lf 16174686383)) (node (lf 50033349713947) (lf 1098986069003452484) (lf 50033349713947) (lf 50033349713947)) (lf 3244315) (lf 9371864818334892130348))) (node (node (node (lf 221195) (lf 9150666037728258162766) (lf 221195) (lf 221195)) (node (lf 12819226783) (lf 747675610851360782) (lf 12819226783) (lf 12819226783)) (lf 16711983305) (lf 3539313)) (node (node (lf 50029859659787) (lf 9530515470) (lf 50029859659787) (lf 50029859659787)) (node (lf 120410416455883) (lf 137452107808836) (lf 120410416455883) (lf 120410416455883)) (lf 139104933028053) (lf 9371864807339775852568)) (node (node (lf 12416524455) (lf 891803996489564198) (lf 12416524455) (lf 12416524455)) (node (lf 1744981) (lf 135247849734170) (lf 1744981) (lf 1744981)) (lf 69827243663455) (lf 8043564129339985739806)) (node (node (lf 16443154597) (lf 107761266884616) (lf 16443154597) (lf 16443154597)) (node (lf 6241755165) (lf 1062960569982271562) (lf 6241755165) (lf 6241755165)) (lf 3506473) (lf 9298077843139431333934))) (node (node (node (lf 112161730035853) (lf 9298276037806919712880) (lf 112161730035853) (lf 112161730035853)) (node (lf 2105533) (lf 1107963581578461198) (lf 2105533) (lf 2105533)) (lf 1941613) (lf 3391869)) (node (node (lf 17044242358287) (lf 13288874054) (lf 17044242358287) (lf 17044242358287)) (node (lf 100344237589254090412032012) (lf 16509747282) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 8523800663) (lf 8043492070646436053020)) (node (node (lf 103915460010125) (lf 107762944950340) (lf 103915460010125) (lf 103915460010125)) (node (lf 65426781003847) (lf 9076707901557701165092) (lf 65426781003847) (lf 65426781003847)) (lf 2105593) (lf 7600977379558972555294)) (node (node (lf 8120639529) (lf 882780299258789896) (lf 8120639529) (lf 8120639529)) (lf 14967070935) (lf 3440961) (lf 8855355988668131672116)))) (node (node (node (node (lf 4764803079) (lf 8855419042361449857082) (lf 4764803079) (lf 4764803079)) (node (lf 4094124061) (lf 76973196132364) (lf 4094124061) (lf 4094124061)) (lf 1826977) (lf 3457357)) (node (node (lf 44531361882121) (lf 1157532865501102088) (lf 44531361882121) (lf 44531361882121)) (node (lf 1630279) (lf 901146) (lf 1630279) (lf 1630279)) (lf 139104127393965) (lf 7526983229984559317008)) (node (node (lf 1351717) (lf 134151224066070) (lf 1351717) (lf 1351717)) (node (lf 61029271330831) (lf 108859033698326) (lf 61029271330831) (lf 61029271330831)) (lf 68727731871803) (lf 7379535384781250838556)) (node (node (lf 104465350049934) (lf 1157559258209747018) (lf 104465350049934) (lf 104465350049934)) (node (lf 14564384921) (lf 9224263857341322543172) (lf 14564384921) (lf 14564384921)) (lf 3408145) (lf 7600842279266732589100))) (node (node (node (lf 92369178460297) (lf 9298140910026889052236) (lf 92369178460297) (lf 92369178460297)) (node (lf 8523341883) (lf 108861181181966) (lf 8523341883) (lf 8523341883)) (lf 1876133) (lf 3514795)) (node (node (lf 10330573028833030774806) (lf 1157516373094875148) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 119310502125705) (lf 111061815083046) (lf 119310502125705) (lf 119310502125705)) (lf 62129856946257) (lf 9372062961325334003728)) (node (node (lf 10846928735012546469894) (lf 1157533966891794468) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 7583965201) (lf 107759522054170) (lf 7583965201) (lf 7583965201)) (lf 114852675792889672658419804) (lf 9298140883638609985564)) (node (node (lf 16174686377) (lf 141303753916526) (lf 16174686377) (lf 16174686377)) (node (lf 122060556427466) (lf 909835981883523142) (lf 122060556427466) (lf 122060556427466)) (lf 3391773) (lf 8855419034664868462636))) (node (node (node (lf 24740957921293) (lf 9298140914424935563348) (lf 24740957921293) (lf 24740957921293)) (node (lf 499761) (lf 891790797048430606) (lf 499761) (lf 499761)) (lf 16174882985) (lf 3424633)) (node (node (lf 10404369013426366930954) (lf 88520216166414) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 119860593524939) (lf 13288456262) (lf 119860593524939) (lf 119860593524939)) (lf 139104664461493) (lf 9372080980121890029592)) (node (node (lf 6789194545579406164104) (lf 91270270304294) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 12544308438262711230546) (lf 7305658340891777351716) (lf 12544308438262711230546) (lf 12544308438262711230546)) (lf 115457138711704186097745982) (lf 8043600158137004769310)) (node (node (lf 16577405111) (lf 9127706632) (lf 16577405111) (lf 16577405111)) (node (lf 16980353243) (lf 1107996566927294538) (lf 16980353243) (lf 16980353243)) (lf 3309867) (lf 9298086850338686091310))) (node (node (node (lf 25840603766799) (lf 88519813898248) (lf 25840603766799) (lf 25840603766799)) (node (lf 1450145) (lf 13153894422) (lf 1450145) (lf 1450145)) (lf 68726792233005) (lf 3506557)) (node (node (lf 52228882915343) (lf 1318994) (lf 52228882915343) (lf 52228882915343)) (node (lf 130305886871749) (lf 137454792163436) (lf 130305886871749) (lf 130305886871749)) (lf 136905775308983) (lf 9371657643955939688476)) (node (node (lf 1062952877965025420) (lf 1126007669787672644) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 135804653068487) (lf 1125990074984054820) (lf 135804653068487) (lf 135804653068487)) (lf 3252619) (lf 9371864810638310735902)) (node (node (lf 16711622839) (lf 9076689871766028861448) (lf 16711622839) (lf 16711622839)) (lf 14967038111) (lf 3547567) (lf 8043618185729653817398))))) (node (node (node (node (node (lf 90119) (lf 9371873831031705026614) (lf 90119) (lf 90119)) (node (lf 16711622809) (lf 74774173335560) (lf 16711622809) (lf 16711622809)) (lf 778321) (lf 3293509)) (node (node (lf 81605370723245044522893318) (lf 141303753916449) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 1459212463857270853) (lf 901142) (lf 1459212463857270853) (lf 1459212463857270853)) (lf 139104127639757) (lf 3506559)) (node (node (lf 999903581619609742) (lf 16375881844) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 130305886822541) (lf 108856348983318) (lf 130305886822541) (lf 130305886822541)) (lf 139654554370230) (lf 9297933718055750565916)) (node (node (lf 7449468967) (lf 108862456578118) (lf 7449468967) (lf 7449468967)) (node (lf 135254830145734) (lf 891803993067012134) (lf 135254830145734) (lf 135254830145734)) (lf 3350935) (lf 8043744273325080887326))) (node (node (node (lf 4764917767) (lf 9372026955618059157562) (lf 4764917767) (lf 4764917767)) (node (lf 8389107757) (lf 8707754992490189996044) (lf 8389107757) (lf 8389107757)) (lf 1777873) (lf 3277139)) (node (node (lf 97316510998665) (lf 88519813742600) (lf 97316510998665) (lf 97316510998665)) (node (lf 14362935495) (lf 107763145932836) (lf 14362935495) (lf 14362935495)) (lf 9298226494919463764140) (lf 7527055287578597376016)) (node (node (lf 1315079681447600132) (lf 108862456250394) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 113813078204559) (lf 137447141425174) (lf 113813078204559) (lf 113813078204559)) (lf 139105067163835) (lf 8855274910680699322396)) (node (node (lf 7583703085) (lf 17247879250) (lf 7583703085) (lf 7583703085)) (node (lf 67626206978123) (lf 9224281871739832057924) (lf 67626206978123) (lf 67626206978123)) (lf 3211543) (lf 7527109346167288709164))) (node (node (node (lf 1006739467) (lf 9298276018015710412876) (lf 1006739467) (lf 1006739467)) (node (lf 12819325111) (lf 134149948997646) (lf 12819325111) (lf 12819325111)) (lf 15369543845) (lf 3285391)) (node (node (lf 972878685320454280) (lf 1157554856002420748) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 7969930299079227113608) (lf 137450094542886) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 2007157) (lf 8043483061248158040088)) (node (node (lf 1384489) (lf 141298250924068) (lf 1384489) (lf 1384489)) (node (lf 14027432081) (lf 1062958370958917658) (lf 14027432081) (lf 14027432081)) (lf 139105067245805) (lf 8043537107742221467678)) (node (node (lf 12483739828) (lf 1157562559697469558) (lf 12483739828) (lf 12483739828)) (node (lf 6241869909) (lf 108859033796678) (lf 6241869909) (lf 6241869909)) (lf 3178789) (lf 9372026947921477763116))) (node (node (node (lf 81000834017453136196747268) (lf 9150666042126304673878) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1564857) (lf 9076707889463073259534) (lf 1564857) (lf 1564857)) (lf 136354744303784) (lf 3187075)) (node (node (lf 10478164998020239958042) (lf 1157562552718147598) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 44535388921925) (lf 129755928952906) (lf 44535388921925) (lf 44535388921925)) (lf 1135041811574325428) (lf 6715326497336932417564)) (node (node (lf 1417261) (lf 1157560355305472038) (lf 1417261) (lf 1417261)) (node (lf 120960776315076) (lf 9076680879959936892964) (lf 120960776315076) (lf 120960776315076)) (lf 2105473) (lf 7896044219945569435678)) (node (node (lf 135802505322663) (lf 1107960283042856968) (lf 135802505322663) (lf 135802505322663)) (node (lf 16980353229) (lf 1126035154961088594) (lf 16980353229) (lf 16980353229)) (lf 3457327) (lf 9298239972726016966702)))) (node (node (node (node (lf 4630585349) (lf 9372062982216054931510) (lf 4630585349) (lf 4630585349)) (node (lf 4228341787) (lf 78074720927756) (lf 4228341787) (lf 4228341787)) (lf 729121) (lf 3490121)) (node (node (lf 95668115996815) (lf 17248092168) (lf 95668115996815) (lf 95668115996815)) (node (lf 1459212463857246212) (lf 11006148634) (lf 1459212463857246212) (lf 1459212463857246212)) (lf 132507057823917) (lf 6420169578360718196752)) (node (node (lf 270365) (lf 16778535034) (lf 270365) (lf 270365)) (node (lf 8707854109071898132620) (lf 909834881834975254) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 13872528070710125068344) (lf 7600842270470639566876)) (node (node (lf 91277957943850287122137102) (lf 1157560357452955718) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 5973385241) (lf 91266847752230) (lf 5973385241) (lf 5973385241)) (lf 3514795) (lf 9371927861033094037534))) (node (node (node (lf 22541666230281) (lf 9150512914241415659596) (lf 22541666230281) (lf 22541666230281)) (node (lf 12685058205) (lf 1062926485256241164) (lf 12685058205) (lf 12685058205)) (lf 1712289) (lf 3539285)) (node (node (lf 30238650343447) (lf 1107974028146950152) (lf 30238650343447) (lf 30238650343447)) (node (lf 12101460473106039095304) (lf 129753378816036) (lf 12101460473106039095304) (lf 12101460473106039095304)) (lf 69826572574799) (lf 8043681215233716191248)) (node (node (lf 125355869667493) (lf 10805428250) (lf 125355869667493) (lf 125355869667493)) (node (lf 999913480378728590) (lf 909817289648668698) (lf 999913480378728590) (lf 999913480378728590)) (lf 1144052860663316666) (lf 8043681221830785957916)) (node (node (lf 11879702701) (lf 129753177505900) (lf 11879702701) (lf 11879702701)) (node (lf 52232909840411) (lf 1126007667170099268) (lf 52232909840411) (lf 52232909840411)) (lf 3490073) (lf 8855355984270085161004))) (node (node (node (lf 1812062219) (lf 9150548944137946316878) (lf 1812062219) (lf 1812062219)) (node (lf 12819292335) (lf 738668411596603406) (lf 12819292335) (lf 12819292335)) (lf 974919) (lf 3457393)) (node (node (lf 50029725442059) (lf 1157562552583929868) (lf 50029725442059) (lf 50029725442059)) (node (lf 1486230763086635018) (lf 129755526299716) (lf 1486230763086635018) (lf 1486230763086635018)) (lf 68727329169461) (lf 9371765728147973521432)) (node (node (lf 92919941079177) (lf 1157562554194542628) (lf 92919941079177) (lf 92919941079177)) (node (lf 185823237144659) (lf 1062960569982205978) (lf 185823237144659) (lf 185823237144659)) (lf 9445872510601273245884) (lf 6862972508620426952734)) (node (node (lf 11363716799950966136868) (lf 9127018504) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 8389369941) (lf 1107994367904038982) (lf 8389369941) (lf 8389369941)) (lf 3309863) (lf 9297996778346138517550))) (node (node (node (lf 94568470151309) (lf 9372081014206750490710) (lf 94568470151309) (lf 94568470151309)) (node (lf 1548473) (lf 1062927584767868942) (lf 1548473) (lf 1548473)) (lf 15906726091) (lf 3309947)) (node (node (lf 120958896832669) (lf 2105370) (lf 120958896832669) (lf 120958896832669)) (node (lf 59929625469003) (lf 137452510462026) (lf 59929625469003) (lf 59929625469003)) (lf 69827109511255) (lf 7600770212876601507868)) (node (node (lf 7315234829) (lf 1157536168062566468) (lf 7315234829) (lf 7315234829)) (node (lf 1098999269854716100) (lf 8707755005684329529380) (lf 1098999269854716100) (lf 1098999269854716100)) (lf 1056881) (lf 9297996769550045495326)) (node (node (lf 3825639449) (lf 7305658325498614562824) (lf 3825639449) (lf 3825639449)) (lf 6376087583) (lf 3350935) (lf 9372080992216517935150)))) (node (node (node (node (lf 1006706695) (lf 9371864826031473524794) (lf 1006706695) (lf 1006706695)) (node (lf 137451705696443) (lf 9395912716) (lf 137451705696443) (lf 137451705696443)) (lf 1827033) (lf 3293515)) (node (node (lf 113261375897743) (lf 1157515273314795528) (lf 113261375897743) (lf 113261375897743)) (node (lf 125358017413317) (lf 13556596762) (lf 125358017413317) (lf 125358017413317)) (lf 139104127590605) (lf 9371648630159615164432)) (node (node (lf 1319069) (lf 10805198870) (lf 1319069) (lf 1319069)) (node (lf 43435743043599) (lf 1107993268392067094) (lf 43435743043599) (lf 43435743043599)) (lf 2056315) (lf 6863008536317934354460)) (node (node (lf 96768768655502) (lf 1157554860163170378) (lf 96768768655502) (lf 96768768655502)) (node (lf 14564384981) (lf 8707755023276515573828) (lf 14564384981) (lf 14564384981)) (lf 3326221) (lf 9371765736944066543656))) (node (node (node (lf 79791760605869319544422404) (lf 9150548943038434689100) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 4228341815) (lf 90169483231246) (lf 4228341815) (lf 4228341815)) (lf 1941733) (lf 3440993)) (node (node (lf 10256777044239291965446) (lf 141296639623180) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 13490512069) (lf 137449960325156) (lf 13490512069) (lf 13490512069)) (lf 8523735087) (lf 9150666003643397701648)) (node (node (lf 3154452519) (lf 1157516374705487908) (lf 3154452519) (lf 3154452519)) (node (lf 5436448785) (lf 1107976775717404698) (lf 5436448785) (lf 5436448785)) (lf 68727732084845) (lf 8043744272225569259548)) (node (node (lf 11879686313) (lf 1126029660020228204) (lf 11879686313) (lf 11879686313)) (node (lf 67626072694811) (lf 1107993268392411204) (lf 67626072694811) (lf 67626072694811)) (lf 3277083) (lf 8855364991469339918380))) (node (node (node (lf 5033385995) (lf 9298239990318203011150) (lf 5033385995) (lf 5033385995)) (node (lf 17114325167) (lf 882783599672721422) (lf 17114325167) (lf 17114325167)) (lf 15369576617) (lf 3309941)) (node (node (lf 50031738740763) (lf 738678859104550926) (lf 50031738740763) (lf 50031738740763)) (node (lf 129206509478091) (lf 111063962566726) (lf 129206509478091) (lf 129206509478091)) (lf 139104933028021) (lf 9150666008041444212760)) (node (node (lf 11342766217) (lf 1157533967026012198) (lf 11342766217) (lf 11342766217)) (node (lf 51132995625029) (lf 129749754937370) (lf 51132995625029) (lf 51132995625029)) (lf 69827243663423) (lf 6862999530218191224862)) (node (node (lf 1098981675520925860) (lf 108860778528776) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 8389369885) (lf 111058057052234) (lf 8389369885) (lf 8389369885)) (lf 3162411) (lf 9371864819434403758126))) (node (node (node (lf 918828892453732493) (lf 9372063014101892137072) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 1515697) (lf 213014) (lf 1515697) (lf 1515697)) (lf 68727060930637) (lf 3416479)) (node (node (lf 34636696870935) (lf 13556596769) (lf 34636696870935) (lf 34636696870935)) (node (lf 100344827939109294114947084) (lf 16778215506) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 69826975031351) (lf 8855148809891132719132)) (node (node (lf 130303739076749) (lf 141300398407748) (lf 130303739076749) (lf 130303739076749)) (node (lf 47834326425623) (lf 9224281854147646013476) (lf 47834326425623) (lf 47834326425623)) (lf 2105585) (lf 8043699237328807100446)) (node (node (lf 8120639513) (lf 882780301137838088) (lf 8120639513) (lf 8120639513)) (lf 14967070927) (lf 3473729) (lf 9371864822732938641460)))) (node (node (node (node (lf 1543626759) (lf 9150566947541339553850) (lf 1543626759) (lf 1543626759)) (node (lf 8389107771) (lf 7305649320498383061004) (lf 8389107771) (lf 8389107771)) (lf 1810649) (lf 3490125)) (node (node (lf 82209907429036952849072140) (lf 1157533965012746248) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 5839069255) (lf 16375513114) (lf 5839069255) (lf 5839069255)) (lf 9298240007368016167116) (lf 8043492064049366286352)) (node (node (lf 10773132750418941878276) (lf 141303753916438) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 114912858300615) (lf 1107994367903711254) (lf 114912858300615) (lf 114912858300615)) (lf 69827243499579) (lf 7527109337371195686940)) (node (node (lf 3288719405) (lf 1157560357721391178) (lf 3288719405) (lf 3288719405)) (node (lf 14564368585) (lf 909834882371895364) (lf 14564368585) (lf 14564368585)) (lf 3440913) (lf 8855220876281263800364))) (node (node (node (lf 109961364504713) (lf 9371927886321861476428) (lf 109961364504713) (lf 109961364504713)) (node (lf 4228309023) (lf 111060204470286) (lf 4228309023) (lf 4228309023)) (lf 16443613413) (lf 3539297)) (node (node (lf 84628054252200188107210760) (lf 909815644810723340) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 13490512009) (lf 11140743206) (lf 13490512009) (lf 13490512009)) (lf 111225898279995991998988336) (lf 9372080975723843518480)) (node (node (lf 100617059377319) (lf 909817295487451172) (lf 100617059377319) (lf 100617059377319)) (node (lf 14027448525) (lf 1107993268392067098) (lf 14027448525) (lf 14027448525)) (lf 114852675792889672658419772) (lf 9371927859933582409756)) (node (node (lf 12550856885) (lf 137449758998638) (lf 12550856885) (lf 12550856885)) (node (lf 137453853442267) (lf 8707773038774536716358) (lf 137453853442267) (lf 137453853442267)) (lf 3440925) (lf 9298140892434703007788))) (node (node (node (lf 42333143965709) (lf 9371927890719907987540) (lf 42333143965709) (lf 42333143965709)) (node (lf 466993) (lf 8707754993589701623822) (lf 466993) (lf 466993)) (lf 16711753897) (lf 3449251)) (node (node (lf 10404369013426501148682) (lf 1062938032275816462) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 128656686547147) (lf 134153707094086) (lf 128656686547147) (lf 128656686547147)) (lf 139104664330421) (lf 6198817663272125448220)) (node (node (lf 163831125229612) (lf 141298384912422) (lf 163831125229612) (lf 163831125229612)) (node (lf 12544308438262711230532) (lf 747687703600218148) (lf 12544308438262711230532) (lf 12544308438262711230532)) (lf 115457138711701987074490430) (lf 9371765731446508404766)) (node (node (lf 135802102669479) (lf 137448081276936) (lf 135802102669479) (lf 135802102669479)) (node (lf 14832853149) (lf 129749754937426) (lf 14832853149) (lf 14832853149)) (lf 3326251) (lf 9371873826633658515502))) (node (node (node (lf 43432789811215) (lf 88520082333708) (lf 43432789811215) (lf 43432789811215)) (node (lf 2105521) (lf 13288128534) (lf 2105521) (lf 2105521)) (lf 1639371844329504812) (lf 3539325)) (node (node (lf 52231030431771) (lf 2105426) (lf 52231030431771) (lf 52231030431771)) (node (lf 112713566560397) (lf 16375513198) (lf 112713566560397) (lf 112713566560397)) (lf 140204310192311) (lf 6862945485923151052828)) (node (node (lf 8707709976289488437388) (lf 1157562556342026308) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 122060287959238) (lf 1062939679395774500) (lf 122060287959238) (lf 122060287959238)) (lf 3260675) (lf 8043708244528061857822)) (node (node (lf 12416622761) (lf 909801897023062024) (lf 12416622761) (lf 12416622761)) (lf 17114587343) (lf 3178821) (lf 9371846809433940754486))))) (node (node (node (node (node (lf 141837671120900) (lf 9371900852629469298742) (lf 141837671120900) (lf 141837671120900)) (node (lf 1531963) (lf 1062924286232985608) (lf 1531963) (lf 1531963)) (lf 761945) (lf 3342661)) (node (node (lf 113810124972175) (lf 137449759055994) (lf 113810124972175) (lf 113810124972175)) (node (lf 11953868503918762827780) (lf 16375513110) (lf 11953868503918762827780) (lf 11953868503918762827780)) (lf 139104127639725) (lf 3539327)) (node (node (lf 999903581619609742) (lf 17248977012) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 130306960629901) (lf 7382188054) (lf 130306960629901) (lf 130306960629901)) (lf 2039929) (lf 9371720694350722990108)) (node (node (lf 7449600047) (lf 141300532625478) (lf 7449600047) (lf 7449600047)) (node (lf 8120901719) (lf 9002902911963730853926) (lf 8120901719) (lf 8120901719)) (lf 3416479) (lf 8855419026968287068190))) (node (node (node (lf 1122313) (lf 9371864833728054919240) (lf 1122313) (lf 1122313)) (node (lf 8389107741) (lf 891789699415851020) (lf 8389107741) (lf 8389107741)) (lf 2105561) (lf 3293523)) (node (node (lf 7674638256168252850312) (lf 141296371875848) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 14362984647) (lf 108862657576996) (lf 14362984647) (lf 14362984647)) (lf 9298240007367613317292) (lf 8043564121643404345360)) (node (node (lf 99517413531813) (lf 141300800765978) (lf 99517413531813) (lf 99517413531813)) (node (lf 122609439662223) (lf 129749754937366) (lf 122609439662223) (lf 122609439662223)) (lf 140204578791611) (lf 9150422815860589019164)) (node (node (lf 3288670225) (lf 141303619682386) (lf 3288670225) (lf 3288670225)) (node (lf 67626206978075) (lf 1062957271447388228) (lf 67626206978075) (lf 67626206978075)) (lf 3408153) (lf 8043618180232095678508))) (node (node (node (lf 1812045835) (lf 9372062994310682837068) (lf 1812045835) (lf 1812045835)) (node (lf 12819325103) (lf 135249460641806) (lf 12819325103) (lf 12819325103)) (lf 974959) (lf 3375473)) (node (node (lf 32437673631771) (lf 88520082178060) (lf 32437673631771) (lf 32437673631771)) (node (lf 1663051) (lf 108864805060676) (lf 1663051) (lf 1663051)) (lf 68727597867093) (lf 6862900447727854010392)) (node (node (lf 22542605918217) (lf 1157559255659610148) (lf 22542605918217) (lf 22542605918217)) (node (lf 14027399313) (lf 108859033698330) (lf 14027399313) (lf 14027399313)) (lf 139105067245757) (lf 6862963501421172195358)) (node (node (lf 1482805) (lf 76974940848136) (lf 1482805) (lf 1482805)) (node (lf 6241869901) (lf 1107994367903809606) (lf 6241869901) (lf 6241869901)) (lf 3227941) (lf 9372080991117006307372))) (node (node (node (lf 95118293082253) (lf 9298239994716249522262) (lf 95118293082253) (lf 95118293082253)) (node (lf 1564849) (lf 1062927584633438222) (lf 1564849) (lf 1564849)) (lf 136355549610152) (lf 3219847)) (node (node (lf 85837127663781805736280076) (lf 1318934) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 59928820162635) (lf 13556891722) (lf 59928820162635) (lf 59928820162635)) (lf 9298276040562678857908) (lf 6862900449926877265948)) (node (node (lf 3288703013) (lf 1157562554328760358) (lf 3288703013) (lf 3288703013)) (node (lf 134155184308437) (lf 9224254832549881741348) (lf 134155184308437) (lf 134155184308437)) (lf 1056895) (lf 8043618172535514284062)) (node (node (lf 1107989974287311014) (lf 891787497707880456) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 14832738461) (lf 1108015258624966764) (lf 14832738461) (lf 14832738461)) (lf 3391797) (lf 9372026949020989390894)))) (node (node (node (node (lf 2483134469) (lf 9372080996614564446262) (lf 2483134469) (lf 2483134469)) (node (lf 8254873627) (lf 107761535320076) (lf 8254873627) (lf 8254873627)) (lf 1056849) (lf 3162443)) (node (node (lf 113260302041231) (lf 88519813021704) (lf 113260302041231) (lf 113260302041231)) (node (lf 117111747322053) (lf 11140382746) (lf 117111747322053) (lf 117111747322053)) (lf 139104396091597) (lf 6862891436130552741904)) (node (node (lf 270361) (lf 17249026170) (lf 270361) (lf 270361)) (node (lf 8707854109071898083468) (lf 107757643005974) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 16712130805) (lf 8043564128240474112028)) (node (node (lf 97318524477583) (lf 1157562556476244038) (lf 97318524477583) (lf 97318524477583)) (node (lf 8120901705) (lf 1062940778907402278) (lf 8120901705) (lf 8120901705)) (lf 3547567) (lf 9150666011339979096094))) (node (node (node (lf 40133852274697) (lf 9298086866831360507980) (lf 40133852274697) (lf 40133852274697)) (node (lf 16980091061) (lf 1125976880844750860) (lf 16980091061) (lf 16980091061)) (lf 9445732885817342951584) (lf 3318163)) (node (node (lf 47830836387863) (lf 1125988426656464904) (lf 47830836387863) (lf 47830836387863)) (node (lf 12101460473106039078920) (lf 11006754852) (lf 12101460473106039078920) (lf 12101460473106039078920)) (lf 69826572574767) (lf 7600977371862391160848)) (node (node (lf 125356406538405) (lf 17247879194) (lf 125356406538405) (lf 125356406538405)) (node (lf 999913480378695822) (lf 90165456699418) (lf 999913480378695822) (lf 999913480378695822)) (lf 1135045110511911098) (lf 8043699236229295472668)) (node (node (lf 11879702697) (lf 141303082762348) (lf 11879702697) (lf 11879702697)) (node (lf 67626341195803) (lf 1062957271581818948) (lf 67626341195803) (lf 67626341195803)) (lf 3522841) (lf 9150503889449974857772))) (node (node (node (lf 122891) (lf 9371909873022863589454) (lf 122891) (lf 122891)) (node (lf 12819292319) (lf 7305658328797149446158) (lf 12819292319) (lf 12819292319)) (lf 974887) (lf 3482023)) (node (node (lf 50031738724379) (lf 9529729038) (lf 50031738724379) (lf 50031738724379)) (node (lf 1486237360156401674) (lf 13154238532) (lf 1486237360156401674) (lf 1486237360156401674)) (lf 1675407238955171892) (lf 8043618169236979400728)) (node (node (lf 11342766245) (lf 882796797234806822) (lf 11342766245) (lf 11342766245)) (node (lf 185823505580115) (lf 129749620506650) (lf 185823505580115) (lf 185823505580115)) (lf 2089087) (lf 7600842271570151194654)) (node (node (lf 16443187381) (lf 90169080578056) (lf 16443187381) (lf 16443187381)) (node (lf 6241820701) (lf 1126008766681956422) (lf 6241820701) (lf 6241820701)) (lf 3424553) (lf 9371783754641110941742))) (node (node (node (lf 112160656195725) (lf 9298239996915272777818) (lf 112160656195725) (lf 112160656195725)) (node (lf 1548465) (lf 9076861011850404134926) (lf 1548465) (lf 1548465)) (lf 16846250187) (lf 3342715)) (node (node (lf 990895282853224588) (lf 13154656324) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 59928551710733) (lf 15838576722) (lf 59928551710733) (lf 59928551710733)) (lf 69827109511223) (lf 7822131141761518780444)) (node (node (lf 90673421238059478307602444) (lf 141300398178372) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1761367) (lf 909817290185850916) (lf 1761367) (lf 1761367)) (lf 2105599) (lf 9371783745845017919518)) (node (node (lf 8120639541) (lf 747672310437429256) (lf 8120639541) (lf 8120639541)) (lf 8523604055) (lf 3375425) (lf 9371765743541136310324)))) (node (node (node (node (lf 1543577607) (lf 8043708259921224646714) (lf 1543577607) (lf 1543577607)) (node (lf 4094124085) (lf 9396142092) (lf 4094124085) (lf 4094124085)) (lf 1827025) (lf 3342667)) (node (node (lf 1187857) (lf 747686057956655112) (lf 1187857) (lf 1187857)) (node (lf 125358554284229) (lf 671770) (lf 125358554284229) (lf 125358554284229)) (lf 139104127590573) (lf 6346391609265000529936)) (node (node (lf 1319065) (lf 129753177489430) (lf 1319065) (lf 1319065)) (node (lf 61028197556239) (lf 909835981346619414) (lf 61028197556239) (lf 61028197556239)) (lf 69827377979483) (lf 8043600157037493141532)) (node (node (lf 104465417232526) (lf 111061479833674) (lf 104465417232526) (lf 104465417232526)) (node (lf 14564384969) (lf 891820485741428804) (lf 14564384969) (lf 14564384969)) (lf 3244303) (lf 8043618178033072422952))) (node (node (node (lf 110512261177481) (lf 9298122895628379537484) (lf 110512261177481) (lf 110512261177481)) (node (lf 4228341807) (lf 91268994875406) (lf 4228341807) (lf 4228341807)) (lf 2007269) (lf 3473761)) (node (node (lf 48929945346057) (lf 738678858970333196) (lf 48929945346057) (lf 48929945346057)) (node (lf 110514274869385) (lf 107763280150566) (lf 110514274869385) (lf 110514274869385)) (lf 69826438094895) (lf 9372026932528314974224)) (node (node (lf 2751782919) (lf 882795697723179044) (lf 2751782919) (lf 2751782919)) (node (lf 7583965257) (lf 909834881834975258) (lf 7583965257) (lf 7583965257)) (lf 68727329366109) (lf 8855419025868775440412)) (node (node (lf 11879686289) (lf 1157562559026380908) (lf 11879686289) (lf 11879686289)) (node (lf 67626072629275) (lf 1126007667170328644) (lf 67626072629275) (lf 67626072629275)) (lf 3293467) (lf 9298086849239174463532))) (node (node (node (lf 614411) (lf 9372062995410194464846) (lf 614411) (lf 614411)) (node (lf 516153) (lf 9076680867865308987406) (lf 516153) (lf 516153)) (lf 16712081609) (lf 3252619)) (node (node (lf 50031738707979) (lf 747686058359308302) (lf 50031738707979) (lf 50031738707979)) (node (lf 129207314784459) (lf 13288226886) (lf 129207314784459) (lf 129207314784459)) (lf 136905641074869) (lf 9372026936926361485336)) (node (node (lf 11879653541) (lf 909818394999078950) (lf 11879653541) (lf 11879653541)) (node (lf 64327135158341) (lf 135247849963546) (lf 64327135158341) (lf 64327135158341)) (lf 69826975227999) (lf 8043591150937750011934)) (node (node (lf 1499191) (lf 9127477256) (lf 1499191) (lf 1499191)) (node (lf 14832853205) (lf 1107996566927065162) (lf 14832853205) (lf 14832853205)) (lf 3244331) (lf 8043708253324154880046))) (node (node (node (lf 1171471) (lf 9372081028500401651824) (lf 1171471) (lf 1171471)) (node (lf 1515681) (lf 11006148630) (lf 1515681) (lf 1515681)) (lf 68727060930605) (lf 3441021)) (node (node (lf 52228882915351) (lf 13557309514) (lf 52228882915351) (lf 52228882915351)) (node (lf 100344827939109294114897932) (lf 15838593132) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 140204444672215) (lf 9150296715071022415900)) (node (node (lf 846773498580074636) (lf 1157559257807093828) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 65426781003799) (lf 1062939679261343780) (lf 65426781003799) (lf 65426781003799)) (lf 3162371) (lf 9150503881753393463326)) (node (node (lf 12416639157) (lf 9076680864566774104072) (lf 12416639157) (lf 12416639157)) (lf 14967038159) (lf 3506497) (lf 9372026952319524274228)))) (node (node (node (node (lf 2617368583) (lf 9298140900131284402234) (lf 2617368583) (lf 2617368583)) (node (lf 4094074909) (lf 7453367388276404027404) (lf 4094074909) (lf 4094074909)) (lf 1810641) (lf 3539277)) (node (node (lf 82209907429036952849072136) (lf 909815644542287880) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 47834057990151) (lf 16509747226) (lf 47834057990151) (lf 47834057990151)) (lf 9298240007368016167084) (lf 6420241635954756255760)) (node (node (lf 1315079681447624741) (lf 137449758998550) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 114912858300559) (lf 111056177938454) (lf 114912858300559) (lf 114912858300559)) (lf 1702428837122097210) (lf 7822257242551085383708)) (node (node (lf 3288719401) (lf 1157562556744679498) (lf 3288719401) (lf 3288719401)) (node (lf 14564368537) (lf 8707773037675025088580) (lf 14564368537) (lf 14564368537)) (lf 3457297) (lf 9297942734051098345516))) (node (node (node (lf 109962438246537) (lf 9150666036628746534988) (lf 109962438246537) (lf 109962438246537)) (node (lf 4228243487) (lf 9530130446) (lf 4228243487) (lf 4228243487)) (lf 15906676933) (lf 3178861)) (node (node (lf 10330573028833030774792) (lf 88520081948684) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 14027399365) (lf 129753513033766) (lf 14027399365) (lf 14027399365)) (lf 13577380161132323012656) (lf 5829873772398985314328)) (node (node (lf 11678318759) (lf 1157536165915082788) (lf 11678318759) (lf 11678318759)) (node (lf 14027448521) (lf 1126007667169984538) (lf 14027448521) (lf 14027448521)) (lf 114852675792889672658288700) (lf 9372026939125384740892)) (node (node (lf 1499317) (lf 141304022384750) (lf 1499317) (lf 1499317)) (node (lf 1126021967399051466) (lf 909835983762571334) (lf 1126021967399051466) (lf 1126021967399051466)) (lf 3473693) (lf 9371927868729675431980))) (node (node (node (lf 42334217707533) (lf 9298239993616737894484) (lf 42334217707533) (lf 42334217707533)) (node (lf 1056825) (lf 891790798927478798) (lf 1056825) (lf 1056825)) (lf 136355549839560) (lf 3473785)) (node (node (lf 1286173) (lf 88520216395790) (lf 1286173) (lf 1286173)) (node (lf 128657491853515) (lf 135253218738246) (lf 128657491853515) (lf 128657491853515)) (lf 1135043461982748884) (lf 6346391615862070296604)) (node (node (lf 163830319906826) (lf 1157554857747251238) (lf 163830319906826) (lf 163830319906826)) (node (lf 134704738771141) (lf 7453367401470543560740) (lf 134704738771141) (lf 134704738771141)) (lf 9445881521099733975230) (lf 7379535385880762466334)) (node (node (lf 12819292327) (lf 882780298318888968) (lf 12819292327) (lf 12819292327)) (node (lf 14832804045) (lf 1108015258624950354) (lf 14832804045) (lf 14832804045)) (lf 3391789) (lf 9298140893534214635566))) (node (node (node (lf 43433863553039) (lf 1319041) (lf 43433863553039) (lf 43433863553039)) (node (lf 2105505) (lf 13556596758) (lf 2105505) (lf 2105505)) (lf 1639378441399271468) (lf 3359103)) (node (node (lf 34636696838159) (lf 17248911468) (lf 34636696838159) (lf 34636696838159)) (node (lf 121509793849485) (lf 16509747310) (lf 121509793849485) (lf 121509793849485)) (lf 139654621749462) (lf 8043537106642709839900)) (node (node (lf 1433647) (lf 1157536168196784198) (lf 1433647) (lf 1433647)) (node (lf 135254830153943) (lf 9076861023945032040484) (lf 135254830153943) (lf 135254830153943)) (lf 3293443) (lf 8855364983772758523934)) (node (node (lf 12416622745) (lf 909801898902110216) (lf 12416622745) (lf 12416622745)) (lf 14966972575) (lf 3195205) (lf 9371864823832450269238))))) (node (node (node (node (node (lf 872488965) (lf 9150666024534118629430) (lf 872488965) (lf 872488965)) (node (lf 4094124059) (lf 1107960283043577864) (lf 4094124059) (lf 4094124059)) (lf 761937) (lf 3424585)) (node (node (lf 113811198713999) (lf 725156514947497992) (lf 113811198713999) (lf 113811198713999)) (node (lf 1459208065542299652) (lf 16509747222) (lf 1459208065542299652) (lf 1459208065542299652)) (lf 130307900154029) (lf 6346364587667236257808)) (node (node (lf 1318945) (lf 16510099574) (lf 1318945) (lf 1318945)) (node (lf 8707854109071898132676) (lf 882795691481792534) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 113643749955258445950812216) (lf 6862972507520915324956)) (node (node (lf 7449468943) (lf 1157559257941311558) (lf 7449468943) (lf 7449468943)) (node (lf 5973401625) (lf 909818389697478694) (lf 5973401625) (lf 5973401625)) (lf 3449251) (lf 9150566932148176764958))) (node (node (node (lf 13745036271623) (lf 9372026963314640552008) (lf 13745036271623) (lf 13745036271623)) (node (lf 12685107373) (lf 1062926485121810444) (lf 12685107373) (lf 12685107373)) (lf 1777825) (lf 3342675)) (node (node (lf 7674638256168252833928) (lf 1098966828892192776) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1646665) (lf 111061680865316) (lf 1646665) (lf 1646665)) (lf 8523751535) (lf 9371765723749927010320)) (node (node (lf 125905692598437) (lf 10805198874) (lf 125905692598437) (lf 125905692598437)) (node (lf 999913480378728646) (lf 137447141654550) (lf 999913480378728646) (lf 999913480378728646)) (lf 1144052860663447770) (lf 9297996768450533867548)) (node (node (lf 7583703081) (lf 141303753916498) (lf 7583703081) (lf 7583703081)) (node (lf 52232909905947) (lf 107759522168900) (lf 52232909905947) (lf 52232909905947)) (lf 3424537) (lf 7600977387255553949740))) (node (node (node (lf 106507) (lf 9372081008709192351820) (lf 106507) (lf 106507)) (node (lf 12819325087) (lf 7231862345302922264590) (lf 12819325087) (lf 12819325087)) (lf 909383) (lf 3408241)) (node (node (lf 50029859676187) (lf 1157559254048997388) (lf 50029859676187) (lf 50029859676187)) (node (lf 50033081294923) (lf 111063828348996) (lf 50033081294923) (lf 50033081294923)) (lf 68727597867061) (lf 8043492068447412797464)) (node (node (lf 10920724719606218145800) (lf 1157560355171254308) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 16174948497) (lf 1107994367903711258) (lf 16174948497) (lf 16174948497)) (lf 9445872513900345000124) (lf 7527046288075924013086)) (node (node (lf 64325524299813) (lf 630578722004631560) (lf 64325524299813) (lf 64325524299813)) (node (lf 8389369947) (lf 1126008766681727046) (lf 8389369947) (lf 8389369947)) (lf 3309861) (lf 7600896323561772761134))) (node (node (node (lf 112711552868493) (lf 9372026971011221946454) (lf 112711552868493) (lf 112711552868493)) (node (lf 1564833) (lf 78072708218894) (lf 1564833) (lf 1564833)) (lf 1117024664285675688) (lf 3244411)) (node (node (lf 10478164998020239958028) (lf 2105366) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 59928551710789) (lf 134153975529546) (lf 59928551710789) (lf 59928551710789)) (lf 2023543) (lf 7379409283991684235292)) (node (node (lf 3020201997) (lf 891820489163980868) (lf 3020201997) (lf 3020201997)) (node (lf 134154915848388) (lf 7453376408669798318116) (lf 134154915848388) (lf 134154915848388)) (lf 1056893) (lf 8855274911780210950174)) (node (node (lf 3825655833) (lf 74774172876808) (lf 3825655833) (lf 3825655833)) (node (lf 6376087639) (lf 1126034055449444462) (lf 6376087639) (lf 6376087639)) (lf 3424565) (lf 9298276001523035996206)))) (node (node (node (node (lf 4630618117) (lf 8043681238323460374586) (lf 4630618117) (lf 4630618117)) (node (lf 16845873339) (lf 108861046964236) (lf 16845873339) (lf 16845873339)) (lf 106390194915959185433296928) (lf 3244363)) (node (node (lf 113261375783055) (lf 88519813054472) (lf 113261375783055) (lf 113261375783055)) (node (lf 125907840344261) (lf 13153894426) (lf 125907840344261) (lf 125907840344261)) (lf 139104396091565) (lf 7600761199080276983824)) (node (node (lf 270353) (lf 141298384551958) (lf 270353) (lf 270353)) (node (lf 1695823) (lf 1062957271447273494) (lf 1695823) (lf 1695823)) (lf 16712130777) (lf 6862999529118679597084)) (node (node (lf 105015105872015) (lf 111061479604298) (lf 105015105872015) (lf 105015105872015)) (node (lf 5973286937) (lf 7453376426261984362564) (lf 5973286937) (lf 5973286937)) (lf 3211529) (lf 9372026940224896368670))) (node (node (node (lf 40134926082057) (lf 9371873843126332932172) (lf 40134926082057) (lf 40134926082057)) (node (lf 12684992669) (lf 9529638926) (lf 12684992669) (lf 12684992669)) (lf 1925349) (lf 3375457)) (node (node (lf 47832447000599) (lf 725157614727577612) (lf 47832447000599) (lf 47832447000599)) (node (lf 114912455614661) (lf 134151425392676) (lf 114912455614661) (lf 114912455614661)) (lf 62129856700463) (lf 9371864802941729341456)) (node (node (lf 125356406571173) (lf 141303753916442) (lf 125356406571173) (lf 125356406571173)) (node (lf 7583965263) (lf 1125990074983677978) (lf 7583965263) (lf 7583965263)) (lf 1144052309766652090) (lf 9371864809538799108124)) (node (node (lf 11879702673) (lf 1157559260491448428) (lf 11879702673) (lf 11879702673)) (node (lf 67626072694859) (lf 9076861041537218084932) (lf 67626072694859) (lf 67626072694859)) (lf 3195163) (lf 9298077842039919706156))) (node (node (node (lf 5033287691) (lf 9371927887421373104206) (lf 5033287691) (lf 5033287691)) (node (lf 17114325175) (lf 747675608972312590) (lf 17114325175) (lf 17114325175)) (lf 581671) (lf 3506545)) (node (node (lf 32437673615371) (lf 10805690382) (lf 32437673615371) (lf 32437673615371)) (node (lf 1486237360290619402) (lf 135253084520516) (lf 1486237360290619402) (lf 1486237360290619402)) (lf 139104933028069) (lf 9150503878454858579992)) (node (node (lf 11879653543) (lf 1157532867514368038) (lf 11879653543) (lf 11879653543)) (node (lf 185823505596499) (lf 7382646810) (lf 185823505596499) (lf 185823505596499)) (lf 69827243729007) (lf 7822203200455068467230)) (node (node (lf 16443220149) (lf 91268592222216) (lf 16443220149) (lf 16443220149)) (node (lf 8389369933) (lf 9224480031222948347974) (lf 8389369933) (lf 8389369933)) (lf 3457321) (lf 8043699246124900122670))) (node (node (node (lf 112161729937549) (lf 9372026973210245202010) (lf 112161729937549) (lf 112161729937549)) (node (lf 1548449) (lf 1098956382189502478) (lf 1548449) (lf 1548449)) (lf 137454793089226) (lf 3375485)) (node (node (lf 1302559) (lf 17248583748) (lf 1302559) (lf 1302559)) (node (lf 59928551661581) (lf 901202) (lf 59928551661581) (lf 59928551661581)) (lf 66528440148023) (lf 7895918118056491204636)) (node (node (lf 97318390243469) (lf 1157554859760517188) (lf 97318390243469) (lf 97318390243469)) (node (lf 48934106587159) (lf 909817292064899108) (lf 48934106587159) (lf 48934106587159)) (lf 2105597) (lf 8043681222930297585694)) (node (node (lf 3825541145) (lf 7453367386077380771848) (lf 3825541145) (lf 3825541145)) (lf 8523603999) (lf 3408193) (lf 8043618184630142189620)))) (node (node (node (node (lf 2617319431) (lf 8043735281518988918842) (lf 2617319431) (lf 2617319431)) (node (lf 4094124077) (lf 891789696731136012) (lf 4094124077) (lf 4094124077)) (lf 2105567) (lf 3391821)) (node (node (lf 9346855575561) (lf 882794046778015752) (lf 9346855575561) (lf 9346855575561)) (node (lf 125358554316997) (lf 15838576666) (lf 125358554316997) (lf 125358554316997)) (lf 130307497500845) (lf 6862900443329807499280)) (node (node (lf 1319057) (lf 17247879190) (lf 1319057) (lf 1319057)) (node (lf 61028197523471) (lf 108857154650134) (lf 61028197523471) (lf 61028197523471)) (lf 69827377979451) (lf 9371765730346996776988)) (node (node (lf 855780697969049742) (lf 141300801060938) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 16711885015) (lf 9076689904751377694788) (lf 16711885015) (lf 16711885015)) (lf 3375377) (lf 7527055302971760164908))) (node (node (node (lf 110512261243017) (lf 8855419052257054507084) (lf 110512261243017) (lf 110512261243017)) (node (lf 4228341791) (lf 107761669537806) (lf 4228341791) (lf 4228341791)) (lf 1876165) (lf 3490145)) (node (node (lf 10330428900450345598984) (lf 1157515273583230988) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 14564270279) (lf 108862791794726) (lf 14564270279) (lf 14564270279)) (lf 1974385) (lf 9298275985030361579536)) (node (node (lf 3154436103) (lf 1157532867380150308) (lf 3154436103) (lf 3154436103)) (node (lf 5436416017) (lf 107757643005978) (lf 5436416017) (lf 5436416017)) (lf 68727329366077) (lf 9150566931048665137180)) (node (node (lf 16174686381) (lf 141303619682414) (lf 16174686381) (lf 16174686381)) (node (lf 1126021967399051466) (lf 9224480030123436720196) (lf 1126021967399051466) (lf 1126021967399051466)) (lf 3326235) (lf 9371873825534146887724))) (node (node (node (lf 1155085) (lf 9372081009808703979598) (lf 1155085) (lf 1155085)) (node (lf 516145) (lf 7453376396575170412558) (lf 516145) (lf 516145)) (lf 16712081577) (lf 3408249)) (node (node (lf 10404368998033204142090) (lf 1157516373229092878) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 129207314800843) (lf 129755660517446) (lf 129207314800843) (lf 129207314800843)) (lf 139104664461525) (lf 9298275989428408090648)) (node (node (lf 11342749833) (lf 1157536166049300518) (lf 11342749833) (lf 11342749833)) (node (lf 12544200349672429731908) (lf 137447141654554) (lf 12544200349672429731908) (lf 12544200349672429731908)) (lf 115457138711704186634616894) (lf 6863008537417445982238)) (node (node (lf 11437512784544570728470) (lf 129751499767816) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 14832853197) (lf 1098989367538335818) (lf 14832853197) (lf 14832853197)) (lf 3260715) (lf 9150512897748741242926))) (node (node (node (lf 17043571204103) (lf 9372081032898448162936) (lf 17043571204103) (lf 17043571204103)) (node (lf 2105529) (lf 11140382742) (lf 2105529) (lf 2105529)) (lf 62129722466349) (lf 3473789)) (node (node (lf 34636696870927) (lf 13557047370) (lf 34636696870927) (lf 34636696870927)) (node (lf 114912724082829) (lf 134156257230956) (lf 114912724082829) (lf 114912724082829)) (lf 140204444672183) (lf 9297870667660967264284)) (node (node (lf 1062952877965025444) (lf 1157560357318737988) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 135804250415303) (lf 90167336124452) (lf 135804250415303) (lf 135804250415303)) (lf 3227907) (lf 9298077834343338311710)) (node (node (lf 12416639129) (lf 891787500392595464) (lf 12416639129) (lf 12416639129)) (lf 17114587351) (lf 3522881) (lf 9372080995515052818484)))) (node (node (node (node (lf 4764852231) (lf 9371927876426256826426) (lf 4764852231) (lf 4764852231)) (node (lf 8389107765) (lf 882782500161093644) (lf 8389107765) (lf 8389107765)) (lf 2105565) (lf 3162451)) (node (node (lf 82209907429036952849055752) (lf 88519813513224) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 118211393167559) (lf 16778215450) (lf 118211393167559) (lf 118211393167559)) (lf 8855504637150434525356) (lf 7600833256674315042832)) (node (node (lf 1315075283132653572) (lf 91270269943834) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 114912858267791) (lf 129749620506646) (lf 114912858267791) (lf 114912858267791)) (lf 1702429936633724986) (lf 7896044218846057807900)) (node (node (lf 7583703087) (lf 141303082745938) (lf 7583703087) (lf 7583703087)) (node (lf 16711884953) (lf 909834884250943556) (lf 16711884953) (lf 16711884953)) (lf 3490065) (lf 9371729710346070769708))) (node (node (node (lf 109962438312073) (lf 9298239989218691383372) (lf 109962438312073) (lf 109962438312073)) (node (lf 8523341871) (lf 129751902421006) (lf 8523341871) (lf 8523341871)) (lf 15906676901) (lf 3309933)) (node (node (lf 118759605141657) (lf 141296640081932) (lf 118759605141657) (lf 118759605141657)) (node (lf 14564270277) (lf 11140972582) (lf 14564270277) (lf 14564270277)) (lf 13577380161132188794928) (lf 6346382606463792283672)) (node (node (lf 12215189671) (lf 141298250694692) (lf 12215189671) (lf 12215189671)) (node (lf 16174948559) (lf 909835981346619418) (lf 16174948559) (lf 16174948559)) (lf 114852675792889672121417788) (lf 9372080982320913285148)) (node (node (lf 1532085) (lf 1157560360539963508) (lf 1532085) (lf 1532085)) (node (lf 137453719216330) (lf 9076707920249398837318) (lf 137453719216330) (lf 137453719216330)) (lf 3490077) (lf 9150666019036560490540))) (node (node (node (lf 42334217805837) (lf 9372026969911710318676) (lf 42334217805837) (lf 42334217805837)) (node (lf 96718788214909369626001440) (lf 9002902898769591320590) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 136355549839528) (lf 3506553)) (node (node (lf 33537051025421) (lf 1107974028549603342) (lf 33537051025421) (lf 33537051025421)) (node (lf 128657491869899) (lf 137452242026566) (lf 128657491869899) (lf 128657491869899)) (lf 1135043461982748852) (lf 6420178592157042720796)) (node (node (lf 163831125213194) (lf 141298385141798) (lf 163831125213194) (lf 163831125213194)) (node (lf 134705007206597) (lf 882795692421578788) (lf 134705007206597) (lf 134705007206597)) (lf 1153061709118423230) (lf 7527109338470707314718)) (node (node (lf 16577454263) (lf 891787497707847688) (lf 16577454263) (lf 16577454263)) (node (lf 16980353237) (lf 1126029657402867794) (lf 16980353237) (lf 16980353237)) (lf 3457325) (lf 9371927869829187059758))) (node (node (node (lf 43433863667727) (lf 141303082745889) (lf 43433863667727) (lf 43433863667727)) (node (lf 9445588753034933305504) (lf 671766) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 132507057873101) (lf 3383707)) (node (node (lf 86441664369572614550798350) (lf 1319022) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 130305886871693) (lf 16778215534) (lf 130305886871693) (lf 130305886871693)) (lf 139654621749430) (lf 6862963500321660567580)) (node (node (lf 7449485359) (lf 108862456348742) (lf 7449485359) (lf 7449485359)) (node (lf 135254427492550) (lf 882796793812254758) (lf 135254427492550) (lf 135254427492550)) (lf 3318163) (lf 9371873817837565493278)) (node (node (lf 16711622837) (lf 9076707886164538376200) (lf 16711622837) (lf 16711622837)) (lf 778333) (lf 3227973) (lf 7896134305132256542774))))))
set_option maxRecDepth 524288 in
private def p20923 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x195e28586570cb216142c385b90b3618cc072809b081e03e403a81030eb50cbe2b6856f101a22842b8880b0ac60a041468805098a0e241e5850b0cae1614314835a834f0c242b68573101215bc4068429083e0cbc23a84730f421ff445081a7191e0c3402b806700d21a9c38b810f03520f4c11287930b3216142dc80e6914315b42b8880b084a09f413b81f31926139606186ca834f15b42b8880b100a0e242b7880d098a15cc404832f08e61ff423a87a10612158c13d82710a1619642c3859b034e31ec45486a7086a06a4272879318fe05ea0d3c56d0ae2202c40283890ade203426285630a1619642c3859b0ae6202419784730ffa11d43d083090852107c0d3879305820c323c9c05700ce1a9c0878c8a865f0c242b68571101615cc404856f101a158c45082bb0582069c19786490b0e19646498793100a13141c4850a8f2715b42b8880b0612228464982bb058215cc40481a7065e19242c385cd130232441c886cb006e1e4c2278146992707c40f98793006e1b2a648c30911420aec160856d0ae620240d3832f0c92161c32c85711016158c212841f0a16200e261836a865f0c242b685731012158c214841f082e12fc198832f06721ff440186a7061a028419641a7834e06a43c980350d4d323e184856d0ae620242b7880d051a1ff423982c1114132360d48c8b8672027a184c433061126461da8990991306a419c84be990f087c2a04c85844a0f4c28585411907195c640c6730ce131ee214827d04f6019c0534c7986b22de432b4c5b8ae215cc22f48c78c0a172409146038b8e177e316860286130c2421845ad8b1a16b2184c3090bbe10bc2b8856f18f61374261856d08e2109420f83630606231c3fe4309885e0c242efc56d0ae2202c2b7880d18f2320426184c50bbe2014235842f0ae615c42b7842908be11740928c5b0949320663a890498f310bc2b68571101615bc40687ed09be31e263fc12508bd31f62b8857308b9177e217805708e215b42b8880b0ae620242b7880d0ac6109420f8c7b023205cc3d084a50346088c0b683030bbe0dac2c488050cee13141e5854098f715b42b8880b0ade203413b827103a61fb463cc4c71209231e2b6857310120cc42b7880d00ae15c420f827d04e2137446380eb0e2d231e1e78563084a107c11285410cee162430c82f505020d8a184c56d0ae2202c2b7880d0ae610a420f827b04e205d424e84a508d61174184828d09ba201426288c698ef230c0b38940918f231c2b6827b04e225140ba81670f4126364c68311137931d62208bf698e70d3c311c0050c46190c2bd4c7197f61882637c3af06991c0e637821b042e1c0a637c6ff04461c9a081c269082e040a636c439025531962078c650c6531ae20785570b5e18ba634c22b18cf044c0754c6182260f6c6304c658b0e19642844c63887204b2630c3f308590ac619e83f318b20ac421682d118bf0e6c14b4c5d882e106413f4c5b851a0f741844c5987aa0f5c14b43298bde097a158c33d085a0ac41944c57889a2b3a62ac58d0c75314e2c3865896f319cc31446378b1618dc207467d84460f3c23c816d05ea178430dc6390c3516be33f867c8b4716bc33285a296e72de41d88b7298a319cc2f24c4f81b618842d8c6550b6124de49b893504fd252e21b8294929322dc45a827e8bcf25244a5827e8b77039c0e585bb0cb6179a626c469189710cc2184c4988d210c21f1c3e30a95311e1698430988b16cc32185d696e32dc42228b6e98870b841654c418596301e603815e987f10f421840c1822a030261ec2cd1877183c3104c398c5a19aa61bc449142930d632a8594986714342804c3185c20b322adc5650ab530be33985b8985b097c325864d0be530ae33986468ccf1884331c6550ccd18f6331863c90af15cc2b7856d10ae12b4429479d8ade1e743e84c2984f609a40c84c1198220b3a2bbc5770009309e02a8c25859e308e603816097db01340c081608b07160c2ed457f8bb215f6002857f0af92fae1678c0717f1183e32a860e8bab15bc2b68beb0a4e2fac2b7856d0742308c6128529040a112449689a312e610cc4d68bed086a26da2bcc5d5023e15e42e24bed80a20d541a686210af2175421c8bec8b93160c2e44c2597d610c2611cbeb184310dc2184c1f85f60a5a60ec5c30ba5306e2fd861e8c4b18b43124c198c86188a60bc9bf06aa25da60ac9b90622262a2e1c6630b85304e1668c11800a183c607c6550aed303602a82cc981713bc42a4c098022047a5fbc5710ade074426f479d8ae615bc5fb879c980f1764602c62d0c25300e17382cc97d715bc2b6841f082e11b45f583b90a5517ee33185fa98030a341834bf78ae615bc23b84790fc51e763ce84730f352fae23684690ae215b45f584ff17ed2ffe0908bfd800a170c331857497db2fc40af816912852fae102842f17d611244964beb8ada15c4098827704d2079427e836d17da2fac5fcc05102c12fae2ea85790c4211245f58bf9069d2fb65f98183132e26b42b880510ada13f41b6857317f22fb41a786210af2117430782b3059a0b9c4b94bfb8caa17525fcc92d132e0ec44d14bf7889a11244dc4bf588ee11e44364bf3889e11244c249178306245a5f8c051030605821a4c36d06912fb62b8856d17da2fbe0f084fe97db268c0c1895a97d7268c0f0844912b5) (ReplayFast.packedGroup 6 0x19c431485b90ade21d411283d3021615c44398563083e13141c4854108e217bc1ad805b05020c3403242f18ce615b42b9842904f609f42d080a70d6a195c2c286170b7215bc43a822507a6042c20f84170f260a04146803700b60ccc07288b905e2175416288cb077a180a3c9c425083e31d41b546578ada15cc085857110e6169440186d5072207cc05c45a18ade15b42b988750ae221cc02b88030daa04341c881f30b42195c075c41f04fa09c40754779821a0f4c2f745a18ae615b440186d50e2e1e3c05688670b42109420b837d0e5f15c42b68bee8b9f19342e745bb821a16ea2d3c65b0b4d1c5e20b827d04d2040232bc73d07a617bc32b80b88cff17c412f45a18ada15cc40186d50cfe15bc43a857110e61c5c3fa84c7120a200c33f856d0ae61b5438b85710ade168238bc5730ada105c13e8269037a019c08080ab0f1d1b4613b827103a51abe21b845c8cff243c2b9856d1852245c3f24647821a02f404f86098b4e196c2cd4603876a21ba2f4c67f0bd116ae31c85aa833f067c25f45ef844a039a2f2c4c7190d01a62b9857100d11776207859d8b4e196c31945898b1216722ddc0bd0cae039a2d0c43509bd088e30481cb8ae615bc2b681cb044621d208dc0110236180c144458b814e1ad22c3c441025913be4bb82e713350cd62b8856f0ada21dc277886a844711dc3e241cb8ae615b40e5421f8ae615c423241cb88e611e43e141058ae615c421484250586117201bc0370b1615b42b988410ade211c08284750c121ec20d1c2c1052504a614586030241049e2b9857102a6117a082c58b11f903f62c685a080cb09ec01b856d0b1615bc4238573108209c40bd87b108ea31da01bc03718da019401b85710ae604a2032cc63006f161c02b81190ada15c42b788470ae621042b18037104a0cd403287b1024e1172032c1a308ea088c0b684bf1856177201bc58700ae04642b6856f108e15cc4208065004a00d4357810f03520ce404f85990b0a177401b87f3024a1ec423a822302d900de2b68065006e1b4401a86af0ae221142b78847098e03f2032c5870ada15c4422856f108e107c13e827100ca131c3f9812501d601c2032c58700ae04642b8856d108a15bc42381050d5e0194397807107a6089409287f303da042c2dd40658b0e162c2b6856f108e15cc42080650f6211d447e41058b0e0254082812500dd04162b6842504fa09dc3f9864701fb15c42b68845072207b42b78847043e15cc42083390352043c2c380570232158c20b827d04d2072c2f285850b3216942f7809b0172097c03a80fd020a1de2365c42904fa09ec01a80a68b0f15b421c85710ae6107c13e827101da1cbc2c3845e8c8f030c36845878ada191c3f9858b0ade211c2b98841085209f413d812502ae1ec405385870d5d19ce21c85730ae2053422f464798ea15b42b788470ae2211426384390ae615c422f814d12c211244db458b8ce6162c2b78573094215c43238125025304a422f46738b1615bc2b68571108a211c3f98673098e191c21f812d029a26dc2b6827b04d206444b081830fa5191e2b785730c8e1282353c2870c06047a339c5710ade10ec26f46578b7219cc2d2458b8ae215b4422856f108e162c26386570fe5162e2b785730942015c238856d1082158c214841704f609a4219849b08d211ac353872f00ca1abc08781a9067212fc327858b0b3e026c03a819506561f4c03e882e8d4f15b42b788470ac6107c20b827104d2042c1e982250a8219e42c585bf01ca084c1de8813019a20ea325c5890c95195e2b782770ae612840b98271094b130c0e944a1894a10bc250464784f609c40ba460984f609c40bb458781ba058c23a805900e6230a272c5730ae2117c01b845c861315c42b684fe80d310cc22e40678ae615c42b7856d0ac6109420f880d1012202c03487fb066a0e343c984e500ce1e840d18475097e19242c386070612119e30482ac86130c2402b856d10061b2c03487fb085209f413d8025005a029c35343098ada15cc40480690ff60cd42b8880b0ade203403387a108ea158c0d184bf0c8e16142ee84e5061226bc26387ed044609dc138816d0232074a033c56d09ca15c440580690ade203413b827100ce131c3f681d30ae615c4094812508cd1826140836a80cf15b42b8880b10061b2c0f984e50ae6202403487fb071a0cd4184856f101a158c214841f135e142c239865d0ffa16243048657055a019c140830c8caf15b440186cb00d21fec012802d18f61a9a272c5730ae201a4272406780ae15b42b988090ae2202c03487fb071a0cd42b181f30a1619642c38067021a166c38b80650d4e06a404f406780ae15b42b988090ae2202c03487fb071a15bc4068563190a195c23986a700ce1ff2401c42504fa09dc05f47938ada15c440580690ade203440284c5120a1d6e2b9857109cb10d422e432f824a074a034c56d0ae620242b7880d00d21ff4239830911f9069e005828680d30c2447e81a7004a0c242b68573101215bc4068429084a107c23a88a10f4231ec353832f061a015c03487170eb6201427288030cad13960d380250ada15c4405842504fa09dc1c884e48caf15bc2b6880d044a0f4c2b98809067206a408785711016158c13e86568eb715bc2b6880d044a0f4c2b98809067206a408785711016158c13e84c50712)) (q (ReplayFast.packedGroup 6 0x103a2f9c62f081d097e2fa825e8aeb17cc12f40058aea00122c0c581000903fe08480fe813b043c04e40c3822a030a01ac10f00691d362b58c8887c715bc1f1473f895e215a053c117014d029608b80a48203044408044c18ae6130205fc115017d152e2b7854a8ac315b42b045118ae214422afc56d0abd15762b6855c8a9315bc2a445478ade151a2cfc1150b3d0f6e1ed8c688be3051c12f85f10b9b196c2e645f784be103c62a85f68bf30d441a545ed8bda097a132c25f0bf217da0ccc0a100dd064e0c982650331020e0258082820b049c082473d886610d439e89808c2704ec22f44ed888e257a033c0670ae215b4276457b8a3e30e430944f38af60012033c5710ada13cc605806689e713ac27988008cd3190c33444ed89da213239ec533130d1cee39d899112511cee1d983af12491ca620f841707791c162b9856f00ca21b428b88188df311cc01b46d980a60ed416746d590aa1f5c256885089db1ffc276884a8da301545f546cb8a3e199c1a745db8bb6147c2f5866c8d77145c28a8c248d5f146c28c80248d5b26b418889808d43015462045a58ada00943ef85190f9909f63cd84ab0f31040e13d807504d20654162841f082e09c410983bd0b4a040c3e38815030e1aba081c2c5083e105c1de827d00ea040c18a86af0eca01fc3e445a5858a107c20b83bd04fa01d4081856f0ada1ab40c383150d421f6c3ec87d50a2e169235ac7a50a2e1eea25ac8cb05da26d2257c4b5095e0192357c92d076a26f2356c92d041a26f2351c6a30d5a01fc34c46a58d5e1a6c03f86a48d5f01ec03e87508d4315cc2b6877f0efa12b43a64693907220dc23a87a88ce300dc2b9856f1052165625587a708ea20b2041c0f10036020c0028c0f0b29196608581ef0179195e26b84308c930d041eb842c897b15ac25e46298ade07fc26985108c2f089429f41a3886e068a2cfc1f70185167621e829289cb043c02d83d101cd1326085822100b2039a1ccc1f30722103c2ce80b881870e6405f40258ade15b401284250186107c1b58861120a088c47740c3804a15bc2b6857110ee09f4212827709ca241416080c30db2167c43084c90fee06f438b880d11ce02ac3c8459f804a109420f836489cb10dc63e42c38ae615c415986ae83e307c40a4422386aa23ea0cfc2fb00d903b61e685ba815f18e42cf403583520ce404d4025886a130c2b7856d0ae221dc2b9856304fa107c13880af0eb600d4076873f04461b640f983910a16196432d859b0c920094365845e804b042c01280650ade15b42b1827b04e21aec01c81a9067232240ab819f013d088e057843509c900d605784350ade15b401a84e50db100d602b80af004a130c2b7856d0ae221dc0328563021a07cc1c8850b0cb2196c2cd8035191a1aea01ac571015e1d6c21a8573006a117a0cfc05908e205ec3e240af815e1d6c159856f084a10d42b8841f06c61372057c75b0ade15b42b88877098609f413b842501861b640f985630722142c32c865b0c9210d403285730852105c13482c306f62fdc26e828d108e0cc430180af101a079422f813b0fd6067c23882228c0715c42b684fc8b8310d4218433587a617bc2e08540856b0ad414940af8ade15b419a80af10d5170633c85bf8c7216fa057c0af123516162c2873b0e52034c37c45858b0a1db4063881e8b730a3418645a581a624c22d0c56f0ada107c20b83bd08d214a22c6c58d0b81162e61684be8b0b0334062878a894b08340af42f185e21a4c02f86a085e3016c02e870480cb15cc2b6841f04fa09c42d0806501da1cf20ddc2b50075038e49282ed116501962d085730ada105c13e826902021e3c032886f018e0fac45988030daa15b42b8857310e607cc1c8856f10ea08941e9810b0b42158c214827d04f6038c2dc85850b4a18c405e840f004a02642c5406591d615b42b98269082e09f4080878f018a208c212827700ca02fc36a40658ada15cc134841700ca09f4080878f0ade21d42b888730ac6109420f839103e602b4055886700ce0df41dd84e70a260bc426381bb0fe90bc611283d30a7a320c28341cb84e209a4236821280cb15bc2b6857310ea08941e9857110e6158c13b82710cae16143388065039611c42f28541094a1fd20e5c0650b4215cc2b6827b04ee09c4134817b0f86072c178816912910bc60e5856d0ae61684138827b00ca05ec0b587c2839715b42b980650cae1614338856f10ea08941e9857110e6158c2f285410fea130c36840658cae1614338856f0ada15cc43a822507a615c44398563084a107c03284710a82130c262836510bd019603286570b0a18a42b7856d0ae621d41e985a10ae221cc214841f03960c34140828d10be13141c4835a839700dc17880370b4209ec13888c302f2072a178c5a10ae615b413d827100be05e43e1421f88860a52032c06502ae087a032c6570b0a16e42b7856d0ae621d41e9810b0b4215c4439842904fa09ec05386b500ca131c3fa85ef00b21f0c092821f0ada15cc32b85850c060bc442f40658ae615b432b85850c06217c33885b90ade21d411283d30ac61504238856d0ae610a413d827d0b42029c35a856f10ea0f4c085841f0bde016c032830d051a209c2b68573085209ec13e85a1014e1ad421282770186222c01686d48c0715b42b9842904f609f42d080a70d6a) (q (ReplayFast.packedGroup 6 0x154165443b887610c23fec3b90a4d0b2e3fe82ca984b30a42d04c15884a105c1be4c0f84e209a41094c0b8b4205f42b9856f00aa05740b081630d5e30c42504bf78e0a30544cd4bef8afe05825c1c673032124a65c189428e0b11ac2b9856f0e0a10cc235856f0ae6126c17f85a104f609c4134892903212fae22489608bb7176c0b04909921226f23f5c7eb0c01168621985a097171cbc4ad4b85888a25ca5c1c445128d16862d0897d88d610c23e5c6690a3d168662685a112191f2621f84308e0b10cc24e46bb80aa30242e3897d0b8916862d089008b4b015435d45a18b4a144c2b9856f04e209a410985a10daa1abc28a8821095a1f2a36ac56f0e0a12b436a87c88b4b144c1388269042616924a4cc810be91696289841f082e169236ac4ad129116961db84a90b490ea61d485730ae215b436a4b7f875e0d3a4c8c4ab0fc525f66028bfb059e1abc0af497180aa0b2a254c4b309520192409c8130c41259622289be9293145c3ee492d88922592494c67302e9249622289a680c3010c030491b934e153c4d44909888a270a471c281002220ba3f0c54f1211040e08188e28f6f111c4be427d8ae615b413e479f829604f21d4c4af0ae615c42b687e109561fa213ec38d04fa1e7a1c6c4af0ae615b43d984ad0f6d0e26023815c866311ac16d42f5879e158c28a83a900ca0cc417a863700220e341c48288922f06a419c88fb8c9e12fa477c42f056e0a8c1cb845c91d706c426048bf832606540d6813e9173005c01089dc835f024c04680a7835e029a459c625069d22a60e88b84843f111410f48a18a7a320419448678afe057a0dbc43902ae0aec430812b054206dc32a4809887210c23edc0a500dd11ee00d8838843f068c433821f08f6202231ec229035609fa23dc439029a18f44d189a108962f0c3ed847b174d18f60b1812a88f70b9c02a815d0ba6202c31e800b08f6228450147db909a053409f824b08721f6c09581ab0329228625b88608f8b22fc45e827e843f219c226844b0346228410f814d157d087e10f843900aa316c095812d02c605742e9863d0f8a0b9c23d880b096e002c43089d88f8b08a44b88b7f109a04fc0d587c4843f015410f844b114310e44c1898517060534426812b025a04fc0d582290f8b07d43e2488b8afe05723fac35515810a0e14185ff0c1e0b2c18787f505490e761ce80be90ef06dc260487582ae04b2439cc530a15201629b83c70bed1fb60ea81c28fb71fdc3f282b3063e0c943ed421f8fca2014159836d0c221fb410f486f8c1e0b32435c36d0549219e0be81a3109a113455f428385060a9c15187f586da1fd2430c43902ae0aec230485f8696215e153836d054521360a6813c8ffb1ff430a41a3888a068a425c2c11295211e23081b10ca9211600580150aed2106173828a9077005441cc5770efe183c2bc482f939a002c551482797fa047a412c13b08c9208e1e1828a903f002409d8096845b08b42a541f983f214420d1c1a315dd201621b82b3100a0a82409cbfb02bd203621b82b305251f4e3e9828a901717642ef8c05050e15e62bc82ca901311345c54805861e310c14941a3888a068a401c1510279068e0d18aac8fff17ec14347f58696188430f860f0bf60b2c2bc82828eff1f4c1434655867e1302326c2cf0bf330ec1a641a3888a112c0d18ad8829f053c09e41a38ffe068c0b480550bf21dfc32a82cb061e0a84153864d15991dfe0088acc8bf3068c2fc466587621dfa2fcc2e715990dc6229813e8347068c1b8844b0bf22b6231cc15d183a18e22fcc43700aa0acc150830f0596184460c85f883471ffc1b882e1034610dc0b4844b0fea27dc004829706a2015433247f585661fd2332c66506950dc61b6837106ea1f9458c4801852e0d441a647ff889a111455f47fd8b0605723fdc2af05411fde15982a08feb10dc17082928fe705143cd47ed86a230641a5465b8012196a3f5cc19069d1f9615982a28fb710dc4a5829307260f7421647d7983a05723e9c5fb000917e62fc82948f9b06040ae47c78bb205723e2c24b04fd1f0e009857c8f4f110c09747a1840a057a0d3c2e7034d1e6e004811e8f330b3c3c9c36d0f230c3c152478f87620a84151830f06da1dfe1678c3b0c59193614385ff0c0a2fec2e4864c8efb0b9c3adc3b10c5a30ec60646658c42187c5fd85c30c99196e00a857c812f050409f817d0286025a2c8c17d028115e6153830f0541025e2bc815c80c3004c04b80070aee1644030465982d2015417380110596195630686150b86160c326c11f0c87057431dc14302fa04f231cc00d023d18d611381788c670d541a5462d87620d3a1ccc64b0c610cd608683988217042c19a46178ace3212076c38b01d9182e1c586588bdf159c30b45e58ad217922acc10b0bdd142e2b4850a8a1315a428440e582160392073c10b01cd155e2b285568a7715942ac45078ad2141a087c5670a75027e087809e8137043c04d44bf8ad612fa05ec10d017902e608680b8816f043405b40bb821a02ea29ec5670a7915062b385408a73159c29c453f8ace14fa25dc56b097517ae31c860a8b0317ac2c045b78bd616da2c9c5eb0b2516d631685b48c33193430c45e38c9a178a303c65b0c0d16ce32185b28b2319542c8458f8cca163a207c63b081d18c631a840e8c5f18cc20745f58c62) (ReplayFast.packedGroup 6 0xd541d7885885c7019c18782a10d5905961118067135a056c0a184390852107c21b8307086a26bc4b784f1105225043f880570952019c4d685a505c60154008887f02b6050c2178381136a1aec0b284bf0c9e02bc30d86b9098e04842e385df180a0bd416746b98ae215b413d82690fd221540ca8075010e00d435c45a5885e019c25684ab0b4a1f02414c067135a019403384b1095214a42d289b48fe315cc2b8856f006e129c41f87ab10791f061c089b48f57004426384c502511cf601b8573094e1eaa278c067128200442b8856f0e0a230c60482e90b8e1ebc3d685df098a0a2a277c5730ae215bc41f883d098e1fc2148c06702d226ba147c3b10699056e278873d004a129c39e829102b615cc2b8856f0ada214c147885d09f90a3e2b785730e7a0a44429815b121e15cc2b7828f107e10dc2b785710ae621c4012822309de1194275829f10c90a3e11180670852107c147473d8522056c48784f10446019c2b985710852107c21b83070e7a10d423287c100ca2124428883d10520a7c41884eb137e14cc29489c290a3088c22284ee909315cc2b8856d084a107c27e829f06c22144414884905ce13144ba47c18852088c20f8067060e11cc25380368e7b243c11187fd133a14cc21a89988df3014c1674529885e12a41c04291886e0a42293c1690f550b2e0088286852310a4111841f00ce0c1c48784f10a4e0b2c148452789620092165c4ab0df10a46258806482b7243c21c822309e210bc2b7856d0596149c29483a1040a0a44257847702d2056c2ec8c050f6e3034258892c88ef24f41888938852310e4138827b00ce05dc1118429082e0c9c48785730ade107c14887b510a611dc147882c852310e4138827b00ce05dc1118429082e0c9c48784f1083e246c21c827104f6019c0bb82230852105c193890f09e215cc20f87b308e60a42165c22309e21edc21c827104f6019c0bb890f09e215cc2b782cb0622263449c81690e7a009425587c0859710e4138827b00ce05dc1118429082e0c9c48784f1083e0b2c1c6873f123711e4148c671051f0c1c147829112950b2e21c827104f6019c0bb82230852105c193890f0ae615bc48d85e70f6a1ecc23982ca9237088c2148417064e243c21c84f104e209ec0338177088e24e42b784470e7a05a43da490f80ce10e44a084f11252019c11189930ae615c42b684fd06da267c3fe89b5075e0d3c30f85fb086e10d4232896f135e0a9c008835505111ff621782230ff9241602a8c07181913c621b89730ae615c423282a70872250c0088223132e019c4d682e7050e180460c8435136e10a420f830709e20db431989a289e300dc2b8856d09fa26e427484f11065217614f8464904b019c4d64223844624023f1c2e100e119064d88169128d088e4ae890f0fc62e2c01284a70fc610d44d2864112ba15cc2b78425083e05a449f844306c225b4111885c8fc7243c4ae84350fc614cc48247e3883e10d4212843706c2243c2b985710ade15b4012854f088e112425484a709621f8c42e8853182e13f427f891b130e258414f882492370d54397894e8fb300942b9856f13221f62320c90f12ba19040128533086a2412320c91b0c8222ca5c5c4350a662692497c17d012522ce2248b8a8c83246c487895d125e22cc357851508fa19042c184a902b522ce39784490ae215b427e836d116611f42998961886a2582459c8b30c7d24be21782e1083e243c289841707760b72492c4a70f81246e487895d0a262494496891b0a9e15cc2b78425083e10d44df8533086e25dc1b08355094e2172496c06508e60092492c445134e249421a89be924b14cc23e863f0bbe10dc21c8977128e00441aa828a921f243c217856d0ade149c486490f921e0e844ae842f0ade15b420f8417077614a44928205088a24bc0288435137e10dc21c8977128e0d540b488130699243e487872f1259243e2b8856d09fe075427e836d074210bc2b78425082e09a429485d5040a0dec080872f1852248448780b311ae168e1918092816703c400d804b01b6168c059495d80ce24a4033872f089225725c2c54f0d9526063978929888a26c23b6c5150ed9242617d82da916f111c4c047fd8ade15b420f84170ff91e3e029878e8ba70b8415a85d28bcf019c13d827704e209a44da81690bcd224e27385568e0b31dc0b4816b116d174e4ce82e712f516362c6840e8b430db41a744a180220a2a1c0c56f0ada0e0224ecc2312e10e062938529074208146134069829604aa033c067054e01a2033c5710ada15cc24e843d08be168413d82c304d2064409d84ff00ce2fdc22584451309019e2b8856d0ae6127421e845f0b4209ec1618269032204ec27f87050852105c193838100ce26e4223898a870315c42b684ff084a105c1c0449d8b4209ec1348433093a04140c8449d89420b842b885730866117c2d08c25027615b424e84ff170912762b885730866117c2d08c25027619cc22e82bb02861c142b7856d0ba6058c24e846909fe24a400882870bfe2fec3078909181630c22e9c7050b4205f4353893d11260154005815d050e17ec2e946a780221a9a250c5710ae610cc22f85a1184a04ec33981430ade15b4250816309fe2e143828c2d1863266c2228996985b16840be805502ba174c2e18c0912512e165c28976985717fc5fd815a8597)))) (q (q (ReplayFast.packedGroup 6 0x5661f7824118d503fe2b985710ade1b4c23986d6810b038c0428375020a0a441618476810b0db4042836f0c06269a042c03106da03fc08282a50112038c49683ed05220bac17682e5006615c42b785630852105c31b86310d0616242ab8257048208fc19580750136021423987e7010e1ada042c5730ae21e3404286b281ff180c44140e3820a10a420f806701fe038a084c5710ade15b4212841f082e0ee41be852b038213fa075c0330852105c13d8269065606541d440e3806602242b98571006e20f4071882b09562402071c5710066109413b810502b6038c15a80c10d9e0a4c20b8269053e20cc05681010ee9038e07180550521038e01985730ae220f4044803701c6129c4b940e3811200cc2b98571107a038c01b815b094e117404485730ae220f42b7884308ea0a9c075800b020a0aec45240eb852204142b7856d10160a1c2ff860f059a0e843d0852a81c700cc044803100ce15cc2b88429083e0d841838037107a129c4de40b382b615cc2b88613012500ce084871701d6038c019810500ce15bc2b68429084a107c20b83b90a560704184837d070a056415280b30282021c07f806c806700c4498803113521ca414880550ae215b41d1803306da13f2019c291076201540448031020a056c214827b069e19943ad8621061e0b842e98bfb00da00cc052892f02b90e8e01889a905220414212841706fa270c15284eb061e19920acc105082e10941be82a5061e0a442ea892112b6258c029815883ab1cb43b980c51021038e075871703aa09ec138806702f210a420f830b01120414148815b0ae215bc2b68425082e0ee42958165040a07040df84ff025e0df41c28705054a0ec418780e30d410e161488089043e269a0eac0311196019c14884b5083e105c1de893108520c2c044827b04e209a40bc821302ca05ac08180d30f45040e36e8749019a1d12059c1030baa0414214841706560a941b682910ae215bc2b68425083e0ee41be852b09fe08140ea872f1242235c1d880b2820710a420b832b0062040c1484361858604120d3c031121905661ba866482130414214841f00ce022401b80ff85860c1a044c06711f900c6033808900622604082808902b615cc2b8845d0576117c13d827702b231d41b04089806210a420f8067020a0b0c183827b0a260a4420b8269006e069c04483b708ee0ebc0c88c0f0da902260d380310852107c033810505860c1c289841701120edc2544089834e00c4214841f00ce04141618307006e154c2a8815b0ae615c422e82910ade158c13d826907460ed428a883f108612b425c84ab0fa220b40cb8089053e01d43bb8835021203fc1c2858c895300dc2b9827b04d220dc25681910f9d00de4968036834f19cc214841f00ce041416183070a26105c13d82710e7605dc1db81658ae615bc01987a90f7611cc3dc403382c615cc2b78bf502c900c6214841f00ce0414161830702b615cc2b8845d054e117c0a185130522105c412803100660b9c4a189a30d4e0ebc0b183b702c900ce08282c312e500c614881050586056c2b9857108ba0aec22f8143054e10a420f8067060e20943398c750ae615c42b789b712e622944af853305ce002c00b81a7107e210c2fe858f006600c422681f307220ce40d48509097a192c32e43618522019c4cf83af083e144c20b83b7020a0b0c4b7856f0ada10944d7836106aa216c42c8517181e205a23bc067133e0b9c4b6438d859e0c3c2d082a4870308340b0410597e610a420b8327020a13b44a941278012025a082c27104f6019c339817702b6049c2b9857108be0a4402a81050d5a0e0423b831102d2226c40f827c8703041403382910d5a056c2b98571024e19cc02a845f028626144528943003205a40048826820b056c2b98571024e19cc148827104f6019c0bb845f028615bc08288a5135a250c0b480090f661ed408f8473095104161488067116e056c08282810ce6049c2b8857308be050c1c085c5088e226c49c81690f350e0602a827104f6019c0bb856f0ada2fec3078971059e0bb417283a107020814357852b0bce0e340ae438182c2057c0cd873f02d219f217ac0670c810a464cb8291088a1cbc4cd42918522255a171c81d018a1ce2148c449132d088e1da820d0da105962b9856f0d25056e0ad84530872019c1118165132624f40b4899702b6050c21b843512d6266460485c70c4a0a44151836d088a266c31988b28523088c3db899682cb056c0a1822300ce10a420f8437086a10e41838165052209c413d806702ee15c42b789b7128625cc17381690f5e1eac3d64291887209c413d806702ee05942148223083e10dc183843502b6050c17a82e707020a8418782e3128a0a4460484a992e230142e342e385ce10e4138827b00ce05dc2148223083e10dc183873d0852088c20b832b083e019c21b8307006e10e4138827b02ee1c1417184ad08ea1e74043806e870300dc2b9856f0852105c19386710b2a149c23b42f5887209c413d806702ee05942148223083e10dc183843504ee09a449b81690e7a24b413b827104f609a449b816912ea15cc2b789250a661ff44bd42e38852088c20f8067086e0c1c21c843504ee09c40e984ee82cb10e4033827b04e205dc1718067135a10d421b816500ce25bc4d782230ade109420f84170a5226d41b0899f076e) (ReplayFast.packedGroup 6 0x13a42ab403782261cdc2b4842104de152c26181110de208dc08b8691020e10ac13c84350a16130433087350352099410b82150e0200dc38845098a4217020ebc11102261bc411b81170d22163c215821b03ae1cdc0f983910a6a179c298852b072207cc2b38419020e099c13286610a12139c2b04535822604442c3841904ce26cc2f6855d0b0a044408986f107de159c08b8691020e17f439a81a9067209942fb86610a6a142a2fec42b04f213022f6c5670226045c34881070856139c284866104ca179e0d081a90e0221dc39a41d78a62163c0eb852b0bcd17a626a87308bcf161c08981170d221754456802d00561cac22d86fc8bab045c08a85d508b600e22eac117022a00ea0ebc41904ce158410d85670222044c3788237022e1a442c78107085609e427384f70e2a02ac0f384c10e6a06a42f685e903ad161e20c82670a26157c2c345d3822e044434b81a90ecd171608881130ed2031c39240658222044c03245a58222044c08a86c1018e1b122d0c737018a1e1a2cac0c507a61e222c7c1110226045436380c50d8516362b481f3072231922c3c42104de144c2a481170222044c21585850ae615c435485870b1a06840d486b510ee20622c6c1130e42108413785130a9220741e9822502221d941f78241022a1b3408b86a90aca041c2c682650d0a156c2c7881909d2206c22a880f066e0e3c2fb458f820e0994328811706fe1aa22c6c1110eca0fbc08a86cd022e1aa42b2810703de07cc3ca881b08ae206419c845b097a203c327838f0c6d161e08881130b0a108413785130a9215cc2b8842b04f2130425388188ae70444089851b0a2e019a2b8c11102261454032c0650ed515be17d890905ba0bac06082928adb054c09f803f08c607dc05f42f585420a94153836d05e9158e2b18aae848f0ff4080826104c6093412381d30385158e1aa8aa28aa7059c08f4551809a1f322a1c3f902010d7e025858086bb0d741af80b28a530be416e452780a21602283c2a3067a0a92278cc1d024513be234852e89db0e6c1d98c4e89d70b7419d82de89bb11a42a1852c84d3002c13444b980260c5460844b58c2a0b3a257c1d109c512a617d82d887e70d34333851c83b3046c1f982dc839b07640e681c2800300041db42d588561084183844285a30644045400180020b4416a8047022e044c03684471189110e08b811300d90b5616a842d11e110961ba8b8485ab013446741b584f2099c0ca404383a2161a000c001022e044c16a844300da010a000c5c10742109416d82e10952045c089819f11da240c00081b48953045c088808d008712a402188ce895322bc02188b088ef10ac2108c21086210cc1864443822e0444046442d822e0444214c3230119107e08b81110226107a212c3b7022e0444089804d11b2011c20f827504de09e413387c4883f01b4168808c882f143426f441392fe111c4d0440b81720fee2d3867e876f015447a43a9844a14f21d1c117022a050c0158041110d07d60fd81f5027d0e7e0b9812e87370ecc1a7438585760a821c1ca3301e22a2a1bfc1a9067212f21b7c1f3072202ec304809c86c30e0c209837e866307cc283430987660d320b8c39b07260a8a0b7c16f02e200c217ac34b18360a22176c18f011609340a042eb86460b6a172c46d08610b4e1b9834a804b04fc12581f500490b0e221812c836b0d540da42b185420a94071c3f101c50a461d885f90df109fe4a4853c84fb052c13b427b87ba02ca13bc12b045204b2138c3fb0abd09a61548286844f0ebc113423f82a604f2071c39501c5089e1678c3b069d07b60d982270061073e08b8115029600e20dac1b50515072e313834a838301342c041b598360d320d3c415083a0ee20b2c4f903f1056e20284090816145c11c88a081cb0f4c6408c2f0a7e0834072412783da131c283411b85f20cc2086c1cf038502fe1cf80be8213114c21841058902130207fc07100da06d405240eb82a2076c09f4025804a18f2071c0250c91030601282b0816b009463040b3804a10b2018c27f004b00c4012846d02b610c2044c04d010b05a4093406785c61e22032c0c70e4d009603388fd004a240201bcc7f02ed00960ad8431121a021401285330a2a019423a8031006e0b4c059815b0ae215bc39780888167019c13d827104d2064413e817718ea2faa012c90d010a1abc01885730ade00940e58820804b129c01240858062056c2b9856f04f609a421880b3016a1cbc0c8808518ea030407182d70fba12b443640e38e7e1f62060c90d0a662faa042c27b04d202d4397819102b610c4033827102ee021413e8169089224ca05ac90d02b610c43f080b38062019c2b6827b04e209a40328025006e11d416982d5109e1ef4257817717061f7a044c96509ba137c1a881c502b615cc2b88447089211144c5896308be1174161867302860a9c4bb894705ea046a042c03105a60b5c0b2403382d60e22018c8e70ae215bc0198085034e00c40848868806302240718033020a019c2b9857104f609c423984790f7e05dc43081050ae200cc042857301c60224239886304f6056c14882e705c2109413b8269018203fc0188899114a0a4c38b80eb053e1e341d480ab032202cc4034031821a15c401980850ae6038c044847310c60a4417582e5125a00c42b180b50e2e1e340ac84e71829)) (q (ReplayFast.packedGroup 6 0xfec2c2817b08aa174c08887670292045c34b827904ce116c3a0802b03de027c2cd80af0b9a193c0a384bd026212b40c8874a82f7044408b869702261b94215842100ae016c2dc875e8293044408b869701f70ce419b876708aa1d72065c0370222044c03086e50792045c34b85a5020e18dc2fa840f0cf217446178b7901fa16b4065876708ae11543a0875d03de0a12065c0370222044c03086e501960f2408b86970b4a161c137842b084212dc0d480fb0986152c03285ef08e611d43af810302921d840bd875303d61de414280570b721d720bdc111022e1a5c13a826f02f6015c04f802b03a604943a0417b84de10ac210827902f60c3421c8125051a11820a4c111022e1a5c08986e504de09e426585590ea6015c0bd8119024a1d0401581ef029103ee08881170d2e044c372826f08420ea43b5854b09a2134c3b0875303d60874142835680c300dc2d281170222041c089826f0842031c1f5868d01f616142b285fd0e460ce403085490a9614bc261846d03e21714268871d07860e2c2fa88f516f20ec41ac41f1822600dc06385fd07d6044407d85850aca108413780610a96130c2a4852f08da16940f98391085e141408b81130d1a1c8c19c81070856108422e850b0cbe18dc1e283c30e36300438e4061822e044c01b80c70d1a17f439183390352044407d85850aca01841f585a50b0e041c032852b078e26cc0f885c503e60e442fb86370a6e197c28541f1822e044c34685d5115a00b4015871908b61bea07dc113006e031c215827901f6130439140fb80c200dc06384190226099c2b0855f09ce07c42e2823b078e1c9c29080fa847700dc2d281170226031c346833907d6041c2c641f18832099c2b081170226031c3468339035215ac1f585a5020e09bc210823507f61c4c38f80ab03ce24541c3850d0a962464402806481f7044c1378421078e0f0c393871d0cae152a030c117022600dc063868d0b4a044412b824101ee03cc11e823b0b0a1c1c38985fd046a1c8c2e2833906de00ac21486fa806f00dc215827900c2130440c4061822a00dc366806110360e440f981f102261c8408b86a902221d94083826f084209e40d4833902b20b8c2a4854b01f602e410e822101be1fbc3d2864700561e54092817681f704443b28113048214242c240b981f60ce40d485f704be038405785ab006a03c405c40fb835203ea0acc1a9072207cc112815901f703ec07a840a82b308941e9833903520e440f985f701e60cd2030c1f1006e045436681130e42045c35481110eca161c2138275020e09bc21084c900c207bc0f381eb0f2a1fe43f78457046a20642c2833907de09fc2a5851108b60b8c273880f07a60e3c0ac427f822a1b34089872102221d9408384c309aa134c40b82e3079a0e2c13f41f1806e04443b28587022609bc21085650ace22142c280c905c5018601b85550992018408a86cd02261c8408b86a902221d942c3810704de108413c825f065219fc05785ab081232042e6880f09ee1e54015860b102e07c42a582e308aa0f4c2f781491032046419c8475013e1e9402b817a89ef00dc2aa84c900c213da2aac1110eca044c120823b0b0a08d43fc44c9822600dc39081110eca09bc210821d044a1fbc26482e289ef045436681170d52041c12f840908b6203a204c5ab071e0a120f8c4c309a20b8c1e9853c80c3045c35481a503521e5422b8818806f161c08b8111020e044c2c78037018a086434d806108021024202838b070e0e3c1c887810f061dbc3c381f107f616141ad84f504ca06940d4874308b21e1227ac11103de116c3a1435b884e09d408886850cf6155c2738511098613441ad43fb8832099c27a856083e30444089823304721d640ebc2350b0901860888037018a045c34d82190b1e041c08980610e8600ac0d281ef03ae16142fe87850ad60ce412a82330eb208d43c3864703de06940158111022609bc13c805700b2040c05e817b0b5204642e781f084ab07bc1fd41d78b1e07bc08b8111018a1a6c10c81070aca08e41fd4061822200dc06281170d36163c2c38107022609bc21081d700c209540f381f303d61d643c3875508ae1e1419c82350b0a114c27384f90f060fb42ab86830c6e1654264c4d30a95114e0888113018a08d42c281170d360ce410c8427020e18a40fc85950f1214ac26189c10a7a19dc33c864b0c6e15541bf42358832099c27b856080c300dc062811100c208d411987510eb210a609d827904ce0642064c5090a95018601b80c5022e044434d842b04f201840d480c886b714f43c44061820e00dc06281d7043219fc2d3858f00c202f21abc0bd09ca0d6c01380290efd0a1601680bc83af04442b585690f0a115c3c34061822200dc062842b04f201842b580c989821e12030c037022203142c781170d36009c06480290b021814313802d0ede08642c38107022610ac21082650cfe097c31585a70b7e02e427281d500c21e04142828d12f20c1c22982e480c3139408b8111085610841e684c901ce015c030830d0616233c140842906ae23c41b9834e806f163c08b8111020e044c13784210de21a4411b81d70e72152c01b84d309a21c44398821503d60e2c43e83fb0dfa115c39a81a90cfe169c05e802d08b61caa1fdc02b034a0fec05e40378226075c39c858f0e6e07cc1c880368a6b) (q (ReplayFast.packedGroup 6 0x31342a3403588e60e242628817098e1fbc08a86cd03e60e8c08b86a9006a1e9402c81a10986089401b8471084e09d4137842103a60dac08c828d02da203c20485e088e7045c35480350f4a068421488190ace089408a86cd11d2041c2aa845708aa1e5440781ef0812097a1d1c1170d5200d43d281a10852206402c81150d9a044c408807308e60e2422b845507461e52239c1170d520ccc01a87a500b20684261842704ea09bc21084c7098a1fbc40b81d306d60464140867c806b130c08b86a904ea09bc01a806708e606940d487951032115c1c484c7065e1fba239c03500ce0f4c08b86a902221d9401b8471083210ac214881909222044199805b08ea162430c809b05e601d403d847288eb045c3548037006a019c21488190922204411285bd09c910a61e98567044a045c35481150d9a04443b288e9006e11c4083811302b20ce41c485550e9a193c328864b015e099421481e70f2a0dfc22d8235101e16141c783ef0c6100d611281170d5200dc24784991032204402d83d1006a16f40734035822e1aa419c81a9006e11c420c842b0b121864325803505e612ec03a831508e70b141958814844b23a401b82590442037c11287a5103a123c40c8473022e1aa419c803708e2027c05788fa88e71e9401b8485022e1aa408a86cd08bf00ac01687950212203a228c541066625221e6c1a90672162a1ccc48d0ae10d6619c83990e990266088811311d200dc26e845104ae031c0fc858507d2159408b869707921694261810709a2134c3b080990ea5095e47484510b4a00dc26e84c308e2045c088810702261a3437281f907d616142b283cd09a2134c38e870f078602661c581eb12160ed41d988f506b211ac12b862b16f222c42d685f5013202f21e6c11102261b9412083eb022e1a342d2811500ca15c41e385390cde19dc2d7864b0aae139c3a6872308ae11541e686fa88a300dc26e88e90222044c0fc85850a36242a0e4c111022623a401b84dd03f2161437882370b1e130c08382090ae6134c38881eb065231440e443a98222044c39a80c50f0900be088811311d21064133855d0b0a163c08b811508ae11540208451075200ac01786aa88a3044408986fd018a1d0a205c50d081510a601581ef013e037c132440b822e1aa408a86cd08ae11543ca83cd808200ac1d4c8ad1156153c451438991d20e2440d406791d204440898066874f08e42ab43898222044c2d0437f91d2044408987f90eae031c3894357806e11a4296833588d2124c218430b888e248a171c11702221dec35880790fa90a1600d8c1084ff11ac12bc2ff05b908ee08b811502ae00e2119c117022a0b0401d421d8afe0e220fcc41904ce157a0f8c4350a1a11720a4c4350a1a117a093c91f024b07840a04037806e23a2065c55f0193032428c85170f1503263b6876480c305f404540378192044c01b806101a6045c08880cd0d1217f43798339035215ac08a86bd0b0e09bc21584210196152c37b83c7043604942c2852b047226cc4dd847309561ba4375812707160e3c1c886ed0dce1bd41468451188e0c1a093c111022a044c35e8427020e17cc2fb85af03ce07cc2ab86e30dea139c0fc4125822600dc03080d30222033409386e1084209bc2a586f704360f1c06481170d1217f43798339035215ac08a86bd0b0e1064083842b04f2099c2af815b0a5a17d4318846d1902162429f847308ea1ba4081830b02ee015c092809f00561b6a093c061022200dc06980cd02261084137854b0dee086c1e380c9022e1a242fe86f3067206a42b581150d7a1064083826703d605242b084e702b618bc2fb8c530466049c37182350de9056e0898111022a1af41c383910dde0fec37a4149806e0184069811102260334210826f0a9617f437985870b0a14ac25389ba81970324089803700c2034c08b8111019a1a242fe86f3067206a42b581150d7a161c08384c301961bdc1e3821b0a7a19e431b838b070e0e4437686ef0dea13541fd86e10b0a07ac0ad40cb89860324089803700c2034c08b8111019a1a242fe86f3067215ac08a86bd020e032c26984db0dea1bb40f98391078621cc31740cb884209bc2a480c9022600dc03080d3022e044406686890bfa1bcc0d4856b022a1af42c38107085609e413386e1042a07ac06585850a5e08e4236825f04ca02bc342853b095a1b7c0ca8075006a015c18581790dd2017408140cb82260444210826f0a92045c3448339022a1af420c810704ce158429084e70862195c26786ed0dea0f0c2c640c9806e018406981130222033420c826f0842099c1f383e907560e9c37785850ac2157c27d898f08da10c4296854b09b2070a030c117022210ac13c80610d2e032419c84c10ecd03262158279098200dc2d280cb0b8a0e4408381110226018437283c9019205242c283e90c6e193c08b86970ece129c1bf4149806e169406585c50222044c03086e507921064083826702921584273858c82f716b405e4149806e032c2e281110226018437283c90b4a0eac1d3839102221064137842104ce15842af84e7131e11b429684310a96130c26b833118f21d82065c0c90222018401b8113029205ec06583e707d21d8c1fd8584819304440308587022609bc21085650ace22142c280c90ed505ee0888061022600dc2d2838b070e0e3c3b087630eba) (ReplayFast.packedGroup 6 0x1d341c7802d0c9e02bc2f58637013a027c15683c5078601dc00787d2819300bc474803708e2045c08881070226045406a80d30d121af437986e70ad606a419c874d071e00b4327864b015e17ac04e809f05560ab400f800f0b0218140628631078a208a062c02f11d2044408983e907ce16141fd86ee815b044408985c501a61bd2055c02f084e09d412b851080cf044c03384570e49019e01788e90222044c06984570de900be01b802f00ce23a40898721022e1a440d483a903421c0424584810861026e07880f90bba02ea033c111022600bc03380750de2045c3488079036a1c32033c067022600bc39088e902221bc411b81150d86041c13784210136144c1048547098607e42c2856503920e241c881f310e619fa04dc113005e1c844748207022a044c01786c300ce045c348809b00561bf4016872b08b60e240f985690e4204443788237006e041c33f8c53015611a408440ab822a044c01786c30dfa1cac22d838903e60e4413784210a8e130c285409b80ce0314089802f0e4204443788237022e1a4401b842704ea041c04e80af015602b41c48511013618a426e8711110a085412f40ad8226045c0178691018a044437881150d86109c20c836f015a0df439940ab8226045c0178691018a02742cb85af015e1c8408886f1046e045436188e909ce03241c4836f015602b407a87150e66155c27d85848193019c089802f0e4204443788237006e041c04d80c904be085c38080cb890a125421840c9822600bc39088e9006e15ac44283a908d21224218409b822a044c01786c303ce07ac38a8711046a032a033c0c5022600bc39088e902221bc40678237022e1a4403380c907fe0f3c1e581d50e62026c07085850a560394087809d0b2e03dc2d78892821f045408986c3022e1a440168029004e1cac3bf810b851a25e207bc09b022600bc39080670436159c08886f1046e0454361803708e2109c13a81070b3202bc640825f021e07cc261851107110396070852b0222044c474809b005e1bc4078891c81c3044c08888e900ce03241e781d50832099c1ab855e8193019c064809b8a2610641338111022623a4033802f01361c82064c113005e1c8410d8567018a04443788237022a1b0c474803708e2109c13a81070a7e19bc33c867b0b5e09940f381f303d61c541c48711046a16141f785570c6e139c1c585e90a210316089802f0e4204443788237022a1b0c08b869111d200dc2388107081a101c199833903aa0ea4248848d00ce1c0c062853f0cf609940f781f30dfa115c1c440c591d21064088811304ce144c04dc517006b157c2c2402f91d200d404d80c5041600ba062c117022223a401a80c50d3600dc089856b0ace0ea43c4848d091e1dcc039805b10f5026e08b811111d200d4062869b006e10640898267034206a408183a90902123c04d852d0abd026e08b811111d200d4062869b03520ea401b81130342040c248877300b6123c2ca80670b1e11c406485ef0cf216fc3bc402f822223a401a80c50432163c083811304de10840178401080a0e1c1c58391071e1e0c3c083890ede0fec27a858504ca0d6c289857309a2151a017c11111d200d4062858f006e11c4089809b03ce07cc0f5875907121d5411a85850196019c2ca852b0ae617bc33c866f0b5e03841f6878309f200bc22983a881c3045c08888e9006a031434d81070c6e0ce42ab83a909ce00ba065c03704de108426980b989de151a04dc117022223a401a80c50d3608642c7803708e2041c08985750652097c30c864b081202e412a809b019617dc2ca83d103aa12341e683a8819723a401a80c502221d0c3b7803708e2032c25d84590751032e1ff8075022223a401a80c5022e1a6c01b84710832044c215826706321dec195832d058a11ac14f878307da16142af852d066a1dcc02d82f28137041c01a8219065202e4132867b0aea162408b811111d2031434d803708e21064089826701c2026c1ff805900b6040c0ea849900ce14fc28980ca8173045c08888e9006a031434d8219006e11c40898333067207541d4848d0922019c081805901c900d64748037022e04440838113022a1d9436686a9044a00d4085825b071215a41c880f709ba07e42c282410172097440c40e18aea17dc2c480e1013503de08a86cd04b60e241c885690216089408b86a902221d944748037020e09bc21083a3103205640d483390172207407b80f30a8e0dbc234845e874704443b288e9006e10640898267074609042c2840b989a157a1d1c1150d9a096c1c48391021600d411281170d5200dc083825d8ad211c430b850b103a1984247826503421e9212dc10b006a089408b86a9022a1b34474803708e2041c2aa825b11020f3440c845708aa1e54020802b114d096e4748555021600d411281170d52045436681110eca00dc2388107022613740fc85850aca096c40c81a901720994202838b0cf6205c2a084d11039096e088811311d200dc26e81f908161612085c035044a045c35481150d9a04443b288e9006e11c4083811304ba079c0f981eb06fe0e243f782350b0a0fbc12d84d309aa019c40b83d307161504085867900b2016c31b87a503aa0ce4248881884b7045436681f3071207bc3ca825b006e09bc2108457189a20642a3842900cd00d601b826f0842130c01a881d02db))))) (q (q (q (ReplayFast.packedGroup 6 0x19c474802f004e033408881150226034c35e81f30722045c3448569006e11c4083851b07d208e401586f7078e086c29f86790cf618dc13283330672068437486f30922040a015c027047200bc03388e9019a044408a811301a61af40f981170d1215a401b8471020e00ac1e286e9091a12643798103042e0f32015c03711d200bc01380cd01a600a411c83e90a36019c088811502261af41c88569020e17cc2d785348053044c08b81110d120ccc19c86e9091a1bca013c0670ad200bc4748037022e044408381130b4a0e440f9803509ba009c06383c90d2e07e42c283e9015a00bc088811311d200dc01a84dd004e031c0fc858507d2045c34b83c90986019c2d283910ad2041c01483330c6e197c04d4029805e23a401380c70222044c01b803509ba07e42c283e9022e1a5c1e480670b4a07cc1c8856908e21d7c014802b0922040c11080590b7500ae08881170d2e041c3b38339015500a6088875d022e1a5c1c88569005602643a04027806e00d426e88e9005e169408b811102261a3437280d100ca00b401480270e3201dc1e283c3074a1c6c3bf810b0e3901de01788e90222044c37281170d1a169401b803509ba07e42c2824107d6130c03381f3072215a40838077013a197c330863704ca0ccc19c871b0e4612442468702813b0e4404dc4e9066101de08981170d1a23a401785a500ca00b438c802b0df606a422c872280cb044408988e9006e00d426e81f90b0a00bc37283eb022e1a3426180670b4a07cc1c8856908e2041c03b809d0e46026c12c81a10dfe1244247871b08a2019204dc113020e169408b868d02221b941f5809d0e46090404d8333016e0e6438d409d83520ce404d407791d200dc01a84dd005e0e944854035822e044c01788e900ee031c34685a5006e027c1e383c500ca1c6c2418035005602bc37d4035806e23a40178077018e044c08b868d006a1c8c238809d00ea01e40da8706815f044c08b868d005a042438c409d822e044c3468339035202740578916813f045c089802f11d201dc063868d006a1c8c1f580670b4a0e442b4803708e2041c1ac4035822600bc4748077018e0fac03385a5072215a401b84190222041c13380bd01721bec062840f0c6e03f433c80bb0dfe027c38d848d019200d403240bb817a044c238827504de123c03285e5065e1c3a04fc11702261a340d0805d013e00b405d40c9817a11c40898491091a1c0c29f8064818b00bc4748077018e044c05c86fb022e1a3419b80bb88b21c6205cc03711d200bc06380bd022e044c34683eb00ce16940f983910ad21064088810704ce02e4199871b091a019405d80358a26145401a40bb818e044c08b868d020e16941f580bd01720ccc38d848d00ca1244381802b034a11c405b853f01e619d42d380ba817b044c1e383c500ca123438d40b98056069404dc09b081e03f404e40b7822e044c3468471020e101c199871b09221234381806504ca19ec29f407780ce23a401785a503e600dc21381170222044c21086970dca01dc3a0802b017a161405c80b706660ce43af876709221234081852b0442016446480ed06060dac3b040bd822201dc3a081170d2e019c01788e9006e106413380bd06660ce43af87670abe11fc246852c817b169408881170d2e00ac08986e5079207cc1c8856908e2041c137842102f619ec20783ad0bde05b40324077805e044408986e50792045c34b806711d216940f983910ad200dc238810700ee16141f480ad01321d7205cc8e9005e04440898585016e0fa437283c900ce16941c88569006e11c4083826f084218dc33c85ef0172019205bc26f0842144c2a385708133044408b8697020e116404c40ad805a0cdc055c17b081d01de03b803681330d643b340778832099c2054067805e23a401b8471022e04440838113022a019c06383c9019a1a5c362876900ee116c22b875d01f61d9c1c7856b0e9a193c204863703ce0fa40eb837e80ef00bc4748067018e04440668769006e044c3a0807709ba07e404c85850ae2242a03bc8e9005e019c06681150222031c36281170d2e00ac0d28769006e11c408980fb00ee027c02b805900b6040c3af848708ed01de08881170d2e109c07d81150d8a00ac0d284210b3602bc2d386070c9e182c25f87610ece11543ae838f08cd019e01788e9006e11c408b8113015a095c03380770b4a1a3405b80ab06720cdc39184550e3102ae08b81130d1a1bec01581a50156027205bc11702261a3437d802b03de0444372847101e202f4391874d0c9e16ac05b40bd822e045422a8041111902ae08b81130d1a1bec01581a502221b941f58427020e108408a859b015e03f4303864f097e1c8c22a80410e3221e41c782ad081e0a041e1836b0e3901de01780ab09ce23a408b81110226045406986890d7a031436d81ef034a00ac03b86f308aa010437388a3071e0cdc06485d1028e033c04e859b0b4e02f2067c1310222044c13c826700ea06240cb86de8193044c08b81110d120cdc08a86bd071e106421580af0bd60274155807505320c5c19686ea80ef044408a811311d200bc06986bd022e1a24015803708e21d34322864f0b5e01dc0ad85850a360e9a03bc5ab03de02f2033c8e9005e02b401b847100ce116c06481170222041c08985a50d1a1b94391871901a20fac2b581a90672) (ReplayFast.packedGroup 6 0x4f455b40a38146282a147c44915410a362f185bc84e70d5402a828284db16cc06d426582161e3c30682a70ffd097e2248afa84bb10d456d425b85761e3a12cc4351485095e027847a84ab10b405c41c18382032e3138605019502be2ef8625094202bc1a6425180360d7a05dc30f017507ee0b480058022006c02680050aee170c5fd81fa849f006c0e0424d8a02093c1384245856e0ddc151415b86ee056a069c42f01a605c41b140b985d60c8c05c424394fa2a04542823714e5090602983b11805042e029810a847310d421b8aaf154608de173821a83df014c18981ef096908d61708198845f0dcc316422d88722a9a114c29d0c590896219843515ed086e02983b1187a0d541474219888e2b9210bc4351535085621a8ae682030ff4080420986aa2a12103c0450b0107ce14081f28407111c5a741ff888e2f6a0fec1690b8e17640fdc643181107e62ec855083e710d42b141ef803e0d7a075c439053203aa05fc36d017d0346011837301a10426154835502120a220f6c3b100a602aa0f3c0530762033c25a40eb83ce03ac56a41e781d6079a0f5c019004627820f3c44715dd03ae21a80ea83b32b640ebc44515b907561ba839a834f00840d341cb801227420e4c1e10a0106c60288a98834f060c445416d86aa2b6a075c16d01d610dc56240eb886605b4083801115ae2a4456c844508922b7455b81e101d505b6083816d086e06862238acc82f70d5457d416d8022111c5418a9915f60d5405b412984a20402083caa501f3111c55640f790de17fa075c05102d903a60f0809681870e4c1b140b580623174213837a814702d407b80c30145035618280b2819b177c6028579059500d61c28153027a04fc01a80ea818707d40e980c30192041a061c1f503a6030c0838153007d032e42f8288814702d407b8433014502f61738838814b0b7c16d83f107ae0eea051c0a30a0e032408381d304e602940bb806b01d2319a051c0bd038a28cc00880a304d608ac1148107018601c4094803e81470a0405e836d01aa28cc05181bd037e10bc0e9826304e607ec0fe81ff007e033429680cb08221054183817a819b08b41f1841d01d203fa065c36d01f2033406540f98abe13fa01fc2bb007d028e1f883db0772069c1eb806d01fe01c405180e5845205da06ac0d50342187c1a580e5149d03de05a80f901ed06a6089811700d505b60b48096820f08ac114816d04da08ac11480a500d503f6011857c81f303e421981a9038a03f45248a5714b60044083884081fb290c519810f038a28bc223801105a603f430f85c70ca617ec09184cd094211e453541a983ea074c0de826d045608a409f807100d6054c17b80a4834b14cc28e41a18022071421785c30bf6048c250816305c20b740cbc3db00e102d605e80b483131e4437c40f98312111c07c418994be0d5452c40e981d20f940bdc1770fb505b6038834300d505960a9813e817b02f451e4159848605620adc2b905450566122814082530b840a18128828f01b4117806e81d70a7c075829f0caa1192083c169118d03b6129855e81d706c423240b581da041c51e80b5146610cc0088a3b147e21043008c19069a0ec451840b5946610bc05a860118320d341a583a106da0b7416f84eb05460bf419082b7119e02ca05ac011085e128414482e1054e0b7416d82a30636233c5208445148a078407583770386050409f80b5048a07b4038410f888e299a085c3b1059904263008c1905a503f62ef862501f9041e51c84471481041606482bb070a054c18d813d027e23ac01a84648207054c01f40fd86960a6c14440fb8042033a07cca6f06aa299a07bc0f70892111c52640f794a2113c52e40ed81c228d2072c44914cd03862248a4081ab28d42248a4a81a70f541ee82dc81a3033c313862c819f014c2c040cd889a28d2065ca6314d200441a5861f0bf621042198a6c81930aec15140c78762014c60940c586d2106c1b340bf8a9a140a05ec355148502be1d080ae81770b6c05cc2b105bd02de01183730a4e072a057c2e105b902b606e816300e102ae311834c813f00342a9409d85f2076204dc46b0a51026622084ae80ef06ac082406787a61562032c24d0a8500de21f839e806b0e5c0b2402f840602fa016c23107be1522015c3c108220efa014c3d90a8d009e20c81110226099c01b88e900561614013855f08d214b2013c111022623a40158585005e009c06980cd006e00b401483ab08060ffc03381150d7a07cc08b86890ad211c408381f908d20cd421886e9092a040c02e82f30c3a082c01a402d8a2607e2014c8e9004e082c088811311d200ac2c28067005e009c066811501a61af41c88569006e1064133802d00ca040c10b8029078e0f1437b86e9066a157a014c67b08e204440838113081e14fc01486f680cb044c08b81110d12041c032840f06660ce437484910de50196088811300c900b603388e9005e009c0668111022a044c06986bd03e6045c3448569006e041c01a8103005a01961e383c50dee1264374402d91d2044c088802f004e034c08380670ad2033408b8689022a1af40f98035020600dc01680cb0ded00d610b81a104c900b603388e9005e009c0668111022a044c06986bd03e60e4408b86890ad200dc2388107043614fc13286790352068431b86f302060ccc24886e88057)) (q (ReplayFast.packedGroup 6 0x2b0a0d5cabf03622bfc010818582d202e205fc20d064621ac12340bb830a2b9205cc20d10cd02be01e81ab14ed025e0e28bfe807b0014218809714fe019401f8471000a01440fe865b007a275204bc06501ae00fc008816900a2025c0fe85b50c4a15f4057846d017602fc0ea81e10171075602883b3041a0e6c05880da817f078457e81d515fd02ee2368471000a2a0c54480bb041a091c542844506da02fc54340af807e05a4008809715ca078412c406580ca01be0578a8c80cb0194539803f02de07ec54982551461019654c8065088a2a72032ca95026201bc5498a73007e07ec518846d08e20014032425d95d2113455c4259888a2ba205cc4451601019619180b905420a9427c80650382024c475861284af0c8c152424d888a2bba104c45b027d02f62228ae480df0b9c037805509860a0c1a880bc80df00fc173805500de1fd414141f188922bf20b7c05500dd02fe05f82a48103013404041238096006c078826d09e5035e1d880d681df143427e852109bd035e173803f0022035c18782c90c1a18442fd8c19050e215c1a740d785420a94153836d0fd60b2a05fc0bf0a1a0a7c12684fc817f14340f884630372195205ec03f02d2004400282e700aa01bc0668ac10b8e18fc09180d708f900fe077803f017a2a8205cc141027e0c8c0f4818f0542157c0db403f84ae02f405c8209007e05bc12c8a7500a21114559838314662ac410683b309da061c0f080bf0bb5096600282e484af02f455640b9807e02f40b78209064610b405c846d054a0db45568ab304a30834123c3b307361b2c3108bfb09662fe2104c0bd151506de22d84fe81ff0f8407f40bd800a00fc077816f041202f423882e514ee2b0c028820d01762b040e8812f02c6057c5fd8845036e273a104c2091519070620e841506820eec16c416f82de0704002847101ef0a0407b41c181de05bc53b8471000a0a0412380f705ce001401781c1139d093e00d824b86ea31ca123c2091571090e0e7806884130014096416f94ea03bc2388005154e2a84173803d02dd070602a800b107505be14089cd105e05ba077c0ef0357112454140bb86aa02ea077c449153200fc0d58449000a11c41728aff076606c410681c1108a16c45fd80db07022fb4077817d0b4629020fcc50d09c106ae0ab82e708e2112402a81f90381055e2248ae4814b0294152403f955200fc1128abb017b0014426802504ce09e42168194807f089400281ab152a0894002803f017a29dc47c8024817b001405e802f041100fe1128471000a29d45ad80bd13d200f615d8153027a118401e834711d500be0ab82bb005e00fa0d5c1ab16d904b60a6813f037a04b2116c50d025e00b6270802d09bd082644f802513d906ae4c78025170d052e15d856c805f00bc231406984fa1e7c0a58069027e04b40d5824b03ea00c20fcc00b002e20e20e0caad036e27620c2c449157105fe2268b30804b21340a6812d004a04aa0b7c01500aa20e2082c449088a2cca07bc14d01ed02f60058015017903de096812b04ee04fc09e81f5035605e412582d502dd035e29881c509c50266298809881ab0c54105401d80a22fc4010857e800b03ac00e800514f502ee1d98533041a0fca038c3b100a60b9c07b401d800a29cc0028a7f086610d4104824301be28bc0258071003a004c53b8105139101c60388011085e16040c24081803a05fa038c005087229d2019c25304e10016002803308722aa2002c22d00662aec00280330102035c029806f00e1025618080d480df07e40fe4005800a00cc0e08094800b02ec008801b01ae012c2bb85b1186a15f42ec80f1012a00cc12b82e9142601bc0b180050aa22aea037c2e1009601ba05dc01101ae0254019842f15c223e457781870176020a11cc16902b908b6019822588922bba06bc03315290256019808181d62b52038c43315d901be0378071012a037404082c701ad086e02a8b4a842f0ba40664215888a2f52105c187010507e617380cc817b014c05e41f3864a0c7c05941e986f20c9415241c7803615f20e0cae101be28f2019c433006506761fc808c81ef03dc1454033887200cc00881e883270ec43138615031318b41b68188806706740198193038e0bd41878291152d067621c819d002207ca0cec19d038207e4219803315c500d60648435006907e606f8033086628fa0e0c19d038e006c0e041f3886607a60198aaa838f0d540198224833b10cc0c9c03301d62b5a0c2c6270c0a1f4c14482e1054e0b7415183a1069105fe2be81f8806710e401940df885e0952069c1690147006c0c3888a806700cc17380a301a600441328273042d034e11c8a8a815f112454c40a381d6097410d8a9080c700d40644033815e11c414080330022238c11681f301920e140698435006a091c1918aa1032628cc1c181810e9d00ce057843504b2032c17a85c90b0600cc5498215154e23cc47b81690a4e014408f812302be05740108015033a07a40e3820b0be100ce2c185c90b260c8c12782510146290451988cd11a205a4293805105de00cc031809f01be048c0108015030a05fc0f485f0849f093c5184259815e10d4217835503e6240c5738a9b02d2014457d81a7158207ec05c8258815f03ac21a8adb06aa03ac2178aa515a62a4400880af02d201442e385d9023e05740a1813302fa) (q (ReplayFast.packedGroup 6 0x444045844911a901d613c82670322106421580750656099412c817684cb106421083b884b311244aa89590762247a01cc26f04f205d401c844282ef045c08886a505c500ee20c8421077a099201cc17304f209bc0bb8175060624d401c88970012096201cc117022a00ec0a980388077253408b811500760aec227896684b305cc0b182e104de09e40bb8175060624444b4801500aa16042be86150bb20962033c01700cd09461b98c7282e709e4137808102ea05e424387c88103094411d817302c60202132c02704de099c109408184ca09c4012895901022362132c117022209e413382d0836b25644d08913003a249a0b9c28104a205cc16a816305c2045c08881cf036a10b4045841f004a05f4013820512fe227c6158268836b06d4132427180162222132c84d04a30994137827902ee0bfc1284265850210ac21082c5060e121c24b843084b330340af83a1040a009a128c025131d09263128c050719090e1248212847b0f741b2423787ea0df2117c1e1035b04fc0d68140818b08bc59f80c5177108be1178bc7076a2d02117c3b1075e2d22110c43910e9012e02582648437086c11083b107662e8a110cbab076a2e6a10dcb3d166e0ebc59a4207840e2cbc59683af1655081e5b983b507662db20fdc1e10a0507561b0837d072a0a82080c08b0202023a0e9c3d507260fc4059404980920ba416641c1852a0a4c1c9827a831f0bec149418b867a07020b6c0510435052e21a8416813b11ac04e40ef886a03ba07ec2bb08c503de22389d881a3111c5f44077888e2f62038c071086a018c2198071870a032415d815307ea118c1cb837c80d31124503406797fa1fca015c44917790096012802b031629ea012c06900ce002c008802480cf01a4223844b15fa0014033843118920b940348447089e2bd40b6807715ca015407e81fc80d300ac54880d100e2002c0088067031e11a42368005089e111c07b822f0c42183c1208a0513562e340348b7a81ef2e2407b8b6e81a301c40088067031e11a4236802b154a2b6422480f7156d01c603880d100e2019c0c7846d043101c60ea8067031e11b42348071005600140a582e7046e031c55280f703a5052e5b380f7029501c60ea8067031e11b4028802b02d201c45de81fb016f11145df4071805600143be8071046e0d4405b8ada83f703a40a541d580ce063c234802b15ad074e010801516b222a443a89ea831f00142184025800a113c2238abf155a009412188a28213078c0c7814080ef001455f8aad00ee0422076c14109fe14041fb80ec821300145568afb0486009408488a28373118c0dc84c0838f112456c41bf874209fa0cdc44715fd062e2238a8282db111c55f40f5801e081a079c4451635039e02884a4816f29ec1b6837515ba07e428681bd0a01019e01580671522111c54c406782da112c227844715060dcc011806706a62bfc02883b3041a0e6c27686cb0c42189c07980f50b622fec293855b01b2057c0078681044230bc073406786e6001416980b70c42003c00885b117f6019c561812d1565019e02883b3041a02bc27683f301b2057c11e80f100ce066c146818a82db00ac56f81c702da2b64222844904a22b7455b836d037d071e10683b3061218845fd8663015e147c2598ad8837f07846194197979e11145e6414b977a11245c040cf94c2111c53840c587662f0201bc44715f900ce226844f15b900ae13880cf000a10c40a5803d0502065c019800f0022002c0e3846b08d200ac5088aa7006e06fc0e880c504e5071e01e8005155600bc4eb4033838e11ac2348aeb041a094400e844506da2ae457482a503c2140c0198140838f00f40028ae305ca2be4128836d054a0c3c191820b147d065e57a846b15c9052e01e8005152e25f454940cf84e2001402a81970f1e033c0ea8431000a096423481c702962afa0e3c78f04ee07ea0a5c14b13b1065e13880050862015401e800515322a5c234806f153e074c2228205153a07840e181970022002c54582431395065e09f8141035a050c0fa81c511d2065c0e8810d151600c4090818f0b8e071c518427395ce2bac1aa8272832f2a7c54d835501ad062613f82ff02e6065c01b40cf8762002c00a8845019e183c313818884e309c413e8005050d0a262c880ae850f25f453e427d84fa09c2141c1d1006d09f65418a73000a31245448277841a074a139c3b3041a205a138c03d150109b600d804f0af907c65be844516f505360c380ae8293061c0268bee825711340f84077804a21340a6842b025601dc0a4426581e2036a131c3b10bf2042a06bc0d705e9096601e800513ae052c55e40cb86aa032a129c3af048f160463986150f31074e1d7805503a60db4152830f059e309c30884b30f9503de00280f683f70aec4ed41d588920aec4ec41d3875e0d3c36586210c1e12c416741ab80aa0b3a0bfc583032505661d78105809e12e206bc3af061e193205fc18302d201440ae40bb828222fc130826302b2094c0e184ff0a1a074a057c051070102961fb855e814703a45ea4065820a05fc5aa403f8a1a07e426f83df06c500f601e803f044a2aea01fc00500ca02bc05d80a3007a00fc008825505ca02940d5830f0892082c51a40bb80ca035c01e80ba814702bc03280d7007a00fc00880bb08da06ac236816900a2028c2248a35017e) (ReplayFast.packedGroup 6 0x1b40b1825880af024431d809e804f001417d8c1f031e015c16c82b502e20abc191832101fe009a02bc00500ae0b5c0304005886e00120bfc445168d05860bf80ae806b10cc01a40eb976a11145db40df975a11145d74083975211145d34039888a2952002c00501d62b140c88acf14f22a3c0ca8ac70072037c1878acd146e112455a81e1028205f4041843502c210cc03181ca832b00145478ac914f203ac56281930f1e067455a80fb08720aec0ca419d800a03ac5628a8f15921e3c0c88acf03c20dc20cac1cb154506460028177888a2b320bac4491599045e170826280730a8421782a505be00e416d408f854a067404740c1831a045c0604091808e024201fc435007d022e028808a80f3014403c412580aa08e2059c4350165011621e8044805f10e401740f5886a07e2053c50107ee13fa046c093011a03d409280a681eb03d40d7417380aa2b920b5c025034105860968aa2825306e422e4127867e0caa092c343052504161d88104822f078c0ed801c822b0be421e8c5f04d1022e073820d01150406050810080030acc000408f811a04a4047411380121f0a088ca8514fe0d5453c4103882a108c1bd405b813a016c18e811a81eb0cf41a2808c800310dc1518001054103c615182370541038e2c080ca818304240d6801c8017002c09688e28017002c4e7800f88922762003c007001e002c4e2400793a2001c50640b5862e082a030c2a50ff6018203ac4370192212c15a838507260f741fa8075004d02ce28681f907be137a001c2c10006212a054c315009e0a1204ac09516d605ac50d409582d2059c5114031823610f404d803104d1018660f8061095102460b3800d0439022e2ec85b501b10206075843080f308342ed407586760af4149400187ea0a4c19d800080e711b412a400180020702030c00103a5017e000809480bb00040f9405b80020d7202bc0010add00e600080e2806300040604027800202ca00ec0010061000e0b2810303ee0e72000c00300020992001c8f10832109c000837d0071000602b800100b20074495830b003a106421083b9004e0edc10288e50006000408b81150376223c00a8bef02fa09dc093401d91ca015c0018001084e106408b8421022a007402f83b9131e009c0298205036a078402d837b0376050402e889e80bf015c02c8000803b000402b801d00b311b4610401d80ae106421083b9076e009c1028003000223942138419022e045402c8995003a25540f0805b06f606ec0a0889d00bb05f400a8bee80b3009c10280030002239420c8117085604541d88059061e0c9c19581bb184e02d40be8021002a049444a4059804e00042138419022e044413c826700b202440c8805b0fee0dea02dc00103f61494610405991ca009c10280030762048c13c8267032a237400e812511a9015e137826702c1011617c846b093500e63f280008007000c0008113022e067c01c81a8800700040018045001a001c1198890808b000c00088b5001208cc4434003847605da000c00111da05cc2158421000606a41864003800600ee2358c4a80071084215800100763134183400191da0004007827e8003000402c827904de011402b88e511d203c4001817502f210fc172806080930dcc02440598002009446c842d082501260118c72808b02044584001800223a2001c05b022e044408980030dd2016434c4003822e0444089805f00ba1a22000c003000200e447a80f50c2a011408b811105d201244b883a1061e009c1028bef02fa01d404888ce8003000c47281170226000401c80731176022c03c88ae81170edc45d8273016901e606a88c48003000c10280270002160430a80610742045c089803900e622ec60682e7189a2302001c419084201e400182050772009a03cc117022600e403988e5002a008408a88bb113a25540e7893b02ce016c05480788007045c0898213007201cc088808b011a05f4187800305d2309c139c3b11179000e0be80030939084e472801b119d060e1da812282c3084c139407980f21a1a05ac117022216045f7861502fa0b3c187809080b7045c08881130e8e1b7402d869480c323b4030803a80f3044c08a86bf00b61b22030c27f001e011c13d88e5016a058413f8061016a015c137842104f2099c0ca818308d610ec3e4854702ea01e20c1c05704de09e40bc88db02d60bbc3cb416180362fba05ac17d00c209fc20c82670abe23fc0c3818311c223540a081e111be153c4268057022e044c137827902ea234c17881670f61018613f827b022e0444030842d001e011c20c827504de09e413381610bb20a1c2be827d0abe260c2228989016a07ea143c047001e23940118bee84ff045c089806d116109f647280210046254213dc20504e509de0c1892a84e7009c20c8421077509c600f857c80fb11a461f40798866128a03ac1170222044c03a86a300f21e5c02c870880f301e403e87708103045c08981a9010201b20bbc177111109a617c859c82ef001c458407f801205145ff407b8566252a03ac117022201d403d817700be1a5403f869c82ef045c08881130d1601fc344407b8222044c02e807b00b61b7203ac07500b605da03ac11702261a7c02f868e807301d401c812d887204b2132c44b120d0966170890482ef0444089870b00f21baa03ac8ff00ea09e41338191022e)))) (q (q (ReplayFast.packedGroup 6 0x92412385b70b0619ac06d8071015e02b428e817d05c214c409e81410eb6098c22d81bd0162137c0884053804a27bc5d0815b161501460258b608093006400680250646095c150836d072a02941be83f9012605f4075805303310066000800d804a003400c821b00922e645c78b0900de02745cb8115172901260068019004a086c037804903c205040be8ad100a20dcc029c39b0c422fec0574051804a01e45854049804a085407e81b700910066006801900de0144062810700a629ec02d809d83c205040be8079815e01e42ec854d0c4a06bc0fd405b80b603a402d811501a1014e00c8ade80a30034569801983360274083800d000a01bc00c844700b6014200cc0190012000c4e4401980a6031c2ec80190252078414441298896000c4f140e9800627da068c00313f102760068218812b08d4606405b800a002404e405180062762006c02502d6041c002805b01a204a400682fb183e063c1a8820900a22d145e4820d03a501461a8816102fd0036094805b020e025456c800d03b60144074400d942e003402380e981d2075a094c05b01a2001409482fb183e063c1a88209035605861d983090c4216c45fd80ad841a014407380ad01b104a608384470472089c0b0805102d203a40944239801a28520b0ca2b02c22c92113cb0502c22862068cadf000a089c0c780d10413078410480ec844f041c2238a2d02c22c9a0b5c16b1589074e028830902d2204a0ddc30918e2039a093c12717d1058600681608357074c0dd4195803215f2038c20d032a06ac0388a1e833b089c0ce8a1c844f011c02b8227002a27ba07cc0f916d108a6577844715a902f605e8ae8843b012c556405380a63014312857d04521b6210ac44b1625081e2238b2083c708545e941b788960872068c44b01a106565108bb702ce039a038c04700e1058601180568253112c57e4127888e075a046c4230a1e0afc094404b824e06dc5af804b020e06a4234808c824f11240838127006a2a82093c1b702c2041c553821300aa00940378195160e0ec40f140f1856630843f287f701e20fd409388ee836f00040834161839e012e0258aa88237005411c408d807a2dd2025c28f00960b14103806f020e0234012811b036e00040f08b65028205f40b041b7804a00045b1411b956604561068424811b00940008b0680970234083802500022c1c5238b651652061c1d9804a811b041c012808d00022d72046c08d014b0c8c150825703c2042409f80a5036d023612b836d064600940ea83f9011a04545b2408d864601d4013808c813b0054063404583462ac2014c11b013a00a4022832c822b2d8c08a8b2884730144118403180b600c208ac54f022908de0d18ace83570ebc2a78b850f2606aa0afcaed02de2b22064ca67088a29a2048c00d012101c60b3815e806b01c4064816509f200d2020c0c905760e140208164842f2dd410b8a2682a711345f14063989a018a020c153047e167c02040fd80aa01445494035806a03f2111c46b04a90406050808f05da0c3c080817d044501060438040846711145cf4231841a2fba116c00b1599087656780111561084e0e5882e83ef11145da411f861e1b6208cc169023d00a617c8028811b0014046405b887a016a010c1190041060e21c822c81a701340694127824e1fda01cc03914a503ee5888445162502fe1068182805700940ba4021889e03ec010800115a9008601581cf00de014c07d8a7f004207042bb8bfb017e03ec0fb8c4d007a2bb20fbc0fb15a902fe5d38c4d017e2e9207dc44f01f6071e00081c681f707dc01581cf00de0094562819301f6002412d89d083ef07dc0008a7a83ef009453c402b839e2b8422781cf03ee000401541f7839e00940fb4133889e071a048c0470afa171c048409f961e087c5894091812204cc04f420b938e01d451241f980ea27f2092c12502d213c20fbc449173d07be170880083db0ec40f740c783da0d4414b82e1018d076e0068a0e839700440e541cf800a0b920e0c011159106e603a8ba6836b083c00e418d83c204fc22d80fe810b1434076406f839e0214545818d00de070454981b500aa000c0dc8a93001200540ed83af04a22a420edcb49088e2d5a0e0c1cf03b506e60dc89e4836b2c0c2238b04823f171c2ec811f0c760492042ca93031a0704545806f0002078402a807d000602140dc81e1036902165a1808513c907ce0f08084836b015404281b483c7005412341cf8002063654780251529053e0c6814e8027004c02782468333073c59d406382a608fc03182bb070a10d442340a9875e02a20adc375002a31ca02fc15b03d2017c0cc41db84062d020e9c44508962d120e0c1c1153903f60a980fc839f111459c41c1888a2a620ddc44716a906ae2bd81aa80ff005c03f41b9888e279a0dac44716a506be1b68b7e835b071403641038a1a07840e480a7020601ac09441a9800a10c20cfc4ff0a4a090a0cec055044d06564f8802513a101ee03d82e106a20b3461d8c6e813708c40bc4045867e046a014c43d08d6011404d849f046200a20c8c005052505c60d98634809708340578c4500950456106811480cf0024033411587661b2a036c1690fae01b202bc04717fa015a02dc2f9022a026c14b8c5900b60d9208ec54509bd03fe14a823d052501b60b4811c80d70e541bd406180d6) (ReplayFast.packedGroup 6 0x6240178025117211241168bb517622ce45d68527041a0ecc33681a4801f009c0994007844a00ac00381d1004604c43d382c3036600c40bc809b00360984135810d02960792003c007005e04ca003c2250266007c0148007002e003a014c047186d001e2248007159a038c57d400d802e0032011c1570046007c0148025044900a60e8844115922b441d7812f151e058c10680e70376175c1a8866901321472011c15702660894011825f08922bfc1aa805501ae00bc005402382ea007e22781c680371e9c0b882c280332ed41298b9e802b0ebc5f3401388da2022006c44d00d1000e0068002800b0ebc03d880c80070874028800300260322001c003002a004c1034003806a00540098005000600440144015802629fc011801500260014001801b003e004400c806e803f004400f8bd28047004c0028003002201040098005000600d458e8c4d004500d60018013000a00440378c4d0095008e0b78b1e803302fc06a8be0802b004c1264005802600145338015088e296200ac0050026000c0d4846b007a2992002c013002a081c00a801300062c5c002803d086211ac58f40158026000c0088023006a013400d844717c22d3c05c820d0032059c00a8122806b11b404040238036004c0018011039e0934026802317862f1c0c382311681008e00d8011007a007c01d8bda803f01342be85d90292081400f81e1027e070c0a18096803f2f8c0a68b50802b06fc5144013804a000e00181a10025000e00980150006011200ac0150026007c08780230053111c5e98be1164202fc0374023989a043c103804b00dd007e00a8013021e00c4009801500b2013410182070033007c05a8bdb030a2f8200ac05100260a6400a844b019e01dc0f6806e802b004c14c8019019e0a6421b82e5004610dc1728299009a09c42ec8447002a049c0b480e716a9008e23585c10051006622580138026006456280090006274a00cc001002600d40e540138026008c02880188047004c00080510071004e0098023178611140288bc4804701440118013006e065c0248bcb177a013c1d7824f163101260118013006e065c05b80a901e500de0098037004607840b2803b009227dc0448bc8809300ec02980491725014e01d81e1086e0214046818d01d900de0ec801380a200dc0788083004600dc01a80f100a608cc0fb83af088a004c4f9405397662e845db815913e900de0008051006e020a028c1e1017500de000803701f62b3c00d804d088a015c12581bf143d00de00080fb02ee014c5d94023839e008c01b8b8f172a2e4458483150036079c037403780c6313402680371616277458781f3013d00de01b826d0232016c5d64023800601f4000802300832f0c5dc805b162d008e0208b15004601ba020c05100b601045e4405b81aa01ba029c0d3175d01465de80d31775012e00d804d0afa012c5e9811917b5012e06980d517a101260698b08808b002407b4041809a0464089826d13bd00de02689ef173e2e74089818702d21f1a011c9df020a2c6200cca5d088a298200ac44b009500360068c4d001a00540398019004604240208049035208bc0f081c1006e050409f81c302fa050c0e281f501ca048400e85c7045601145e88ba502da085c3f180cc808b00f40928b9a80830064020802515950106006801500e60064011821d00820014218805503c200dc0a0813f038605f40a181ac8083009456340238032003400a80730082008c022815f17a1011601180410032003400a807303c605bc10f8ba880830064020802501bd01060128019046e003400a80730179008e0f8800d002a01cc0228b708033000400ac00d189a005456a801501f2006402081c101fa0144011857d03fe04640fe8b9a80a32c7458f8b21161a0c4432c4041802a03e400c80fd000a000c0f580510afa112c029804117b9014e0b481190145014600489d480330014172800c802b0034626801500a200940028add020600645624051802a001400682e5088a2ef40d18bc88083040c00c4015802a3134006403783c2050409f820f033e08040604015801a001417280fd029e0094083844b002a00dc08481e1027e05040a1805102fa07140368acb00330784002808d031a03fc0e480a700d5005600282e500de0094081804b003205a400282e501fa000c029817d02ba17646028625002a01044ff4053800a0b940a08803027a07740de801d15d2151408e84e308b60d4408b819080a304ec0a881b50385012e2238be48083001408583b103dd0066223844b176500560048194801b0064025800d0092070402880fd00de014c02d805d03d204240f0855f028204fc27f817d046202bc22d80150bb201041508c05023e27ea02ec24d15e1016e0068a7e80a7003457940518096003400c80490382088c19182570542023c0c580a503aa10441f883f905b2024c186817d0142014401e8bdf163e2d3408d8a0080a32eac58689f102362cda025c001003101260258b76803308a4006c019001a0094024806f029e014402981e9021206a40f0855f08de050409f84ff0a0608041b68397003a116c02082a10f1e084c187805d010e2e8c585819d060a051a029c025001a0064024806f043603ac02880fd00a6016c0c981010b0601c202dc025173e2e8408a8b0a80a708340128051000a084c029878f0326)) (q (ReplayFast.packedGroup 4 0x2ed2008cbef038a172c10287ed0271003612d806e801711240098133001a002c1118af502d206c4033400b801a04cc0098011044a002400b8449089a00840058bd900362fa2005c173048a0a040048017004201fc2c081c5019600fc005801517ad0046009800d0012005c0998449002200045cf8055003100460008ba6801b04cc224800d06460e144ec400d8266003401280108037015412940118892004403a8b9f04b62ce2008c449000227ca006c1330892004c008801b001a280a00dc1b914050046224800f145100360088021000e01bc07e803d15c200345f08bdf1646069c0b1805f02a5003605083b5041a003200cc02108920062009c0070439003e0238091026a04dc0b38638801b018406e80d9011616cc0b186110129002e055844902f5001e005800708d22022005c00b0026001a005c007044a00740e8801b0442002c007800d01fa04c42bb860f089a112412e806518ae09045f2400f800e006c00f400b800e00740e882210036002c007401f800200ca00ec12b044a10e4015808d01fe0acc099401b83a2052c07a80b30036151432b852301de0734061801d02aa0b0a00dc21103be070a007c0330002315a003c023001e11040e88007050604bc0168043044a1104012818308b6063c62b400f804604cc1128007001e) (q (ReplayFast.packedGroup 2 0x140034001801200940028001156900260028abb000704b40014007957e111c55b40058016004c0028009028a005c070804d0302044c008807e800b089401281330026089422480210532003c0028007001a009c566400d83f22e7a003c20b143d00162248015000e0b1402a8005001a27ca00aca0900ea) (ReplayFast.packedGroup 0 0x30002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20923 : (runProg 6 (evenMask 217) (s20923,get4 s20923 0) p20923).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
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
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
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
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6101 := (m.poolC false [6, 9] [15] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6103 := (m.poolC false [6, 9] [63] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6201 := (m.poolC false [9, 36] [15] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 36] [63] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [15] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h9 h10 h21 h50 h51 h57 h67 h73 h74 h85 h89 h116 h119 h121
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u73 (R u65 Z21 65) 73)
  have u69 := (R u73 (R u65 Z28 65) 73)
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u75 := (R u89 (R u73 (R u65 Z446 65) 73) 89)
  have u77 := (R u89 (R u73 (R u65 Z449 65) 73) 89)
  have u105 := (R u89 (R u73 (R u65 Z452 65) 73) 89)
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
  have good : Claims4 f s20923 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z5684,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u96 Z1457 96),(R Z6864 u105 105),(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R u48 Z2457 48),Z3637⟩,⟨⟨Z322,Z5943,Z322,Z322⟩,⟨Z1712,(R (R (R Z7183 u10 10) u74 74) u75 75),Z1712,Z1712⟩,Z2764,Z3882⟩,⟨⟨(R (R Z773 u75 75) u77 77),(R (R (R Z6220 u10 10) u74 74) u119 119),(R (R Z773 u75 75) u77 77),(R (R Z773 u75 75) u77 77)⟩,⟨Z1966,(R (R Z7292 u10 10) u74 74),Z1966,Z1966⟩,(R (R Z3049 u115 115) u121 121),Z5097⟩,⟨⟨(R u21 Z1160 21),Z6584,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R Z2240 u75 75),Z7597,(R Z2240 u75 75),(R Z2240 u75 75)⟩,Z3327,Z5293⟩⟩,⟨⟨⟨(R u1 Z102 1),Z5748,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u32 Z1533 32),Z6999,(R u32 Z1533 32),(R u32 Z1533 32)⟩,(R u112 Z2480 112),Z3701⟩,⟨⟨Z380,Z6012,Z380,Z380⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R Z7202 u10 10) u74 74),(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,Z2784,Z4812⟩,⟨⟨(R (R Z907 u17 17) u50 50),(R Z6300 u77 77),(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨Z2014,(R (R (R Z7379 u75 75) u105 105) u119 119),Z2014,Z2014⟩,Z3133,Z5143⟩,⟨⟨(R u32 Z1215 32),(R (R Z6638 u105 105) u119 119),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2295,Z7746,Z2295,Z2295⟩,Z3399,Z5453⟩⟩,⟨⟨⟨(R Z192 u67 67),Z5813,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R u32 Z1582 32),(R (R (R Z7049 u10 10) u74 74) u119 119),(R u32 Z1582 32),(R u32 Z1582 32)⟩,(R u113 Z2557 113),Z3817⟩,⟨⟨(R Z616 u75 75),Z6082,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨(R u116 Z1860 116),(R (R Z7224 u10 10) u74 74),(R u116 Z1860 116),(R u116 Z1860 116)⟩,(R Z2890 u119 119),Z4910⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z6384,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨(R u112 Z2067 112),(R (R Z7454 u77 77) u105 105),(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3184,Z5197⟩,⟨⟨(R u89 (R u73 Z1292 73) 89),Z6710,(R u89 (R u73 Z1292 73) 89),(R u89 (R u73 Z1292 73) 89)⟩,⟨(R (R Z2347 u77 77) u105 105),Z7775,(R (R Z2347 u77 77) u105 105),(R (R Z2347 u77 77) u105 105)⟩,Z3467,Z5504⟩⟩,⟨⟨⟨Z270,Z5852,Z270,Z270⟩,⟨(R u96 Z1643 96),Z7143,(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R u116 (R Z2677 u115 115) 116),Z3864⟩,⟨⟨Z680,Z6166,Z680,Z680⟩,⟨Z1924,(R (R (R Z7265 u10 10) u74 74) u105 105),Z1924,Z1924⟩,(R Z2996 u121 121),Z5060⟩,⟨⟨(R (R u21 (R Z1068 u17 17) 21) u53 53),Z6440,(R (R u21 (R Z1068 u17 17) 21) u53 53),(R (R u21 (R Z1068 u17 17) 21) u53 53)⟩,⟨(R Z2183 u105 105),(R Z7527 u119 119),(R Z2183 u105 105),(R Z2183 u105 105)⟩,(R Z3262 u119 119),Z5261⟩,⟨⟨(R u89 Z1401 89),(R (R Z6772 u75 75) u105 105),(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨(R u112 Z2387 112),(R (R Z7829 u105 105) u119 119),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3533,Z5581⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z5704,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1476,(R Z6880 u119 119),Z1476,Z1476⟩,(R u48 Z2466 48),Z3656⟩,⟨⟨Z346,(R (R Z5962 u10 10) u74 74),Z346,Z346⟩,⟨(R (R Z1736 u33 33) u50 50),(R (R (R Z7187 u10 10) u74 74) u75 75),(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,Z2771,Z4751⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R (R Z6228 u10 10) u74 74),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1972,(R Z7353 u75 75),Z1972,Z1972⟩,(R Z3077 u52 52),Z5106⟩,⟨⟨Z1167,Z6594,Z1167,Z1167⟩,⟨(R u48 Z2254 48),(R Z7608 u119 119),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3335,Z5305⟩⟩,⟨⟨⟨Z152,Z5792,Z152,Z152⟩,⟨(R u96 Z1556 96),(R (R Z7018 u105 105) u119 119),(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R u112 Z2484 112),Z3708⟩,⟨⟨Z517,Z6020,Z517,Z517⟩,⟨Z1822,(R (R (R Z7208 u10 10) u74 74) u105 105),Z1822,Z1822⟩,(R u51 Z2794 51),Z4854⟩,⟨⟨Z927,(R (R Z6324 u77 77) u105 105),Z927,Z927⟩,⟨Z2025,(R Z7401 u77 77),Z2025,Z2025⟩,(R Z3153 u121 121),Z5147⟩,⟨⟨(R u32 Z1221 32),(R Z6652 u105 105),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2309,(R Z7752 u105 105),Z2309,Z2309⟩,Z3436,Z5476⟩⟩,⟨⟨⟨(R u1 Z201 1),Z5819,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u96 Z1602 96),Z7086,(R u96 Z1602 96),(R u96 Z1602 96)⟩,(R u51 (R u49 Z2588 49) 51),Z3828⟩,⟨⟨Z626,Z6098,Z626,Z626⟩,⟨(R (R Z1892 u33 33) u53 53),(R (R (R Z7250 u10 10) u74 74) u105 105),(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,Z2962,Z4957⟩,⟨⟨(R Z1015 u52 52),Z6398,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R (R Z2105 u9 9) u33 33),(R Z7460 u77 77),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,Z3208,Z5217⟩,⟨⟨(R (R Z1330 u10 10) u25 25),(R (R (R Z6748 u10 10) u74 74) u75 75),(R (R Z1330 u10 10) u25 25),(R (R Z1330 u10 10) u25 25)⟩,⟨(R u48 Z2352 48),(R Z7787 u119 119),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3496,Z5537⟩⟩,⟨⟨⟨Z293,Z5860,Z293,Z293⟩,⟨(R u96 Z1647 96),(R Z7156 u105 105),(R u96 Z1647 96),(R u96 Z1647 96)⟩,(R u113 Z2712 113),Z3870⟩,⟨⟨Z717,(R (R (R Z6174 u10 10) u74 74) u77 77),Z717,Z717⟩,⟨Z1931,(R (R Z7270 u10 10) u74 74),Z1931,Z1931⟩,(R u51 Z3004 51),Z5064⟩,⟨⟨(R u21 Z1102 21),Z6538,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R (R Z2187 u74 74) u105 105),(R Z7532 u105 105),(R (R Z2187 u74 74) u105 105),(R (R Z2187 u74 74) u105 105)⟩,(R u48 (R u32 Z3283 32) 48),Z5265⟩,⟨⟨(R u32 Z1424 32),(R Z6799 u105 105),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u48 Z2404 48),(R Z7851 u119 119),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3572,Z5585⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z5720,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u89 Z1505 89),(R (R Z6909 u10 10) u74 74),(R u89 Z1505 89),(R u89 Z1505 89)⟩,(R u112 Z2472 112),Z3666⟩,⟨⟨(R Z351 u67 67),Z5974,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨Z1755,(R (R (R Z7193 u10 10) u74 74) u77 77),Z1755,Z1755⟩,Z2776,Z4763⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R Z6254 u75 75),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1989,(R (R Z7358 u75 75) u119 119),Z1989,Z1989⟩,Z3101,Z5122⟩,⟨⟨(R (R Z1196 u85 85) u119 119),(R Z6604 u105 105),(R (R Z1196 u85 85) u119 119),(R (R Z1196 u85 85) u119 119)⟩,⟨(R u48 Z2261 48),(R Z7734 u105 105),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3375,Z5312⟩⟩,⟨⟨⟨Z164,Z5803,Z164,Z164⟩,⟨(R u96 Z1560 96),(R (R (R Z7038 u10 10) u74 74) u77 77),(R u96 Z1560 96),(R u96 Z1560 96)⟩,(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115) u121 121),Z3759⟩,⟨⟨Z530,(R (R Z6034 u10 10) u74 74),Z530,Z530⟩,⟨Z1846,(R (R Z7213 u10 10) u74 74),Z1846,Z1846⟩,(R u51 Z2804 51),Z4878⟩,⟨⟨Z936,(R Z6348 u77 77),Z936,Z936⟩,⟨(R u48 Z2044 48),(R (R Z7419 u77 77) u119 119),(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z3158,Z5173⟩,⟨⟨(R u96 Z1236 96),Z6684,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2313,(R Z7763 u119 119),Z2313,Z2313⟩,Z3445,Z5480⟩⟩,⟨⟨⟨(R u21 (R u1 Z211 1) 21),Z5832,(R u21 (R u1 Z211 1) 21),(R u21 (R u1 Z211 1) 21)⟩,⟨(R u96 Z1606 96),(R Z7103 u119 119),(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R u116 Z2668 116),Z3832⟩,⟨⟨Z633,(R (R Z6103 u10 10) u74 74),Z633,Z633⟩,⟨Z1899,(R (R Z7256 u10 10) u74 74),Z1899,Z1899⟩,Z2984,Z5028⟩,⟨⟨(R u116 Z1024 116),Z6414,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨Z2136,(R (R Z7472 u77 77) u105 105),Z2136,Z2136⟩,Z3225,Z5230⟩,⟨⟨(R u89 Z1342 89),(R (R Z6754 u10 10) u74 74),(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨(R u48 Z2363 48),(R Z7798 u105 105),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3514,Z5557⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z5869,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R u96 Z1651 96),(R Z7168 u119 119),(R u96 Z1651 96),(R u96 Z1651 96)⟩,Z2734,Z3874⟩,⟨⟨Z735,(R (R Z6198 u10 10) u74 74),Z735,Z735⟩,⟨Z1946,(R (R (R Z7276 u10 10) u74 74) u105 105),Z1946,Z1946⟩,(R u51 Z3016 51),Z5068⟩,⟨⟨Z1138,(R Z6554 u119 119),Z1138,Z1138⟩,⟨Z2203,Z7544,Z2203,Z2203⟩,(R u112 (R u96 Z3309 96) 112),Z5277⟩,⟨⟨(R u32 Z1431 32),(R Z6841 u105 105),(R u32 Z1431 32),(R u32 Z1431 32)⟩,(R u112 Z2428 112),Z3616,Z5621⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z5743,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u32 Z1522 32),(R (R Z6942 u77 77) u119 119),(R u32 Z1522 32),(R u32 Z1522 32)⟩,(R u112 Z2476 112),Z3675⟩,⟨⟨Z366,Z5992,Z366,Z366⟩,⟨Z1765,(R (R (R (R Z7198 u10 10) u74 74) u77 77) u119 119),Z1765,Z1765⟩,Z2780,Z4775⟩,⟨⟨Z883,(R Z6282 u75 75),Z883,Z883⟩,⟨Z1997,(R (R Z7366 u75 75) u119 119),Z1997,Z1997⟩,Z3115,Z5138⟩,⟨⟨(R (R Z1200 u85 85) u119 119),Z6620,(R (R Z1200 u85 85) u119 119),(R (R Z1200 u85 85) u119 119)⟩,⟨(R u112 Z2275 112),Z7740,(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3393,Z5423⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z5809,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R u32 Z1576 32),(R (R Z7044 u10 10) u74 74),(R u32 Z1576 32),(R u32 Z1576 32)⟩,(R u116 (R u113 Z2552 113) 116),Z3763⟩,⟨⟨(R Z588 u10 10),Z6052,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨Z1853,(R (R Z7219 u10 10) u74 74),Z1853,Z1853⟩,Z2843,Z4902⟩,⟨⟨(R Z957 u17 17),Z6368,(R Z957 u17 17),(R Z957 u17 17)⟩,⟨(R u48 Z2050 48),(R (R Z7449 u77 77) u119 119),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3179,Z5185⟩,⟨⟨(R u96 Z1245 96),(R Z6696 u119 119),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R (R Z2343 u77 77) u105 105),(R Z7769 u105 105),(R (R Z2343 u77 77) u105 105),(R (R Z2343 u77 77) u105 105)⟩,Z3452,Z5499⟩⟩,⟨⟨⟨Z261,Z5845,Z261,Z261⟩,⟨(R u32 Z1633 32),(R Z7138 u105 105),(R u32 Z1633 32),(R u32 Z1633 32)⟩,(R u116 Z2673 116),Z3860⟩,⟨⟨(R Z643 u9 9),(R Z6142 u105 105),(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R (R Z1919 u69 69) u97 97),(R (R (R Z7261 u10 10) u74 74) u119 119),(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,Z2990,Z5056⟩,⟨⟨Z1036,(R Z6422 u105 105),Z1036,Z1036⟩,⟨(R Z2159 u10 10),Z7492,(R Z2159 u10 10),(R Z2159 u10 10)⟩,Z3235,Z5253⟩,⟨⟨(R u89 Z1390 89),(R (R (R Z6760 u10 10) u74 74) u119 119),(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨(R u112 Z2377 112),(R Z7813 u119 119),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3524,Z5564⟩⟩,⟨⟨⟨Z308,Z5875,Z308,Z308⟩,⟨(R u96 Z1655 96),(R (R (R Z7178 u10 10) u74 74) u75 75),(R u96 Z1655 96),(R u96 Z1655 96)⟩,Z2754,Z3878⟩,⟨⟨Z739,(R (R (R Z6206 u10 10) u74 74) u105 105),Z739,Z739⟩,⟨Z1956,(R (R Z7286 u10 10) u74 74),Z1956,Z1956⟩,Z3035,Z5072⟩,⟨⟨(R Z1145 u85 85),Z6566,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z2232,(R Z7551 u105 105),Z2232,Z2232⟩,Z3322,Z5284⟩,⟨⟨(R u96 Z1446 96),Z6854,(R u96 Z1446 96),(R u96 Z1446 96)⟩,(R u112 Z2434 112),Z3620,Z5658⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z5686,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u96 Z1458 96),(R (R Z6865 u105 105) u119 119),(R u96 Z1458 96),(R u96 Z1458 96)⟩,(R u48 Z2458 48),Z3639⟩,⟨⟨Z326,Z5946,Z326,Z326⟩,⟨(R (R Z1733 u33 33) u50 50),(R (R (R (R Z7184 u10 10) u74 74) u75 75) u119 119),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,Z2768,Z3885⟩,⟨⟨(R Z774 u77 77),(R (R Z6222 u10 10) u74 74),(R Z774 u77 77),(R Z774 u77 77)⟩,⟨Z1969,(R (R Z7298 u75 75) u77 77),Z1969,Z1969⟩,(R (R Z3051 u115 115) u121 121),Z5100⟩,⟨⟨(R u21 Z1161 21),(R Z6586 u119 119),(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R (R Z2241 u75 75) u105 105),(R Z7601 u119 119),(R (R Z2241 u75 75) u105 105),(R (R Z2241 u75 75) u105 105)⟩,Z3328,Z5298⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5749,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u32 Z1534 32),Z7004,(R u32 Z1534 32),(R u32 Z1534 32)⟩,(R u112 Z2481 112),Z3703⟩,⟨⟨Z391,(R Z6014 u119 119),Z391,Z391⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R Z7205 u10 10) u74 74),(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,Z2785,Z4817⟩,⟨⟨(R (R Z908 u17 17) u50 50),(R Z6314 u77 77),(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨Z2016,(R (R Z7382 u75 75) u105 105),Z2016,Z2016⟩,Z3140,Z5144⟩,⟨⟨(R u32 Z1216 32),(R (R Z6640 u105 105) u119 119),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2303,Z7747,Z2303,Z2303⟩,Z3424,Z5455⟩⟩,⟨⟨⟨(R u1 Z195 1),Z5814,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u96 Z1599 96),(R (R Z7050 u10 10) u74 74),(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R u113 Z2558 113),Z3823⟩,⟨⟨(R Z617 u74 74),Z6084,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨Z1866,(R (R Z7226 u10 10) u74 74),Z1866,Z1866⟩,Z2946,Z4916⟩,⟨⟨Z989,(R Z6388 u119 119),Z989,Z989⟩,⟨(R u112 Z2071 112),(R Z7456 u77 77),(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3189,Z5203⟩,⟨⟨(R (R u89 (R Z1302 u81 81) 89) u121 121),Z6712,(R (R u89 (R Z1302 u81 81) 89) u121 121),(R (R u89 (R Z1302 u81 81) 89) u121 121)⟩,⟨(R u48 Z2349 48),(R (R Z7778 u105 105) u119 119),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3488,Z5505⟩⟩,⟨⟨⟨Z272,Z5857,Z272,Z272⟩,⟨(R u96 Z1644 96),Z7150,(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R u116 (R Z2678 u115 115) 116),Z3866⟩,⟨⟨(R Z694 u10 10),Z6168,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨Z1925,(R (R Z7267 u10 10) u74 74),Z1925,Z1925⟩,(R Z2997 u121 121),Z5061⟩,⟨⟨Z1095,Z6444,Z1095,Z1095⟩,⟨(R (R Z2184 u74 74) u105 105),Z7529,(R (R Z2184 u74 74) u105 105),(R (R Z2184 u74 74) u105 105)⟩,Z3264,Z5262⟩,⟨⟨Z1404,(R Z6777 u75 75),Z1404,Z1404⟩,⟨(R u112 Z2388 112),(R Z7832 u105 105),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3540,Z5582⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z5706,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u21 Z1480 21),(R (R Z6884 u10 10) u74 74),(R u21 Z1480 21),(R u21 Z1480 21)⟩,(R u48 Z2467 48),Z3658⟩,⟨⟨(R (R Z347 u67 67) u69 69),(R (R Z5964 u10 10) u74 74),(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R (R Z1737 u33 33) u50 50),(R (R (R Z7188 u10 10) u74 74) u77 77),(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,Z2773,Z4754⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R (R Z6230 u10 10) u74 74),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1974,(R Z7354 u75 75),Z1974,Z1974⟩,(R Z3078 u52 52),Z5107⟩,⟨⟨Z1173,Z6596,Z1173,Z1173⟩,⟨(R u48 Z2255 48),(R (R Z7614 u105 105) u119 119),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3337,Z5306⟩⟩,⟨⟨⟨Z158,Z5793,Z158,Z158⟩,⟨(R u96 Z1557 96),(R Z7027 u119 119),(R u96 Z1557 96),(R u96 Z1557 96)⟩,(R u112 Z2485 112),Z3715⟩,⟨⟨Z518,Z6022,Z518,Z518⟩,⟨(R Z1843 u52 52),(R (R Z7210 u10 10) u74 74),(R Z1843 u52 52),(R Z1843 u52 52)⟩,Z2795,Z4863⟩,⟨⟨(R (R Z932 u66 66) u81 81),(R (R Z6334 u77 77) u119 119),(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨(R Z2027 u119 119),(R Z7403 u77 77),(R Z2027 u119 119),(R Z2027 u119 119)⟩,(R Z3154 u121 121),Z5152⟩,⟨⟨(R u96 Z1229 96),(R Z6674 u119 119),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2310,(R Z7753 u105 105),Z2310,Z2310⟩,Z3437,Z5477⟩⟩,⟨⟨⟨(R u1 Z205 1),Z5825,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u96 Z1603 96),(R Z7091 u119 119),(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R u51 (R u49 Z2589 49) 51),Z3829⟩,⟨⟨Z627,Z6100,Z627,Z627⟩,⟨(R (R Z1894 u33 33) u53 53),(R (R Z7252 u10 10) u74 74),(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,Z2965,Z5001⟩,⟨⟨Z1018,Z6400,Z1018,Z1018⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z7463 u77 77),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,Z3210,Z5224⟩,⟨⟨(R Z1333 u10 10),(R (R (R Z6749 u10 10) u74 74) u77 77),(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R u48 Z2360 48),(R Z7792 u119 119),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3505,Z5540⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z5862,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R u96 Z1648 96),(R Z7163 u119 119),(R u96 Z1648 96),(R u96 Z1648 96)⟩,(R u113 Z2713 113),Z3871⟩,⟨⟨(R (R Z720 u74 74) u77 77),(R (R (R Z6176 u10 10) u74 74) u77 77),(R (R Z720 u74 74) u77 77),(R (R Z720 u74 74) u77 77)⟩,⟨Z1932,(R (R Z7271 u10 10) u74 74),Z1932,Z1932⟩,Z3005,Z5065⟩,⟨⟨(R u21 Z1105 21),Z6540,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R Z2188 u74 74),Z7534,(R Z2188 u74 74),(R Z2188 u74 74)⟩,(R u48 (R u32 Z3284 32) 48),Z5266⟩,⟨⟨(R u32 Z1425 32),Z6809,(R u32 Z1425 32),(R u32 Z1425 32)⟩,(R u48 Z2405 48),Z3613,Z5586⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z5724,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R Z1516 u77 77) u85 85),(R (R (R Z6910 u10 10) u74 74) u105 105),(R (R Z1516 u77 77) u85 85),(R (R Z1516 u77 77) u85 85)⟩,(R u112 Z2473 112),Z3668⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z5976,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R (R Z1761 u66 66) u97 97),(R (R (R Z7194 u10 10) u74 74) u77 77),(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,Z2777,Z4767⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R (R Z6266 u75 75) u105 105),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1990,(R Z7360 u75 75),Z1990,Z1990⟩,Z3105,Z5127⟩,⟨⟨(R (R Z1197 u85 85) u119 119),Z6612,(R (R Z1197 u85 85) u119 119),(R (R Z1197 u85 85) u119 119)⟩,⟨(R u112 Z2269 112),Z7736,(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3380,Z5362⟩⟩,⟨⟨⟨Z165,Z5804,Z165,Z165⟩,⟨(R u32 Z1573 32),(R (R Z7039 u10 10) u74 74),(R u32 Z1573 32),(R u32 Z1573 32)⟩,(R u116 (R u113 Z2549 113) 116),Z3760⟩,⟨⟨(R Z538 u9 9),(R Z6044 u77 77),(R Z538 u9 9),(R Z538 u9 9)⟩,⟨(R u116 Z1847 116),(R (R Z7214 u10 10) u74 74),(R u116 Z1847 116),(R u116 Z1847 116)⟩,(R u51 Z2805 51),Z4898⟩,⟨⟨(R u51 Z943 51),Z6352,(R u51 Z943 51),(R u51 Z943 51)⟩,⟨(R u48 Z2045 48),(R Z7421 u77 77),(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z3163,Z5178⟩,⟨⟨(R u96 Z1238 96),Z6686,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2314,(R Z7764 u119 119),Z2314,Z2314⟩,Z3446,Z5484⟩⟩,⟨⟨⟨(R u1 Z212 1),Z5833,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u96 Z1607 96),(R Z7133 u119 119),(R u96 Z1607 96),(R u96 Z1607 96)⟩,(R u116 Z2670 116),Z3848⟩,⟨⟨Z634,Z6114,Z634,Z634⟩,⟨Z1900,(R (R Z7257 u10 10) u74 74),Z1900,Z1900⟩,Z2985,Z5051⟩,⟨⟨(R u116 Z1025 116),Z6416,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z2141,(R (R Z7479 u77 77) u119 119),Z2141,Z2141⟩,Z3226,Z5236⟩,⟨⟨(R Z1359 u74 74),(R (R Z6755 u10 10) u74 74),(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R u48 Z2364 48),(R (R Z7799 u105 105) u119 119),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3517,Z5558⟩⟩,⟨⟨⟨(R Z299 u66 66),Z5870,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u96 Z1652 96),(R (R (R (R Z7173 u10 10) u74 74) u75 75) u77 77),(R u96 Z1652 96),(R u96 Z1652 96)⟩,Z2748,Z3875⟩,⟨⟨Z736,(R (R Z6201 u10 10) u74 74),Z736,Z736⟩,⟨Z1948,(R (R (R Z7277 u10 10) u74 74) u105 105),Z1948,Z1948⟩,Z3018,Z5069⟩,⟨⟨Z1140,(R Z6556 u119 119),Z1140,Z1140⟩,⟨Z2204,Z7545,Z2204,Z2204⟩,(R u112 (R u96 Z3310 96) 112),Z5280⟩,⟨⟨(R u32 Z1432 32),(R Z6844 u119 119),(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R u112 Z2429 112),Z3617,Z5624⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z5744,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u32 Z1523 32),Z6950,(R u32 Z1523 32),(R u32 Z1523 32)⟩,(R u112 Z2477 112),Z3677⟩,⟨⟨Z377,Z5996,Z377,Z377⟩,⟨(R u51 Z1773 51),(R (R (R Z7199 u10 10) u74 74) u77 77),(R u51 Z1773 51),(R u51 Z1773 51)⟩,Z2781,Z4779⟩,⟨⟨(R Z904 u17 17),(R Z6288 u75 75),(R Z904 u17 17),(R Z904 u17 17)⟩,⟨Z2004,(R Z7368 u75 75),Z2004,Z2004⟩,Z3121,Z5139⟩,⟨⟨(R u32 Z1203 32),Z6624,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u112 Z2279 112),(R Z7741 u105 105),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3394,Z5427⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z5810,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨(R u32 Z1578 32),(R (R Z7045 u10 10) u74 74),(R u32 Z1578 32),(R u32 Z1578 32)⟩,(R u113 Z2553 113),Z3764⟩,⟨⟨Z590,Z6070,Z590,Z590⟩,⟨(R u116 Z1854 116),(R (R (R Z7220 u10 10) u74 74) u105 105),(R u116 Z1854 116),(R u116 Z1854 116)⟩,Z2864,Z4903⟩,⟨⟨Z967,Z6370,Z967,Z967⟩,⟨(R u112 Z2058 112),(R Z7451 u77 77),(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3180,Z5186⟩,⟨⟨(R u89 Z1281 89),(R Z6698 u119 119),(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R (R Z2344 u77 77) u105 105),Z7771,(R (R Z2344 u77 77) u105 105),(R (R Z2344 u77 77) u105 105)⟩,Z3454,Z5501⟩⟩,⟨⟨⟨Z262,Z5846,Z262,Z262⟩,⟨(R u32 Z1636 32),Z7140,(R u32 Z1636 32),(R u32 Z1636 32)⟩,(R u116 Z2674 116),Z3861⟩,⟨⟨(R Z644 u9 9),Z6150,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R (R Z1920 u69 69) u97 97),(R (R Z7262 u10 10) u74 74),(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,Z2991,Z5057⟩,⟨⟨(R (R u21 (R Z1064 u17 17) 21) u53 53),(R Z6424 u105 105),(R (R u21 (R Z1064 u17 17) 21) u53 53),(R (R u21 (R Z1064 u17 17) 21) u53 53)⟩,⟨(R Z2162 u10 10),(R Z7494 u105 105),(R Z2162 u10 10),(R Z2162 u10 10)⟩,Z3236,Z5257⟩,⟨⟨Z1395,(R (R Z6763 u10 10) u74 74),Z1395,Z1395⟩,⟨(R u112 Z2378 112),(R (R Z7823 u105 105) u119 119),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3525,Z5565⟩⟩,⟨⟨⟨Z309,Z5879,Z309,Z309⟩,⟨(R u96 Z1656 96),(R (R (R Z7179 u10 10) u74 74) u75 75),(R u96 Z1656 96),(R u96 Z1656 96)⟩,(R (R Z2757 u50 50) u53 53),Z3879⟩,⟨⟨Z740,(R (R (R Z6208 u10 10) u74 74) u105 105),Z740,Z740⟩,⟨Z1957,(R (R (R Z7287 u10 10) u74 74) u119 119),Z1957,Z1957⟩,Z3044,Z5077⟩,⟨⟨Z1147,Z6568,Z1147,Z1147⟩,⟨(R (R Z2237 u75 75) u105 105),(R Z7557 u119 119),(R (R Z2237 u75 75) u105 105),(R (R Z2237 u75 75) u105 105)⟩,Z3323,Z5287⟩,⟨⟨(R u96 Z1450 96),(R Z6856 u105 105),(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R u112 Z2435 112),Z3632,Z5671⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),Z5692,(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨Z1466,(R Z6874 u119 119),Z1466,Z1466⟩,(R u48 Z2461 48),Z3641⟩,⟨⟨Z335,Z5951,Z335,Z335⟩,⟨(R Z1734 u33 33),(R (R (R Z7185 u10 10) u74 74) u75 75),(R Z1734 u33 33),(R Z1734 u33 33)⟩,Z2769,Z3886⟩,⟨⟨(R Z775 u75 75),(R (R Z6224 u10 10) u74 74),(R Z775 u75 75),(R Z775 u75 75)⟩,⟨Z1970,(R (R (R Z7303 u75 75) u77 77) u119 119),Z1970,Z1970⟩,Z3052,Z5101⟩,⟨⟨(R u21 Z1163 21),(R Z6588 u119 119),(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R u48 Z2248 48),Z7602,(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3331,Z5303⟩⟩,⟨⟨⟨Z141,Z5760,Z141,Z141⟩,⟨(R u32 Z1535 32),(R Z7005 u119 119),(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R u112 Z2482 112),Z3704⟩,⟨⟨Z404,(R Z6016 u119 119),Z404,Z404⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R Z7206 u10 10) u74 74),(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,Z2786,Z4821⟩,⟨⟨Z920,(R Z6320 u77 77),Z920,Z920⟩,⟨Z2021,(R (R Z7388 u75 75) u119 119),Z2021,Z2021⟩,Z3146,Z5145⟩,⟨⟨(R u32 Z1218 32),(R Z6644 u105 105),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2305,(R Z7749 u105 105),Z2305,Z2305⟩,Z3433,Z5459⟩⟩,⟨⟨⟨(R u1 Z199 1),Z5815,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u96 Z1600 96),(R (R Z7051 u10 10) u74 74),(R u96 Z1600 96),(R u96 Z1600 96)⟩,(R u51 (R u49 Z2586 49) 51),Z3826⟩,⟨⟨Z621,(R Z6086 u119 119),Z621,Z621⟩,⟨Z1871,(R (R Z7248 u10 10) u74 74),Z1871,Z1871⟩,Z2958,Z4926⟩,⟨⟨Z992,Z6392,Z992,Z992⟩,⟨(R u112 Z2074 112),(R (R Z7457 u77 77) u119 119),(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3191,Z5211⟩,⟨⟨Z1307,(R (R Z6714 u10 10) u74 74),Z1307,Z1307⟩,⟨(R u48 Z2350 48),(R Z7780 u105 105),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3491,Z5508⟩⟩,⟨⟨⟨Z287,Z5858,Z287,Z287⟩,⟨(R u96 Z1645 96),(R Z7153 u105 105),(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R u116 (R Z2679 u115 115) 116),Z3868⟩,⟨⟨Z695,(R (R (R Z6170 u10 10) u74 74) u75 75),Z695,Z695⟩,⟨Z1927,(R (R (R Z7268 u10 10) u74 74) u119 119),Z1927,Z1927⟩,Z2998,Z5062⟩,⟨⟨(R u21 Z1096 21),Z6448,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R (R Z2185 u74 74) u105 105),Z7530,(R (R Z2185 u74 74) u105 105),(R (R Z2185 u74 74) u105 105)⟩,(R u48 (R u32 Z3274 32) 48),Z5263⟩,⟨⟨(R Z1411 u75 75),(R Z6784 u77 77),(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨(R u112 Z2389 112),(R Z7844 u119 119),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3564,Z5583⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z5707,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u21 Z1486 21),(R (R Z6907 u10 10) u74 74),(R u21 Z1486 21),(R u21 Z1486 21)⟩,(R u48 Z2468 48),Z3661⟩,⟨⟨(R (R Z348 u67 67) u69 69),(R Z5966 u75 75),(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨Z1749,(R (R (R Z7189 u10 10) u74 74) u77 77),Z1749,Z1749⟩,Z2774,Z4757⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R (R Z6232 u10 10) u74 74),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1976,(R (R Z7355 u75 75) u105 105),Z1976,Z1976⟩,(R u116 Z3080 116),Z5110⟩,⟨⟨Z1180,Z6600,Z1180,Z1180⟩,⟨(R u48 Z2259 48),(R Z7623 u119 119),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3339,Z5307⟩⟩,⟨⟨⟨Z159,Z5794,Z159,Z159⟩,⟨(R u96 Z1558 96),(R Z7033 u119 119),(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R u112 Z2487 112),Z3756⟩,⟨⟨Z519,Z6026,Z519,Z519⟩,⟨(R Z1844 u52 52),(R (R (R Z7211 u10 10) u74 74) u119 119),(R Z1844 u52 52),(R Z1844 u52 52)⟩,Z2796,Z4868⟩,⟨⟨(R (R Z933 u66 66) u81 81),(R (R Z6336 u77 77) u119 119),(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨(R Z2028 u119 119),(R (R Z7404 u77 77) u105 105),(R Z2028 u119 119),(R Z2028 u119 119)⟩,(R Z3156 u121 121),Z5160⟩,⟨⟨(R u96 Z1232 96),(R Z6676 u119 119),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2311,(R Z7759 u119 119),Z2311,Z2311⟩,Z3439,Z5478⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z5827,(R u21 (R u1 Z206 1) 21),(R u21 (R u1 Z206 1) 21)⟩,⟨(R u96 Z1604 96),Z7098,(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R u51 (R u49 Z2590 49) 51),Z3830⟩,⟨⟨Z628,(R (R Z6101 u10 10) u74 74),Z628,Z628⟩,⟨(R (R Z1896 u33 33) u53 53),(R (R (R Z7253 u10 10) u74 74) u119 119),(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,(R (R Z2971 u50 50) u57 57),Z5007⟩,⟨⟨(R u116 Z1019 116),Z6410,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R Z7469 u77 77) u105 105),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,Z3211,Z5227⟩,⟨⟨(R u89 Z1337 89),(R (R Z6750 u10 10) u74 74),(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨(R u48 Z2361 48),(R Z7793 u119 119),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3510,Z5541⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z5864,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R u96 Z1649 96),Z7165,(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R u113 Z2724 113),Z3872⟩,⟨⟨(R Z723 u74 74),(R (R Z6194 u10 10) u74 74),(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1934,(R (R (R Z7273 u10 10) u74 74) u105 105),Z1934,Z1934⟩,Z3006,Z5066⟩,⟨⟨Z1121,(R Z6544 u105 105),Z1121,Z1121⟩,⟨Z2189,(R Z7539 u105 105),Z2189,Z2189⟩,(R u112 (R u96 Z3300 96) 112),Z5267⟩,⟨⟨(R u32 Z1426 32),(R Z6811 u105 105),(R u32 Z1426 32),(R u32 Z1426 32)⟩,(R u48 Z2407 48),Z3614,Z5597⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z5727,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u32 Z1520 32),(R (R (R Z6913 u10 10) u74 74) u119 119),(R u32 Z1520 32),(R u32 Z1520 32)⟩,(R u112 Z2474 112),Z3670⟩,⟨⟨Z353,Z5978,Z353,Z353⟩,⟨(R (R Z1762 u66 66) u97 97),(R (R (R (R Z7195 u10 10) u74 74) u77 77) u105 105),(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,Z2778,Z4769⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R Z6274 u75 75),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1993,(R Z7362 u75 75),Z1993,Z1993⟩,Z3108,Z5133⟩,⟨⟨(R (R Z1198 u85 85) u119 119),(R Z6614 u119 119),(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨(R u112 Z2273 112),(R Z7737 u119 119),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3385,Z5368⟩⟩,⟨⟨⟨Z186,Z5805,Z186,Z186⟩,⟨(R u32 Z1574 32),(R (R Z7040 u10 10) u74 74),(R u32 Z1574 32),(R u32 Z1574 32)⟩,(R u116 (R u113 Z2550 113) 116),Z3761⟩,⟨⟨Z574,Z6046,Z574,Z574⟩,⟨Z1848,(R (R Z7217 u10 10) u74 74),Z1848,Z1848⟩,Z2807,Z4900⟩,⟨⟨(R u51 Z946 51),Z6362,(R u51 Z946 51),(R u51 Z946 51)⟩,⟨(R u48 Z2047 48),(R Z7445 u77 77),(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z3175,Z5183⟩,⟨⟨(R u96 Z1241 96),Z6688,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2315,(R Z7765 u119 119),Z2315,Z2315⟩,Z3447,Z5486⟩⟩,⟨⟨⟨(R u21 (R u1 Z213 1) 21),Z5836,(R u21 (R u1 Z213 1) 21),(R u21 (R u1 Z213 1) 21)⟩,⟨(R u32 Z1628 32),Z7135,(R u32 Z1628 32),(R u32 Z1628 32)⟩,(R u116 Z2671 116),Z3854⟩,⟨⟨Z638,Z6118,Z638,Z638⟩,⟨Z1905,(R (R (R Z7258 u10 10) u74 74) u105 105),Z1905,Z1905⟩,Z2988,Z5053⟩,⟨⟨(R u116 Z1028 116),Z6418,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z2144,(R (R Z7484 u77 77) u119 119),Z2144,Z2144⟩,Z3228,Z5242⟩,⟨⟨Z1360,(R (R (R Z6757 u10 10) u74 74) u105 105),Z1360,Z1360⟩,⟨(R u112 Z2375 112),(R Z7801 u105 105),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3521,Z5561⟩⟩,⟨⟨⟨Z300,Z5871,Z300,Z300⟩,⟨(R u96 Z1653 96),(R (R (R Z7174 u10 10) u74 74) u75 75),(R u96 Z1653 96),(R u96 Z1653 96)⟩,Z2749,Z3876⟩,⟨⟨Z737,(R (R Z6202 u10 10) u74 74),Z737,Z737⟩,⟨Z1950,(R (R (R Z7283 u10 10) u74 74) u119 119),Z1950,Z1950⟩,Z3031,Z5070⟩,⟨⟨(R Z1142 u85 85),Z6560,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z2205,(R Z7547 u105 105),Z2205,Z2205⟩,Z3317,Z5282⟩,⟨⟨(R u96 Z1440 96),Z6846,(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R u112 Z2432 112),Z3618,Z5649⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z5745,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u32 Z1531 32),Z6993,(R u32 Z1531 32),(R u32 Z1531 32)⟩,(R u112 Z2478 112),Z3679⟩,⟨⟨Z378,Z5998,Z378,Z378⟩,⟨Z1783,(R (R (R Z7200 u10 10) u74 74) u77 77),Z1783,Z1783⟩,Z2782,Z4799⟩,⟨⟨(R (R Z905 u17 17) u50 50),(R Z6290 u75 75),(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z2007,(R (R Z7370 u75 75) u105 105),Z2007,Z2007⟩,(R (R Z3130 u53 53) u57 57),Z5141⟩,⟨⟨(R u32 Z1206 32),Z6628,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u112 Z2281 112),Z7743,(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3395,Z5429⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z5811,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨(R u32 Z1580 32),(R (R (R Z7046 u10 10) u74 74) u105 105),(R u32 Z1580 32),(R u32 Z1580 32)⟩,(R u113 Z2554 113),Z3810⟩,⟨⟨(R Z591 u10 10),(R Z6074 u105 105),(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u116 Z1856 116),(R (R Z7222 u10 10) u74 74),(R u116 Z1856 116),(R u116 Z1856 116)⟩,(R Z2865 u52 52),Z4904⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z6372,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨(R u112 Z2061 112),(R Z7452 u77 77),(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3181,Z5189⟩,⟨⟨(R u89 (R u73 Z1283 73) 89),(R Z6700 u119 119),(R u89 (R u73 Z1283 73) 89),(R u89 (R u73 Z1283 73) 89)⟩,⟨(R Z2345 u77 77),(R Z7772 u119 119),(R Z2345 u77 77),(R Z2345 u77 77)⟩,Z3455,Z5502⟩⟩,⟨⟨⟨Z263,Z5848,Z263,Z263⟩,⟨(R u32 Z1638 32),(R Z7141 u119 119),(R u32 Z1638 32),(R u32 Z1638 32)⟩,(R u116 (R Z2675 u115 115) 116),Z3862⟩,⟨⟨Z671,(R Z6154 u119 119),Z671,Z671⟩,⟨(R (R Z1922 u69 69) u97 97),(R (R Z7263 u10 10) u74 74),(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,(R Z2993 u121 121),Z5058⟩,⟨⟨(R (R u21 (R Z1065 u17 17) 21) u53 53),Z6432,(R (R u21 (R Z1065 u17 17) 21) u53 53),(R (R u21 (R Z1065 u17 17) 21) u53 53)⟩,⟨Z2176,Z7523,Z2176,Z2176⟩,Z3260,Z5258⟩,⟨⟨(R u89 Z1397 89),(R Z6769 u75 75),(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨(R u112 Z2385 112),(R Z7825 u105 105),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3528,Z5579⟩⟩,⟨⟨⟨Z310,(R (R Z5887 u10 10) u74 74),Z310,Z310⟩,⟨(R u96 Z1657 96),(R (R (R Z7180 u10 10) u74 74) u75 75),(R u96 Z1657 96),(R u96 Z1657 96)⟩,(R (R Z2759 u50 50) u53 53),Z3880⟩,⟨⟨Z741,(R (R Z6216 u10 10) u74 74),Z741,Z741⟩,⟨Z1959,(R (R (R Z7288 u10 10) u74 74) u119 119),Z1959,Z1959⟩,(R (R Z3046 u115 115) u121 121),Z5083⟩,⟨⟨Z1148,Z6572,Z1148,Z1148⟩,⟨(R (R Z2238 u75 75) u105 105),Z7559,(R (R Z2238 u75 75) u105 105),(R (R Z2238 u75 75) u105 105)⟩,Z3325,Z5288⟩,⟨⟨(R u96 Z1451 96),(R Z6859 u119 119),(R u96 Z1451 96),(R u96 Z1451 96)⟩,(R u112 Z2436 112),Z3633,Z5679⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z36 1),Z5702,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u21 Z1474 21),(R Z6879 u119 119),(R u21 Z1474 21),(R u21 Z1474 21)⟩,(R u48 Z2462 48),Z3654⟩,⟨⟨Z336,Z5954,Z336,Z336⟩,⟨(R (R Z1735 u33 33) u50 50),(R (R (R Z7186 u10 10) u74 74) u75 75),(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,Z2770,Z4736⟩,⟨⟨Z777,(R (R Z6226 u10 10) u74 74),Z777,Z777⟩,⟨Z1971,(R Z7310 u75 75),Z1971,Z1971⟩,Z3075,Z5104⟩,⟨⟨(R u21 Z1164 21),Z6592,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u48 Z2249 48),(R Z7605 u105 105),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3333,Z5304⟩⟩,⟨⟨⟨Z146,Z5785,Z146,Z146⟩,⟨(R u96 Z1547 96),(R Z7017 u105 105),(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R u112 Z2483 112),Z3706⟩,⟨⟨Z405,Z6018,Z405,Z405⟩,⟨Z1818,(R (R Z7207 u10 10) u74 74),Z1818,Z1818⟩,(R u51 Z2792 51),Z4848⟩,⟨⟨Z922,(R (R Z6322 u77 77) u105 105),Z922,Z922⟩,⟨(R Z2024 u119 119),(R (R Z7394 u75 75) u119 119),(R Z2024 u119 119),(R Z2024 u119 119)⟩,(R Z3152 u121 121),Z5146⟩,⟨⟨(R u32 Z1219 32),(R Z6648 u105 105),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2308,(R (R Z7750 u105 105) u119 119),Z2308,Z2308⟩,Z3434,Z5473⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z5816,(R u21 (R u1 Z200 1) 21),(R u21 (R u1 Z200 1) 21)⟩,⟨(R u96 Z1601 96),Z7085,(R u96 Z1601 96),(R u96 Z1601 96)⟩,(R u51 (R u49 Z2587 49) 51),Z3827⟩,⟨⟨Z622,Z6092,Z622,Z622⟩,⟨Z1873,(R (R Z7249 u10 10) u74 74),Z1873,Z1873⟩,Z2959,Z4932⟩,⟨⟨(R Z1014 u52 52),Z6396,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u112 Z2076 112),(R Z7459 u77 77),(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3207,Z5213⟩,⟨⟨Z1325,(R Z6727 u119 119),Z1325,Z1325⟩,⟨(R u48 Z2351 48),(R Z7781 u105 105),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3495,Z5534⟩⟩,⟨⟨⟨Z289,Z5859,Z289,Z289⟩,⟨(R u96 Z1646 96),(R (R Z7154 u105 105) u119 119),(R u96 Z1646 96),(R u96 Z1646 96)⟩,(R u116 Z2680 116),Z3869⟩,⟨⟨(R Z697 u10 10),(R (R (R Z6172 u10 10) u74 74) u75 75),(R Z697 u10 10),(R Z697 u10 10)⟩,⟨Z1930,(R (R Z7269 u10 10) u74 74),Z1930,Z1930⟩,Z2999,Z5063⟩,⟨⟨(R u21 Z1101 21),Z6534,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R (R Z2186 u74 74) u105 105),Z7531,(R (R Z2186 u74 74) u105 105),(R (R Z2186 u74 74) u105 105)⟩,(R u48 (R u32 Z3280 32) 48),Z5264⟩,⟨⟨(R u32 Z1419 32),(R (R Z6789 u77 77) u119 119),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2402 48),(R Z7850 u119 119),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3566,Z5584⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z5712,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u89 Z1499 89),(R (R Z6908 u10 10) u74 74),(R u89 Z1499 89),(R u89 Z1499 89)⟩,(R u48 Z2471 48),Z3665⟩,⟨⟨(R (R Z349 u67 67) u69 69),(R Z5970 u77 77),(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨Z1750,(R (R (R Z7192 u10 10) u74 74) u77 77),Z1750,Z1750⟩,Z2775,Z4760⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z6244 u75 75),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1977,(R Z7357 u75 75),Z1977,Z1977⟩,(R u116 Z3086 116),Z5116⟩,⟨⟨Z1191,(R Z6602 u105 105),Z1191,Z1191⟩,⟨(R u48 Z2260 48),Z7733,(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3352,Z5309⟩⟩,⟨⟨⟨Z161,Z5795,Z161,Z161⟩,⟨(R u96 Z1559 96),(R (R (R Z7037 u10 10) u74 74) u75 75),(R u96 Z1559 96),(R u96 Z1559 96)⟩,(R u113 Z2507 113),Z3758⟩,⟨⟨Z522,Z6030,Z522,Z522⟩,⟨Z1845,(R (R Z7212 u10 10) u74 74),Z1845,Z1845⟩,Z2797,Z4875⟩,⟨⟨(R (R Z934 u66 66) u81 81),(R Z6344 u77 77),(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨(R u48 Z2038 48),(R Z7410 u77 77),(R u48 Z2038 48),(R u48 Z2038 48)⟩,(R Z3157 u121 121),Z5164⟩,⟨⟨(R u96 Z1235 96),Z6680,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2312,Z7761,Z2312,Z2312⟩,Z3443,Z5479⟩⟩,⟨⟨⟨(R u1 Z207 1),Z5831,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u96 Z1605 96),(R Z7100 u105 105),(R u96 Z1605 96),(R u96 Z1605 96)⟩,(R u51 (R u49 Z2591 49) 51),Z3831⟩,⟨⟨Z632,(R (R Z6102 u10 10) u74 74),Z632,Z632⟩,⟨(R (R Z1897 u33 33) u53 53),(R (R Z7255 u10 10) u74 74),(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,Z2983,Z5026⟩,⟨⟨(R u116 Z1022 116),Z6412,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z7470 u77 77) u105 105) u119 119),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,Z3222,Z5228⟩,⟨⟨(R u89 Z1340 89),(R (R Z6751 u10 10) u74 74),(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨(R u48 Z2362 48),Z7796,(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3512,Z5554⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z5865,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R u96 Z1650 96),(R Z7167 u119 119),(R u96 Z1650 96),(R u96 Z1650 96)⟩,(R (R Z2731 u85 85) u119 119),Z3873⟩,⟨⟨Z724,(R (R Z6196 u10 10) u74 74),Z724,Z724⟩,⟨Z1943,(R (R (R (R Z7274 u10 10) u74 74) u105 105) u119 119),Z1943,Z1943⟩,Z3009,Z5067⟩,⟨⟨Z1133,Z6552,Z1133,Z1133⟩,⟨Z2193,(R Z7542 u119 119),Z2193,Z2193⟩,(R u112 (R u96 Z3306 96) 112),Z5272⟩,⟨⟨(R u32 Z1430 32),Z6840,(R u32 Z1430 32),(R u32 Z1430 32)⟩,(R u48 Z2411 48),Z3615,Z5603⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z5733,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u32 Z1521 32),(R Z6937 u77 77),(R u32 Z1521 32),(R u32 Z1521 32)⟩,(R u112 Z2475 112),Z3672⟩,⟨⟨Z354,Z5990,Z354,Z354⟩,⟨(R (R Z1763 u66 66) u97 97),(R (R (R Z7197 u10 10) u74 74) u77 77),(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,Z2779,Z4773⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R (R Z6280 u75 75) u119 119),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1996,(R (R Z7363 u75 75) u105 105),Z1996,Z1996⟩,Z3109,Z5137⟩,⟨⟨(R Z1199 u119 119),(R Z6616 u119 119),(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R u112 Z2274 112),Z7739,(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3392,Z5422⟩⟩,⟨⟨⟨Z187,Z5807,Z187,Z187⟩,⟨(R u32 Z1575 32),(R (R Z7043 u10 10) u74 74),(R u32 Z1575 32),(R u32 Z1575 32)⟩,(R u116 (R u113 Z2551 113) 116),Z3762⟩,⟨⟨(R Z586 u10 10),Z6048,(R Z586 u10 10),(R Z586 u10 10)⟩,⟨(R u116 Z1852 116),(R (R Z7218 u10 10) u74 74),(R u116 Z1852 116),(R u116 Z1852 116)⟩,Z2840,Z4901⟩,⟨⟨(R u51 Z955 51),Z6364,(R u51 Z955 51),(R u51 Z955 51)⟩,⟨(R u48 Z2048 48),(R (R Z7446 u77 77) u105 105),(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3176,Z5184⟩,⟨⟨(R u96 Z1242 96),(R Z6692 u119 119),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R Z2342 u105 105),Z7768,(R Z2342 u105 105),(R Z2342 u105 105)⟩,Z3449,Z5487⟩⟩,⟨⟨⟨Z247,Z5837,Z247,Z247⟩,⟨(R u32 Z1629 32),Z7137,(R u32 Z1629 32),(R u32 Z1629 32)⟩,(R u116 Z2672 116),Z3859⟩,⟨⟨(R Z640 u9 9),Z6120,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨Z1911,(R (R Z7260 u10 10) u74 74),Z1911,Z1911⟩,Z2989,Z5054⟩,⟨⟨(R u116 Z1031 116),Z6420,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R Z2158 u10 10),(R (R Z7485 u77 77) u119 119),(R Z2158 u10 10),(R Z2158 u10 10)⟩,Z3234,Z5247⟩,⟨⟨(R Z1383 u25 25),(R (R Z6759 u10 10) u74 74),(R Z1383 u25 25),(R Z1383 u25 25)⟩,⟨(R u112 Z2376 112),(R Z7812 u119 119),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3522,Z5563⟩⟩,⟨⟨⟨Z305,Z5872,Z305,Z305⟩,⟨(R u96 Z1654 96),(R (R (R Z7175 u10 10) u74 74) u75 75),(R u96 Z1654 96),(R u96 Z1654 96)⟩,Z2750,Z3877⟩,⟨⟨Z738,(R (R Z6203 u10 10) u74 74),Z738,Z738⟩,⟨Z1954,(R (R Z7284 u10 10) u74 74),Z1954,Z1954⟩,Z3032,Z5071⟩,⟨⟨(R Z1143 u85 85),Z6564,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨Z2223,(R (R Z7548 u105 105) u119 119),Z2223,Z2223⟩,Z3321,Z5283⟩,⟨⟨(R u96 Z1445 96),(R Z6852 u119 119),(R u96 Z1445 96),(R u96 Z1445 96)⟩,(R u112 Z2433 112),Z3619,Z5652⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z5746,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u32 Z1532 32),(R Z6997 u119 119),(R u32 Z1532 32),(R u32 Z1532 32)⟩,(R u112 Z2479 112),Z3697⟩,⟨⟨Z379,(R Z6002 u105 105),Z379,Z379⟩,⟨Z1796,(R (R (R Z7201 u10 10) u74 74) u77 77),Z1796,Z1796⟩,Z2783,Z4805⟩,⟨⟨(R (R Z906 u17 17) u50 50),(R Z6298 u77 77),(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨Z2010,(R (R Z7378 u75 75) u105 105),Z2010,Z2010⟩,(R (R Z3131 u53 53) u57 57),Z5142⟩,⟨⟨(R u32 Z1210 32),(R Z6636 u105 105),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u112 Z2287 112),(R Z7744 u119 119),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3397,Z5430⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z5812,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨(R u32 Z1581 32),(R (R Z7048 u10 10) u74 74),(R u32 Z1581 32),(R u32 Z1581 32)⟩,(R u113 Z2555 113),Z3816⟩,⟨⟨(R (R Z614 u74 74) u75 75),(R Z6076 u105 105),(R (R Z614 u74 74) u75 75),(R (R Z614 u74 74) u75 75)⟩,⟨(R u116 Z1858 116),(R (R (R Z7223 u10 10) u74 74) u119 119),(R u116 Z1858 116),(R u116 Z1858 116)⟩,(R Z2866 u52 52),Z4906⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),(R Z6376 u105 105),(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨(R u112 Z2064 112),(R Z7453 u77 77),(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3182,Z5192⟩,⟨⟨(R u89 (R u73 Z1286 73) 89),Z6704,(R u89 (R u73 Z1286 73) 89),(R u89 (R u73 Z1286 73) 89)⟩,⟨(R (R Z2346 u77 77) u105 105),Z7774,(R (R Z2346 u77 77) u105 105),(R (R Z2346 u77 77) u105 105)⟩,Z3456,Z5503⟩⟩,⟨⟨⟨Z267,Z5849,Z267,Z267⟩,⟨(R u32 Z1642 32),Z7142,(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R u116 (R Z2676 u115 115) 116),Z3863⟩,⟨⟨Z679,Z6162,Z679,Z679⟩,⟨(R (R Z1923 u69 69) u97 97),(R (R Z7264 u10 10) u74 74),(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,(R Z2994 u121 121),Z5059⟩,⟨⟨(R (R u21 (R Z1067 u17 17) 21) u53 53),(R Z6436 u119 119),(R (R u21 (R Z1067 u17 17) 21) u53 53),(R (R u21 (R Z1067 u17 17) 21) u53 53)⟩,⟨Z2179,(R Z7524 u105 105),Z2179,Z2179⟩,(R Z3261 u119 119),Z5259⟩,⟨⟨(R u89 Z1399 89),(R Z6770 u75 75),(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨(R u112 Z2386 112),(R Z7826 u105 105),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3531,Z5580⟩⟩,⟨⟨⟨Z320,Z5934,Z320,Z320⟩,⟨(R u96 Z1658 96),(R (R (R (R Z7181 u10 10) u74 74) u75 75) u105 105),(R u96 Z1658 96),(R u96 Z1658 96)⟩,Z2763,Z3881⟩,⟨⟨Z748,(R (R (R Z6218 u10 10) u74 74) u119 119),Z748,Z748⟩,⟨Z1960,(R (R (R Z7289 u10 10) u74 74) u119 119),Z1960,Z1960⟩,(R (R Z3047 u115 115) u121 121),Z5091⟩,⟨⟨(R u21 Z1152 21),(R Z6574 u105 105),(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R (R Z2239 u75 75) u105 105),(R Z7593 u119 119),(R (R Z2239 u75 75) u105 105),(R (R Z2239 u75 75) u105 105)⟩,Z3326,Z5291⟩,⟨⟨(R u96 Z1452 96),Z6861,(R u96 Z1452 96),(R u96 Z1452 96)⟩,(R u48 Z2456 48),Z3635,Z5681⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20923 ok20923)
