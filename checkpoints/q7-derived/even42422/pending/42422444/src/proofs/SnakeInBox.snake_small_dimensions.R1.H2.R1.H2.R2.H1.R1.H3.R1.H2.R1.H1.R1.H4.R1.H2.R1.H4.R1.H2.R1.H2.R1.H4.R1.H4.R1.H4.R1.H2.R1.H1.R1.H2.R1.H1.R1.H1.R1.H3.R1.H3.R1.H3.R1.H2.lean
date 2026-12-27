import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def s37924 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391821) (lf 57349) (lf 57349)) (node (lf 846773498580074636) (lf 9298086841542593069086) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 100344827939109294114947084) (lf 909824992068845618) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1639371844329504812) (lf 7453223278585886048278) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 918828891648401546) (lf 918841536836894748) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 12685058213) (lf 7822347324439237607470) (lf 12685058213) (lf 12685058213)) (node (lf 185823505596499) (lf 141303754883180) (lf 185823505596499) (lf 185823505596499)) (node (lf 9298276040563618513108) (lf 13288898596) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1237015) (lf 7822131139562495524888) (lf 1237015) (lf 1237015)) (node (lf 8389107765) (lf 9371873843126332932172) (lf 8389107765) (lf 8389107765)) (node (lf 8120901717) (lf 8707773004689676255240) (lf 8120901717) (lf 8120901717)) (node (lf 9445872513900345000124) (lf 9224281871739832057924) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 86441664369572614550765582) (lf 9371783744745506291740) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1613893) (lf 801729253753634828) (lf 1613893) (lf 1613893)) (node (lf 6376054815) (lf 1107996568403394572) (lf 6376054815) (lf 6376054815)) (lf 3244315))) (node (node (node (lf 13745036271623) (lf 3318163) (lf 13745036271623) (lf 13745036271623)) (node (lf 3288719377) (lf 9372026945722454507560) (lf 3288719377) (lf 3288719377)) (node (lf 130305886822541) (lf 945863684692525124) (lf 130305886822541) (lf 130305886822541)) (node (lf 8855504637150434525356) (lf 891820488425766934) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 113811198713999) (lf 1144026468625399884) (lf 113811198713999) (lf 113811198713999)) (node (lf 135801968418967) (lf 9372026949020989390894) (lf 135801968418967) (lf 135801968418967)) (node (lf 64327135158341) (lf 6051171642093026263048) (lf 64327135158341) (lf 64327135158341)) (node (lf 1144050661371822262) (lf 134151425392676) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 100615985504407) (lf 7896044216647034552344) (lf 100615985504407) (lf 100615985504407)) (node (lf 4228341807) (lf 9298239990318203011150) (lf 4228341807) (lf 4228341807)) (node (lf 6241869907) (lf 6051171644292049518604) (lf 6241869907) (lf 6241869907)) (node (lf 1056889) (lf 1062960576022282314) (lf 1056889) (lf 1056889))) (node (node (lf 29140078370853) (lf 6641584558137745408030) (lf 29140078370853) (lf 29140078370853)) (node (lf 1026937276964839618) (lf 1157562552583929868) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 761945) (lf 891795199121080334) (lf 761945) (lf 761945)) (lf 3326245))) (node (node (node (lf 109962438246537) (lf 3539313) (lf 109962438246537) (lf 109962438246537)) (node (lf 16174686353) (lf 7600977387255553949740) (lf 16174686353) (lf 16174686353)) (node (lf 122609439694991) (lf 129755660951660) (lf 122609439694991) (lf 122609439694991)) (node (lf 140753663525040) (lf 1107996569074483222) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 82209907429036952849072140) (lf 6862900443329807499280) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12416639145) (lf 9371864823832450269238) (lf 12416639145) (lf 12416639145)) (node (lf 134705007206597) (lf 9224047651573859532808) (lf 134705007206597) (lf 134705007206597)) (node (lf 1702429936701104186) (lf 1098987172675878962) (lf 1702429936701104186) (lf 1702429936701104186))) (node (node (lf 10268893321) (lf 7526983236581629083676) (lf 10268893321) (lf 10268893321)) (node (lf 17114325167) (lf 9298276025712291807322) (lf 17114325167) (lf 17114325167)) (node (lf 9224371956933029675210) (lf 7231862344203410636812) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3326211) (lf 137455463874682) (lf 3326211) (lf 3326211))) (node (node (lf 12215238824) (lf 6862972508620426952734) (lf 12215238824) (lf 12215238824)) (node (lf 972891882211819716) (lf 135250735906830) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 2105565) (lf 7748434229762512535566) (lf 2105565) (lf 2105565)) (lf 3227955))) (node (node (node (lf 9887652997286160605188) (lf 3342715) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 1482805) (lf 9372062976718496792620) (lf 1482805) (lf 1482805)) (node (lf 5436416017) (lf 17248698450) (lf 5436416017) (lf 5436416017)) (node (lf 68727597867061) (lf 7231925407792333471780) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 14161436819) (lf 9372080975723843518480) (lf 14161436819) (lf 14161436819)) (node (lf 1007675) (lf 9371873833230728282170) (lf 1007675) (lf 1007675)) (node (lf 135804116164759) (lf 9002812823478508863496) (lf 135804116164759) (lf 135804116164759)) (node (lf 9372081034555501002938) (lf 137450899849266) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 6241361933) (lf 6862972507520915324956) (lf 6241361933) (lf 6241361933)) (node (lf 2105535) (lf 738678858701897736) (lf 2105535) (lf 2105535)) (node (lf 8389369885) (lf 891820487754678284) (lf 8389369885) (lf 8389369885)) (node (lf 3375377) (lf 134154512400466) (lf 3375377) (lf 3375377))) (node (node (lf 19998818348) (lf 8855274911780210950174) (lf 19998818348) (lf 19998818348)) (node (lf 120410416439435) (lf 108862658322468) (lf 120410416439435) (lf 120410416439435)) (node (lf 15906676933) (lf 111060204470286) (lf 15906676933) (lf 15906676933)) (lf 3547567)))) (node (node (node (node (lf 1597587) (lf 3457359) (lf 1597587) (lf 1597587)) (node (lf 1062952877763625100) (lf 8855419026968287068190) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 114912724082829) (lf 11946696754) (lf 114912724082829) (lf 114912724082829)) (node (lf 139104127639725) (lf 9002749780780306956310) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 25840603766799) (lf 900827138461597726) (lf 25840603766799) (lf 25840603766799)) (node (lf 1499191) (lf 9298086850338686091310) (lf 1499191) (lf 1499191)) (node (lf 120410819158163) (lf 1157562559563251828) (lf 120410819158163) (lf 120410819158163)) (node (lf 9298262528114529304756) (lf 1126008769500626980) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 47832447000599) (lf 9150296712871999160344) (lf 47832447000599) (lf 47832447000599)) (node (lf 12685107381) (lf 8855419052257054507084) (lf 12685107381) (lf 12685107381)) (node (lf 8120901657) (lf 115457848393736) (lf 8120901657) (lf 8120901657)) (node (lf 14093889002893577273406) (lf 1108000970208067652) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 999903581619609742) (lf 9298077833243826683932) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 1459212463857270853) (lf 108862456823820) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 14967070927) (lf 1108000966449971212) (lf 14967070927) (lf 14967070927)) (lf 3391773))) (node (node (node (lf 40133852209157) (lf 3473761) (lf 40133852209157) (lf 40133852209157)) (node (lf 3288670225) (lf 8855220876281263800364) (lf 3288670225) (lf 3288670225)) (node (lf 8707854109071898132620) (lf 1062957275004371012) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1040497) (lf 1107993270539550742) (lf 1040497) (lf 1040497))) (node (node (lf 783713206245908618) (lf 1144031966183538774) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 9076653869361651925142) (lf 9371765743541136310324) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12544308438262711230532) (lf 7748272096877392019464) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 13872528070710125068344) (lf 1126035157779693604) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 118208171532435) (lf 8043708241229526974488) (lf 118208171532435) (lf 118208171532435)) (node (lf 8523341879) (lf 9371927890719907987540) (lf 8523341879) (lf 8523341879)) (node (lf 6376087627) (lf 78074720927756) (lf 6376087627) (lf 6376087627)) (node (lf 2105593) (lf 14094483538) (lf 2105593) (lf 2105593))) (node (node (lf 1315075283132653572) (lf 7527028273677414498334) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 117661167575234) (lf 882794047180668942) (lf 117661167575234) (lf 117661167575234)) (node (lf 1056857) (lf 7231862345302922264590) (lf 1056857) (lf 1056857)) (lf 3522857))) (node (node (node (lf 13624254603) (lf 3252619) (lf 13624254603) (lf 13624254603)) (node (lf 168229171789875) (lf 8855364991469339918380) (lf 168229171789875) (lf 168229171789875)) (node (lf 936862535504150670) (lf 16510402721) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 16846332147) (lf 9002956946363166375958) (lf 16846332147) (lf 16846332147))) (node (node (lf 114910844559503) (lf 8043492064049366286352) (lf 114910844559503) (lf 114910844559503)) (node (lf 12416622745) (lf 9371927874227233570870) (lf 12416622745) (lf 12416622745)) (node (lf 1761367) (lf 7453223270889304653832) (lf 1761367) (lf 1761367)) (node (lf 140204713140459) (lf 111062620389426) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 14563877001) (lf 8043492070646436053020) (lf 14563877001) (lf 14563877001)) (node (lf 516153) (lf 9372081028500401651824) (lf 516153) (lf 516153)) (node (lf 1126020867820241098) (lf 90169349013516) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3482023) (lf 1108000970610720842) (lf 3482023) (lf 3482023))) (node (node (lf 1384489) (lf 6862999530218191224862) (lf 1384489) (lf 1384489)) (node (lf 50033081294923) (lf 882794047717539862) (lf 50033081294923) (lf 50033081294923)) (node (lf 1777825) (lf 9224173755661961019406) (lf 1777825) (lf 1777825)) (lf 3391797))) (node (node (node (lf 86321394720907) (lf 3441021) (lf 86321394720907) (lf 86321394720907)) (node (lf 11363464596172608782372) (lf 9150395804158429397038) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 16174948559) (lf 135254024396882) (lf 16174948559) (lf 16174948559)) (node (lf 1675407238955171892) (lf 97867541135396) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 12147990675) (lf 6862891440528599253016) (lf 12147990675) (lf 12147990675)) (node (lf 1126004373065261234) (lf 9298140900131284402234) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 135804116066455) (lf 7453367386077380771848) (lf 135804116066455) (lf 135804116066455)) (node (lf 2072701) (lf 909835989533933636) (lf 2072701) (lf 2072701))) (node (node (lf 14832607389) (lf 8043591149838238384156) (lf 14832607389) (lf 14832607389)) (node (lf 2105533) (lf 945844441561317384) (lf 2105533) (lf 2105533)) (node (lf 14832853149) (lf 1107993269868462092) (lf 14832853149) (lf 14832853149)) (node (lf 3490065) (lf 134156257230956) (lf 3490065) (lf 3490065))) (node (node (lf 3020201997) (lf 7527172388865490616350) (lf 3020201997) (lf 3020201997)) (node (lf 8634058123378647646346) (lf 1157540563961659428) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 15369543845) (lf 1108000966584188942) (lf 15369543845) (lf 15369543845)) (lf 3293509)))) (node (node (node (node (lf 4630585349) (lf 3277139) (lf 4630585349) (lf 4630585349)) (node (lf 516143) (lf 9150666011339979096094) (lf 516143) (lf 516143)) (node (lf 130306960629963) (lf 135251876913202) (lf 130306960629963) (lf 130306960629963)) (node (lf 139104396091565) (lf 891810592820969494) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 9961448981879765196806) (lf 981891931754414110) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 1396149973103861782) (lf 9371900848231422787630) (lf 1396149973103861782) (lf 1396149973103861782)) (node (lf 133605361344659) (lf 6567671468958578475016) (lf 133605361344659) (lf 133605361344659)) (node (lf 136905775538359) (lf 9002920925262728740900) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 47832446984199) (lf 7527046284777389129752) (lf 47832446984199) (lf 47832446984199)) (node (lf 12685058221) (lf 9150666036628746534988) (lf 12685058221) (lf 12685058221)) (node (lf 14564384921) (lf 129751499767816) (lf 14564384921) (lf 14564384921)) (node (lf 140204310257855) (lf 16510386244) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 270365) (lf 8043744272225569259548) (lf 270365) (lf 270365)) (node (lf 117111747322053) (lf 10805673996) (lf 117111747322053) (lf 117111747322053)) (node (lf 17114587351) (lf 137448349712396) (lf 17114587351) (lf 17114587351)) (lf 3522845))) (node (node (node (lf 79791760533807327459983364) (lf 3178861) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 11879702697) (lf 9150395803058917769260) (lf 11879702697) (lf 11879702697)) (node (lf 5302214671) (lf 141303754555460) (lf 5302214671) (lf 5302214671)) (node (lf 8523751471) (lf 13288783894) (lf 8523751471) (lf 8523751471))) (node (node (lf 927837191354310794) (lf 6346364587667236257808) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 8120639543) (lf 8855419039062914973748) (lf 8120639543) (lf 8120639543)) (node (lf 134705007206611) (lf 6567716504954852261896) (lf 134705007206611) (lf 134705007206611)) (node (lf 9445854497302812229816) (lf 107764085456946) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 963857191877664914) (lf 9372080980121890029592) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 12819325111) (lf 9150566962934502342742) (lf 12819325111) (lf 12819325111)) (node (lf 8255135819) (lf 6567716507153875517452) (lf 8255135819) (lf 8255135819)) (node (lf 3195139) (lf 1126015368852095058) (lf 3195139) (lf 3195139))) (node (node (lf 125905692598437) (lf 6862963501421172195358) (lf 125905692598437) (lf 125905692598437)) (node (lf 12101460473106039078920) (lf 1157536164438687758) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 106390194915959185433296928) (lf 90169483231246) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3260715))) (node (node (node (lf 15944059559941) (lf 3473785) (lf 15944059559941) (lf 15944059559941)) (node (lf 133602945179827) (lf 9298113870836938735660) (lf 133602945179827) (lf 133602945179827)) (node (lf 5436465229) (lf 1157540566511796298) (lf 5436465229) (lf 5436465229)) (node (lf 16577880275) (lf 134150485868566) (lf 16577880275) (lf 16577880275))) (node (node (lf 7674638256168252850316) (lf 7896026197850478526480) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 16711622809) (lf 8043681238323460374586) (lf 16711622809) (lf 16711622809)) (node (lf 119311441748167) (lf 1107975677413720072) (lf 119311441748167) (lf 119311441748167)) (node (lf 139105067032763) (lf 9224281861844227407922) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 6107389981) (lf 9371657643955939688476) (lf 6107389981) (lf 6107389981)) (node (lf 1056829) (lf 141303082745889) (lf 1056829) (lf 1056829)) (node (lf 6241869901) (lf 7231925394598193938444) (lf 6241869901) (lf 6241869901)) (node (lf 3178761) (lf 16510435402) (lf 3178761) (lf 3178761))) (node (node (lf 11879653541) (lf 8043600158137004769310) (lf 11879653541) (lf 11879653541)) (node (lf 181425459019851) (lf 17248206870) (lf 181425459019851) (lf 181425459019851)) (node (lf 1925349) (lf 107761669537806) (lf 1925349) (lf 1925349)) (lf 3522871))) (node (node (node (lf 112710479093899) (lf 3359103) (lf 112710479093899) (lf 112710479093899)) (node (lf 134702591025331) (lf 7600896323561772761134) (lf 134702591025331) (lf 134702591025331)) (node (lf 14027432081) (lf 15839010924) (lf 14027432081) (lf 14027432081)) (node (lf 139104933028053) (lf 891820489365291044) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 14295474329) (lf 6346391613663047041048) (lf 14295474329) (lf 14295474329)) (node (lf 137451705688242) (lf 9372026955618059157562) (lf 137451705688242) (lf 137451705688242)) (node (lf 9076770979996205891734) (lf 9224254817156718952456) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 114852675792889672658419772) (lf 1098987173883838532) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 4228112407) (lf 9371765730346996776988) (lf 4228112407) (lf 4228112407)) (node (lf 1450145) (lf 1157559253780561928) (lf 1450145) (lf 1450145)) (node (lf 16980353229) (lf 13288701964) (lf 16980353229) (lf 16980353229)) (node (lf 3277079) (lf 137455329034356) (lf 3277079) (lf 3277079))) (node (node (lf 90673421238059478307602444) (lf 9150485867354883948574) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 59928820162635) (lf 1098968479837356068) (lf 59928820162635) (lf 59928820162635)) (node (lf 16846250187) (lf 16509943822) (lf 16846250187) (lf 16846250187)) (lf 3457353)))) (node (node (node (node (lf 1006706695) (lf 3424597) (lf 1006706695) (lf 1006706695)) (node (lf 104465417232526) (lf 9371765736944066543656) (lf 104465417232526) (lf 104465417232526)) (node (lf 114912724033677) (lf 108864805806148) (lf 114912724033677) (lf 114912724033677)) (node (lf 130307497500845) (lf 8707664925995200561174) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 96216999387275) (lf 963880284506996808) (lf 96216999387275) (lf 96216999387275)) (node (lf 16577405111) (lf 9298140893534214635566) (lf 16577405111) (lf 16577405111)) (node (lf 8929206032956583854226) (lf 76974940848136) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 140204310421719) (lf 8707809048879858073636) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 10256777044239291965446) (lf 9371765728147973521432) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 16980091053) (lf 9372081008709192351820) (lf 16980091053) (lf 16980091053)) (node (lf 16711885001) (lf 9003074032256896827400) (lf 16711885001) (lf 16711885001)) (node (lf 1153061708849987774) (lf 1108019661906018372) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 1319069) (lf 9371927859933582409756) (lf 1319069) (lf 1319069)) (node (lf 8412670172896167502018) (lf 1098966829160628236) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 17114587295) (lf 1126035156169080844) (lf 17114587295) (lf 17114587295)) (lf 3178789))) (node (node (node (lf 110512261177481) (lf 3408241) (lf 110512261177481) (lf 110512261177481)) (node (lf 11879686289) (lf 7527109346167288709164) (lf 11879686289) (lf 11879686289)) (node (lf 114912858300559) (lf 111063963279434) (lf 114912858300559) (lf 114912858300559)) (node (lf 647215) (lf 7748542320551616135190) (lf 647215) (lf 647215))) (node (node (lf 44531361898509) (lf 6862891436130552741904) (lf 44531361898509) (lf 44531361898509)) (node (lf 3825541145) (lf 9372080995515052818484) (lf 3825541145) (lf 3825541145)) (node (lf 16443416787) (lf 7748308125674411048968) (lf 16443416787) (lf 16443416787)) (node (lf 69827377979483) (lf 909835988325974066) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 1253401) (lf 6641539521041959993372) (lf 1253401) (lf 1253401)) (node (lf 12819292335) (lf 9372081014206750490710) (lf 12819292335) (lf 12819292335)) (node (lf 122610245066955) (lf 82472767504396) (lf 122610245066955) (lf 122610245066955)) (node (lf 3260675) (lf 16778838138) (lf 3260675) (lf 3260675))) (node (node (lf 125355869667493) (lf 8043555122140730982430) (lf 125355869667493) (lf 125355869667493)) (node (lf 114912455614601) (lf 17248141326) (lf 114912455614601) (lf 114912455614601)) (node (lf 2105567) (lf 9224110705267177717774) (lf 2105567) (lf 2105567)) (lf 3440941))) (node (node (node (lf 42334217707533) (lf 3219847) (lf 42334217707533) (lf 42334217707533)) (node (lf 1089973376620331187) (lf 9371927868729675431980) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 5436448841) (lf 1098989370558283850) (lf 5436448841) (lf 5436448841)) (node (lf 16309182643) (lf 9224434968838395494422) (lf 16309182643) (lf 16309182643))) (node (node (lf 1466515) (lf 8855364976076177129488) (lf 1466515) (lf 1466515)) (node (lf 516155) (lf 9371864826031473524794) (lf 516155) (lf 516155)) (node (lf 135804653068499) (lf 7453286321284087955464) (lf 135804653068499) (lf 135804653068499)) (node (lf 138005018534075) (lf 9224317890641246437426) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 155037179789340) (lf 7527046286976412385308) (lf 155037179789340) (lf 155037179789340)) (node (lf 1564861) (lf 137449759055994) (lf 1564861) (lf 1564861)) (node (lf 8389369941) (lf 97865930522636) (lf 8389369941) (lf 8389369941)) (node (lf 3293453) (lf 1108019662308671562) (lf 3293453) (lf 3293453))) (node (node (lf 12416524425) (lf 7600896314765679738910) (lf 12416524425) (lf 12416524425)) (node (lf 129207314784459) (lf 801730904430362660) (lf 129207314784459) (lf 129207314784459)) (node (lf 1925315) (lf 13288718350) (lf 1925315) (lf 1925315)) (lf 3440961))) (node (node (node (lf 112711552868493) (lf 878288798956634136) (lf 112711552868493) (lf 112711552868493)) (node (lf 134702322573477) (lf 9297996778346138517550) (lf 134702322573477) (lf 134702322573477)) (node (lf 50033618231379) (lf 2105590) (lf 50033618231379) (lf 50033618231379)) (node (lf 136905641074869) (lf 1107993271479074852) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 116558702772370) (lf 6862900447727854010392) (lf 116558702772370) (lf 116558702772370)) (node (lf 4094124061) (lf 9372026963314640552008) (lf 4094124061) (lf 4094124061)) (node (lf 5973401685) (lf 1062958372838277128) (lf 5973401685) (lf 5973401685)) (node (lf 139105067245805) (lf 111063828348996) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 6375858207) (lf 8043618171436002656284) (lf 6375858207) (lf 6375858207)) (node (lf 1614019) (lf 1157503178955145228) (lf 1614019) (lf 1614019)) (node (lf 6376087631) (lf 1126008767890014220) (lf 6376087631) (lf 6376087631)) (lf 3473689)) (node (node (lf 103915460010125) (lf 9298077834343338311710) (lf 103915460010125) (lf 103915460010125)) (node (lf 59928551710733) (lf 1157562554194542628) (lf 59928551710733) (lf 59928551710733)) (node (lf 68727060930605) (lf 1126035156303298574) (lf 68727060930605) (lf 68727060930605)) (lf 3244363))))) (node (node (node (node (node (lf 17314136068) (lf 3457357) (lf 17314136068) (lf 17314136068)) (node (lf 1062952877965025444) (lf 9371873817837565493278) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 100344827939109294114897932) (lf 1157536166854606898) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1639378441399271468) (lf 7748371183765775745046) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 918828892453707914) (lf 954870333855924252) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 134702859460773) (lf 8043708253324154880046) (lf 134702859460773) (lf 134702859460773)) (node (lf 120410953392339) (lf 1157562559026380908) (lf 120410953392339) (lf 120410953392339)) (node (lf 9298276040563618513076) (lf 1062958374717325348) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 17044108140551) (lf 7895918115857467949080) (lf 17044108140551) (lf 17044108140551)) (node (lf 4094009373) (lf 8043735291414593568844) (lf 4094009373) (lf 4094009373)) (node (lf 5973385241) (lf 9002920909869565952008) (lf 5973385241) (lf 5973385241)) (node (lf 9445872513899808129212) (lf 115461874925636) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 855771900802154638) (lf 8043681221830785957916) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 46734412161093) (lf 1157522970164740108) (lf 46734412161093) (lf 46734412161093)) (node (lf 6375989279) (lf 9224281840953506480140) (lf 6375989279) (lf 6375989279)) (lf 3277083))) (node (node (node (lf 13745036271621) (lf 3375457) (lf 13745036271621) (lf 13745036271621)) (node (lf 3288703017) (lf 9372080988917983051816) (lf 3288703017) (lf 3288703017)) (node (lf 130306960629901) (lf 1157540566109143108) (lf 130306960629901) (lf 130306960629901)) (node (lf 9298240007368015970476) (lf 7453367393773962166294) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 96217938911371) (lf 963886881576763476) (lf 96217938911371) (lf 96217938911371)) (node (lf 12819292311) (lf 9298276001523035996206) (lf 12819292311) (lf 12819292311)) (node (lf 12544200349672429731908) (lf 6567680476157833232392) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 1117028513516011702) (lf 16510124068) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 118208171548823) (lf 8043618169236979400728) (lf 118208171548823) (lf 118208171548823)) (node (lf 4228341791) (lf 9372026966613175435342) (lf 4228341791) (lf 4228341791)) (node (lf 6241869899) (lf 7231763265011608305676) (lf 6241869899) (lf 6241869899)) (node (lf 1056881) (lf 1098989373041311818) (lf 1056881) (lf 1056881))) (node (node (lf 29139809902597) (lf 6715371534432717832222) (lf 29139809902597) (lf 29139809902597)) (node (lf 118211393167559) (lf 1157507577135939598) (lf 118211393167559) (lf 118211393167559)) (node (lf 761937) (lf 82472901722126) (lf 761937) (lf 761937)) (lf 3408169))) (node (node (node (lf 109962438312073) (lf 3178869) (lf 109962438312073) (lf 109962438312073)) (node (lf 1466419) (lf 8043699245025388494892) (lf 1466419) (lf 1466419)) (node (lf 122609439662223) (lf 129755660689516) (lf 122609439662223) (lf 122609439662223)) (node (lf 140753663295664) (lf 9224281846451064619030) (lf 140753663295664) (lf 140753663295664))) (node (node (lf 82209907429036952849072136) (lf 7379409277394614468624) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 12416639129) (lf 9371873831031705026614) (lf 12416639129) (lf 12416639129)) (node (lf 14832804037) (lf 6567779555349635563528) (lf 14832804037) (lf 14832804037)) (node (lf 1702428837122097210) (lf 135253219229746) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 12416393367) (lf 7600770212876601507868) (lf 12416393367) (lf 12416393367)) (node (lf 17114325151) (lf 9372081016405773746266) (lf 17114325151) (lf 17114325151)) (node (lf 999920078253867210) (lf 891802895568371724) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3350935) (lf 115462277578826) (lf 3350935) (lf 3350935))) (node (node (lf 1425576) (lf 7379481342685233922078) (lf 1425576) (lf 1425576)) (node (lf 972891882211819656) (lf 141303754113038) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 1810593) (lf 97866064740366) (lf 1810593) (lf 1810593)) (lf 3277107))) (node (node (node (lf 9887797112474236461060) (lf 3375485) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 64325255864371) (lf 9372080991117006307372) (lf 64325255864371) (lf 64325255864371)) (node (lf 7583965201) (lf 1062964971585765458) (lf 7583965201) (lf 7583965201)) (node (lf 66528305913909) (lf 891810593760493604) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 10537345171) (lf 5829873772398985314328) (lf 10537345171) (lf 10537345171)) (node (lf 138001394393267) (lf 8043735281518988918842) (lf 138001394393267) (lf 138001394393267)) (node (lf 135804653068487) (lf 1107983373995229192) (lf 135804653068487) (lf 135804653068487)) (node (lf 9372081034554964132026) (lf 9003074055346641010738) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 10478164998020239958028) (lf 8043564128240474112028) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 1548473) (lf 882794046778015752) (lf 1548473) (lf 1548473)) (node (lf 14832853205) (lf 7453367388276404027404) (lf 14832853205) (lf 14832853205)) (node (lf 3408145) (lf 16510500946) (lf 3408145) (lf 3408145))) (node (node (lf 19998916652) (lf 9150422816960100646942) (lf 19998916652) (lf 19998916652)) (node (lf 8634058124478226456770) (lf 909817295487451172) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 15906676901) (lf 1107996568537612302) (lf 15906676901) (lf 15906676901)) (lf 3178821)))) (node (node (node (node (lf 13020315786) (lf 3162451) (lf 13020315786) (lf 13020315786)) (node (lf 8707709976289488437388) (lf 9150566932148176764958) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 121509793849541) (lf 17248436274) (lf 121509793849541) (lf 121509793849541)) (node (lf 130307900154029) (lf 1107975678353244182) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 43432789811215) (lf 918841536971112478) (lf 43432789811215) (lf 43432789811215)) (node (lf 31339772796951) (lf 8855392014166615818286) (lf 31339772796951) (lf 31339772796951)) (node (lf 133605361377491) (lf 141304023400570) (lf 133605361377491) (lf 133605361377491)) (node (lf 9298276040562678857908) (lf 7748542328248197529636) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 30238650327047) (lf 9297870665461944008728) (lf 30238650327047) (lf 30238650327047)) (node (lf 12685107373) (lf 9150566957436944203852) (lf 12685107373) (lf 12685107373)) (node (lf 14564384981) (lf 8707809033486695284744) (lf 14564384981) (lf 14564384981)) (node (lf 140204578889951) (lf 9224317900536851087428) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 8191210140627843072142) (lf 9371864809538799108124) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1459208065542299652) (lf 909815644810723340) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 17114587355) (lf 129751768203276) (lf 17114587355) (lf 17114587355)) (lf 3440925))) (node (node (node (lf 22541666230281) (lf 3490145) (lf 22541666230281) (lf 22541666230281)) (node (lf 7583703081) (lf 9297942734051098345516) (lf 7583703081) (lf 7583703081)) (node (lf 8707854109071898083468) (lf 1157554859760517188) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 925775) (lf 9224254824853300346902) (lf 925775) (lf 925775))) (node (node (lf 927828394321764490) (lf 1144046259834699888) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 1515577) (lf 8043618184630142189620) (lf 1515577) (lf 1515577)) (node (lf 119311307530437) (lf 78074452492296) (lf 119311307530437) (lf 119311307530437)) (node (lf 1693423836756377656) (lf 891820490304815154) (lf 1693423836756377656) (lf 1693423836756377656))) (node (node (lf 118209782145171) (lf 9150566928849641881624) (lf 118209782145171) (lf 118209782145171)) (node (lf 4228243487) (lf 9298239993616737894484) (lf 4228243487) (lf 4228243487)) (node (lf 67626072694859) (lf 8707502790911056789516) (lf 67626072694859) (lf 67626072694859)) (node (lf 2105585) (lf 1062964974068793426) (lf 2105585) (lf 2105585))) (node (node (lf 1315079681179164676) (lf 7822176178857304195102) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 117661570228418) (lf 1157532865903755278) (lf 117661570228418) (lf 117661570228418)) (node (lf 729121) (lf 891802895702589454) (lf 729121) (lf 729121)) (lf 3162411))) (node (node (node (lf 13624270987) (lf 3408249) (lf 13624270987) (lf 13624270987)) (node (lf 168229171806259) (lf 9371873825534146887724) (lf 168229171806259) (lf 168229171806259)) (node (lf 999913480378728590) (lf 137452242346106) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 16443662547) (lf 1108000967121059862) (lf 16443662547) (lf 16443662547))) (node (node (lf 97316510998665) (lf 6862963493724590800912) (lf 97316510998665) (lf 97316510998665)) (node (lf 16711622837) (lf 9372026953419035902006) (lf 16711622837) (lf 16711622837)) (node (lf 48934106587159) (lf 7748371176069194350600) (lf 48934106587159) (lf 48934106587159)) (node (lf 140204713140443) (lf 8707773027779420438578) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 7969822190145161576584) (lf 8855148809891132719132) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 516145) (lf 9372081032898448162936) (lf 516145) (lf 516145)) (node (lf 1126021967331868874) (lf 8707601870102859120652) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3514795) (lf 9224317903835385970762) (lf 3514795) (lf 3514795))) (node (node (lf 10920724719606218129416) (lf 7379508364282998194206) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 1486237360290627659) (lf 108861718536214) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 2105553) (lf 891820487888896014) (lf 2105553) (lf 2105553)) (lf 3424565))) (node (node (node (lf 95117487743115) (lf 3473789) (lf 95117487743115) (lf 95117487743115)) (node (lf 11363716799950966136882) (lf 9297969756748374245422) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 14027448465) (lf 141303754670162) (lf 14027448465) (lf 14027448465)) (node (lf 139104664576213) (lf 8707664933691781955620) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 14295474323) (lf 7895909108658213191704) (lf 14295474323) (lf 14295474323)) (node (lf 1126004373065261234) (lf 9371927876426256826426) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 9076798002144061571270) (lf 7748515291257270468616) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 68727732084845) (lf 945864786552963140) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 990895282853224588) (lf 6863008536317934354460) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1515697) (lf 10805641224) (lf 1515697) (lf 1515697)) (node (lf 14832804045) (lf 9224254819355742208012) (lf 14832804045) (lf 14832804045)) (node (lf 3522833) (lf 16510713964) (lf 3522833) (lf 3522833))) (node (node (lf 7315234853) (lf 7822320294045380313118) (lf 7315234853) (lf 7315234853)) (node (lf 8634058124478159274122) (lf 11007172644) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1099008066820014244) (lf 9224317870850037137422) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3342661)))) (node (node (node (node (lf 2483134469) (lf 3293523) (lf 2483134469) (lf 2483134469)) (node (lf 385039) (lf 9298239963929923944478) (lf 385039) (lf 385039)) (node (lf 121509793849485) (lf 141303754407986) (lf 121509793849485) (lf 121509793849485)) (node (lf 132507057627309) (lf 7453286328980669349910) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 9961593097067841052678) (lf 1135014319085289502) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 12416639155) (lf 9298122879135705120814) (lf 12416639155) (lf 12416639155)) (node (lf 8929206034056162730178) (lf 7231754255613330292744) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 140204444672215) (lf 1107996570014007332) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 10256632915856673923078) (lf 9371720692151699734552) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 12685058205) (lf 9298239989218691383372) (lf 12685058205) (lf 12685058205)) (node (lf 14564368585) (lf 134149546344456) (lf 14564368585) (lf 14564368585)) (node (lf 1153061709118619870) (lf 137452107808836) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 270361) (lf 8855419025868775440412) (lf 270361) (lf 270361)) (node (lf 125907840344261) (lf 17248124940) (lf 125907840344261) (lf 125907840344261)) (node (lf 14967038111) (lf 9003074034455920082956) (lf 14967038111) (lf 14967038111)) (lf 3359007))) (node (node (node (lf 79791760605864921497911300) (lf 3244397) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11879702673) (lf 9297969755648862617644) (lf 11879702673) (lf 11879702673)) (node (lf 6375989263) (lf 1126007669787672644) (lf 6375989263) (lf 6375989263)) (node (lf 7583948847) (lf 1062958373777801238) (lf 7583948847) (lf 7583948847))) (node (node (lf 1187857) (lf 6715299469142098378768) (lf 1187857) (lf 1187857)) (node (lf 3825639465) (lf 9298140896832749518900) (lf 3825639465) (lf 3825639465)) (node (lf 14832804051) (lf 7231799291609604079624) (lf 14832804051) (lf 14832804051)) (node (lf 1153058410315055288) (lf 8707746006181656166450) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 963870386017198226) (lf 6198817663272125448220) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 12819325103) (lf 9150666042126304673878) (lf 12819325103) (lf 12819325103)) (node (lf 121510733439179) (lf 891795198986862604) (lf 121510733439179) (lf 121510733439179)) (node (lf 3219847) (lf 15839314028) (lf 3219847) (lf 3219847))) (node (node (lf 125906229469349) (lf 7379472335485979164702) (lf 125906229469349) (lf 125906229469349)) (node (lf 114912455614661) (lf 945844441963970574) (lf 114912455614661) (lf 114912455614661)) (node (lf 1827037) (lf 8707601871202370748430) (lf 1827037) (lf 1827037)) (lf 3309867))) (node (node (node (lf 42332338626565) (lf 3506553) (lf 42332338626565) (lf 42332338626565)) (node (lf 102816619585683) (lf 9371900847131911159852) (lf 102816619585683) (lf 102816619585683)) (node (lf 5436465225) (lf 13557309514) (lf 5436465225) (lf 5436465225)) (node (lf 16577880243) (lf 16510009366) (lf 16577880243) (lf 16577880243))) (node (node (lf 7674638256168252850312) (lf 9371765723749927010320) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 1531963) (lf 8043699252721969889338) (lf 1531963) (lf 1531963)) (node (lf 119311441748119) (lf 9224110701968642834440) (lf 119311441748119) (lf 119311441748119)) (node (lf 140204578791643) (lf 115460666966066) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 6107389983) (lf 6862945485923151052828) (lf 6107389983) (lf 6107389983)) (node (lf 466993) (lf 141303619682337) (lf 466993) (lf 466993)) (node (lf 8389369947) (lf 891810592149880844) (lf 8389369947) (lf 8389369947)) (node (lf 3211529) (lf 137452510462026) (lf 3211529) (lf 3211529))) (node (node (lf 12416524453) (lf 9371765731446508404766) (lf 12416524453) (lf 12416524453)) (node (lf 120410416455883) (lf 1157554856673509398) (lf 120410416455883) (lf 120410416455883)) (node (lf 1990885) (lf 1107993270002679822) (lf 1990885) (lf 1990885)) (lf 3350935))) (node (node (node (lf 112711552835723) (lf 3383707) (lf 112711552835723) (lf 112711552835723)) (node (lf 12685058227) (lf 7822257252446690033710) (lf 12685058227) (lf 12685058227)) (node (lf 16174948553) (lf 17248911468) (lf 16174948553) (lf 16174948553)) (node (lf 139104933028021) (lf 7453367401470543560740) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 14295670937) (lf 6420178589958019465240) (lf 14295670937) (lf 14295670937)) (node (lf 1548349) (lf 9372080998813587701818) (lf 1548349) (lf 1548349)) (node (lf 9076798002144061472918) (lf 909835985507401736) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 114852675792889672658288700) (lf 135253219377220) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 6375596055) (lf 7379535384781250838556) (lf 6375596055) (lf 6375596055)) (node (lf 2105521) (lf 135250735857672) (lf 2105521) (lf 2105521)) (node (lf 14832738461) (lf 1062958373106712588) (lf 14832738461) (lf 14832738461)) (node (lf 3375385) (lf 16779231354) (lf 3375385) (lf 3375385))) (node (node (lf 97318390243469) (lf 9298059819944828796958) (lf 97318390243469) (lf 97318390243469)) (node (lf 59928551710789) (lf 1157559255659610148) (lf 59928551710789) (lf 59928551710789)) (node (lf 137454793089226) (lf 137448483930126) (lf 137454793089226) (lf 137454793089226)) (lf 3539273)))) (node (node (node (node (lf 1543577607) (lf 3473749) (lf 1543577607) (lf 1543577607)) (node (lf 1450033) (lf 8043618178033072422952) (lf 1450033) (lf 1450033)) (node (lf 130306155323533) (lf 108864805544004) (lf 130306155323533) (lf 130306155323533)) (node (lf 139104127393965) (lf 9002812831175090257942) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 113809185431691) (lf 1135017070347386952) (lf 113809185431691) (lf 113809185431691)) (node (lf 12819292339) (lf 9371927869829187059758) (lf 12819292339) (lf 12819292339)) (node (lf 8929206034056095482002) (lf 9002641686692668473352) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 135805995245751) (lf 1108000968060583972) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 87421443301523) (lf 7527109335172172431384) (lf 87421443301523) (lf 87421443301523)) (node (lf 16980091037) (lf 9298140911126400680014) (lf 16980091037) (lf 16980091037)) (node (lf 14564270233) (lf 1108015259832909832) (lf 14564270233) (lf 14564270233)) (node (lf 2105473) (lf 1126035159927177284) (lf 2105473) (lf 2105473))) (node (node (lf 1319065) (lf 9372026939125384740892) (lf 1319065) (lf 1319065)) (node (lf 954875284611965122) (lf 1157559254048997388) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 778333) (lf 6051207674188580175886) (lf 778333) (lf 778333)) (lf 3227941))) (node (node (node (lf 110512261243017) (lf 3441009) (lf 110512261243017) (lf 110512261243017)) (node (lf 16174686381) (lf 8043618180232095678508) (lf 16174686381) (lf 16174686381)) (node (lf 114912858267791) (lf 115462009790546) (lf 114912858267791) (lf 114912858267791)) (node (lf 8523472943) (lf 111060741341206) (lf 8523472943) (lf 8523472943))) (node (node (lf 26939175854089) (lf 8043483056850111528976) (lf 26939175854089) (lf 26939175854089)) (node (lf 8120639529) (lf 8043618185729653817398) (lf 8120639529) (lf 8120639529)) (node (lf 134704738771141) (lf 82472499068936) (lf 134704738771141) (lf 134704738771141)) (node (lf 69827377979451) (lf 945864785345003570) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 10330573028833030774806) (lf 6715326497336932417564) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 12819292319) (lf 9150666044325327929434) (lf 12819292319) (lf 12819292319)) (node (lf 138003676356819) (lf 1107967981100646412) (lf 138003676356819) (lf 138003676356819)) (node (lf 3285391) (lf 1099008064738984044) (lf 3285391) (lf 3285391))) (node (node (lf 125356406538405) (lf 8855211861385427648542) (lf 125356406538405) (lf 125356406538405)) (node (lf 119310502125705) (lf 1062938032275816462) (lf 119310502125705) (lf 119310502125705)) (node (lf 1826977) (lf 7231925395697705566222) (lf 1826977) (lf 1826977)) (lf 3457325))) (node (node (node (lf 24740957888517) (lf 3244411) (lf 24740957888517) (lf 24740957888517)) (node (lf 1089971177462849682) (lf 9150666019036560490540) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 7583965261) (lf 1157559258209747018) (lf 7583965261) (lf 7583965261)) (node (lf 9224480056519836713138) (lf 1108019658819010582) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1728659) (lf 9150666003643397701648) (lf 1728659) (lf 1728659)) (node (lf 483379) (lf 8043708259921224646714) (lf 483379) (lf 483379)) (node (lf 122609976631447) (lf 7748434226463977652232) (lf 122609976631447) (lf 122609976631447)) (node (lf 138004481663163) (lf 129754318340146) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 155037179789342) (lf 8043555121041219354652) (lf 155037179789342) (lf 155037179789342)) (node (lf 1564857) (lf 725156514947497992) (lf 1564857) (lf 1564857)) (node (lf 6241820701) (lf 8707664920497642422284) (lf 6241820701) (lf 6241820701)) (node (lf 3211535) (lf 9224471026222716846154) (lf 3211535) (lf 3211535))) (node (node (lf 828759099802157192) (lf 7822257243650597011486) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 120410282221707) (lf 1157522971775352868) (lf 120410282221707) (lf 120410282221707)) (node (lf 1990851) (lf 1062958373240930318) (lf 1990851) (lf 1990851)) (lf 3473729))) (node (node (node (lf 112711552966797) (lf 878288799225069596) (lf 112711552966797) (lf 112711552966797)) (node (lf 16443154611) (lf 9371783754641110941742) (lf 16443154611) (lf 16443154611)) (node (lf 1522266157846528083) (lf 16778535034) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 139104664461525) (lf 9224254832549881741348) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 116560313385106) (lf 7379409281792660979736) (lf 116560313385106) (lf 116560313385106)) (node (lf 8389107771) (lf 9372081006510169096264) (lf 8389107771) (lf 8389107771)) (node (lf 8120901719) (lf 1098987169857306632) (lf 8120901719) (lf 8120901719)) (node (lf 139105067245789) (lf 8707773037675025088580) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 34636696838159) (lf 8855274910680699322396) (lf 34636696838159) (lf 34636696838159)) (node (lf 1630403) (lf 1157507577001721868) (lf 1630403) (lf 1630403)) (node (lf 8523604059) (lf 7748542315054057996300) (lf 8523604059) (lf 8523604059)) (lf 3490073)) (node (node (lf 130304812884133) (lf 9371864810638310735902) (lf 130304812884133) (lf 130304812884133)) (node (lf 44535388872717) (lf 882803394304573490) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129722466349) (lf 6567779563046216957974) (lf 62129722466349) (lf 62129722466349)) (lf 3260747))))) (node (node (node (node (node (lf 1204363) (lf 3490125) (lf 1204363) (lf 1204363)) (node (lf 1062946280693858444) (lf 8043735266125826129950) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 114912724082885) (lf 945853789087875122) (lf 114912724082885) (lf 114912724082885)) (node (lf 132507057873101) (lf 90170020102166) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 918828892453732493) (lf 981891931620196380) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 16443154597) (lf 8855364992568851546158) (lf 16443154597) (lf 16443154597)) (node (lf 133605092925651) (lf 135256306098292) (lf 133605092925651) (lf 133605092925651)) (node (lf 9298276040563618382004) (lf 1098987171736354852) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 30238650343447) (lf 8043492068447412797464) (lf 30238650343447) (lf 30238650343447)) (node (lf 8389107757) (lf 8855392030659290234956) (lf 8389107757) (lf 8389107757)) (node (lf 8120901705) (lf 1107996568134959112) (lf 8120901705) (lf 8120901705)) (node (lf 9445872510601273245884) (lf 8707809066472044118084) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 999887088878010510) (lf 8043699236229295472668) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 42336097181701) (lf 882794047046451212) (lf 42336097181701) (lf 42336097181701)) (node (lf 8523603999) (lf 115458116829196) (lf 8523603999) (lf 8523603999)) (lf 3293467))) (node (node (node (lf 22541129293829) (lf 3408225) (lf 22541129293829) (lf 22541129293829)) (node (lf 3288702993) (lf 7527055302971760164908) (lf 3288702993) (lf 3288702993)) (node (lf 8707854109071898132676) (lf 13154656324) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 9298226494919463764140) (lf 7748515298953851863062) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 113810124955787) (lf 1135023667417153620) (lf 113810124955787) (lf 113810124955787)) (node (lf 16577454263) (lf 9372062977818008420398) (lf 16577454263) (lf 16577454263)) (node (lf 12544308438262711230546) (lf 7231763262812585050120) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 1144050661371592886) (lf 137449960325156) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 118209782161559) (lf 8855274908481676066840) (lf 118209782161559) (lf 118209782161559)) (node (lf 8523341883) (lf 9372062995410194464846) (lf 8523341883) (lf 8523341883)) (node (lf 8255152219) (lf 891790800940285964) (lf 8255152219) (lf 8255152219)) (node (lf 2105599) (lf 135253487829066) (lf 2105599) (lf 2105599))) (node (node (lf 10773132750418941878276) (lf 6862945487022662680606) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 963883583378350274) (lf 738678859104550926) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 1056861) (lf 9224047654872394416142) (lf 1056861) (lf 1056861)) (lf 3424553))) (node (node (node (lf 900812294652559497) (lf 3277173) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 32439284441139) (lf 8855355984270085161004) (lf 32439284441139) (lf 32439284441139)) (node (lf 999913480378728646) (lf 141303083483244) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 1153054011597390000) (lf 115458787917846) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 82209907429036952849055752) (lf 7526983229984559317008) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 16711622839) (lf 9371900852629469298742) (lf 16711622839) (lf 16711622839)) (node (lf 16443416773) (lf 7231862342004387381256) (lf 16443416773) (lf 16443416773)) (node (lf 1702429936633724986) (lf 1126008770440151090) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 14563877015) (lf 7822131141761518780444) (lf 14563877015) (lf 14563877015)) (node (lf 9371806279240076607646) (lf 9298276037806919712880) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 1126021967399051474) (lf 7453223273088327909388) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 3416479) (lf 8707809069770579001418) (lf 3416479) (lf 3416479))) (node (node (lf 1491112) (lf 7600842271570151194654) (lf 1491112) (lf 1491112)) (node (lf 972891882211803272) (lf 1125988427059118094) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 1777873) (lf 9002812826777043746830) (lf 1777873) (lf 1777873)) (lf 3309875))) (node (node (node (lf 9887797121270329483268) (lf 3391869) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 33538661834789) (lf 7822230230848925761582) (lf 33538661834789) (lf 33538661834789)) (node (lf 14027448525) (lf 1157554860700041298) (lf 14027448525) (lf 14027448525)) (node (lf 68727329169461) (lf 7453286336677250744356) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 12147957907) (lf 6346382606463792283672) (lf 12147957907) (lf 12147957907)) (node (lf 138001528610995) (lf 8855419042361449857082) (lf 138001528610995) (lf 138001528610995)) (node (lf 122609976533143) (lf 9224173752363426136072) (lf 122609976533143) (lf 122609976533143)) (node (lf 9298289549712696230074) (lf 1108015262651482162) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 12684861581) (lf 8855220867485170778140) (lf 12684861581) (lf 12684861581)) (node (lf 1548465) (lf 108862456791048) (lf 1548465) (lf 1548465)) (node (lf 14832853197) (lf 7748515293456293724172) (lf 14832853197) (lf 14832853197)) (node (lf 3440913) (lf 1108015264798965842) (lf 3440913) (lf 3440913))) (node (node (lf 19998916654) (lf 9297996769550045495326) (lf 19998916654) (lf 19998916654)) (node (lf 8043708269824413548682) (lf 1157536165915082788) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16443547845) (lf 115458251046926) (lf 16443547845) (lf 16443547845)) (lf 3227973)))) (node (node (node (node (lf 872488965) (lf 3195219) (lf 872488965) (lf 872488965)) (node (lf 1433647) (lf 9298140884738121613342) (lf 1433647) (lf 1433647)) (node (lf 130305886871749) (lf 1157554858552557618) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104396091621) (lf 9224110709665224228886) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 43433863553039) (lf 954870333990141982) (lf 43433863553039) (lf 43433863553039)) (node (lf 11437260579666835947542) (lf 9150539919346505515054) (lf 11437260579666835947542) (lf 11437260579666835947542)) (node (lf 120410953375891) (lf 5239505895649074839560) (lf 120410953375891) (lf 120410953375891)) (node (lf 140204444672243) (lf 111061680865316) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 47830836371463) (lf 9371657641756916432920) (lf 47830836371463) (lf 47830836371463)) (node (lf 12685107357) (lf 9298140910026889052236) (lf 12685107357) (lf 12685107357)) (node (lf 14564384969) (lf 9002956938666584981512) (lf 14564384969) (lf 14564384969)) (node (lf 140204578889919) (lf 129755526299716) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 1318945) (lf 8043708243428550230044) (lf 1318945) (lf 1318945)) (node (lf 1459212463588810756) (lf 945844441829752844) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 14967070879) (lf 134149814779916) (lf 14967070879) (lf 14967070879)) (lf 3473693))) (node (node (node (lf 40133852274697) (lf 3514795) (lf 40133852274697) (lf 40133852274697)) (node (lf 7583703057) (lf 9371729710346070769708) (lf 7583703057) (lf 7583703057)) (node (lf 1695823) (lf 1098986072023400516) (lf 1695823) (lf 1695823)) (node (lf 925743) (lf 909835986446925846) (lf 925743) (lf 925743))) (node (node (lf 927837190414786698) (lf 1144052856904466556) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 3825655861) (lf 8855355988668131672116) (lf 3825655861) (lf 3825655861)) (node (lf 14564368595) (lf 8707502788712033533960) (lf 14564368595) (lf 14564368595)) (node (lf 13872528070710125068344) (lf 7453367409167124955186) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 118209782210711) (lf 9371927857734559154200) (lf 118209782210711) (lf 118209782210711)) (node (lf 8523341871) (lf 9372026969911710318676) (lf 8523341871) (lf 8523341871)) (node (lf 6107586635) (lf 1107963583054069772) (lf 6107586635) (lf 6107586635)) (node (lf 3162371) (lf 1098993771087822930) (lf 3162371) (lf 3162371))) (node (node (lf 1315079681447600132) (lf 8043537107742221467678) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 1646665) (lf 108862456840206) (lf 1646665) (lf 1646665)) (node (lf 1056849) (lf 7453223274187839537166) (lf 1056849) (lf 1056849)) (lf 3195179))) (node (node (node (lf 111060205011083) (lf 3424633) (lf 111060205011083) (lf 111060205011083)) (node (lf 102816619602099) (lf 8043735273822407524396) (lf 102816619602099) (lf 102816619602099)) (node (lf 999913480378695822) (lf 137452242083962) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 16443662515) (lf 9224317875248083648534) (lf 16443662515) (lf 16443662515))) (node (node (lf 114908697043081) (lf 9371720687753653223440) (lf 114908697043081) (lf 114908697043081)) (node (lf 12416524441) (lf 9372062982216054931510) (lf 12416524441) (lf 12416524441)) (node (lf 52232641470487) (lf 8707601867903835865096) (lf 52232641470487) (lf 52232641470487)) (node (lf 140204713140411) (lf 9002920932959310135346) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 3959676957) (lf 9150296715071022415900) (lf 3959676957) (lf 3959676957)) (node (lf 499769) (lf 88520082333708) (lf 499769) (lf 499769)) (node (lf 1810525) (lf 1107975677682155532) (lf 1810525) (lf 1810525)) (node (lf 3547567) (lf 129755928952906) (lf 3547567) (lf 3547567))) (node (node (lf 1333096279248805896) (lf 8043591150937750011934) (lf 1333096279248805896) (lf 1333096279248805896)) (node (lf 181424653697099) (lf 909815645481811990) (lf 181424653697099) (lf 181424653697099)) (node (lf 1712289) (lf 7453367389375915655182) (lf 1712289) (lf 1712289)) (lf 3359031))) (node (node (node (lf 112709673787531) (lf 3506557) (lf 112709673787531) (lf 112709673787531)) (node (lf 11363716799950966136868) (lf 9371756733043346669614) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 14027432137) (lf 1126015366369067090) (lf 14027432137) (lf 14027432137)) (node (lf 139104664576181) (lf 1107983375874277412) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 14295670931) (lf 8043483061248158040088) (lf 14295670931) (lf 14295670931)) (node (lf 137451705696443) (lf 9150666026733141884986) (lf 137451705696443) (lf 137451705696443)) (node (lf 8191327264458147414166) (lf 107761266884616) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 68727732084797) (lf 13289160772) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 1302559) (lf 7896026204447548293148) (lf 1302559) (lf 1302559)) (node (lf 1515681) (lf 17248092168) (lf 1515681) (lf 1515681)) (node (lf 16980353237) (lf 909835985775837196) (lf 16980353237) (lf 16980353237)) (node (lf 3211543) (lf 137454792163436) (lf 3211543) (lf 3211543))) (node (node (lf 7315234829) (lf 7896107270340352737310) (lf 7315234829) (lf 7315234829)) (node (lf 1679437) (lf 17248321572) (lf 1679437) (lf 1679437)) (node (lf 16846266603) (lf 129751902421006) (lf 16846266603) (lf 16846266603)) (lf 3408201)))) (node (node (node (node (lf 4630618117) (lf 3342675) (lf 4630618117) (lf 4630618117)) (node (lf 11879702671) (lf 9372026940224896368670) (lf 11879702671) (lf 11879702671)) (node (lf 130305886871693) (lf 1125997774183022642) (lf 130305886871693) (lf 130305886871693)) (node (lf 139104127590605) (lf 7748434234160559046678) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 9961593105863934074886) (lf 1144021519950659638) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 135802102669491) (lf 8855419035764380090414) (lf 135802102669491) (lf 135802102669491)) (node (lf 8043744303020015894674) (lf 891789701160206344) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 140204444672183) (lf 9224281854147646013476) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 10256777031044749778950) (lf 6862972505321892069400) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 16980091061) (lf 9372026965513663807564) (lf 16980091061) (lf 16980091061)) (node (lf 16711885013) (lf 16509894664) (lf 16711885013) (lf 16711885013)) (node (lf 1153061709118619838) (lf 1108015263859441732) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 270353) (lf 9150566931048665137180) (lf 270353) (lf 270353)) (node (lf 125908377215173) (lf 1062938032141598732) (lf 125908377215173) (lf 125908377215173)) (node (lf 17114587343) (lf 1108015260101345292) (lf 17114587343) (lf 17114587343)) (lf 3408159))) (node (node (node (lf 92919001391241) (lf 3309933) (lf 92919001391241) (lf 92919001391241)) (node (lf 16174686383) (lf 9371756731943835041836) (lf 16174686383) (lf 16174686383)) (node (lf 12322848423588720623630) (lf 1157562556342026308) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 1040463) (lf 1098987170796830742) (lf 1040463) (lf 1040463))) (node (node (lf 9346855575561) (lf 7895891089861657165840) (lf 9346855575561) (lf 9346855575561)) (node (lf 3825639449) (lf 9298239976024551850036) (lf 3825639449) (lf 3825639449)) (node (lf 134704470319301) (lf 891795198718427144) (lf 134704470319301) (lf 134704470319301)) (node (lf 1153058410180837560) (lf 1107993272418598962) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 963870386419859607) (lf 6346391615862070296604) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 12819325087) (lf 9372026971011221946454) (lf 12819325087) (lf 12819325087)) (node (lf 138003542139091) (lf 7453160222693544607756) (lf 138003542139091) (lf 138003542139091)) (node (lf 3227907) (lf 16376184948) (lf 3227907) (lf 3227907))) (node (node (lf 125906229502117) (lf 7527046288075924013086) (lf 125906229502117) (lf 125906229502117)) (node (lf 119310502125765) (lf 1157540562485264398) (lf 119310502125765) (lf 119310502125765)) (node (lf 1827033) (lf 9002749776382260445198) (lf 1827033) (lf 1827033)) (lf 3326251))) (node (node (node (lf 24740957921293) (lf 3539321) (lf 24740957921293) (lf 24740957921293)) (node (lf 133602945163411) (lf 8855419034664868462636) (lf 133602945163411) (lf 133602945163411)) (node (lf 7583965263) (lf 17248632906) (lf 7583965263) (lf 7583965263)) (node (lf 16846315731) (lf 137449020801046) (lf 16846315731) (lf 16846315731))) (node (node (lf 7674638256168252833928) (lf 8043618164838932889616) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 499771) (lf 8855355991966666555450) (lf 499771) (lf 499771)) (node (lf 135804250415303) (lf 7231925392399170682888) (lf 135804250415303) (lf 135804250415303)) (node (lf 140204578791611) (lf 8707809056576439468082) (lf 140204578791611) (lf 140204578791611))) (node (node (lf 155035032076316) (lf 8043537106642709839900) (lf 155035032076316) (lf 155035032076316)) (node (lf 1056825) (lf 17248993313) (lf 1056825) (lf 1056825)) (node (lf 6241869853) (lf 7453286323483111211020) (lf 6241869853) (lf 6241869853)) (node (lf 3178765) (lf 9003074068540780544074) (lf 3178765) (lf 3178765))) (node (node (lf 11342749833) (lf 7379535385880762466334) (lf 11342749833) (lf 11342749833)) (node (lf 129206509478091) (lf 1157559254720086038) (lf 129206509478091) (lf 129206509478091)) (node (lf 1876163) (lf 9224254820455253835790) (lf 1876163) (lf 1876163)) (lf 3375425))) (node (node (node (lf 95118293082253) (lf 3506559) (lf 95118293082253) (lf 95118293082253)) (node (lf 134702859460787) (lf 8043618181331607306286) (lf 134702859460787) (lf 134702859460787)) (node (lf 14027399313) (lf 16375881844) (lf 14027399313) (lf 14027399313)) (node (lf 136905641205973) (lf 7748515306650433257508) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 14295670941) (lf 6641539518842936737816) (lf 14295670941) (lf 14295670941)) (node (lf 4094124085) (lf 9371864833728054919240) (lf 4094124085) (lf 4094124085)) (node (lf 9076798001593970114710) (lf 945864782526431240) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 114852675792889672121417788) (lf 1126008771648110660) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 4228112399) (lf 7527109337371195686940) (lf 4228112399) (lf 4228112399)) (node (lf 2105505) (lf 1125988426656464904) (lf 2105505) (lf 2105505)) (node (lf 16980353181) (lf 1098987170125742092) (lf 16980353181) (lf 16980353181)) (node (lf 3408153) (lf 1126035162611531884) (lf 3408153) (lf 3408153))) (node (node (lf 130304007577765) (lf 8043699237328807100446) (lf 130304007577765) (lf 130304007577765)) (node (lf 42336231399437) (lf 135250937389092) (lf 42336231399437) (lf 42336231399437)) (node (lf 1941613) (lf 1108019658282139662) (lf 1941613) (lf 1941613)) (lf 3162443)))) (node (node (node (node (lf 1543626759) (lf 3539285) (lf 1543626759) (lf 1543626759)) (node (lf 3288719405) (lf 9371864816135868874792) (lf 3288719405) (lf 3288719405)) (node (lf 130306960629957) (lf 909834887673495620) (lf 130306960629957) (lf 130306960629957)) (node (lf 9298240007368016167116) (lf 1107983374934753302) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 96217938927759) (lf 963882483530252364) (lf 96217938927759) (lf 96217938927759)) (node (lf 12282388631) (lf 9150666020136072118318) (lf 12282388631) (lf 12282388631)) (node (lf 1744981) (lf 1107962483273990152) (lf 1744981) (lf 1744981)) (node (lf 140204310192311) (lf 9224317882944665042980) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 100615582834835) (lf 7600896311467144855576) (lf 100615582834835) (lf 100615582834835)) (node (lf 1564735) (lf 9371927887421373104206) (lf 1564735) (lf 1564735)) (node (lf 16711884953) (lf 9224434961141814099976) (lf 16711884953) (lf 16711884953)) (node (lf 1056895) (lf 945866985710436426) (lf 1056895) (lf 1056895))) (node (node (lf 1319057) (lf 9372080982320913285148) (lf 1319057) (lf 1319057)) (node (lf 1026932878649893058) (lf 141303754096652) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 778329) (lf 6567716508253387145230) (lf 778329) (lf 778329)) (lf 3260709))) (node (node (node (lf 92369178460297) (lf 3457393) (lf 92369178460297) (lf 92369178460297)) (node (lf 11879653521) (lf 9297996777246626889772) (lf 11879653521) (lf 11879653521)) (node (lf 122609439695047) (lf 1622177) (lf 122609439695047) (lf 122609439695047)) (node (lf 13577380161132188794928) (lf 8707773012386257649686) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 44531361898505) (lf 9371648630159615164432) (lf 44531361898505) (lf 44531361898505)) (node (lf 8120639513) (lf 9371783759039157452854) (lf 8120639513) (lf 8120639513)) (node (lf 14564368581) (lf 9002686722688942260232) (lf 14564368581) (lf 14564368581)) (node (lf 68727731871803) (lf 13289013298) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 84628054252200188107210760) (lf 6862900449926877265948) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 17114325175) (lf 9298239996915272777818) (lf 17114325175) (lf 17114325175)) (node (lf 138003676356811) (lf 9224047653772882788364) (lf 138003676356811) (lf 138003676356811)) (node (lf 3293443) (lf 1126029662503256172) (lf 3293443) (lf 3293443))) (node (node (lf 125356406571173) (lf 9297933719155262193694) (lf 125356406571173) (lf 125356406571173)) (node (lf 114912455598217) (lf 1157554856136638478) (lf 114912455598217) (lf 114912455598217)) (node (lf 1810649) (lf 891810592284098574) (lf 1810649) (lf 1810649)) (lf 3506477))) (node (node (node (lf 42333143932933) (lf 3277179) (lf 42333143932933) (lf 42333143932933)) (node (lf 1089973376486105234) (lf 9372026947921477763116) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 5436448785) (lf 1157562556744679498) (lf 5436448785) (lf 5436448785)) (node (lf 2007157) (lf 9224470997635414523926) (lf 2007157) (lf 2007157))) (node (node (lf 12013723795) (lf 9372026932528314974224) (lf 12013723795) (lf 12013723795)) (node (lf 8254873651) (lf 8855364999165921312826) (lf 8254873651) (lf 8254873651)) (node (lf 135804116164807) (lf 97865662087176) (lf 135804116164807) (lf 135804116164807)) (node (lf 9372081034555501134042) (lf 134152364916786) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 1286173) (lf 9297933718055750565916) (lf 1286173) (lf 1286173)) (node (lf 1564849) (lf 1157502079175065608) (lf 1564849) (lf 1564849)) (node (lf 8389369933) (lf 1107983374263664652) (lf 8389369933) (lf 8389369933)) (node (lf 3244303) (lf 1126035160329830474) (lf 3244303) (lf 3244303))) (node (node (lf 3959808045) (lf 7896044219945569435678) (lf 3959808045) (lf 3959808045)) (node (lf 129206375243915) (lf 882795697723179044) (lf 129206375243915) (lf 129206375243915)) (node (lf 133056612303042) (lf 1098987170259959822) (lf 133056612303042) (lf 133056612303042)) (lf 3506497))) (node (node (node (lf 774704907479523466) (lf 878304192388087836) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 12416622757) (lf 8855355985369596788782) (lf 12416622757) (lf 12416622757)) (node (lf 185823237144659) (lf 17249026170) (lf 185823237144659) (lf 185823237144659)) (node (lf 139104664461493) (lf 909835987386449956) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 116560313417874) (lf 7526983234382605828120) (lf 116560313417874) (lf 116560313417874)) (node (lf 4094074925) (lf 8855365009061525962828) (lf 4094074925) (lf 4094074925)) (node (lf 5973401625) (lf 7748542312855034740744) (lf 5973401625) (lf 5973401625)) (node (lf 139104664527069) (lf 9002920942854914785348) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 52231030431767) (lf 9150422815860589019164) (lf 52231030431767) (lf 52231030431767)) (node (lf 1663171) (lf 738678858970333196) (lf 1663171) (lf 1663171)) (node (lf 6376087583) (lf 111060070252556) (lf 6376087583) (lf 6376087583)) (lf 3522841)) (node (node (lf 130303739076749) (lf 8043708244528061857822) (lf 130303739076749) (lf 130303739076749)) (node (lf 59928551661581) (lf 1157532868319674418) (lf 59928551661581) (lf 59928551661581)) (node (lf 68726792233005) (lf 7231862349700968775702) (lf 68726792233005) (lf 68726792233005)) (lf 3293515))))) (node (node (node (node (node (lf 1597579) (lf 3539277) (lf 1597579) (lf 1597579)) (node (lf 1062952877965025420) (lf 8043744273325080887326) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 130306155323595) (lf 1157540564901183538) (lf 130306155323595) (lf 130306155323595)) (node (lf 132507057873069) (lf 8707601875600417259542) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1171471) (lf 878304192522305566) (lf 1171471) (lf 1171471)) (node (lf 9002857885867424759972) (lf 9150512897748741242926) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 118211795902611) (lf 141303754948724) (lf 118211795902611) (lf 118211795902611)) (node (lf 9150688575524852891828) (lf 135253219115044) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 47830836387863) (lf 8855148807692109463576) (lf 47830836387863) (lf 47830836387863)) (node (lf 8389107741) (lf 9371900864724097204300) (lf 8389107741) (lf 8389107741)) (node (lf 5973286937) (lf 9224281838754483224584) (lf 5973286937) (lf 5973286937)) (node (lf 2089087) (lf 9002956971651933814852) (lf 2089087) (lf 2089087))) (node (node (lf 999903581619609750) (lf 8855355975473992138780) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 46734412128261) (lf 1157532865769537548) (lf 46734412128261) (lf 46734412128261)) (node (lf 14967070935) (lf 8707809035685718540300) (lf 14967070935) (lf 14967070935)) (lf 3326235))) (node (node (node (lf 40133315338245) (lf 3440993) (lf 40133315338245) (lf 40133315338245)) (node (lf 7583703085) (lf 7600842279266732589100) (lf 7583703085) (lf 7583703085)) (node (lf 8117504253868195217548) (lf 17248583748) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 9298240007367613317292) (lf 107762206408726) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 113811198697611) (lf 1135024766928781398) (lf 113811198697611) (lf 113811198697611)) (node (lf 16577388695) (lf 9372080992216517935150) (lf 16577388695) (lf 16577388695)) (node (lf 12544308438262509879364) (lf 891790800671850504) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 1144050111280234678) (lf 1108015261711958052) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 100615985488019) (lf 9371864807339775852568) (lf 100615985488019) (lf 100615985488019)) (node (lf 4228309023) (lf 9372081009808703979598) (lf 4228309023) (lf 4228309023)) (node (lf 6376087635) (lf 7748272099076415275020) (lf 6376087635) (lf 6376087635)) (node (lf 2105597) (lf 1126010970805583946) (lf 2105597) (lf 2105597))) (node (node (lf 1315079681447624741) (lf 7379454321087469649950) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 113263121064130) (lf 801729253887852558) (lf 113263121064130) (lf 113263121064130)) (node (lf 729169) (lf 6567779558648170446862) (lf 729169) (lf 729169)) (lf 3457321))) (node (node (node (lf 9597722763) (lf 3342709) (lf 9597722763) (lf 9597722763)) (node (lf 168228903354419) (lf 9371864818334892130348) (lf 168228903354419) (lf 168228903354419)) (node (lf 8191291231262545068174) (lf 141303620354164) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16577896691) (lf 8707809041183276679190) (lf 16577896691) (lf 16577896691))) (node (node (lf 79724190736521) (lf 7895918111459421437968) (lf 79724190736521) (lf 79724190736521)) (node (lf 12416622761) (lf 9371909859828724056118) (lf 12416622761) (lf 12416622761)) (node (lf 9003002018649834406084) (lf 891802895299936264) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 140204713140467) (lf 7748542335944778924082) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 12416393353) (lf 7895918118056491204636) (lf 12416393353) (lf 12416393353)) (node (lf 516157) (lf 9372063014101892137072) (lf 516157) (lf 516157)) (node (lf 1126021967399051466) (lf 7748371178268217606156) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 3449251) (lf 9002956974950468698186) (lf 3449251) (lf 3449251))) (node (node (lf 1491118) (lf 8043564129339985739806) (lf 1491118) (lf 1491118)) (node (lf 1663051) (lf 1157562552718147598) (lf 1663051) (lf 1663051)) (node (lf 2105561) (lf 1107983374397882382) (lf 2105561) (lf 2105561)) (lf 3326259))) (node (node (node (lf 9887797121271134789636) (lf 3416479) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 64324987412517) (lf 8855247898978539700270) (lf 64324987412517) (lf 64324987412517)) (node (lf 14027448521) (lf 1157559258746617938) (lf 14027448521) (lf 14027448521)) (node (lf 1675407239156768852) (lf 7748434241857140441124) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 14295441555) (lf 6715317487938654404632) (lf 14295441555) (lf 14295441555)) (node (lf 104466222637234) (lf 9150566947541339553850) (lf 104466222637234) (lf 104466222637234)) (node (lf 135804653068439) (lf 891820487486242824) (lf 135804653068439) (lf 135804653068439)) (node (lf 9372076526007534436538) (lf 1126035158719217714) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 14832345229) (lf 9371729701549977747484) (lf 14832345229) (lf 14832345229)) (node (lf 1548449) (lf 909815644542287880) (lf 1548449) (lf 1548449)) (node (lf 16980353243) (lf 107761535320076) (lf 16980353243) (lf 16980353243)) (node (lf 3457297) (lf 1126035160866701394) (lf 3457297) (lf 3457297))) (node (node (lf 1417261) (lf 9371783745845017919518) (lf 1417261) (lf 1417261)) (node (lf 8634004080183119200394) (lf 945846092506480676) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16443547813) (lf 8707809036785230168078) (lf 16443547813) (lf 16443547813)) (lf 3260741)))) (node (node (node (node (lf 2483101701) (lf 3227987) (lf 2483101701) (lf 2483101701)) (node (lf 4228243471) (lf 9371927861033094037534) (lf 4228243471) (lf 4228243471)) (node (lf 112713566560397) (lf 1157559256599134258) (lf 112713566560397) (lf 112713566560397)) (node (lf 139104396091597) (lf 7231925400095752077334) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 43432789794823) (lf 963877533244899358) (lf 43432789794823) (lf 43432789794823)) (node (lf 11437260579666835947542) (lf 9298113871936450363438) (lf 11437260579666835947542) (lf 11437260579666835947542)) (node (lf 133605092909203) (lf 6051162634893771505672) (lf 133605092909203) (lf 133605092909203)) (node (lf 136905775538391) (lf 8707773020082839044132) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 47832447049751) (lf 6862963498122637312024) (lf 47832447049751) (lf 47832447049751)) (node (lf 16980091067) (lf 9371927886321861476428) (lf 16980091067) (lf 16980091067)) (node (lf 16711885015) (lf 9224317867551502254088) (lf 16711885015) (lf 16711885015)) (node (lf 140204578693311) (lf 134153572876356) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 270367) (lf 8043735265026314502172) (lf 270367) (lf 270367)) (node (lf 1459212463857246212) (lf 1157540562351046668) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 14967038159) (lf 16509927436) (lf 14967038159) (lf 14967038159)) (lf 3490077))) (node (node (node (lf 40134926082057) (lf 3539297) (lf 40134926082057) (lf 40134926082057)) (node (lf 11879702701) (lf 7822230229749414133804) (lf 11879702701) (lf 11879702701)) (node (lf 5436465227) (lf 1157559257807093828) (lf 5436465227) (lf 5436465227)) (node (lf 8523751503) (lf 945864783465955350) (lf 8523751503) (lf 8523751503))) (node (node (lf 927837191354318991) (lf 5829855753602429288464) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 3825655833) (lf 9371864822732938641460) (lf 3825655833) (lf 3825655833)) (node (lf 121510330785989) (lf 6051207670890045292552) (lf 121510330785989) (lf 121510330785989)) (node (lf 136905775554777) (lf 7748515314347014651954) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 819742003801809042) (lf 9372026936926361485336) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 8523341855) (lf 9372081013107238862932) (lf 8523341855) (lf 8523341855)) (node (lf 8255135827) (lf 6051207673089068548108) (lf 8255135827) (lf 8255135827)) (node (lf 3187075) (lf 135254024699986) (lf 3187075) (lf 3187075))) (node (node (lf 99517413531813) (lf 9150341752166807830558) (lf 99517413531813) (lf 99517413531813)) (node (lf 1477229061658452036) (lf 909815644944941070) (lf 1477229061658452036) (lf 1477229061658452036)) (node (lf 663585) (lf 7748371179367729233934) (lf 663585) (lf 663585)) (lf 3244331))) (node (node (node (lf 1155085) (lf 3449251) (lf 1155085) (lf 1155085)) (node (lf 100617462112403) (lf 9150539918246993887276) (lf 100617462112403) (lf 100617462112403)) (node (lf 999912930287337614) (lf 945866983227408458) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16846348531) (lf 129752439291926) (lf 16846348531) (lf 16846348531))) (node (node (lf 7674566190327676371080) (lf 9371729694952907980816) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 16711622825) (lf 9372080996614564446262) (lf 16711622825) (lf 16711622825)) (node (lf 1540282755513507862) (lf 9002749773083725561864) (lf 1540282755513507862) (lf 1540282755513507862)) (node (lf 139105067229371) (lf 1107996570953531442) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 6107160605) (lf 9297870667660967264284) (lf 6107160605) (lf 6107160605)) (node (lf 499761) (lf 2105377) (lf 499761) (lf 499761)) (node (lf 6241869909) (lf 9224110704167666089996) (lf 6241869909) (lf 6241869909)) (node (lf 3383707) (lf 134153975529546) (lf 3383707) (lf 3383707))) (node (node (lf 10920724719606218129416) (lf 6863008537417445982238) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 181425459003467) (lf 10805755926) (lf 181425459003467) (lf 181425459003467)) (node (lf 9445732885817342951584) (lf 7748515294555805351950) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3506487))) (node (node (node (lf 95118293049483) (lf 3539325) (lf 95118293049483) (lf 95118293049483)) (node (lf 12416622771) (lf 9371765740242601426990) (lf 12416622771) (lf 12416622771)) (node (lf 16174948557) (lf 1157562557281550418) (lf 16174948557) (lf 16174948557)) (node (lf 134706483601589) (lf 9224173767756588924964) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 12147990681) (lf 6198817661073102192664) (lf 12147990681) (lf 12147990681)) (node (lf 137451571470514) (lf 9298239979323086733370) (lf 137451571470514) (lf 137451571470514)) (node (lf 9076798002144061571222) (lf 1107993269600026632) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 114852675792889672658419804) (lf 1062958376864809028) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 2080563215) (lf 8043600157037493141532) (lf 2080563215) (lf 2080563215)) (node (lf 2105529) (lf 1062938031873163272) (lf 2105529) (lf 2105529)) (node (lf 14832803997) (lf 945864782794866700) (lf 14832803997) (lf 14832803997)) (node (lf 3227927) (lf 16510779508) (lf 3227927) (lf 3227927))) (node (node (lf 59926403915789) (lf 8043681222930297585694) (lf 59926403915789) (lf 59926403915789)) (node (lf 44535388921925) (lf 1157554857613033508) (lf 44535388921925) (lf 44535388921925)) (node (lf 15906726091) (lf 134149948997646) (lf 15906726091) (lf 15906726091)) (lf 3424585)))) (node (node (node (node (lf 4630814725) (lf 3391829) (lf 4630814725) (lf 4630814725)) (node (lf 12819226767) (lf 9372080983420424912926) (lf 12819226767) (lf 12819226767)) (node (lf 130306155323589) (lf 1157562555134066738) (lf 130306155323589) (lf 130306155323589)) (node (lf 139104127590573) (lf 97866601611286) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 9961593105864873598982) (lf 981891933633462330) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 12416639127) (lf 9150566940944269787182) (lf 12416639127) (lf 12416639127)) (node (lf 8929188018558074372242) (lf 7748263089678137262088) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 136905775308983) (lf 115459727441956) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 10256777044238889312262) (lf 8043564126041450856472) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 12684992669) (lf 9372062994310682837068) (lf 12684992669) (lf 12684992669)) (node (lf 14564368537) (lf 137448081276936) (lf 14564368537) (lf 14564368537)) (node (lf 1153061709118423230) (lf 9224434994127162933316) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 1319071) (lf 9298140883638609985564) (lf 1319071) (lf 1319071)) (node (lf 125908377247941) (lf 1157554856002420748) (lf 125908377247941) (lf 125908377247941)) (node (lf 14966972575) (lf 1108019658147921932) (lf 14966972575) (lf 14966972575)) (lf 3490079))) (node (node (node (lf 110511187435657) (lf 3285391) (lf 110511187435657) (lf 110511187435657)) (node (lf 11879686313) (lf 9371765739143089799212) (lf 11879686313) (lf 11879686313)) (node (lf 114912858300615) (lf 111063962566689) (lf 114912858300615) (lf 114912858300615)) (node (lf 1040431) (lf 1126008768561102870) (lf 1040431) (lf 1040431))) (node (node (lf 26939175854093) (lf 5829873768000938803216) (lf 26939175854093) (lf 26939175854093)) (node (lf 8120639541) (lf 9372026952319524274228) (lf 8120639541) (lf 8120639541)) (node (lf 14295916741) (lf 7453160220494521352200) (lf 14295916741) (lf 14295916741)) (node (lf 2056315) (lf 9224254840246463135794) (lf 2056315) (lf 2056315))) (node (node (lf 963870386419851410) (lf 6420178592157042720796) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 17114325179) (lf 9298276023513268551766) (lf 17114325179) (lf 17114325179)) (node (lf 138003542139083) (lf 7748308127873434304524) (lf 138003542139083) (lf 138003542139083)) (node (lf 3252619) (lf 2015430) (lf 3252619) (lf 3252619))) (node (node (lf 98967590600869) (lf 7600833264370896437278) (lf 98967590600869) (lf 98967590600869)) (node (lf 110514274869385) (lf 10805690382) (lf 110514274869385) (lf 110514274869385)) (node (lf 1827025) (lf 1107975677816373262) (lf 1827025) (lf 1827025)) (lf 3391789))) (node (node (node (lf 42333143965709) (lf 3187075) (lf 42333143965709) (lf 42333143965709)) (node (lf 837769598330101906) (lf 9298140892434703007788) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 5436465169) (lf 1062960573539254346) (lf 5436465169) (lf 5436465169)) (node (lf 16846315699) (lf 9003074039953478221846) (lf 16846315699) (lf 16846315699))) (node (node (lf 1237139) (lf 9371864802941729341456) (lf 1237139) (lf 1237139)) (node (lf 8254890043) (lf 9298077849736501100602) (lf 8254890043) (lf 8254890043)) (node (lf 122609976631495) (lf 891810591881445384) (lf 122609976631495) (lf 122609976631495)) (node (lf 140204578660539) (lf 1108000969000108082) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 155037179559964) (lf 6862963500321660567580) (lf 155037179559964) (lf 155037179559964)) (node (lf 96718788214909369626001440) (lf 141304022384673) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6241820749) (lf 7748434228663000907788) (lf 6241820749) (lf 6241820749)) (node (lf 3244301) (lf 1108015264262094922) (lf 3244301) (lf 3244301))) (node (node (lf 11879653513) (lf 7527109338470707314718) (lf 11879653513) (lf 11879653513)) (node (lf 113813212455051) (lf 141303754178582) (lf 113813212455051) (lf 113813212455051)) (node (lf 1990891) (lf 945864782929084430) (lf 1990891) (lf 1990891)) (lf 3408193))) (node (node (node (lf 112710479126669) (lf 3539327) (lf 112710479126669) (lf 112710479126669)) (node (lf 12148170917) (lf 8855274920576303972398) (lf 12148170917) (lf 12148170917)) (node (lf 1728595) (lf 17248977012) (lf 1728595) (lf 1728595)) (node (lf 136905641205941) (lf 107763145932836) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 98966516727954) (lf 6715326495137909162008) (lf 98966516727954) (lf 98966516727954)) (node (lf 4094124077) (lf 9298239987019668127816) (lf 4094124077) (lf 4094124077)) (node (lf 1777753) (lf 13288669192) (lf 1777753) (lf 1777753)) (node (lf 114852675792886373586534460) (lf 7748542345840383574084) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 6375596047) (lf 7822257242551085383708) (lf 6375596047) (lf 6375596047)) (node (lf 9445588753034933305504) (lf 725157614727577612) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 6376087639) (lf 135253218918412) (lf 6376087639) (lf 6376087639)) (node (lf 3424537) (lf 1126035163148402804) (lf 3424537) (lf 3424537))) (node (node (lf 130304007577741) (lf 8855355976573503766558) (lf 130304007577741) (lf 130304007577741)) (node (lf 59929625469003) (lf 1125990077601628196) (lf 59929625469003) (lf 59929625469003)) (node (lf 68727060930637) (lf 9224470993237368012814) (lf 68727060930637) (lf 68727060930637)) (lf 3195211)))) (node (node (node (node (lf 1122313) (lf 3359063) (lf 1122313) (lf 1122313)) (node (lf 3288719401) (lf 9298239969427482083368) (lf 3288719401) (lf 3288719401)) (node (lf 121509793800333) (lf 1157536168062566468) (lf 121509793800333) (lf 121509793800333)) (node (lf 9298240007368016167084) (lf 9224173760060007530518) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 113810124972175) (lf 1135019269370642508) (lf 113810124972175) (lf 113810124972175)) (node (lf 16577388723) (lf 9298239972726016966702) (lf 16577388723) (lf 16577388723)) (node (lf 51132995625029) (lf 9224002615577585745928) (lf 51132995625029) (lf 51132995625029)) (node (lf 1144050661371822294) (lf 129753378816036) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 118207768879251) (lf 7822257240352062128152) (lf 118207768879251) (lf 118207768879251)) (node (lf 4228341815) (lf 9150666037728258162766) (lf 4228341815) (lf 4228341815)) (node (lf 1794139) (lf 9224470989938833129480) (lf 1794139) (lf 1794139)) (node (lf 1056893) (lf 13557612618) (lf 1056893) (lf 1056893))) (node (node (lf 1351717) (lf 6346436652957855711262) (lf 1351717) (lf 1351717)) (node (lf 1026937276696404162) (lf 1125988426924900364) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 778321) (lf 7231799294908138962958) (lf 778321) (lf 778321)) (lf 3309861))) (node (node (node (lf 109961364504713) (lf 3482023) (lf 109961364504713) (lf 109961364504713)) (node (lf 16174686377) (lf 9371783753541599313964) (lf 16174686377) (lf 16174686377)) (node (lf 113813078204559) (lf 2105542) (lf 113813078204559) (lf 113813078204559)) (node (lf 140753663525072) (lf 9002920917566147346454) (lf 140753663525072) (lf 140753663525072))) (node (node (lf 44533509398537) (lf 6346391609265000529936) (lf 44533509398537) (lf 44533509398537)) (node (lf 12416639157) (lf 9371846809433940754486) (lf 12416639157) (lf 12416639157)) (node (lf 16443449557) (lf 1107967980832210952) (lf 16443449557) (lf 16443449557)) (node (lf 69827243499579) (lf 1062958375656849458) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 10330573028833030774792) (lf 7379409283991684235292) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 12819226783) (lf 9372026973210245202010) (lf 12819226783) (lf 12819226783)) (node (lf 138003407855819) (lf 6567779557548658819084) (lf 138003407855819) (lf 138003407855819)) (node (lf 3318163) (lf 1126034060549767284) (lf 3318163) (lf 3318163))) (node (node (lf 12282355881) (lf 9371720695450234617886) (lf 12282355881) (lf 12282355881)) (node (lf 119310502109321) (lf 1157559254183215118) (lf 119310502109321) (lf 119310502109321)) (node (lf 1810641) (lf 7453286324582622838798) (lf 1810641) (lf 1810641)) (lf 3162419))) (node (node (node (lf 42334217805837) (lf 3309947) (lf 42334217805837) (lf 42334217805837)) (node (lf 1089973376620322962) (lf 9298276000423524368428) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 7583965257) (lf 14094180434) (lf 7583965257) (lf 7583965257)) (node (lf 68727597867093) (lf 1126035156840169494) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 14161207443) (lf 9298275985030361579536) (lf 14161207443) (lf 14161207443)) (node (lf 8254873651) (lf 9298086856935755857978) (lf 8254873651) (lf 8254873651)) (node (lf 118211661586583) (lf 8707664918298619166728) (lf 118211661586583) (lf 118211661586583)) (node (lf 9372081034555501134010) (lf 16510238770) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 4093878285) (lf 9371720694350722990108) (lf 4093878285) (lf 4093878285)) (node (lf 1564833) (lf 725157614459142152) (lf 1564833) (lf 1564833)) (node (lf 6241755165) (lf 9224173754562449391628) (lf 6241755165) (lf 6241755165)) (node (lf 3293455) (lf 129756465823826) (lf 3293455) (lf 3293455))) (node (node (lf 163831125229612) (lf 8043618172535514284062) (lf 163831125229612) (lf 163831125229612)) (node (lf 129207314800843) (lf 1157532867380150308) (lf 129207314800843) (lf 129207314800843)) (node (lf 16443613413) (lf 7748542316153569624078) (lf 16443613413) (lf 16443613413)) (lf 3522881))) (node (node (node (lf 918820095555379338) (lf 900827138327379996) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 134702591025317) (lf 9371864819434403758126) (lf 134702591025317) (lf 134702591025317)) (node (lf 185823505580115) (lf 1157559260491448428) (lf 185823505580115) (lf 185823505580115)) (node (lf 139104664330421) (lf 945864784405479460) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 116560313417880) (lf 7600770210677578252312) (lf 116560313417880) (lf 116560313417880)) (node (lf 4094074909) (lf 9298086866831360507980) (lf 4094074909) (lf 4094074909)) (node (lf 5973385289) (lf 111059801817096) (lf 5973385289) (lf 5973385289)) (node (lf 9445872513900345131196) (lf 1107996572161491012) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 52231030431759) (lf 9297996768450533867548) (lf 52231030431759) (lf 52231030431759)) (node (lf 1728707) (lf 1157515273583230988) (lf 1728707) (lf 1728707)) (node (lf 8523604055) (lf 8707773006888699510796) (lf 8523604055) (lf 8523604055)) (lf 3195163)) (node (node (lf 130304812884109) (lf 8855364983772758523934) (lf 130304812884109) (lf 130304812884109)) (node (lf 100344237589254090412032012) (lf 108863597846578) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1639378441600868396) (lf 891802896239460374) (lf 1639378441600868396) (lf 1639378441600868396)) (lf 3342667))))))
set_option maxRecDepth 524288 in
private def p37924 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xaac16482cd058626844d185a5848a0c7c2d282689253406439d815d02de04040138023004a02cc0438011001e007c81a808500fa001c024892906b240f407c80f7050e131425c8e611ce639d416d852d122a23e47f28333011a23ca81ec35f06ba040480985b50a3606140ed89a69253057481f903d207e057480985170a3603f4494815120620c244ea5035810e40d41ac835d06be080c82080f901ee0a1c2ef84c51cc239ec16d85ed122a21e42ee5041a02616d428b851b0a3a061407e8889050e177c34086090bb940d681f902b11de08dc0ed502b8336404c2e385170a3603f44d38311046e0dda812d03f20620c2c81a50198e7605740b78101004e008c01280b3010e004400f9025010a01f40249019205609f4811c5e3037940660ae80b300fa01240039019010940762f185e9084940660ae816f0202021c4e1902302a2406448b903d125303cc8098511092e16d42de851b0a8627ba48bc35f010e061419f85b50b1a165c8098917011a24a280cd03f203a270c81e82810336404c2e39018a07f065c0c150238202270c140816f010e40c448a901d0202270c14090310366408c81ec0f911f640ee289903988da40de1c883c4a0470d7408080f32026144424b85b50b7a146c2a1839f13da27544f589ef066211e48118f08923b17b42ee491586be021c0c28335067e16d42cb9013123a023448a503185ce40c40c1903591f240544ea5033934a0b3447c5031832e066c47c502583e607e40ae816f004e008c0128087003e409413e80f7205f0b34813c2c303894096080815d138606bc8139025038940b62c68542a0570d6c1b6827d030603dc07e82cd0ad606ec4d385e908da1092814c5710e09409e813818306ee23bc2e39012a04f065c0cd88eea04b0cec80e50238d4e071c810c341043140764d3901511dd405e19882e6a0230dec005500984fa074c0dd49c381ee404407e48f3938640544794fe786f23f9a39dc0d902ba0404007801f0e76174c3298657202e3aa27fec7831fe320dc3d8473b9fe205740b780230002402439d808d1ff91cee01180b300021cec14481130eda1ccc3d687f7203a403e0f381e08e7702cc12f82d302b61e0c39d87b10ff64074169900ea03b3fbc04250098426003c804901d00923fc40b79021053e3a4a810c25f05a6407e0ad87830e761ec40f2501da012004400790031ff239ca804cff102de008c00090090512044c3b687330efe056c169901b84ee097280bc277037603dc07e81d32023145c809500d84ee03da805c3cd1f373e6c0f14ff184263fc2802c5e10bb93fc606c8ff09ff7195c2ee475b8e6610b43ad80969fe30574080800f003e40342968ff10ba6195c32c8c6d1ff63a727f8c15102de008c0009011201a14b4805800702a2147c0ae816f0202008c0598087001e097c12d9007202e02141f690090002079480287ad085a1ccc3b681150992126c7f8501983a20dda80bc0270046009400f800103ce01cc80b83c9012e1d6c39987ad03bd405e4d488fd13d20b1c80ac19b0a36052a809c19b02954036805804902a205bc0079013201a174c32b8e95038e09dc0de825703f20ccc176501380460004808c28902261db439987ad03c9403e0f381dea01b402c024800702a205bc011800f0002096c13b81e50f5a1ccc3ad876d012e045421684c9075639f2805c15102ba05bc01180b30022003c000807d03ce077c3d687330eda044c144800b06f20dec1be837f0bb6402c2968eeaa01739cc804c27704b5401e0cb8335030540160008097079a1d6c42c87f6a0070de40055001879e3ffe3fc880e9ffb0f447f287f705a61ccc12f876d0512044a7fdc27701fa03dc0dd8517059a052a7fcc37d00153fde424875c9feb133426585b09fe7036c0054ff1875639fa1d2c37b07493fbe1f683ce9fdb1c7c2b0835702c61f5c7f5c8670f113fa61ab883d107e1f6a7f3c4b709313f960ad87830e761fec1e84fe390ce20e27f0c80f10b7212442d4fdf8bce17727eec6530bb93f6e06c800a9fb3194c3514fd786f60eaa7eac7ab1063215c418472f8f561cbc41886029fa70a140de45a58f921f2c3a287470fae1e2c1ab85a502c51dc641b87709fa317042dc80e10a893e8e7d183d08e6b1cd40014fcf9f421e023a1c7430f691cfe3d9873d80061cfc39e4fcd87a23f2e7cd81e49f9305bc0ad80970efe3f1e42c875a9f8b137c09b47f990921fe23d7c01703591cde3d781a90e6e1e6a3d0c7430f413ed639587271f693f0e1be840f07413f063cc87aa9f7f1f8c4054f8780063e1c0d64fbd8cc2197c7ddc2491f6211fa409c82110253ee641b88109f6f035c0054fb5881a18727d9c48104963ec640988210f893eae06d8faa9f5f1efc3ccc8570f313eb613382488eab215c3aa4fab896e03f27d4c7290e4e12e43404fa7906e1f0a7d2c3cf1f47000c3fc8fa190921cd27cfc01703513e3e394872704f21a0a515c72b0e4e3e3c5154f9d9f2e0e2a7cdc7b30ffb20843fe4f9987e60f3a7cbc7f50fc7215c3f14f958e521c9426e869e9f27011c06380ac9f23038412f4f8f8e561c9c2fd85fd153d28ae51585f714513e363958725152a2a6c31783d09f1706ac7c4c0031f0f1e6442b872c9f0b17647c1c04700153e063d981e49eff21243d74f7d89be126a7bdc5fb0bfa2cf27bcc3a30781) (ReplayFast.packedGroup 6 0x5ac18e807b13660bf4136835713471f2443387d692531c842548817122b1d1439dc84b0d51083e11b8231136623cc17e826d0f921d143eb820f06ad16960b781010046009405d8195010e0034007873b0d6e2454155835b06c640fc49488ef058e0b0447a88f70b4a0bb4819492986c60d6c16689a305da269248ac73b02de04040138023004a02ec05e8195010e0044006800f003e245449488ef17be2e0a6b5c5190d652e0e47d8011001a003c00f8b8306ba076c6b5836106ba0d6435b815d035e09dc478901901f241046a882df11f2415619890478666071a6b5c6b702ba03dc07f80db0a2641046b2852f078a24142db85bf0a892e0e008800d001e007c6b58b8304e60c2414088f905be34fa5c1d04711e223ec0ae8b8301b209ec13b80f916fe41646a04d6b91f60574006800f003e03dc07f80d901b612746b58d3f1a8e0b7c824c52f204b11fc7fac15b101e1e0642487809ad74124170902497bf007c0118101122a05bc013800f001a00440ca80bd004a1cec4948bdf003e02cc011802511de009c47d835d06b235ac7fa81daa08714042ad84a9102e20643a2874710961e2c356834d02c541061b0835d06b2130c26290570e020c1c4854ff58d6e09dc1778ff49ad7057407b8005208601fa5efc01f004624540ae8bdf1ad60c247fa4d6b8d6e41025efc023004e23ec01288ef01660044007801f1ad603dc07f800501b201f403f823707222f7c5ee8e6106ee0b7c18588f89ad71adc6b581f920830bb47fac2e111f135ae042807d037a11b402485e9203a16f41e2492982ba040480990410a2e146c7fa80fd134e0d641ae81db0d6e09dc17782e113a91cee0ae816f0202009c0118025017a06540438011001a003c39d892906b60d8c1b5836f207e40bc47788fb058e23d417f81d31a82415c07f4b878bc6081a494c73b02ba05bc08080270046009405d80bd032a0044006800f003e24545c3835906ba0d84494904111de23ec6b588f120aa4066181800901b603b4480855b02c61e343a487bb100607c480c81daa0b7140425450198bea06cc142901911fa0e841ff85fd1aca14b448589050ace1c1280cc5f508da40a432289070bf2242a6b5d01902de040482088fb11ea0bfc004836106ba0d640ae80db01fe144c82b8d6b20b635040d883c50b7e177432484c6a0b70d741ac85ed040d415e2618391098a23f42af81630f1a1d2440184030bea1c1448585f7120e414e23986449253007c007800d0022065405e80bb004a008c013873b020224545c3836106b205740b7892911f6414c07b905720b5417e2f68624a0b7057407b80f920b6350482ec4c5050d416e47882851ace416618184c3072223f42af81630f1a1d243dd81f10bea17f4382890aa0af09dc1728d4ea0a7008c00f8101122a05bc012800f001a00440ca80bd004e1cec5c3892911de057482981af1a82353c07c82e5098a40f2829c01f0046040448a816f001e00340088195017a0094013873b170e24a46a5c15d01ed0b96172829b13db195c12f492982ba040480984f70a2e146c28e851101fa22244d389ed13d627c42ad87211a9626cc18189289a970d741ac81af1a82082c1cf861907352e1e0ae816f0202021c6a5904111de23ec5c380d917060d94829905583b641260de85e90bce036c07f8513078a16fc2634b87a08223ec0ae8087208e23d417f80d9170e2e0c18c890b0e3e15840b1878f0e9621b4379865d0cca198448089090a261ad25c3c8f50e4e1ca45c3890b121203fc33084c51735352e0ae81011fea23bc47d904901ee352c829cb8306120a0482a88f8970740c45c1905306ee074482ac2db1a7d414e16d8b8097070b6c5c14d4b81ee23c407c827704e62dfc5be8d411a9e0ddc1c88395047e23f448385fb1a9641462f68620a09f17a40de504981ee411e11b8311035e40ae5bf8b7d06ed406611b8311035e08027fac15d0202404c81584f70a2e146c28e8511136627b44f589f10606156c390892982c61e243c587450e8e209440c8ff509451cee0b78101004e008c01280bb032a021c006800f003e1cec4949019208d169617f85a4a08f02cc0ae800500fe01f40ca8087122a412482088ef11f60d740ae9046a083404c82080e50a360bfc4e5504d97ee2fe41bb504b8336404c2e38376a093057481282f9208223bc47d8237208f410c822c1af03b5410e23680ff0a2640da820d01301ca039c28d851d139627ac4f882b70ab6198c81cc16304da1e2c42787caa06b193c2ee4915810e065c48a818292531cec0b781010046009405d8195010e0034007892920330aac1ad8363207e0b9c81982f9134623bc16382c111ea169447b492992521cec0ae816f0202009c011802501760654059808700220034007801f206a0d7c80c89152071245e039800a922b24540a88916a033176c2e9815d202616d42de85c50a2e146c0c280fd134e27ac1cf855b2082021403e89b300920c0c80c5041835e40f43248e7aa06b0574080903f206a40e647788fb01f203dc3378513207a40e4042503d835e0c4414350358bb6174c0ae9013205616f42e285170a36021403e89b313d60e7c02483030ab6406621281630bea1e3c0f8874b0f7924a639d815d02de0404011802501760654043800d001e24a41ad8363207e0b9c81989a311de0b1c07b49a385f2)) (q (ReplayFast.packedGroup 6 0x268606b8186933f2e6c392837306d22fcc10081e9146d25762f3864d1f1d24a63958729161617dc59d490d85ba3eca485c4811023000c40888370e711d4642b87509213137c7eb49078a5611fa481c7250b2a173a480c56902d523fe47f82fb05ee257247fc957060a25fa089c11302c523f61b085b9031123be2d888ef104d23de2d88bdf095123d62d8870913d6208a3bfc1990ad21dfa479c7c904d923c61ab87d911df1d1c42686aa90f30664186833106ed21c6253854290d70afc0e248058cae096a3dec6490bb91eee11782068f730364173477f8b12173a17ec37908ce16242d282fd0b9e0f4c28983a08edb1cac82947338b7216ec1bb46cf872215ac21346458e5619122d2c5630aca0e822a6c7d706ad0bf623382fd0b9d13de81d8084894f125424b84478caa151a1ffc379073d0d4638489f106ad0d1619d81c6830b065c0c242fd876a111a179c64f0d3d0aae16e824a848b1d34417420f8e8e2132089c5b10f12219c4124025832a02ec012802302de1694089808702020d6c81f834511de0b3c4848001001e0b1c47a82c111ee1c8412281550efe1ccc3b6811509f640cc471836f06c60aac179820f0cba198c3308901121615bc07587010d9e096c1734245863e0912179c025004605bc2d28113010e04041ad903f068a23bc1678909058e23d4471836d06c60aac008800105fa0c0417a88f11216055418e85750efe23f40b5873300de1db408a84fb06a2240433182f286a321e4075800a868b0d8c1558011001e0b2416682d1126626844d780f11356198c280820f05fa267c18e89a905e7155c494420f8e42060e13689150f91044e08982f306c20d741ac816f0046007c007800d0022065405e80bb004a009c2d2820f0306238c0cc88fb11de03d4480904511e20d1447e83ff060a0d44485857502d50ffe2ab89b3120e11cc32285f50f790d460598345003e003c0088023004e065405e80bb004a05bc2d2820f0306238c47782f306ba044c82280810092059c07a890111fa155c478810100020d4417b830511f20554485833706661dfc48688f30e6602343b688ff022a15fc80c89050b121b442a3434582de008c00f800f0022065405d8025004e1694107818311c60bcc1ac811301d2066443c8804863b06642b9807b02d5044e00f800f001a00440ca80bd01760094011802702de1694107818311f6040417988f509ee23cc04688ff08ce0d841ae835911c6066447780b3022623c417e831d120e2e0c4f4816b0ade15cc48089b311f90c760ed90230c89044e179835902de008c00f800f001a00440ca80bd0176009401385a5041e060c47181990f722404089816b0a9a15a42b98575120a23f448587bb0e3e199443886bd0de621a443587470e92206440184a70a5a0ffa089c16f0046060c00f800f0022065405e80bb004a009c2d2820f0f72240447d810105e613dc479808d11fe119c1b088e3033200040b3807b11fa155c3dd887105a60c7448683450e3a0a24089876d0e661dfc0ab857b2032240c286858f0b9d406627c84790b62128c5efc82513e7219c40b431d88ce0d8418e833d0b2a23dc2e782450a321c844844871863a000447c815506620cdc3bf88f7121a1ccc156871d0eda0d5c08a87dd09f215fc415c74b105616c227bc33309ee23e23ddc55705e60c740c1801f001e00340088195017a02ec0128023004e05bc2d2820f020200041a882f511f2055419b83330efe24344798733011a1db408a84f90afe16c441188250e9e1d1443888010e120ffc2988fe48f730bcc1ac816f0046007c0078011032a02ec01280270b4a083c0c188e3033221e42b780eb02d601bc00544f7863a0ce41a088f7121a1c7412242f382de008c00f800f001a00440ca80bd0176009401385a5041e060c47182f3062606644778879010e03a407a890109ee23c43dc8377047e241c3dd89b311fa20162b9880502d526ce2ab85fb0f792016038800a8f77007c01180270202009447788e3062606641bb823111e608fc48384f711e20bdc18288f9121615d4818827b0e021b344f947b98e4e1ca4395890b1212241c2ac83050cbe14042fc84a903e2206442787b889ef08dc82242f382de008c00f800f001a00440ca80bd0176009401385a5041e060c47a88fb11de238c3dd82f306ca0c5c18d88f11216201447e846d09ee0f141c981bd03b513de27b85190a26242448082b70cc6156449448058aba17f43dec1f108061ef441688048f77065405d802302de169400f800f001a00440128027041e060c47a89b311c6066447d88ef020202cc1bb8237047e08c4478890711e60bf4391808d11fe2e0c4f4816b0a9a15bc2b98575120223f448586650bfa07c437b87bb107e21aa4f4c19902ce27a25c1c59513e718c448649f18faa27ae439887093d3119c47a85cf09ee1464289890901f6240415b800501b6198c49480810a9e24144e5c3d30a8526ce00780010e361c943938729121a242c48483010cc20adc13687c90e8a1f5c1ab83250652055408989a78efe268e42c876c830704040438197030624fe19d833f038d09a674e852d1d29091617a82ad048a0d5c4d182688a2f219c3e4420f8202021c0cd901309ee16d42de85c70a2e146c28e8185134e27ac4f8893f0e4203bc4e58663056e083c49485570ab227a44f9831b06ee) (q (ReplayFast.packedGroup 6 0xe0c615409d890a1c943948acd0e562b2c3938acf112a172c2e38ac9003e40c456085f7013a2b1432f8c7f078a100e2f283a0813b172c564801f0b8e0f0c8198381090a1c943958acb0e4e2b3c8188ac10bee2d4422d855d1592007c38d837306c2071c4d4804f13a6100c82088010e8a1d8c41285b1013a234c1168abd0181027639285cb06ea0dcc06980a1013a27a24d4c72520622b04564801f0b960dd41b980d51352234a4e9c7250e562b2c3938acf20622b042fb8ac9003e12142e5837506e6001402388fd01a62ef44e988d302de022c5e98ac3074604da819cac9003e171c2e583c4a0632b2400f85cb0b8e40dc392872b15961ca4566903314320aec564801f090a1c9c56788950e36172c2e385c106de2b1432f85010ab21ab44258745102e40c42fc8a371f1e234c01589192026035c2548381084a415c21550339592007c24287290e4e172c2e3837306de40cc82c8c7f078a076c1c88393050a1a2a830c0110715416624287250e522b343938acf112a172c2e0865f0cc22b145548391084a10ac07690578092002a819cac9003e172c2e390330789414e076800aa0831c943948acd112a142448c80e7001540ee3938725159e15843958acb08c608b40ca8729159a1c6c1ba903aa07f1c9c3928acf0ac21cac5658463045a06543948acd0e360dd432f850120771ab442687470eca209c06085b102ee021c47e89d2a0671c9c3928acf07222b143948acd0cbe0e4c3958acb1592007c2fc8a3706e60dbc0ed81af0d1631da4d4c7250e562b2c3938acf0bee12142e0837506d22e5c02b89a8a03303145efc7650e8e1ddc09f417d82021c9c3928acf0e3616e41ba83610ac20c1c2d8835702fa061c4e94ac9890a1c943958acb0e4e2b3c2e585c1206217e42fb8a37158240645ef8ac90856013c03c807b11a625c40ca822d0ac20c1c3f687630e8a1e240b150198e4a1cac5658727159e17dc56085f9146e12143948acd112a171c1b9836f06d20aec15e82b72032286448c8aa9035e404c10580d7122d2f7e5b687250e522b3456285010e4e2b3c32f871b0d5a21443a487a7109a1d1c3b2872b159640c42fb8ac10bf228dc24285cb0b820dcc1b48bdf0fda10ac1058393033e31dc0e7868b035e28623f6c04f00f2234c0ca87eca0631214639501985760af450c803b12312f7e115822d143200e44694ac9890a1c943958acb0e4e2b3c1c88ac7958217dc63947ed88c60312242c7250e5212142e987cb8d4231e22d3c6b705d912163e585f50e4a1ca4566872b15961c9c567871b0b8e17042dc861f0c3a12143f685a10b4e13ec28085050a122b1c5628abf12320e44263865d01e203cc4b88683060e191c37b84ef10ca05043a28f8f1072234c116863c8fdb121439587270f9618742fa87250e522b34567871b0b8e17042dc8bdf0cba197c3308ac51552131c07a8381081a0e444b88abf0ac20c1c3f6874510ca1bd42a1899f15911fb6392872b1596117c3f683ae97bf17d43928729159a1cac5658727159e1c6c2e5837506e62f7c4b881910ac20c1c4d586f706a60aec15e886510da286448c87450e9620e43c7863d02c6117c231804f157e234c01d80d497bf1cac39387cb0c3a187c2fa87250e522b34565871b17be1ab4425884d10a61d143a3874b10ca20ec3bd90191232064c09f801f1f1e234c811c22d08c618f280cc7270e4a2b3c38d80f101de2b14554855917e70c0437b4bdf857a0adc48c80ef155126ae18385610d5a1bdc42585af90ce2192242c7250e522b344d58a19057611dc39587270f96187430f8acf0e362fcc5628bdf203212143568661155216bc5b68f8f11a600ac07989189f1f172c1ba83731f1d16be392872b159608ac3948acd057617d438d801f039e1e943d387470e9220ec3bc863d0b5e117c231813f157e234c01b8918890b1c6c3938725159e1ca456684771356286415d8bf3158a1f2c44a84fb158e12142ee50198e4a1cac565822b0e522b3415d87270f96187430f85f50e36172c1ba8373109a21443a3874910761e9c31e81cf08c6007c4698f8f80f203525f9c65f0a0215643568bef894a27cc4254bdf8e561c9c3e5861d07da187c0f387250e522b345678ac5097212dc63b8c270cc22cee00b8b3b071d2e0e1c4801716771fac3d081ac96171e7c3f4c8210fd126ae39587270f96187c3928729159a2b3c44a836f06d20d8458585dd0cb2195481e8aa90cc226cc4d54b0b8c96177255ec087043129be42788688efb1d343be499f98aa14ac63047cb8ba217d43928729159a1c9c567871b133e067c5378aa9037a198418082b70c1609b456087cb0aba1d1c43486f694df267c2f682770e4a0d841b482e9157a27c660582dd18f926ae1748abc933f1c943948acd0e4e2b3c4cf89ab155219842e885d70d061a84643499f8bde175c2e8872b0e521c9c2e585c106e60da41008627084e267c2628680933f27c44cf49ab8bde175c2e88725112a1ca4393836f06d229bc340828701b23e0c4d54a6f8bda17bc39285c10b720da41b080f512e20bb42a38abd02a22b224f8c5ed0bae1c943948acd0e4e2b3c1b7836906c2197c3308ac5155203b414382ed04bd27a6561858313a526ce64482dd181d26be5cb81e917dd26ae392872b1596172c2dc837306c208642258a6f0c662b0a4d4c16b12e1) (ReplayFast.packedGroup 6 0x112a53fc7290e4e03c4077868a948f1c9c39285cb0b8e0f1457d802d16d928762fd8a6293f71c9c392872b1692172c1ba837306d2035410588e114c601642fd8b96924f1cac392892693a71cac392892f14422be4017c02f16d9249e2fb85fd14b9235e394872701d603a43454403898a100a450c36f06d241723dbc38f04232c2c0d541f18e9a1daa0dac16f1771060e0c181b5123206d4392872716321cac58a89d3148d060e0c1828503e1060e0f882110e521c9458b88a10e4e2c6463b865f160e060c53f87a586e60d8410c86ed808e414a0c1c183044f08340e141f18e521c9458b81830e4e2c6455781bb0cc2179c63b41838422013c0cf87250e522c5c3938b190e562c5438d86ed15ea141422f81f1148e06bc557866106020adc0c141f1844e17e418281f10c7a3f8c3db46ed8422013c0cf87250e4e2c643958b150f4a007c01c88d7032a08b423180c50ec61d143db86ed155e06bc52385f9060a07c2376c7250f4a00ec493803911ae1ca458b87271632198437647a584221c943948b170e4e2c643d286610cbe2abc58381af01ea20ea4c5c0e1001520ee2e5837506e60214041804701a51e96108804f033e1ca43928b170e4e2c642e5837506e61e9446b80d3008e20ec4c580830ac20c1c0d78aaf056e26ae0c89038907708440da87250e4e2c643958b1500ea291c2fc862718fd1e960da87250e4e2c643958b150f4a06bc52385f9050a31fa3d2c72b0e4a2c54231822d032a0844027819f0e522c5c3938b190e362abc18082b704da1f243a287630fae03041ab80870e4a0dd447e817513f51bb63948725162e142415b872716320c043958b1508c608b40ca8211009e067c38d85b906ea0d8413687c90e8a1d8c3ba87d7018204ec1ab8087020205ec0c589fa8c4f179c7e944558b960dd41b9803901a908461b481b506e61c943958b150e4e2c6463985f9040e291a0dac7250e561c9c1b9836906c2188c4d581b50bbe18742f6820112ba0ba44f88ad8836b26ac393872b0c460dcc1b48c7704021c943948b170e4e2c6432f8b070c4e1cac31185f5162a1c6c1b98361033e06bc0da8a1d0c3a0aec11585ed169e31f43768abf003e073c3d287470fb220ec1ab863d042211542318a7f1602235c0508218957f26ac313872b0e4e188c39281af143a172c1ba837301aa2db446b802b01e6249a313c9ab0e4e1cac3928729162e2c645578abd0cc22aa42f1861d0bda17bc3138c8895531c9c39589a99352188a50ccb0b035126ae02789ab003e2aa450c8c77157b1cac39487270bbe1a0c2eb861c94331c9c39587250e522af42ef861d0bae17b42f78681143203d44c54abd809e26ac00f8c7715531ca43928b170e4e2c64330865f155e2c1c07a80f31316249c0c88561060e058c28482bd027e28de3c488670ee926ae3948725162e1c9c58c8a370cc226ac5574a378e4e1cac63b85df0c3a17b42f7862718f9286639285c10b720da41b082ed0a8e2b640a88b0e907b1d2441e49ab8e4e1cac311804f0e4a22843948b171632197c58380ed01ea03cc4c589270322158418381630a120af43c487450eea04fc4d58a1d0056235c4f4c06b001526ae393836f0e56188c0fe837303b5189e35b87250e4e2c642e085b906d20d84176854715b21af458746238c4e174431149a986e60da4100497186e60da40058919035e0104035820692330dcc479c3690405234e0ed81c4912b1ca439286a08fdb20fc3f8468b8d16174c34247a983fa187a242c10102f9116e32986a082fb16e41ba8361030d0276392872b1596027455f845f0e522b343938acf0f5228dc2fc871b044e18f441e874910521f6c41d87470eee22542428c7f0cc22aa44798919057a064c22d850501ea04ec0be89708f531c943958acb090a1c9c5678ac70e4a1ca456688f312320af40c9809d157e14143958acb08be26a43d4807b00f225c4469822d0fda1d943b387470e921ddc3ed882902fa04f23d4c9a90e4a1ca45668727159e26ac3308aa911e6246415e872b1596027455f850508be12142e585c106e60da4215820b0702067c0d783b114321fcc11581cf0e9a1ea24d5c7250e522b344798919057a22543958acb013a2afc282845f090a1c9c567871b0b96170463f86ad0bee214456087490fe226a41d88abd070210aa4d4c72511e6246404e8abf003e00b47c788d291e7116c3928729159a027455f8505090a1c9c567871b06e60da44f489a901e603c4554897106020adc35689ab1096082c3a2819f11e526a622d87250e522b343938acf0cc226a24f4c7250e562b2c242872713d22b3a55ec04f0e4a1cac5658729159a027455f850508be1c6c15e86ad109a1d1c4d581930eca25c403a88d3045a03124d5c04f0e4a1cac5658729159a027455f85050e4e2b3c38d89ab207617dc46980791581225632e845b0e4a1cac5658729159a027455f8505090a1c9c56785cb0b8231cc2fc85f7146e2b0444a842b009e01e403d88d312e240ec15e82b7123226a60798aa8912b131422dc7250e522b3404e8727159e2254562865f1352116a4f4ca3713a717e463949a9873e179463b445b8e4a2b142e085cb090a1c943938acf0e562b2c04e8abf08b62b04215804f084a01243948acd112a31cc2fc8a3700f201ec4698971207e0af415b891915520394005445b8bee)))) (q (q (ReplayFast.packedGroup 6 0x14240c988ab0e36172c2e383c515f230fc1d38fe3037e2a84195821d20330d5c3ec8747109a1aa27f1c7270e4a1cac5a4830517ca28543948b47006a24bc15e850903261c6c04e81c7020a0c9c7d888dd044a00b41ab813d0fb23f4e42787769f63172c1ba83730142034a7c7c00b188b16e41ba836101ba061a5f2cbf30e4a1cac4558be5001528de4cd856115ea28dc09d4c2b8fb20d5a5f9c375008e23f25f2c5b906ea0d844d04bd385d62bc25a9c10501392d461b7836901b20a1a53fcaf10fa31af459f477b8aba16c23a7c19320311d363bb884f0ec905ee0c9884d10a61d1c3a587650fb21dec060835702f604ea08fc5cb0b8200bc7d485df0bca109208dc7250e521cac5a38035125e0af42848193009e1c9c5a48bd50276197c3308775165a2adc3a280f50f122bd44cd4035809e00d408d81010e561c943938b4911561ca45a3871b0b9617041ba800b008e012453f88fd133628540c88561060e2bd43c5878f0e8e1d2c40c886d023a2d443a786f7013a00bc2fa8125084a2cd41c084c509f612a4596411d8e4e1c943958b490e522d1c32f8661165a03cc55b411b82021cac392872716921ca45a3871b0236038c08f811d01ba037c50a899b166a027435284fb05620c9c6358c13029e05347de86a910aa0a443a687d096a30c9c39287290e562d1c158872716920c1c2b0871b0b8216e41b48361029e053459f8af10a8e0b9c35b82430de60a3443187cd90e61f323a7c7270e4a1cac5a483070ac20dd447e8a1502021ca45a3871b0b8216e41b48361177e053c0a68175167e2bc42a382e70d6e090c3798863053a1d3c04e87cd05620a3201ac37306de0da41b08035209529fe39387250e562d243948a7f168d00d6027872b0e4a22ac01a800b06ea1c9c392872b16921ca45a3871b0b8216e41b080db01ce03940718187165a2adc345899b142a156432f830116a62bd43c7814f0e962cfc43685450d6e1bca01ac3750e4e1c943958b490e522d1c2dc8361008e062c50a8035133629fe0788a7f00e201bc59681830c46297432f81a18bfa31fa01ac18f003e013c39387250e562d243948b470e360da42b0830715ea1e243a287a30fae2d4452e803514420aec1118357064e0c8c04e8af1202e09340e581a1156d00d639287290e562d1c01d803515f22374112817e96a31c9c392872b169215840c7804f15ea1e243a28763008e007c1b9836100d601cc46e818308ba03141108219154105fe39587250e4e2d242b084610e3614140c888250b62160459a87d70ec60c1c2e3836f018a030400f802d02fe24bc1ab90130562049404e4b178e4e1c943958b490e36172c2e085b906ea0dcc1b78b15009e01cc038804700da012452e899b11fa23742128305044a06442b08a1508c217d40a78b3f0a8e1adc2f686f50c3e21942f1874503b61d8c00f80c4962b1cac39285cb0b820dd41b4842707b6012c59f816b11fa266c0a78a14961f0af4354813f10a62c2e416877a960f012c0054b01824a404a57ac30702c52b6606d8496959719845f94abd8e561ca439385df0d02175c30f4a6f86e60dbc8224a1d8b6203043a488288f271e4c41149fb8b621d9e3bb884f104d1d263a487668f2721cc3c9497194de2062376c3790cdf17841d0402f8dda177c63986ed0bbe00bc39387290cdd246609f8a3702c51bb601787270e521cac34085d70c8e1874640872b0e4e00bc39486810bae1874337c68b050a28740c1402f83061cac3938725005e0dec2ea85d9115622b430e85f7188900be25c849d080600bc39587270b9616e41b9836906c225c4565866f0c46177c55e861d0bda17bc37681e704c20a1407980ed04020eb4005804700d60864225803d038e3f5c0e489fa8cdf060c63989270cde2b1c48c466f8306100c0178c73124e19bc5628918959b11f47d8824695531ca43928aa89597060c4ae864d04f6036412d8abd12320a7c4938c809593112c7eb4ac78e521c9c14285e70d052aa6274869e92e3100c2e585c7078225c24f4c14101ae04ca4b8c403005e060c4f4897115522b160ea8abe9553100c01789e90306311450ec919124d25c60768971124e31124f4c72b0e4e188c55e828501e603b455489e9007d100e1bc8402805f00bc61f49278e561c9c3928927143a2d22560c7290e4e193413d868293f713241448ac117b627ec5fe4ac1958227ec5fc8be517d22b0e295890c9583308c61a8aaf8a5e24324fdc017034a2c2c1c6402f8cba060c39487270e4a1c6c2e585c7078a1bb40178a7f155e31cc561828501e62b042fb8b4b15f626744fd8b2f0322013c1c1904295871c9c3928abf158217dc2fd891914c52b0639587270e4a2d2448c8926957f179c0dd4aaf86e60d841b4836f209629fc1bd865d0e521c9c2e085b903b6067c14285e7037a1a2c34183a90972191c3248125013a081c0278545155e157455f85f719012afe39587290e4a2d1c4cd8ab705620c1c4d54aaf8e521c9c3928b4b15722d0c4ce82b105fe15544d5402f8b96171c1e2837b0e521c9c2e085b906ea0dcc1b78369005e076c14285e7037a1a2c34183a90972191c27780d7001603dc037816a805f172c2e383c50e4e1c944e98c730bee2bec498802f14451bb61bd872b0e521c9c2e585b906e60da431185df157a18742f782850bae08041d386810dda) (ReplayFast.packedGroup 6 0x197c37b85f5034210ac0c18383095106862f4839e82431c9c392872b16920c1c2b080350e36172c2e085b906d20d8402584290bea187c37a85ed0a8e0bb453f40bd817a067c03487450f921c9c392872b16920c1c3948b4702422adc0ea80f30085048633082b704d902f603487450f121c9c392872b169215840c880350e522d1c2e5837506e6035446e80bd165a04843308ab715ea015452e81af034203cc4e941a1806a1c9439585cb06e60dd406a88dd0e4e2d242b0819100d21d143c48af500ae060c05e8b2d0b8e40da090c72b0e4a01a43a280bd165a21943c4872716920c1c2b0871b0de61bdc2fa86b70e4a1cac2e5837306ea00d406a88dd0e4e2d242b081910b8216e457a8057030610ac26284b70a8a319c2978b3e817b1c9439585cb06e60dd401a80d511ba219440b87890e4e2d24183856103221ca45a3871b0b82197c28086f70bea2bd42548057070210ac0c140bb8e4a1cac3938b4901730c1c2b080b78322058a034c7250e5606443948b470eea01a44978509057a04ea034c7250e5601a455b884b11561ca45a3872706e60dbc1b48361016e412c072811d01e62f54596827b005e140405c82bb0562288404e803b05522be40058647162e179434040b9823a1c94394872b168e1c6c35640b7806a1c9439585cb06ea0dcc05b88dd0282035205bc7250e521cac5a380b7166a13ec41287950e4e2d242b08191006a1c6c05d8349056202740908141142a16042d88181017a02e45ae40bb90961c943958729168e02dc59a84fb0e36047435440b78e4a1cac0348ab70fae1c9c5a48307032200d43948b470e36172c1ba83730246049450a809d05620c9c1ab814101aa23741148225144229bc52e40698fae1e543ba87270e4a1cac5a48307032200d43948b470e36172c1ba83730cc20adc034892f0396167427d85010a0a2cd45968af901ce06840918125142a027419383570302021c06888dd016e02ea0d0c0350e561c944558bd5005e13140d040b78e561c942e3836f069608a405b8a21030200ec50a8123202502ee392872b0e522d1c0e5850515f213ec59a859d0eea01a449782b70fae1e543938b49060e064401a871b16f6048c0928a15013a0c9c1ab8181045202ec510803b16b9072e39287290e562d1c15b87271692198438d873a83432c54005417f8b96171c1e2839101f901a615b81910a1204ea01ac7270e4a1cac5a48729168e013c01a892f0326142415e817f146e05fc39387250e562d243948b4700d22adc33088ab0342002c06b88d717a905fe39387250e562d243948b4700d22adc3308035125e0af4284804f0e361aa442587450f12072c0bf899a8397064c2b08af482ff1c94394872b168e00d449782bd0a121c6c3938b4900d22adc330836102fe1aa4425874510ca1f2418088ab06d209ac0d0800b01d62cb42ac86f30d6e0b7c5e941a18e4e1c943958b490e522d1c0348ab70cc201bc0388a5d0c46060c01781a082ff1cac3928035125e2f9450a8107166a04043938b490e522d1c0348ab70cc222ac2e385b9023613bc0708659001601246a5899b00de01c452e8623023e06840c1411b8e521c9414f845a80d3046c39287290e562d1c01a892f057a14240c9804f0e4e2d2445580d904ee0874005804702fe04fc3ba87770e8a1d1c3c4876515ea266c037806900e2297446e8183044a1174062417f8e561c942e5837506e60dbc00f81db01a6288401588dc8237046c111872b0e4a046c2e587a50b8e1f641e181c3038a20ec5108be5142a1ca45a38035125e0af428481930e4e2d2438d836f06c219742f2817f033e072c15486470d3e1aa434083a3109a0e4459187470306160c22888270ef5072e39287290e562d1c01a892f057a14240c988ab02022a8446e802b045204f40e58b0f8ef21e9e41f87a69543172c1ba837301a63ec47c1812b1fad05fe392872b023628840bf903a9077046c3d285cb0b8e0f143ecc01f0fb2197441d49198326246241dc7250e521cac5a38035125e14240c9871b161d1f6608d82228f4b00d402189d284471cac3928729168e1c9c5a48223165a197c63b42238e561c940e188ab0f49087639387250e562d242b08559133603d4596417f8e4a1cac5f28a150e522d1c01a892f057a14240c98727169222ac38d836906c2040406b813b00161ddc3a382e70fb22bc417d832306ae08a411188dd00d6297208dc7250e562f9450a8729168e00d449782bd0a12064c3938b490e360dbc81f903d14ba0c1408d810101ae04ec0978777037e1d1c55087d9065608741ab411b8e4a1cac1b7903f207a29741b4828703aa2f9450a8035125e1c9c5a48fe302fe2cb42ac811b20662d4a0bfc7270e4a1cac5a48a5d060a2f9450a8035125e064c02788ab0e522d1c07680f50016266c41d806d0ac2058c1c888dd0f122be4112886702fd3f8e392872b14ba1c9c5a488ab0e522d1c2e585c70b820dbc1b083c520622be432f8c3f165a0ea41d384c71fc61374154503f8e4a1cac3948b47006a24bc28481930e360dcc1b7865d050a2c3c00f81daa0771c943958be5142a00d449787290e4e0dbc1b085e511421a0432382a9013a04145eb50398e521c9c25a864b0d0140ce392872b06d20d840df8aa103ba0b9c57850318e4e1c943958b4914ba0c145f28a150e522d1c01a892f057a)) (q (ReplayFast.packedGroup 6 0x1c9c3928c730bf2267450b809d0c8e1f5a04ec7270e4a171c2dc836f06c213bc1548b39013a043c5eb47d7958e1c9c39283610b720dd40c380350bf2285c39486a10d3e0a2426487d90fae07ac5f447d983d62f6a3ebc14f029a3eca3e8c7290e4e177c55e826d20a6175c34147778ac22bd43bb86f68f93137c098411d8e561c9c08e81828f4b0dec1db839c8f2b179481c477790da1b66416878e8d5b191c2ee408d86d20d8404682ed06f6172c2e08649005e1ab436c85f10bda10a236cc5cb0b8209b42ee85e508551ab6324837b0d5a17b411185dc8d5b0dcc1b4820689f717942ee4489891226644c0815312a1122627d86d884470dcc1b485e70bbe082a090c5e5024102f61bd85dc811b1704046837b0e521c9c2dc82230d5a1ddc2a3854513e2192c05e85e709121a023bbc2230b8202341bd87290e4e1c942dc86490eed1ab611185c1011a0dec39487270e4a16e432686ad0eef1b7c2e885f10d02150c244c48900151ab63268fd104f6097205ec36906e6080401a87270e4a2bcc51f85f9017a26bc1ec826c84470da401a87270e4a0dcc356822312ba08043bb8af3147e17e44d785df15811dde1b4895d0b820dd40b5808d06f61c943bb89991f1e13ea3bbc36906e60804393872506de0d840a8899d12be1af45d081e920991ab639387250c921b82111c5c106d20dd40b587250eee27c4575822311fa1ab2111c08d04460dec39487270b96170421f83e507d617442eb85ef074e1a043c4c39108551dee1bd80df0c963df23bbc7270e4a26744cc89810d7a0b6c60b408d811a012c111411f8e4e1c9408f47758e4e1c942e085b90a8e150c2f686550dbd1d9639284fa8e771c9436ccaeb0d5b053c4f344a58e4a26fc0a78a5884db1cac39386d8811b17041b4837502d61cac39385cb06e60d8406884a5009a09b41eb83dd0432023435686d98bbe187a046c5c106d20dd40b580350e4e1c94046899d0bf2257a046c3750b960dcc06880350e4e1c9436c85f911c22a9c5938055011a2de236cc0350e4a292c3198a2c8d5b0dcc1b082190b960dd40688725172e2ef410988cf12ce0154516426d8e561c9c0c18623124e09b231ec7270e4a267438d85c10b721bdc37885530d6e151c4cc45a79fd218f22c1c3b7008113ee0a8814d141d12961bd872b0e4e172c2e3837306d20d840268207040217bc2ef8fb50c3a0f5c10c83a7038607541e243fb8e4a0fec4b3445385c2078a1fdc7251536054453d426d8e4a0dcc1b48b97040e09b445e805f119909b602b805912bd088e39487270b9617041b98369005e10a421384c50d162af4034c285040100d639587250b820dd41b4803500d205ac4cd41cb876e00fa08fc5ed0dc504763118927172d01a6392872b04462cb40e58069020200d439587250b9617042dc837506c2061c50a814d029e2bc459f85470a861b6c36c826d125e047408f84b7173630bc62d842707ea060a111c1cb00d2040439387250e562d2418385610e522d1c38d85c10b720dd41b0865f0a02061c50a814f167e151c2a186b708ee1bcc43487470445072e03481010e561c942dc837506c2061c50a81cb029e2cfa158c24d05d5088e40c84a483971c9439583610b7201a40808375030e28541b48173029a2bc41118b2d0b4e072a111c7250e560d842dc806902020dd40c38a15029a2bc405d826d125e05bc08e822300960f6c0178bbe8447088c392872b1156002a136c7250e560d842dc806902020dd40c38a150e4e2d244558729168e1c6c2e385c10a120af40838105166a027424184ef0a8a1a6c35b85dd043a197433084c7156e17a412688a0843b0c1c2b0821c84471c9439583610b7201a40808375030e28540a68af102e61c9c5a483070ac21ca45a3871b06d2036417586b703962cb407680e7156e24bc33082b70a120876379891510c9072e39387250e562d241838561032200d43948b470e36172c1ba83730cbe1404379886510d221b43a287470e961dd441288190f1e16c42548af507f6060c1e98b2308ae114c46e8af901aa115401b801f144224bc15d813e8243177c21540bd86d20dcc100872b0e4e060c3118927135d02ee1b483610be20bb2034c7250e5600d41b98369017a01a41008a5c80d31c9c392872b169215840c880690e8a1e2405e871b0e522d1c43280bb0bea2b2c55b83070dee197457a865f165a2d440e580351156172c1ba837303ce015446e80d1001604841cb8b14817701a43a2878901760874392872b006a0da41b980bd041607b452e421d8e4a1cac01a836906e602f410589af14b9072e05e80350e561c941b983690306072c1058a5d124e017c5cb41cb817a1c9c3958035135102f6034874510ca1c9c392872b16920c1c2b08729168e1c6c0e585f50bc62b2c37a8ab7017a18742f786b70e4e1c943958b490b8216e41b4836104ee0ba457885470fa102f639587250e4e2d243948b47060e01a43a288650ac21c6c0e585f50dee197c5968acb156e02f401a88ab07222c5482941cb817a01a43a288170e4e1c943958b490ac200d43948b470b9617040e5842b07020e44596865f20b5072e392872b0e4e2d24034874503061e242b08191006a0dcc1b48af500be081c52e40bd80d21d1443288170e4e1c943958b49060e158401a88ab0e522d1c38d85cb0b822be428280bd165a) (q (ReplayFast.packedGroup 6 0x1b147f084808f6b1ed436287d310c121a653b86bb153d219635f86bd005d213e41d8b1d0d762c6a426c929168120ee393872515b62b8435c8ade9073053c51d481f945218bc513481b9472255c02b88ca8fdf18bc54a437586e6021c1b0821906d20bb41ba8431042629c21bac3c70b8216e42a38375010e23f410984310fde054c54148198d7228f240bca3b0d76295a3f9cba107f2320a3f8c7f10c6718ec31980348fe31cac1fd862f14ee05444b247ef8e561c9450189ff0c6227123eccb0d161217e452147d783061cac3938afd0fa318bc52085f915fd01b65f9872b0e4e2a144ff8b2101122364036806b15fa17f4524475d82de007404b80031f421d723c9c191057204fa3c7c02d044a01543a7466b8cd619ec2ee47758b161c623b9c59109d51dae0a380fa8ed311b42b285ce8ecf11d406847658cfe15b4380474b8e4e0b2c33986b08e8f0c1c37a47458bc20e72337c5b30b6e10a2267c50d0b1e119c2e744a38b621e4c0c0445f8c3619ba0b1c19500ae157c0b143ab83220c0c02a8162873f000c7e78154823b192c1bf80db0972126204ec2bd0a1216c43b3813a80d301241f2402f805e01a402387270e4a22b41ba85c10b720da41b0800b01b2035c06d82e7030e2bcc50b89f1013a193c36f86e10be2150a017c5c10b9600bc08e842b084e17bc034804b0e4e1c9445683750b720da41b0800b01b2035c06d82e7030e2bcc50b89f1013a0c1632786de823b1c9c39283750b820dcc1b48b19073e081c531811d00be0c121cfc7250e4e2c64395837306d2188c10085e30c3a17bc0178c550457309c1fa8b92805f00bc61f4223832a0af42848bdf018505fe1cd839f0bc210a2017c38100d21c9c3928729169622b401a871b06ea17042dc8369005e2bec22f8505075e2d3c3f787f1109e20fc413881b02fe3e0c0058b93009605ac62a899d02c216c42948b430a8611dc25b84a3165d05fe06c8222823f1dd408f402f80d20edc01787270e4a22b41ba85cb0b820dcc1b4822301b209dc7c180d5172623840b5899d02fe1d2a111cc0b0e4e1c941b4836105ce0b6c579414b94320e32091c201084e188a034c069005f00bc076c11b18f100be0178c7717da1c9c392836f06d20a1c6058267157101a63938725115a0dd42e585c10b720dcc11580d311c21d140a580d70016048c5dc80b5172603b4024806918c1048e2e58375045630fc2e385b906c20f1409183a3031217a411187270e4a22b40a580d700161d142e5837306ea08ac06988e1142e04dc5dc80b501122a9c0df81bb037203cc5c980730741048e61f822302961c9439385cb06e60dd411580d311c222b459383ab0246285c0458bb884471c9c392814b01ae1d142e5837306ea08ac06988e1187e16e41b08931005a00ac57d8a23099e0e8c11181bf031204ba267c0d706ea16e41b081890261052e3a287250e4e172c1b983750456034c4708195187e171c2dc836f06c2052c0c58931142e00b40158afb1446133c1d18b270446022c5d18105037e2b3a267c7270e4a1ca45a58509057a2ce4083858102761dcc439881f099d1d165b6822b833e1c9c39287291696007c3a2822b0e8e00e401b8a2312620aec0e781930a122c3c09f474b80ae2c620e7c2bb039d1d1e5dc87270e4a0dd42dc836103aa00f40a0818b17a205bc50b4745805e31dc3a281d500811d16393872515f622b41ba85cb06e6034407687450bd21d1a076cc3f0e4e1c9445680ed07511d1e0d0839d00da01e482981bc8e8b1c9c392802f0b8e170461384c70e8a2cba076cc3f0e4e1c9445680db09be002c0768bd08e8b1c9c39288ad0706128458c8c6100da3fca342c6511f29140620784a5809201fa1d8c50908c608b40ca802d018a0ec43b587e10fe50c160b5899c845700d43938725045608b4511803911c1088e3938725164e00d43198aa6836b20b43b4417b845a118c06040ed8e4e1c945f98047036a285a034cc550a8614b45a1402f805e0c1461f402f81da088c560802f0e4e1c94456872906ea172c2e085b906c201a425c84c5084e129431e86470a0205ec50b45018e4e1c944568fb701391296393872506ea17042dc836906c2012c1ed82e7031205ac5798765133901a607687290e4e0dcc1b480690d1505ee4d0800a81db00bc32e87270e4a1ca45a588ad006a0dd42dc8361009e01cc03c807b11c226741168463094a103c00580db01b2035c0c38a17013a191c0768b2f0d0a14040728931057a291c00f874e81db00d4231822d0e4e1c943948b4b0e3603b40738ab912620adc17f850902f61aa231ec68320a61a02252c7250e4e00bc03d899d00e61c9c39288ad06ea17042dc83610016036c06b8543030e2d0c0a78a16860b00bc046804f0e4e1c94252804917e601c4036830514c6189c31e873b83d62fb231ec7270e4a285c4ce85c10b720da41b08c730bbe2af413685ed029a2b0425c82eb0a8a1cea182c65d006a1c9438d874712be22f418285f90c7a21943a2883920451d1e017865d006a1ca4392871b0b9617040c88561060e058c3bb878b0bea17e43a3842514c220641c084c520b6294a252c37b0cba023402787270e4a1c6c2e085b906ea0d8400588d701b6036406b81870fa21f5c531895f060e06442b081630f1e1d2c43686f30d6e151425247d786c216e41ba8187006a) (ReplayFast.packedGroup 6 0x78a83ac1c520e7083414487c2a0e309dc7f4506f83a60a4c0e2506d8b2e06224ffc2cf13fd41ae0c380b0a0b30c441178376971f2e3c5c6837697631cfc0f0476d8bd21db411f8bb107392f6e82c87e50ff20f342168bdb1fad41a623483a6a0cf164c09484ee8edb17a43b69065847e08ec0dc50638a3e11fa830cb2d20b71ecc3e28a22a0b30e241d683a917b713245ed505383da0192826c47d20870eb426483a8a08311942254b5d96ba1ffa498c931038d40fe16d87c2a07b0e3c24e8498a077004400d8734a0730fcc1c750338e6a2f4c3fc8d4aa063092c814cfa70e71408e32a8499092e134429d4fff8dca1b7c19e87749fe31b9c36e830f0e093fb618a87049fd3038412e4fe38f363f7e7bf81e29fa3078c7e7c44f04913ed61db83a89f6301fc117831704053ea60a980969f43147c24c849d165f2cbc1c74f9581b612cc24c4f8f8caa036c25b89a909320e6c26883b30a753df63d987e90ffa35ae1c58d4b94c60f3229dc5350a76173a5f9c6e50e0a0d6438c4be9896a0e825f2c65509352f7e3f1838a97b711f4407880b0ff21f8c1e68a6307112f561d683a697a72cbc1c54bbd84c2091a5d8c46f0c892eae1e88ba39ffe11fa5cbcfa704952b1e2968ac6812302443afc75f0f652dee0f0885790ae1eca5bcc3a1093a11fa5aec74303c12d4e1db83fe8dc70ecc1d346e18dc6175c3704b4f842607825a5c00f15412d260ee824a968f3ee42404b438f2e0d5a5a0c42d02da02c259fc3ed093a0e8259ccfc103c12cd60a08042965f1f8c0014b2d90261ff4593c52d079e11fc592c3ed093a219a591c1d5036d2c7e3d981e0963b006439e4b1b8e7a1f141234b1985820aa213fc27f03a62afa58bc47101a52c5628e80fa961f0a040de4b0d8d8e177257fc2d303c52bf60e881c295f7107c1d04af987e6418257ac0b500c92bce65780111bf92bc614481c695c307240d34ad989922b3e2168fd6959714b41d383a9085a1324563c3d11ffe20da560c3f3157b14b455cd001106d2ade1c983a6954f1cd40018f7f0f3220f60f181ad05a620f2550c01b0e792a5618c8704950f0a2452ec1c7038a08340e48a5c950714b441b82db101e3ecc7bf828914ff0794538c20d038d298e1d68a61885a0e9a52ec73703c11bee32486fb0dc9296600c80b5001a1cd43ab806494a7099c523c2471f5e06b2520c29d038d28fe32b80dd053a097a51eca29079928de16d87de94531fd43ff87990e8606a4513c1e1044f072411344fb86f2192427d4a2385b6288612481e3143309840f381bc942f0dec4224a158616081a4d5c4a108f925960a080f890cf17a41d0485983da0fe43014857902611f2424c47d1f7e0e3a422c6491fbd210e29682db07a220fe12587c70ffd20f6130825c906f14b424048338ffa0f42416c83d10491fc62b285448f1f147c3f841138322044a10ec4610f1d05fe1bc817e83271c7c10e409d832602723bbc1910eed208617f89aa894f0dfc25347e183223fb23e9c6b712c91e4e281879288bf0de422f47478e3e1d1a384c72115951aae39086aa8de31c7438446a98e421aa20cac71f0de103160ca80c481830654060413f832604fa09dc193027504f60c9813c8de71c7c37946f78e3e1bda377c71f0ddd1bd638f86f48f231f843c84797905a1e5a3a0c7d30e811f1e3e987c68f0f1f4c3c3478590421e123acc8210eb1202641f8808900720fc401480190ce2002417c83710891e0e41b878290532124419475790921d5a3a9c8590ea5209e42b88428b6320bc2d84825905216c2411c8270b611f7641285b08fb7208c2d843578fba0d5a396c7db06ad000e39680028e831d0400147318e62000a501c3791f05030e0ca80c28303063c0c047758e4a1dd23b2c7270ec927fe3948d6a8ecf06743b3474586f21d12034c37d00d1274e18587ba82f706540bd49c58e46408a4d4c37f15b116961bc85a49203066448046cf88da1b3a4d0c72720512676163903c81ab067406a40cf833a033a069c19d01a50e761bc839c81a30674068416b833205aa1f3c37d07cd062e0cb818a830f065c0c346438e56190a320c72b0c8118fe395863e87370de41cd43a186f20e8224bc37f092d12561bf849489270dfc249439986f20e621d4c37b07510e9e1bd83a689330dfc24c449b86fe126a1f1c37d07c50fae1be83ea9337192c7d443e586fa0f921f4c37d07d126062f78fb48e0b1c9c38246b58e521ad238cc7250e311ace39486b28d631ca43584189832e062238bc7250e2d1c5639287148e271c9438947038e4e1c0a380c7270e011bfe39386fe863b0c5c18e47df8496113c0f1424586ae16c412287de8fab1f541ab496786ae1f843ef47c384960794227cff10f85020602380c70101112622785b7089125962e085b906d20d842a382eb107525462e085cb084a2ec45de8bab07e61f5a498c28904951ce639c8002860b1c9c3928304909f18bc575483b907621944274929806a1cac3938928925f1bac63b484f8e4e1c94427492995ba1aec5904095816a02523afc8210ebd249e26482890d49245639387250a7e1b7242ec83710b923f63958727150a17e454448e18b8216e42a348dd8a5e2baa46cc72b0e4e00d459e86bb15c9233e3958727006a1ae459048cb8bee060a45ecc55115714c41e848a1964a2a1c3188b1e90e7))))) (q (q (q (ReplayFast.packedGroup 6 0x8621fdc5ef0e4e1cac2ef861d082a2a04323898106fa0194106842d07ae30fc21f8b9d07f62f0c00a800b01ae1d745eb4a65887e086248ac5ef06fa1cac39389150bbe09b430e841514ca2a043238c8a950317bc393872b0bbe187420a826d06fa0dcc1b48895040129961b98369108a080248ac5ef0e521c9c3928c89190e193c35083050dba245434f828905a6147c63384c91f660a7c6074455968e1f9a032c06508aa177c63b4455987e11544c08c270cba1cac39285c70b8231e45328685098e29cc5488629151529ee08d8c0694cb115461f82131772070c21f909d14c9019622a85ef00ca02f461f4a7790ba1b12537c8130fd212841c68a6ba08611ea534c0e109351fbe62a8acb18c1115639287270fde17b403286dd0dbe11545348123187e0dec2e585c10b720dcc1b78369038e070c0ed8543202e0384126800b008e112c1d38fd70076120c07d47ef8fde31f2093c127030d29a63f78065187e0dec2f185dd0bda31f244ac5e30bb921a6395872710d11fbe3f7806518f20a7c44a4a4b83ce427a450c5af0fb91fbe35b836906c20ba40328c3f0e561ca439387250b8216e44508a4b0d0a225434f8541051213243f78c0318a2243435c808d0c522a7a525c8a118260b74046872b0c5229da4cec8330f65228639288a118260b740468a7a91431adc61f85c10b721a142a08c550fdf019461f88950e4a1ca434f84c905121a1439587270fde301c16e87c30fbe092c31981e70f8a188c3fe83ed07991fbe2958481101e1fe41e886331f19115661f837b00ca17842ee85ed08aa1ca43928c55181631f463c8685112a1a7c630828909922b0a22ac455038d1e56525872b0e521c944504455853e31e2095c52b09010196032808d8c6e18b401a40799fbe203a032c08d00ca194c3268c8680cb02342e987270e56175c30e8079084230fc20681c30c3e079c39480650c8e04ac1db839114de1a2a095c79518d60ea422a84c9093a2dea032c5d30e4e1cac2eb861d00f2108461f81c3038e187c2e08369133a01941d4869b21460494095816b01ed11562e585c102fd01962e987270e56175c30e8079081a316c2108b9b187e070c0e3861f03ce0fb41db845516e200340f087b30eb21ff403283cd016a10b45df90a11fad023603c8c3f0386071c39587270ba6175c30f861d0e52197463c86530d3626741d48391011a2a8c5358663151d023604687ef1519023632f8a6880f330fc0e380790e561c9c2e985d70c3a02341fd8a81186129a63328a68950330bc39385c70b821a1432786530d36308c2638c3517fa3f5c54083d3152e1ae45498479151d0fee3238c30811b30fc0e181c700f21cac39385d30bae187c30e87290e4a17042dc836906c200bc5528a9b185e1924326864b011a105403d82e90a820fea54dc65d0cc229b4128899c9503308c2e085b9183e15042958a9694e731842508c768f1f0b9c37040798f1e174c393872b0bae187403c8415214a0e0430f8c3f038629cc2e585c706e60da410081d5038e0f141d4869b2146137c32d4a73987e01e42e987270e56175c30e841503861e3c1c0861f06f6172c2e3837306de0da41b0864f038e0aa410081d5078a0ea41d3812b15352996025843f015a11541d347ef8cc229923c7cc3f00f21e3c21f90a50cb2195c32987ef04262f0a3f7c36106d20bb42e083810b8e131c6438c8b18d612841708a728f1f17041c085c7214a196426386570ba61c9c39585d70c3a01e420a836906c2311402583db02d60bb43c7883b18de32245e384a104262a023c7c72b0c661e3c3f783fa988b19642dc86570bae1704564c54507d501e61c0872b0e4e174c2eb861f0c3a30fc1bd85cb0b8e17042dc842700f201cc00590a9214e194c62280dd015213bc56450a7987e0e042e987270e56175c30e85cb0b82109c30f807900e616e485690a708963f5c34d81c6a14f0dec00590a70b720d8485550a78e521c942e585b909d21a947eb8127214d42b661f83810ba61c9c39585d70c3a172c2e084270c3e01e403990a9214a0da41b0865b05ce047a855c187015142a61bd800b0b9616e41b0848f01be42a2852c3810e561c9c2e985d70c3e187461f837b0b96171c2e085b906c2192c32390a5084e01e4039800b01ae13bc854c1871fae429e054844aa14b174c393872b0bae187420a861f06e60da410085d30e4e1cac2eb861d0c8e19341c08c3f06f6172c2e3836f06c2071c54e82a9078a0e9c06b8a9b87ae002a54cc38f0fd61f9c3e38fb90496219423f4a978e521c9c3928a9b152e2a6435d8fbca147171c2dc836f06c20aa432c84eea14316e41b080af025a061a1bac375178d207e3958725103d427e1f68622953b07540e14a4b8c661cac3948725153a18bc5524a498bc61872516c62f14f9048e39587270b9617041b983690245207e524881f14592926319872b0e4a29243188a4aa13b17bc024841507cd426e16e87de930317844c050998bde0f9a84bc2c50d6542560b5831301f5424e2b18546a037195c06c901aa1230c5c103508f846a19124c4c9f9029a2622846c21904620712845c33f0311422605880ab210f08cc06a424f849e06da842c20d15e1420e1e285b709dd420619c82a8979f2f445e78376a0ff1bcc83ec5af0a9941ee1f9838f079e127428f8498a0f30a240e250778e7e) (ReplayFast.packedGroup 6 0x31dc3758c7d0ba2174c04680a291971b745618c78872b30fc5bf842d17ae0e545ea8ab711950e565eb85e5160a10c42168c3f16fe29cc3958727005e18bc1d38393072a2c4c59583f9156b1c9c394872b168a2ee463b8b931406198c5a88ab497fb005c1c54bd78b9617fc2e08065084a2dfc5eb8bfc9807083c4114bfd8c6a00ba5ebcbd5119718bc4654bd58c6a00d25cdc4a107192e0e7d3824694e701946398a73160b17fc62a4a738bd2309c1f98c3f18f2172c2ff85c1203a060c2f48c270bce1cac2e38685098e29cc3148b04953f3e6c1e74a9987da020a467c5d51f6d1cee032873b18e517fe5c18b7f0bfe197449786eb0e561c9c1b98361011a18a431a8c3f1642299454f45ff8bfe2dfc63b85e70e7517fe5c18b7f16da174c39487270e4a31e435082890bfe2efc630892f0bca179c08d8c2717da302c00b8a991736291a2ffcb6d0bfe318240cc20d016117fe63c8b8316fe2db4395872706e60d842ff88190d7202343148635119e2a7c546ca65187d20662e987250e521a7c2648481101e20a454686028bff2e0c2e987250e5231e434f84c916fe2db42e883ed1032147c240880f10522a3431485fe951b1ca439285d30d420a2434f84c90d762a3240cc6b700ca1c9c1b9836906c20fa402482ed040e205c4328818977f00d42fb802e9737098424e868a925f24bc0174b8398f231f42e8811b06092dfe0328c7296e3046c6404b6d935e30fa5aec20301092d1e00e8fc88ebf1d7c04b410993ba273c08488f893cf1ae44f34ad78092103c1f34a918bf617e456b4a4b840601f2524c5cb06e60d8410c85b90896292447ec08d11f929261f68a3d84262a4a22dc7290e4a116a4d7c68518f1267e1f687a50c79121e032837306de0da41b082a9090e093400581bd008e081a4c0c64f09dd25764d781eb03da2dfa42bc5c106d2011c0b547ef8b9616e4053844a8f970754021463d98ba0fcc61a43fb89921202136c1af0405048e4ae82e880cb0fec0328c54823f005c1c740a38e4e1c940914065823e17840328c3f06f618f42ee85ed01460eb43a283ed04da10b410683cd0ffe1d0c0f28c79023627c23d4cfcb079918f608f80a3075a1d141f68065187e1784136842d041a1cac39385d70c3e079c549411f987e028c1d683a9023e13a463c411f80ca30fc13685cb07f616e422580a706f6047c00541238dba1b7c28f82d31f99047e08f863d0bae048a31ec7a91491048e0328123037e1ca439287ca82470fec61f80a3075a0ea40e284870d0a1fba08fc36f06e6048c0ed811f0389121e1b7836115220aa208fc28900ca30fc136842d07f608341b4836101b60364173811f13e23f343e1899f182d048e61f806501460eb413685cb07f616e422580a1014e10b41068041007e075409180e300fa01fc0f383ed152509b65ea80a2825307540dc40a3987e0fec62a812904da019410685c106e60da41b08219008e029c051816b17263f5c1d384c9076e2db400684870c7a2af4630890917a2006c3a087350ffe3dfc0f2898105a6047c63e463d87f6315413685e10e561c9c392836906c20fb41e483a10c3a17b463e82ed154a122431788d8890f04a4023863c825330fc13685e106f21cac39487270e4a04a4216800b0c7a108430e84870bae1f4e34f8c788c7b18f43e9826d0bc20194106872b0e521c9c39287ff0e8607840f3861f0372175c0df87ca8fa70fec62a826d0bc21cac39383cd07da18742f688bd18f918f65c983fb18aa1cac393837306d22fb410081e9002628f4311412980ca09b41b983611fae0e9c10c83b704da0de42e585b906e60d840058487084203540944487899209b42f08065041a1cac39386230742079c24e848703c2215c630426d80ca172c2e3837306c230fc136842d074e08641e287d3008e18f23e9c3fb18aa309c032820d0e561c9c2e585c11726109c1fa80150c463df4807463d86f6002c7eb85b906c2031c094c0ab0252061a136cc3f00ca0dec1fd8c5506e60d8410c8a4b04da18f42f680a718fa31e408d87d294970fec62a8a4b0fca30fc613872b0e4e31e43428a73071a0e2400b83ed17da2d1c311463d87f6315461f837b0e521c9c2ef826d0bae18f2136c5df0e561c9c13685dd0c3a079c324864d07da27c48054a4b80ca083439587271efe1fe40f08a4b07992d1e1fd8c5500ca08340f381fd03c22e4c3d983f50ffa0f32564c38b0fc61eaa561cc3f0d0a17042dc8542954b17042dc84830a812a6e00b8f9c952f177c2ee4a9396ba0f32548c5c70b72038406e84ee951f3e5c1e64a3d87da28f23d4c72b0e4e178c3d44a4987f61cac39385cb0b82109c524812293030194106872b0e4e07840f281e710ca3fbc311430586d20d84173830487f70fec61f49158e7e07921fdc98107f6309a245c16f012d0fee032837306c20fec1d68a65074d0fee1fd85ef0e561c9c24586230c3e0fb420a85e312292a3663c811b151731847d98c0a922b2e4c48a81e917d9122e032837306d20d8424585e30432080421f909c8917122c2f7837d0bba193c63c448b8bde01941be837306c20864025843f0bba3f5c1f5848b1519245632e8c7917da046c3428c0b14e6099c5c143fb922a0fec63b47b58f6a0792540c85d0f610fee2f783fb1502192c35b8a8b151b17042dc804b15912a2e032837306c2)) (q (ReplayFast.packedGroup 6 0x2a4456a46db8e561c9c4c485f913ee05344c34487947225640a689b4823701341b9836900ca081c2e585c1085200145bf8c3f06f6028c2e385b906c20b9c32b85dd0db61cec42b84870fde046c277849906e60da403282070b96170421487d111ae0e5a3e8c37306d2019410385cb0b8210a45bf8c550e561c9c3e885fd0bf60f2459047d18e561c9c3e889f7029e261a243c37306d201941038b7f0b961704214873b06c20b9c1218c3f18aa121c296868514f5121e1b9836900ca081c5bf85cb0b8210a439d85c70b7213bc24c85b90b8e13bc1b9836900ca081c2e585c1085230fc1bd80a311ae0e5c4ae8487038d235e62a84b704550e5e1cb895890af0dcc1b48065040e2dfc2e585c108521cec62a87290e4a2f9434f88518a5a31aa3f9c1231742019462a87f30b8216e42a385cb08522dfc1b9836906c2081c176873b03da207c0a98a38903f24d44dc815113611e3e32b86550f1d0dd61ba8c3f0b9616e42258fd702021c9c39285c70b820da41b084770a8613bc370811b05cd0dd62e585b90896048c1ba8c548c67120c2a1406d808e0dcc1b082190b9616e4225807716fe315431981e70c6a2ee4036863110a118ce1b983610432172c2dc844b18aa207c3198431177118ce1b983610432172c2dc844b11fa2dfa03dc48500ee2dfc61f80a300ca172c2e085b906e60da41b0807b11ae215c489890100e201bc2a1844b04323f5c24183a1103e18cc46c89508c6718cc515892c9227215c242807718aa2dfc39387250b820dcc1b483610dc205ac173807100de195c39d82190a5a244c1e4892d8e5618cc51649138b9616e4225800516fe244c0b788d9136d244e2e585b9089601945da8fe712a12366393816f00da17e450048d780f61ee661f837b0e4e1c942e085b90f721b847f985428f7330fc1bd800b06d20d843dc478f8a861e3a03dc12318aa028c2e085b906d205ac2a388d900de01ec07380db11ae03ac6378c89074214b41d78c3509422c0a46cc5c10b72151c1b4816b024612145bf872711b2244c49680e7008e01c45e3816f137a17ec4fc492d82463154051872701b603a406c88d718de06f460b8c890a5a2fe41338ab2922723642e085b90a8e0da40b58123090a2dfc62a85f70bf2244c07380db11ae03ac6378c890a5a197c5264913808e01c45e3816f136923662e085b90a8e0da40b58123090a2dfc395872711b2011c0388bc702de284c4fb85fd137523660918c550e561c9c46c8b3d01ce14b406d8c6e91b3048c62a872b01ce036c07488d718de3224296866115612336063803e832701942e585c10852280c21240e7a02230fa03bc1010b720d84073818700ed039e2e585c100ca2dfc0c184250852013c01a802f0bf2048c61f837b01461c941b9836f06d20d8482583b707fe039c07880f303260c1c2b080b70db221b43798661122e28d20c9c91712bd01de2e585c100ca2dfc0c18429009e00d401785f9187e0dec392871b032601c418e8077137e244c466800b031e05bc0b882bd045a05ec07481b5146a0c041ab419396da00bc2e085b90a86064c32f8c6118aa172c2e0806516fe060c2128c3f0e4a2b2c29683911651064e2e085b90a8600bc0918c550e4a064c2968c608327266449682bd0a12064a45ec20d1261060e5df81828e771cac39383951486295c2fb8a54872b079c39587271ef60e521fdc3d1085a0fec7eb41238d6e30fc05188bd085a3f5c26488d9143e1cec1f683a1093a2a9425b8c6105c211ec4078f7f10b6048a39dc8d918aa1cec1e74a1f91b201946398c550d6e172c2e085b906d20d842128c2707e60bb42a382e115a523662988c54917b22f439dcc550d6e17042dc87fb0ffe21743a18b6d0a82318429582e10247019463986b706d20d8436181e30dd61cec2fc8c7702462362479c2e103c9232e0078a5c90a31cac3938a89152617dc54247ed83da2e723eccae9029a265a3ebc2dd0f851aae0f58aa68c7b137c24d45ff81b63f9a282c53105c23f321d7c0650c7a320a1cbc14f13690e5639587270fb106ce14e812e814717fc62a8b7f0366179c2f28bed184e005c0d985e70b9617fc2e080650bca10941f987290e4e0e5434582610306028c0e481ab0f3620a4314839703ce18021cac1b30bca179c1d7849d07e6172c2ff85c100ca10941ca8396875f0dcc03288f2872f028c1b9836f03b617fc032872b0b9616e41b08a4512ba020422582190fae18cc53e43958b9617fc2e080650366179421283f30306179c3178bed002e2a3c81c41b3814617fc03285cb0b820e542f4901d036631cc63b8c2707e6060c314872b0e521c9c5898b110cc22ab21cac0a306de174c394872506d231e4350811b037e0a1c5f6872b0e4a023463b8c0b04ce29b43148a66857714b423f40a3814600bc31480a3072a30fc5bf8a730bfe174c032872b0e521c9c39285cb0b8216e45a28b21143e112c15d808718f21a7c1d18af70a0a315435588510fda0ebc58984250bca0e5a1d7c45907e60eba1cbc5ff00ca1cac39385cb0b8210a42128397009e2ad459540a38b9617fc2e08065014610945bf88cb0bee18a40c148cb8bfe174c2e887270e4a232c58280a3187e2dfc63c80350b9617fc2e08065084a1cac2dc86850a82309c63e83f30d722c22051c5ff18aa17941ca80a316fd2ade3fc83d08147) (q (ReplayFast.packedGroup 6 0xf23b4c19903360364806473b8332066c06c80f88e5706740cd803c8e53196424b47278c3e188418a85710e011c9623482350c8518fe239863e8e37164c0c246d78a16163c04646858dae097a315c53f07d117f632b825c8297005c0a545fb809617c41f445cf858a1ad22e5c50f0d65171e285848309dd170625c84ee8b730c44185836306b20aa47f484ee8b5716842d485ab0d760c9483f453b81be13843288496899f0b3c35a448d8ac216bc17086f4856f0adc33086a8890b02bc2c9812d0676061a22dc40d21310fde18c861b0e050fc6286851b02650f5628b85af04d60b7c37943bf82ca03da1d7c4e91fad0e5628e86b486ef05241df803e86e710841ce436f8aca15ac24c4369810601fc11c80d286c316f40b384b3069703f407c82c920250c1600e8fc71346025c56c8118805f00bc82c42fd805e3e3a178c02f20450bbe017853a845700bc3b44211805e133a0bec02f05f903b6017877e814700bc43c408d805e173a036c02f06ed0196177835905e100be036802f0be203b41828c78806b07ac465402f806a00bc3238c78805f02340178c7d00ca00d41b4836101460ba4329817d0dd632020c1c51f085a0faa0bec36106d2028c01a818305d1028e01a80a302fa26cc0c1c653190d05f663e808d005e028c03280350dd60b7460686531901028e0468c7d00ca028c4978c7e81470234017818308ee31f437580a2811b31f403280350e561c9c1b4836118f2194c174808d181a0b741088065011a31f401a8c790ca6303416e81830c8e31fc1b4836105d21cac39486b91f7a18a4576408d806a31e4329836906c20ba43238c7d00da0dcc314822b0dd6023431a8c4702fa2994494422b806a31e432989f106d20d8401a8c790ca60ba4036872b0e4e0dcc57786310c5e29e45468ade830700d40c1865118f1060e63e8065006a0da41b08c6518d6191c3298c6705d2301c16e822a81cf1f6450640bb829e25fa051c06518fa1c942e085b918ca151446e403580ca00d40518c0d011a019401a8c7d05ba1ca439287c305121a8464040a3806a01945b8403580da0df405185dd18fa039c28f806d06d20d8405d86b9006a060c1ea80ed05d218ac41d40bb98fa039c432806d0e561c9c1a580bb15dd0d2e314802e81cf03b463e80e706d20d84174822b05ba302a115c6eb005e1cac39382118c522bba073c7290e4a1f4c0738c7883271f1c12440e7899231f439487250d420a240738c0f121a319c3428c4682fb21a401a40e78e521c943508289099231f415380e70d0a0b8454540e78146171c2dc899b09d901ee00b8211071901de0ea81c480db0e5403b807b16fe30fc1bd8c55014601942e085b906e60dbc1b483610016039c023820700da0fe411583a1096e150c5c7852d0e7501b60368c3f00f60dec00580e702fa2aa41b9836900ca011c1038b7f00ee060c62a872b0fda1214522417d8e4e1c942e085b906d20d843c7412383da0782073cc3f00da172c2dc844b12120dcc1b082190e4e1c942e083690a861b8452082e680ef01b403d8193187e172c2dc844b00ee3f5c2748bc280ef31543dc8b7e80db2f443948727020201b41a58123075e2cdc0be807701cd05f603683af0e521c9c1b9836900ca2dfc0be872b168a17ec52f8207008e1e521d7c12306962dfc0be806d020230fc1bd80a300ca1cac394837306d217dc2fe8b3314b61f4410385dd0f2a01dc7c2412382fa0fb40368b7f0246315405187290e4e17042dc83af074212dc2a38c6f0a5a21321a5c4c9024630fc1a584cb135e31bc22d8c6a8697048c264848d187e3f5c5bf817d177e15fc62a83f707f20fc403687290e4e1c6c2e585b91056209443a87490de20d2c197832d0896021c06087ef0bee2a8c05088de8fdf1cac3948a11013e236a246cb5716aa116e394872505e505f62e585c100ca116c2128429072a01b40808c550e5216e43ca8a0300ee2db42a18c6102fa14b4598417d987e172c2e0806508b6109408085c706de0e542148795140601dc1d483b7202605f40368c550e5216e42a18c610a5a24ac0838a0a80ef1ca439387250b8e17042dc836906c21f4403b854309de1b84350825305cd01de002848d00ed1f462e385b90caa26023cac06d0b9616e41b98361089608643ca47b988622922242c62f0c622a4a22dcb7f00da1cac3948b110c52060a1cac12318f901ee00287b880db01b407380db00f50dd64a3810511d5046e49d810711cd01ee080848500f601b408d8395187e315439387250b8e17042dc836906c2150c37082d305ce094c22d84ef18d63f5c1ba81c7085a028403f807d07da079c805439582461ca439288e10fa231bc3f78395124e048c63780e711c2315461f87290e4a1fbc1ca84c91fae1a7c352842d04aa210c60b439598aa14b45bf8123187e028c2e5837309022b1c55e880f085a0fb44cf8f7f00fe0e54069881903c11fbe0918c8a8fa3048c61f868519151b6e4c289f5029a2b4a08dc07b090a1fcc03680e701b60dcc1b48065040e172c2e0842916fe315439487270e4a16e41b085430dc21cec17382530cae1a844284077987e0dec393872506d20d84370898b05cd01b60808077090a01ec03687f306e60da403282070b9617042148b7f18aa028c39387250b72046c37085430db608ac46b83a08db71cac39384870db6) (ReplayFast.packedGroup 6 0x118c478831f13a2265c505874f057208a4015819703320d9c1b8804f00aa207c09f820b0ef2067c3d381ce91e30ae44784875920a0ae40ce8197029a232417c818d0e3a0c944784321832e0a3c0a6819d11922414584818d03320d9c2e18b3106420d2415782bd056a274450589cd1622282423189970912271c34b8a070afe1bc443a882b16422cde3398704938f17241b686b2932f16ec1af83518d2a1c62190c28f029a065c1a88321063e271c0df89d086a30a3c0a6819d032e23242e6837106a208b44cb4351851e0534598819705f22c242e4818d12ce21bc1a889cd166e282c267865d0ce62c843798a0c966f0a3c0a6819706a22734482819d1192063459882f918563f4c1ab8b331622282436c8967103a21bc1b385c3166e1c1432e867f140a156c59e4351831a0a3c0a68b3105f230ac7e9890506a204fa59ec13f02c612a4010802317a52cde14782f9029a2c240cb819906ce0dc45908a0d0e8e1bcc33085f9139a09b440f4b33805a04fa598c1970e4629265888a0886a3065c147814d0b9a0dc41a88723132f19145044351851e065c0a68905033a232401689ef003e098417c85c9031a06642e683570db2058c36d8351206e28121a8c1990336127407f428f83320d9c2e1819b051e265c3828351132b19cc33880fe91e300ac1148a49027d0d462e1836703320a3c4cb87030e0a19240cb89490646221448285cd06e22654322899306a21b2447882f512d219f42ee48f18332067445d822d0a120af4390865d031a40621a8c199033a22ec1b885cd120a265415e8645132608b4390819712920c8c584818d0912161416a835090ef21dc378428f832e06644a48323120a0bec1478995057a142438f8199033a22ec0c685cd06e219144c9822d11e10a3e3748b09051e1f563708c7a851f16ec1af871905f61c7c0cb819912920c8c0ce88bb120a06342e683710d2a25bc08282af0c8a264c11682db0faa1f341474b098b760d7c35b871716112cae0ce8197118208b44f0497d832e06644f1814f12f902ee0cb8199017523a60cb8199033623a40a788f8965326540a68a0a964305342b08a0c920b065c0cc819b120a053447648ef8e420af428488ee962719145724b118b9a0dc43224b09832e066424485c306ce1adc3818b0315ee17341b886450c522b92582c105055e2d0c0c04b03832e066435f86bb01cd2bde0cb81990d7202ee05d89e495df103c56b83e9130a05f41ce4aed937e0232525c37106ce06640ce8a4a8df7159437d499b874e3f5c1d684c913352ade55b880e95bf0f14239846d0c452b560f481a8925b2ac44964ac38b0e13b2260c2cb0cf21ad225dc4bb0982023255ac40d07d12ace0f581e295630ea42338fd6955b3f040d64a978c8e2a5a554c64f0bda1b9a3afc75f03c92a9645a852f1fe92a8e3c0815a952717b432486f90dc92a460f683f9153d2a3e1bf864b11292a362f484b707412a2e3e0880f049211fc1308a89893a03f2542c40f07c91e5619881bd0f2a2afa53ec3b507fd1b5e232865506de19545f286d7093129ee26e8fd683430de40d04a7988fe3f843614a7388b616241f44147828e00f2536c5cd0b861094533c19d033201fa532c19d032e02aa52dc19d032e10fc0554a57839200f252ac19d032e066403f83d30155293631a86c48f93065c0cd80df0f9129267e98c2a948b0c1c3794a438c9a096a51ac49d04c203fa516c6d50e2d28ae0ec90270089028623580a090d70b1c4354a1f83fa06f2319c5630b0e18ca45ac52f0901082646381051169081610283650411284e1b58363057e06ec5c381b69423010c01e850d08ea02323a6c37b06fa11a422244f5857a142409e874d018513c627a85b509e128061bc837b0b9a17241e049f9857a1aa24fbc0e10cb227e412f9007066a062426d89f693f31964070833b025a06244fbc58d093527c6297847e937f144c28583a8937b15242a385891377135c7eb49b98d4e1a8426a86b4936f16cc2df844a93670fa421b843d06d215a42a249af83f607d4036499f83e607e4036499b88fa26667df838c93170cf42c8869d0e31262621d8443042202341da83a8930f12147eb4765862a1d921a2c047042e0d140544985809610fc1f3421186f60e8c108839d0ad606824c0c87920d2190a4afc3a71fae14341e2495d846a1c9443c83a692b317c481a445f88be1a2a4a8c2a3038d24c62c4844c925f17a40dd47cba04e00f43b387ca8dff1bfc38285b30ace1c64373492d878a0ea2495cdbd08623ae2494c5670e05249e59182bf00ed244e2f18620921b1e140ad40a18466028406848fd81b603e2475c5190a2a0682473c6e10dce192438242118422163c0d0850b011923862f4886707d20e7428985890ac6119c04648df874e3f5c115c587045523762c9908a91b714ac5d548d98a5a2eaa46bc8a10de5232e3c387fe90f311cc321486983aa215a432c56b01190efe14083be90af06e418881ba90a313a4099484d8d421a9c28786b49077165438b48198b2a1c623f9c31900d91fbe29f8be48fdb3fdc3b747d38d3a1dd2115c50d04551f4621883d08d230b1484b86b50d222a5a3dcc40b076a02323cac2c10f1d04b619d812d0b26062a224c33b0b2e1124225818b08ce04b41d4478f846e0c2c036477f833a066c3bf41b3832e066c0d9477f83aa)))) (q (q (ReplayFast.packedGroup 6 0x145c4a782fb032a208e43187e193d61bc228bc19b03322652135c197033204d454983010912252419189050cba063416b8b0305be19cc4b482b50a9a145c13547d9832e06644c9814d14111f562e683710c851e263c48ae681cf065c0cc80e68f13065c0cc8b288efb065c0cc8abb139e053c4b546f380920fa2364c7190dc11aa61e0803e8cff04d42f686e50dce18562f68615161919f600e8fa28cf7194426e849a8bf3194c14f85f781b2097a2d7c37f0bb916ae2f78049082a0fa2214c5cd0b860df41bc8424863f073c0f043018b760d7c38b42b7886228f2147c717045308a435e86bb141d08a64f389de839f0834054413596120d9c2e1828f0e0a1f540cc81cf026a054c0cb8151056e24e42e183670e0a253c17d85530452067445b8b111296118c11687230336238c58485bb031a17341b8835f0e321c5c2d5864f0dca1f7441285f10b5e1d2437a85f70bf2250440f84290406013c0d780c5005624ca15bc135032e073c0a981510332170c1b38705129e0bec2a98229033a22dc588894b08c608b4391819b11c6063415a83010b56208c122820f063e0adc49d8997129916ae0cc81970336238c27e8509128e0c844a64301839e04d40a9819703320544588894b0c521222147c2290332073c09a8153033a065c0a888b71622252c231822d0e46066c4718b09031a1974147894f0aa60bec379886d1056140c27e8509128a251c4a68679064224e424482b50b550a3e1148199039e04d40a9819d032e054445b8b111296118c116872310f6066c471818d06ce170c3818649051e19cc33f867d129a25142ee82bd0a12153c364882b09120c9416a8356851f170c1b387030332073c09a8153033a065c0a888b71622252c11687230336238c0c685cd06e20d7c49c82f5056a0a3c24488e7064a17c41ab81b50c6224dc10c808702f6013c21482071282016440f428f8332065c2e183670e0621ec0cd86c90cd603fa114c1cf026a054c0cc819702a221ec0cd85bb06ce170c1af85770af614a42938579128e12244a187190e2e1a6413685f10bba1b94382867b0cfa03fa09ac19d032e17341b8813511820a3c2e683710c8a065c0cc81350452122431489e08453073c474822912fa065c0cc8135127a15540c6830111dd141e3be813e8603073c114897d032e066409a893d0aaa23a42bb85290a4e15e44ee89d90a12065c44385bb06ce170c1af87190e2e1a6413685f10dca1774382865d0cf627e45f789da84db16ec2e6844509ba313a114c26d032e04d40e781990d520c0411485770af62774190848884db065c09a85cd06e21c8c1364301832e04d40cc893d039e23a42e4836d0a0613f428389db13ba2754190848916222cac3c486b30d6a130434b86711392273c05d8301056a0ca43f04789832e06744608199127a17342e1804f00ae1e244eb46a9832e067446085cd06e20a3e231826c8453073c0cb8199026a24f42aa818d10561f742d8886d1fd627cc3be822884db19144f04229839e065c0cc8135127a15544748b090b920db4114865d0d6908a60cb819d1182066449e83670b8629144f287050ce219cc4ed89c9056a0bfc5998b3c826b073c0cc83670b86066c1148705026a26544be41358332073c0a78b1112f615f40cb813509121c740ce88b908c6170c1b382290e0a197438188e70be223a415e8509031a314c3548523180508a609a8b090fa904d60cc81cf029e17341b881350c8a25ea09ac1cf029e16ec0cc835f0e2e04d44be826d0aa625fc364822884db073c474819d0332053c45c84630afa0634477413586be06640a788e906da065c1b383710336265c190896b026a04145e74229833221f41b385c30aa6153c4bf89770cd61c120e7c1cf0b9a0dc4589819b039e248c1148ae70a120af4147819912f2067446a819713be06341b38371045a118c3ec817905fe0c0c0af8aab14761d3c015826d14351f660cd8923033a23540cb89df02ea05c4195832709ea29d455d8793805606fc50d417982f2118c116824506ae05840da8b0b02f605bc09d4179845a05e215cc22d0a120af418382b902f305e40b98357161604ea15cc3070ac2118c1168509057a09140b8809c84530a3c0e7819b124606640ce88d5032e277c58485c911e208a415c82af056a286c55d8aab1622265c572848908c61614267819b124606644bc819713be063432e86790ce62b8c3ec855b0a06235a147c1cf0b9a0dc43918b128453073c4d688f10452066c491819912f2067446a819713be2c242e4836d031a0d5c2a68b0b0b5e21d450d802b0f262b8c14786b490eb073c4d688f10452067446a8b09162221d42318ae4935b065c4ef8199065e0c9c2448997157523c60cc81cf12f2065c4ef83670b860bfc1838aab166e1f6243ac19b124606644bc819713be17240c683570a9a2c2c2d784cf051e2b8c2ad8503048a05cc09d47a79616141c599428f8cba19c43ec85610de508a60ce88d5045a2c4457241cf961206740cb818d03322414147814d05f223240e7859d0b52140c27e8509140a281c50582290642122443b877912ce08b452447798b92065c15c82b5135a273433c84ce864316ec1af86930e3108a60cb8199063e0c944e889970911073e0cb828f029a067446482f9120a06340cc8321135a00ac11482b910ea12245888a090e46) (ReplayFast.packedGroup 6 0x23b44aa813f0f1214241b385c30e0219744fc413f833606642e48995099d039e0458161033204ec4bc819712920c8c0ce88bb026a17241b6818d018606d409f815f0f121ac4073874b152625a45ac82f506ad057e0cc819d027622ec0b080c3036a022c4bc819712920c8c0cd88ed026a17242dd836d031a0d7c39082bd09ea0d5c0808105020e0bdc17a896f1322256c4b482a909de182430b82510b5d04fe0cc819d027622ec0b080c30ec227ac0da8979032e2524191819b11da04fc3c484f5020a041c0b9896f13221bc434e8488827f022c0cc813b12f2065c4a48323110a04d40c680e7027e0d5c17b82f512b625a4304861702be1a342ee413f833204ec4bc8885026a065c391871d16b21f6424485ed0d8e18342ee40e78336066409d88ed055e0ad44b78969132e057a045c161033204ec4bc819712920c8c0ce88bb01ce05c42cd855d0ab21b6c4c7813f011612243708175043a030c3f08760843b066c0cc88ed033a22ec01680230042260c5e98179872230ca0bac197033204ec060c949033a22ec1b8835f010e022410c8962811706640cb80e702e2157436d813b110a16ec1af808b131a206438b864f0cfd022e0cc813b01ce05c42ac898f032e157436d859b12f20bec38f816112920c8c0cd88ed033a22ec0c6808b160a25bc4cb8789057a1cb43a4880901860304016804f13061b3c1e3843482e3039c0b8813f8d6e16ec1af81970332039c09d813f12f105c60cc813b12f20bec38f819712920c8c0cd88ed026a17d40c686f510c621bc4f58967055e0af44b78789132e12242c286f082c3066409d8979032e2524191819b11da067445d8885026a17d42e4818d0b5a168c22e84630db61f6430986050c1e039c47f81610dea21bc4b382af057a25bc348878882c316ec0cb819906be1adc09fc6bb0e2e122209dc13b02c205c416c813e82e306740cb813b029a232409a81990e461c7c3ec8a0d0c1e18444fa808500ae2d320b0c19d032e04ec0a688c9026a16ec0cc835f044a08b440f87d90c0e18440b087170e32058e32786e482c306740cb813b029a232411687d9026a0664112881f0c2627d43088b2101ce0be42fa82290e8e21b436c8162827f065c09d814d05f224140c6819906ce170c09f859d09fa140c2848a07140a1e2419087790912259c43b86b7160619c4380413f832e04ec0a68905026a17d40cc813f055e0af415a89d10f1227344cb848902be039c5908b030e8e218c4f586f10afe281c34b89c682bf04d42e483670b861d2c3398aa90e0104fe0ce81970276053446482f9120a17240c681990b9a1cb42a6835710062c2c3d389ef02c2057c0b882450abe156c36d813f05fe28120b8c13b029a065c4f7859b010e065c09d814d1122067446481350bea16ec0cc85cd06be10cc4fe844b089a0f1c2f783a3140e15fc24487170e32193c372861513ea015c200415f831a04ec17c854d02c2259c437872d0e9206740cb814d119204d42fa85bb03320d7c0af80c10b36015402b881f0db6186c07386f50d6e0a3a0b0c19d032e04ec0a688c905f204d42fa819908ba118c36d87d90c1e1234073415f8e5a09143a48161018104ee0cd892302761e242848721043a057c0ce88d5032e277c0c687d515ca08b4231817902ea05c4195832709ea29d43c9877c827717241b686b5135a087409d815f033a23540cd8923032e277c09a85f5031a0664549830109121c743ea8ae5045a05e44b385a10a0621bc57186f70ce22ba210ec13b02be067446a819b1246065c4ef81350bea06340cc8355055e0af415a877d0f122aac4cb84890b0a0874339867901ce2b8c2b085030dee1ddc436805500ae20ac51d86db08c6184c572421d8336248c15e8789055e1df42e485ce8277066c49185c90cba04ec15782bd0efa173c3c4417b8caa177209dc19d11aa05ec51d822502be066c491818d027616a42d0850907561e2436c89ad06ad04ee0ce88d502f628ec02a82250336248c2e481970332173410e8ad10276168c2af855b0e9e1b6c57182ff803e40da09dc19d11aa066c491817b14760154112865d02be065c4ef85c9031a0eac48c878b0db200ac7e98a1b0276133c0b887890e420d5a15cc5c906da1ad20bdc65d02be067446a819b1246065c4ef81350b920db40bd80e70e3e158415c8353045a2b9435a86130f122b4c284845d00ae02dc089878b02e63f4c09d42b982f6039c2b0819d11aa065c4ef81350bea16ec2e682b915ca184c569845d00ae0d343a4880301821004043808b05fd0d360ce88d5026a05ec07382b915ca184c569815f0f1a058a15cc71f033a23540cd8923032e277c2e4836d031a0ae435a878882f7057c0ce88d5026a184430d8ae515a6015c2af817b0f1a02da0bdc19d11aa118c09a85f50b7617343a4880302f61004043843105ff0f1c2258ada82bf04d41a6834f0606057c17f830714762aac574861115ca21d40ce88d508c6066c49185c90e9e140c2848ae309821e2243aca3b1556067446a819b12460db41b8801f0056411450d482d8dee117445045a7845a118c2d348258c1e2bda411c463105a2712400c801080106560ca8135152619742fa81970332066c1808489132a065c0cc893d065e15f405d8af70aa6208c3774195826a2a4c32e85f5032e06640a881530602122435f857b064a)) (q (ReplayFast.packedGroup 6 0x8416c8197033200b4244813b011600840a8819b02a6238c284887b0e4204d42dd835f011202ec40f82f70056154c2a8894f1282185438b402b90de17d40cb818d033216c437a802b129d02ee0cc819d032e22dc0c680bb0b62117423189410c26252a05dc197033202ea044c13b011600840a88197033606640a988e3057a067445b8721026a063404e881f011202ee2a98551129e186c4a040898332065c045802102a6063409d872102a2067445b819b11c60af404e881f005a122443d81350b760d7c044894f0c12185c5868716813b0bdc1128966811304ec045802102a2065c0cd819902a6238c15e8509033a22dc39081350bea063417d86f512ce21b411682251056252c40f845d0c262502016c13b011600840a88197033606640a988e3057a14240ce88b70e4204d42fa818d0d7e15ec192802d129e154c17d86f510da21bc415896708ba118c11289411296184c40f402d80420c94045813b02a2065c0cd819902a6238c15e819d116e1c8409a85f5031a00b42a889410c1e186c4a5881f05ee169a016c135011600840a8815300560c942bd86bf0276065c0cd819911c61424390818d11e900ae0cc819d032e22dc22e84631282183c4a5402182761c840458135033a065c0c6819911d2142415e8089152600ac0a7855511820c04244857b02e2022c0cb8199026a0224549802b029e0c04244857b033a23042aa865d027623a42848721031a008422e882b10a627e2010c08b0056053c0cb8199026a02245498301091215ec0ce88c10aaa197409d88e9057a142439089d7004204240cb819d118206344f0846302c100860cb89d713aa067446085090b92173400f802300422f4c05d83c510960e444f984a913b500ae09a80891526022c474819d033222e404e802d004600844b9802b0aa2153c292897517a605e44bb402b8116065c0cc893d033a22e4474813501122a4c1808489065e15f432e813b057a1424390818d005602ec42988551056259c22e846312ea25ec309860f11fd02ee28489f8805706640ce88b9011623a404e802b12a6065c49e813501122a4c1808489065e15f409d85090e4217d40c6822d044a088405f897b12ae25843ed882b0c221f3443680bb0e12030a04ec197033204d40448a9306021224045893d0afa067445c865d027623a415e85090e4217d40c6809d02be25ec060834f044a255c309861112ea20b405d40c183320634474819d1172065c49e857d02be25ec19780c108ba04fc412897482bf08b423180c0813b04d40448a9301161494290811d18d902260cc808b013a053c474815f0aa2153c4bb8173011602740a78199033a22e43ea897b027623a40ba80870112039c4b04173833205cc4ba4175833a066445c8463045a088a0b9c19d033222e42e485cd003e00b481b897282bf06740cc808b013a053c45c87d512f615f409d88e90a121c8409a85f5031a208a061c1990116053c0ce88b9027623a415e8023004206fc39e877d0f8a0414124828c818303042d881f1018504fe0ce8199117217d40c685a308ba25d4309860f11fe02ec4b3886f0de90426309881f0606015448c409d832e02744d2813b011604d44748197033a230401582bd0a1217d42838841138a1f544f0409d8b9a0dc40af808b032e066449e8555033a230409d88e9057a1c8409a85f5031a04fc2448173013a1174231845713ae27844ec86130c1e1c9440f80bb13820c0c37a832d20f902760458197033212240b9857b127a155409d88e90a121c8409a85f50b9216ec1b6818d06ce170c1af819b105621b43a380bb0e0217b455486e70cae195404e8101055213bc084417386ce170c35b870115ed05c6016846102c3141c2d8413f8116065c0cc893d0aaa04ec47482bd0a121c8409a813f032e221c0ce88c10b9a0dc40b0864313c105862dd836d031a0dc41af84630b62141c38c8717003e17b43278170827f065c443808b026a16ec1af85290a4e15e42bb89d913ba1c6438b826d0d321a742f686e50c2a17ec07381c68277022c2e4836d032e04ec0a7815113c61ad4045813b029e05442e68371027e057e3218b2a827f197409d808b02a2053c0cb89e30a2e02ec1838555026a17d437b886313d60664549830109122bdc2bd813f06921bc209fc65d0276022c0a8814f032e278c28b80bb060e155409a85f50dee21bc0cc8a930602122438e813f031a259c0af83290ef9057e38e8197031a259c19681bf138104fe045813b029e065c0a889e3033623e40ce88c1026a06644d2802b027e2a4c180851709122bdc3958b74827f022c09d8151032e053c15c89e28277022c2e4836d0276065435a413d89d20ea209dc197033225f40a9894c811704ec045819912f2067445d822d0faa1f62060c16f02ee27ec09e408b832e066409d80c10115039e1b8835f0431022e0458199027625e40cb89490646066c476818d06ce170c07386b705ae1c0432e830109121c7413587890a120af4615820f13f1039e0cc813b12f20b540cd8199027623b4045819d1176039c0158955027e1e2415e872112f2065c4a4801f0646221409a836d031a0dc41ab8c2b0f2e083c0af85ed02c21b1c0b8c89503b5058609a85ed033204ec4bc819712920c8c0cd88ed06da06341af848915521b9c2c2865703022c1408082a912dd057e0cd81990276) (q (ReplayFast.packedGroup 6 0x1d363d981e283270b6c0c9474b9e1e177c786474985b63ada3a3c0d91bf51cce0e382c103851cb616f8aa48de705bc37946bb81b21aea395c27d036d1ca606b8e508e4b035c6fd472381ae3812384c2db03c51bfe0e2907303851bde0c1890a8deb09840d546f39f8e268c04b908502311bc606b8e4e8db7035c70b46d781ae395a367c1c30d8f071c16081da8d7f39dc2f08e9e8d7b035c65e46bb81ae386a358c0d71c1114260858fb286ef0a9c0e24167800a033435880e381c601fa040c0050ba2036c6ec80c70a121bcc1f3808100fe08942c4843903ce038c0b3808d119a00f41bb83ad03923ca47408f351dda12840a546b1819a119c01f439596960e5216bc52d05ad1a7606380051f62020234cc5b30b7e11122a5c23300d9141e00285068a4f0a7c3514509881e10542f54507818e3e4c05584fd867e061a27ac6ff1ffd12ce14f8a5c86a701b439985c909d907fe1a98dd903fe036c27a855504c20e042e983a91fae125c24d8ab1125a0eb424e84b301e61624046819d174a00f40e4807a89eb152c0ff4423884602321eacfad0f7e1f043cc8f7f0356089c0f241ff8b5207fc00283d50d3236c443582610a120d941398de509ea13f40e381c503b605044f488dd025d13f61448dc309fa091a27ac0170a0e1efc405800308fa13d412382490222149a284c3d50d3236c44358261050e3794283880b08fa13241d483ad00f607240e2829f0a11141e3f185071bdd07fe2ea800b1b620f542d48699002e09842fd80d901d207fc04183ed023e1edc3f587e703921f1c7dc81c50512091c27a8dc08d331754024800b082a012407485fb03fe020a348c79f0d1b1fa43fe8d4b17f919fe826838c8cf308640e3467189be0ea2334c4a11bdd18f60248307011a10dc1f3462b87e640ca30dc3eb07ce161c3f84615887a0c1a309c07d162e020a308c3110405183e16586b48c1b0b2428890128c1306640ce807c8c0f05740ac457d86260c442be836506260c44069807c8c0b0a7c0e045fb81b221ac14345c78dd61b0a2e0c0e901050d4e2e98353093a37642d4854b135116c621185af82ce020a2d4c5a91bdd16b616d87c70e82044412545a9894237922d3d0290491168e16d8a9e8b4337742508dd68b3f0b6c0f5859d94ba0a243ef459b9b8212846e2457f86821a822bec08308e201f22bdc33100d90c1e20483068af310f44dd4577838e2c640e14561877200fa2afc35906ca0d8c15488d28aab174c2aa43bb87760ea22aec5bf136e257a2aac4d1137e125a0a1c141028604940e28553838e08c40ed43239bde0c8c6e1454f83b207122a6c7010c45149e16d8d9c86a70d4c6ec85270a9713746f8454981b612cc0b380fc8a53066c0cc80f68a4f036c2e989a91fae2ac424d84b3137e1624076808d033603da27ec0170f8a1efc3f4811f071a0fb41d683a709fa37ba292c2db03c9145e0d58b830f3907de0ff81f700d90fde07083f686a737641a98de48a071e843e38412898314b4565847f075a26621a9cdef098236c400b83810ba617442f583530a061fac3f387c71f7220bc27a82671f5a11fc33482d30d7a147c37486e51be513d627a847e8a07005c08f838d07da0eb41d483a70992145c13385028a2f2b2c6df43538ba60364200809d06a60eb41c687e71f72142623f852d1bc5141e00b811f071a0fb41d683a9074e1324281c4fd101611f227ec799104e06ac0d686690392079c37481c30e4a188a27ac52d1b7d133e0b384c686a70ea41d3858f09de142c1a944c19bde01246d880170702175400580d90bd616ac28f8a6f0f3e1f146e1848d84ce104a230c52d05b63eea22ec52d079d115e3cf84358f8a104e20981aa8867174c35186a10a2216442764413839241e4123440181b20fde14f825a813b0a7404e43d5870217aa1d2c0e104b50e563cf81aa86e7158c2b583e886af1d0440a883686ab14b41e843538a2203ea1a7c5d500150d3629f81810dae0faa1a4c56301190cbe13381ab0f321efc7d6432d8a5a3e92195c81113e10ca616d90291f590c960f58aad15650c8e16d8fac86431f1428f87e907d20fb408f430788260232181c54500410c0613382ff85be14bc7dd42fba026405428883a485eb147c17a42f987ce0bde46f83ea85eb0fb41f442d982ba079c04142d7902211fa16ac5e913110af617d83d4857314442e042b580922bba157c1d50f950a3e2f38794842317a4108428d87661ee2136c8e107cd09ae1838776848b004c56a422d8582284a114c40d14e508960028a548447003457a421d8bca2fa2107c5ef156907c62f284c507fd06d632c8a688367037c31e419580922a120c6c5870b8d06062f8862a82f303740d94177867a1f4a0bac65920e105ce1a087188057178c01541718096296a0b1c5950e9905862f18a1e82bf1464267415185a20e5209fc37911d504ee2f08372826b038439441098ae20fda061c6591f2103062f4839c817f19647f440bb88d6034204ec0dd04b5022e2a585b30a91022615381c6805b145435a402b83fa06e2010c5bb032e06641af8135005a122401087170e3217b40b14021832e06640168489011600840a98151026a022401585290b3e166c09d819b11c60af40ce88b710f61c842fa818d060217b436386150bba250430b881f00b2100440382d90139022635b83008057) (ReplayFast.packedGroup 6 0x21bc06c8017104102ce00080050b56427420a851f085a11fc406880f1f8e1e0404981570166057403f4821904239a2334c1cd10ed115e1098b46864702040e68457064621bc040845706460364334894f0f421f1c473848d1d91239e0e688548cd307342508854864725f46d880d912fa174447385df0cd2252c3e283228cd325f4334414783b2051a473c1cd0c7b25f46f644578102073400e863d08ae239c4a9c4a112a5115e469801d02de1cc44d187350f020734250873d01b212744c685df08ae3b324c6c73113461cd43c0873d01b21274765845785b6115c1cf815b131309840ae847901fe04e408a463d810218f4469c01d12a518f606c863c8de7066c1b3819906da0a1c07f463d839a128437988248103073431e88d3002e00540088e7d1d06350c66385df0101234e31e8f1f01b2234a4c2c1cd129b3ccc2ef8f3491a73af44a681cd1e66177c79a8e8104ce234a4a6c4a101b21ee42ef8ec11d0a0b6c429801b19f602046ba890583d21672429c2db0f2b1cf43ca47b9839a3cca31ec63d01b21ee231ec1cd002e005431e8e7d1d06350c2ef85ab02de0b6c742851f094240923dccf1f129a12843dc85df0de63b023dcc1cd0de63afa145c1eb0e9d07360e6828b01b2179c482885312fa03641458dc3039a03642f3828b1dba128406c801d0f72004400a8d590ef233724c1c3f317b50e26535838892fb17444bdc00512c1258e264851f07520fa41d683ed0711214e06c828b1d791ee62e88005127a1ee459747a387e6184a31ec0d91cc505de36f81770dc918560f582b28a7b031c03f42bd8c2a14f429b863c8567007410fc21317610736145896307e6036473480170a5a214c22e832d0fea1ffc00d81eb0f321f8c4188743153e06a40d6811f0c06078410f82b3093e0af43d181cc92c70a2c2d180d9051617440028ec91cd230244a182f71b8520be00e8bd28b47036475e428b85160fcc2d185e7105e214c4b1861292ef090c35b82dd01160194125810f13bd168e14583f30b4614b422e87fb0f063ee441b84c91fae10b4460c2db1182210a4bac01712e70fcc0f58f7d1452078431c83cc8b470a2c1f9852d1d0207ac2d1496f82b6043c12549498f06056a417c8531e69184e22e8acb0fea0eb45ef428b905e184c14580110fa633fa145c82f0c260a2c2508f1f129e1d0416d801b0f97102467f461587d618541f44183800a084c0b7875f03064092309c7cb0022005400285d112922584417800505b61bfc20481d1036232ac64c8613042605bc0ae81e51ffa05523e5c0050ba225244b0882f051612844a682db0f9610244b5c01b195525a60b79024929320bc4b4801112911de63bf81d5153a071419c896b04321de40638147133d25ae0ea81f304662c8c072803c92d320bc14584a10f96006c4a449678fa632524a4c7d319ed20be417828a91a717444a584568517252446989550bce067c2e8800512c20a2c4b1c0110bce1f4c689496182e20bda145c28b1bdd25562f38f3492a71d044a7c8150fd619fa4a6c01d0f95252e00287e91026047c17a847e851705bc00e82db0e7a1cd41cf87b30f8a1e04384824b0492056c0f6828a8de705bc00e82db0f961cc439a86f308f22a8a37bc01d0e7a1ecc4a546f3803a174400286f70de525264a488d7002e167c46b4949928a3a04410c2db17d6174400282f71b6200740b78521842625243af428b85161484410494b83d61c224a4c42d05f1251600b859e928707ac00b801d00061cd43cc8f7f0e9d23fe2e8800511fd24f600e874092771a8c49cc33d107524de26a83a891ff0dcc57643bb89aa0eea17bc985087e0bda3bec8ff01c21df2499c0d901b63b1a48cc52d1f31241676e88f91d9123fe70780df1d5d18fe320863f048208fc02048f987e6214a47ace2301ba3ab2404c0db101123c673a80df1bf923be06b80db1c4923b606d8f028e971d2c2f285e11ed123ae1068b4091d307ac227c2db0e12113c7d640e3818e038c46648e791ce178c2f38f548daf1b5c2f185df0d61239e74785df1d21238e39185e30de121de43b85e30bbe3a82470c0db1c9122ee45d85e710c5201e06d8806855b0ab441048df85ba079246bce8d11a7179c7a748c99c9e177c72848c1821e056a45ec0db01ae38e245dc0d71c7d22e606b8e3a8f3b035c3ce48a181b6035c701489181b63a5a443c0db1e89221606d8f5e90fb036c74c46d790fa179c36b487d81ae381a43dce9901be381a43bce9f10eb179c7b4486f9e9a178c746486d9ebe177c7b0486381ae380242acf4d0bbe3d3a429c52d2002212e25082ba9083036c745482f8bea0e04416c65d0bd520ae0f681e2904f3b5406e8e46904b3b6c2ef8edc9047004c0f48f869033177c6c6480981ae036470a480781ae39123f0c0db0fc1200e2cb81868fcf3d842f28f028fc3036476947db81b63b4a3ecc1e914b91aee25086ba8fab0ff459747d385b6102205dc23d01751f3601e876700851afe35f85e30bd23c323e5c5d1000a2cbc3a087b987da205483183e88f6f179c6a447a79f5e09223cece4f0bbe1ca23cbc2db0f2b1ecc3e287768f27099c22b478d81b60364757478b82b61e143e2478985b6169a204ca9d03aa41d20b3c0050812059c1f3477d81ba38923bcc92716460a040364777917a07923b0c1eb0f3e1ecc3a7ca271f3d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xbdc04089c507120b6c3bb881510c218a43918ea50a5e22d4362863703ca1f0c3d9810f12191c8e1a287228c53002400285f112b22fd46db80d705f2084c705842d13b50bde06c8389000a05c417b85f100ca27141a2843f1fae13243148e6f139b0b84492c52f116a21cc4078f7f0c7f18dc0f246298bea27141a28389087e00140b882f70be211dc1d386031fae13244f082db0dfe249431f803b0c523a92492c389087e271423b8381139918a6297872d1f6621cc08286291249278630989c704860b6c29780651f6621cc1448629038e18d48478adc86d315bc1b44345938a0d141c449dd8426276e0b7801d0ebd2766008895493af14bc43986290c6a2b724e8cf7f03ce1c221a2c0d90689264606b8da2868b02044e78477070226444e689d1085a275c000801119ba0d1465549d7885a02044e789d710de32aa4ebc42d10de370c4aac01b010225524e8c081139e0e0436d899105b6035c65d80111976368c00c898e939b00141d3895f0b7e16dc2e6846d05f20f942f88544932305c44c849c982e208624c8c005087e0bdc1d3895f0be2180e2df85b708da180a418c005074e3f5c4af84c908da2722301c54507c90e264e289cd13a214b448c87f50fc60fcc3fd8fb90712127441888f90102273c4c88acb075a2be430186bc93a322e44c8c9d101b202044e783f30a5a23e448c89910fea1fec3f188311f720e2424e8acb0c06127c67049d181b23b244b1c081139e258c67f49cf8efe04a24e6c0d9138a3a3424f8e689393120428f83e490c7203c43188148c070a1431381bb03ce180c37486890d16191c4ff47d5802a1f524e3c0d71c19186e30d8fd6938b201c44880db01021f844b189ba938314c41e749bb98be04a468448698be23fea094c869153a075409481c5037608bc19c886b00d926b624785dc934b0fcc6b5499988da257a4cbc15b0216092a4c1c86b005d24e6351869f12723f5a4b1c0110036255681d87391efe3e9c51148e38dba238619b8718919f10c41e648bd8d121a0416585ca857b17c415e48bb80321d02431cf7f0f8e288a3d1c6e90f4505ee2f8817a8f470984344479d85b605bc4eb4747886221ba040c0d701011c9606b86d781b638ba156c9551d01020615680811c610ab606c82ad01021b6a309c74701ba1c92230c5d309d21a8a156c863055a184c13388e109421182309c08110c60ab447088f911c50ab64318081055a005c47087a30f39127e16d852d150613247eb842d108642147e642ad90c6020436b83f31176260c309845d093e00543fd87831f4e3ee441b84c91fae10b429682db1086056415682489177001445e88a090c723844cb84a110c6258c3bbc2db0eed218e4708997094222ec04085d30ba20024467889510c6005c0c9c2670326253a467c005119e38f24cbc0810f3a22ee04088bb11c2265c2f382db0e5212843bb89638ba2001440a87eb08fe258c23e4997928a020439148e18102201a45ec5e7119e238245dc0811176005c008886305b6102406b8cb69177020445e82db0b3e22ec250894f0eef1d0c3e38776932b00546a349938752057c351498f8e7a084c7c0434582de0b6c1a2498582ba0da2290c49d07190d16109875e8103036c4c2852101020d142f18f5f13220d1404080d9131e1f6a4c8c011003618aa4c7c7d31a11232e29889de8a43261406c80811e86020446580811e86020476980810ba2001400e8c5f02de0b6c290498d82de0b6c3af4345868a020474b498581023ca2211c41b0845239e0f581e091830eb4417c3ed105d0d1606c83448cd3289c122434581b602043348ed2828f00140638345028e23040fb821500fa059403648d9980a001443ac87505f119a633483d5802e099c16d83d491a70fd434648cb92fa3792334c0db0cd1230606380051f2602a4221818690eb10b4437c2130eb920766f685df1bdd1e4610981e4816f02dc3c8881c8cd302043348ed2905b110c21d808c9043138c2218fd68def005c37b4669802e02042cf886c839b007439e40e38b2602aa040c0e3039a020433480d90bc614b4425880f0ff23a041e8842d1fae13245418e688cd3038c33447b9879e232c0ad40e3802e20843dc80e3133610b4437808081c702043dc8821105a006c00e80171096202c40a87990fc61f1c1c7838d091a0fb41fa83ad01b200146de8cd701c6354a416c01705ad208641089848f731ee42508821802e07342ef808101b2060c76e47b9894226123c5c78b04951a7600280c70d3a0d1405488031f25073606c88210f7202040e6852d08fe203c3fc83d1085a3f5c2648a831db520863dc8821002e02040e684a1070e14b406c83cf157a1fec26487831fae10b44168e6b0bce3b8a416c52d1181208641087b9133610b446c8080904320842f38081039a128479d80d91dc6060e0c1832290430e04416882090df14b455b884a9043020406c81cd0f720c8c410842d1fae1324541882490432b1c2d68824864714b4191480d8a5a1de63a08323902a1ffc1fd41838b5a2a0a040c081033e073443785e3039a20344be8ded039a03642f18edb039a0c8c00a80110ef2128400085d105b6060a3bcc5e70bc6364c3bc8d18901b0c8c00880150bc607346b9877919f10c8e191897d0bc607346f6832311a6178c0e684a110e90c8e2f187b8810307340408323002e) (ReplayFast.packedGroup 6 0x11d41e245c185c218ea1ddc0b908a90e260fe8161082a170205cc38901723d8a1c4c389101a0eea418c21311e5042e085872c901b127c0c980170172203443a879705ee1e14409873d003a20c46fc8f750bde25ea43ac0171291203617b80810012001440685f112f617743248c8510ea37d2406cf57101a3d621ddc389077602e417b849f05b600147498bf51d4e17bc17c897b085a27746db48e385ba22e600e898e901b002440648a193e221064098796901b17b43de4193802e12840c947f18df2238c54947cf8df21a2230dc43d1fad0eee1c480b9010227644e78d14871302e41c4430582de0c120c1c5430041051e00c880c81d3170c2a240b981d222840c18147001202044ac85ef0c3610f421b842d0486019400280b905b625ec3cb86ff0d3a1f3c1dd81d71172190c3f885450ace18723e7cccb1952005c437469d80222a820a3c081001203a445085ef12f625640c180b9139e0b6c4ec861b195210b44ee40e9810202e40c1869d002a005c00887cf1012022c080824305b6019401080e91a8e210474e8ccb0a62051c3cb8daf123b1e1443ec16f02b503a600289cf1a1e325c67e853103fa05843cb80e90ffa3fbc04147cf8d3a004400b818305ee02043e7887c9143060c443c2f71ebd21ce3e389968d3b060c34e887301022024045824300ca008405c888711420b6c05c81010f2e1bfc39e81c9003a3a5c48e81e9048a3f04384491d9b0a051c6f248a185b6343c67e85310f2e1e143fe873d02b622ac08586390f85221e05c801b10a521ce05c8955030602044dd469d83060bdc44382f7017221cc74c81010f2e2d2c39e868d1a1600741f683f51bce1a746c34873810225543e7c9cf1a15115e2968ba308b9060e0c18457010200242ee86470c9e02e4121800505b601944398015002222844bd861b086e10f43e783bb11721fc42a285670c3a189411d898091730fa4010841101191f3e3e78c8d1936327c0b784a1209122864398011002e22e405c487385b6020400481830bba191c32780b910e622844bd891d12861e5c3c288130e7a20c400e8df6923b0b6c040891d0102273c3cb81cd1b6922860c1808100121774327894b017121ce04080090bba193c32382db0172127c43989251142250e2508fad0f8e253a492c97b05b60204450891d8942253c3a187c7127a16b451189251b7122863cb878510261cf4418801b1a3d21ce05c891d10e5115e04080090bba193c22b88a1132202e222bc0810012177432780b905ee0b6c4a1897b0c3610b44b780111a3a32b4297845692870bdc4a18011093e34024a1c2f712dd060e05c8183002e00444cd85ef117322e400b849f128522e624f88b8933700444cd88a1802e02044e788a093370bdc688418381720204004818312b217bc4c8c2f70f2e1e14409873d10623db24b7c7970f0a204c39e801b106234720c1c0b90306252e24f89498f2e1e14409873d10623d4a4a1c081139e3a3248ec8d91a0e1e5c3c2881310621cf246ccb4b0f2d21ce43988b992c63322439cf5305be14bc43948a185ee3a7a439c01b20761ce448588118f023e9c4b7418385ee17b40c18f4c8f9f001420a89b28db71b6c4cd46d98942253a35ec3f517b51ac629587788cff0b7431dc52b102213247eb842d0b630f447e687fb0c6e29da281c3f503d22a7a17fc1e70b610bd6250867e85230b7481842638c761b1205cc2f5002e004405c88a101ae02044e78cb881730bd400a80170022020400488730bba193c32380810d62128405c80d70a0502e616f852f05fe27c48128263101e20543c087c702b2092c19382910f9e1b6405c8a788d631ac44e786bc8a07271c4e78cc085eb035c17a43038dd2189217ace4501ae020400488730bba191c327830305ea3944180c4a106010bd60028e5d0942099c28188150fd6212c23f811f05ea390a439c0d705ee21cc2f78e4e90e7127c71d48118a561204439880f0ff218d41e8480980121ca6327891c8d771d0c19143038d76201c17b80d71c9e395400488090bde25ec54b872885d70d7c2e1836705d60c0a394c0811c0a1ca44c889cf094232ec4f880191021202624f88b88de31c9c0de46db8a5610b45d546bb85ee0204004864f0bba17b437846299dae0374725459b8b221c5a283c7eb0ffe269217bc0db05ed115606c86da879709847c542f781020f2c05e845505ee005c00281eb12ea29744a4825512c2141c40488d91b81141e00b87610e7a204c3c281eb14ba09544a58507128620c42cd86491b91141e35d86470c510f2e22a87e10796115417b801703d629743b087850fd2204c39e89490be2271408089431062141c06c8ee68a0f0a7c2838dc8906314bc17088b5021a056a283c2f7070210fc41083a71fae20c428383ad09922ff445a83fd1abd271617b81eb002e297422a862901ae0a7c70b494988aa03647644945887e3f5a1a2c01d02de0d1439c493b83d628da30dc0050c35243629782df0eef00740b789490e710f2e29683ca88ab251417b43cb87e60bdc00b8455085a0f2c3fa87fb0fc63ee41c59043090111561d38fd7075a132422a8bfc8e4724ec34f462981b2035c70e4613802a1cf21c4c0d71ca50d163b8811885ef0d1417b89c5071218a4391861301b239bc6d382e10a5e084c3da8635168d1c8e040800910d225647364629868a)) (q (ReplayFast.packedGroup 6 0x147c08e4a0b853e281a2e5c6b30b96145424b4a07838a08c40e34a0583ae08540e149ff8e321dd42c881b48803194c20049fd8a1a3de24fdc23d01a927e60d781b10d1127d6285856d011927ce024854693df0cec09981848bfb0b8c2fe46db93d61b6c78e49eb8a5a14c479849e787ee1c624f1c6430c45152e19c854a93c317a40dc49a7846e42422d7c0491f6d15ee4d3815685870b0c58043078092182404683070b5d0afe15f857a93bb085457e4295852a09be137825a93b703dc07d856f02d52766326825c939b377c2988dea938f271c296852f1e01271e78585311ded09a613485310a5e3a2a224c4490b2e422c0e349c58cb2038424c49bb8ca60a7c35348038152200c05643a58cb20e924d9c65304bd15d62ba816a934b194c32b8714813f165c04f818492ef192c24c4967867208d403646218c421874486c3190ada1c02485c64b096a125a46bc5630a16161c046486390c60ffa434cb150d0d21961fa83ce8a3b11cc30e42d18a3a0b443594863874208ac24c484987fe0e7428588649023103c1ce47cb8a5e1dda04acff701291dc61428abe8c07119c301417b86fa05ea1fbc37d12b10d861be8868869b17c41a642af86d60aba18bc0db06c109ae38f826a845319441fb41118bde08a2085c10b0022044416d849f062e1f2c18b8111093e042c00b8e8c862f0b6c088837b021602cc0058011002a012418b840919310c5e088837b021602cc0058049062d16b61bd8f82862f005c094c0151a910446085801102221dc4424852d025217542d64129821600440888771102221240598129062e05bc7c18ca68253042c00881110ee2204442480b303aa1dfc7c1802b062e05bc6ed88f90252179c6ee48498fa633ca408c10b002a35c218bc2db0a5a0c5a3b8c10b002e3a022d6d05b10c61ff423f838708b90c5e3dc8387204904460858011002e00540598111062e01244b3431781663fe2088c37d1091042e18b8111093e042a2d4c6490bda0e7e2ef80bc82173d44085864f05b616a42d68de1127a0e7c4a745ad9e9a167c746837b016616b424e84a11e9e235c00582850c4e1a240238abf046e0c6410345ad86f602cc2d683fd1f0635f22d4c64f06f617b444a8a971d1a064c7a7410b8486019423b808b02023d4c16d852f121a042c6f088211016061c4bb89df0f8a043439e45098b6a150a1abc30b05cd0c8637c86dc82230c8416d811086430c5c78f41118a5a04441ab873510221ce2088c52d0642056c3c087c1101e092c0888836864304342844317862e0c843b8838108ee02cc0808df106fa2584025843f128a17c42f783a70a1a180c27785b30b0e3e0c21583e48b43177c3de43219e6e0c5e19087710b4211dc059897b06fa36c416d890b129e12742d4800b0c4e0a1407e86470bce012418b816b0aea1a22485c7c70e82092c00d828900ee32aa2d0c0b312f616842f885ef121624342cf8f6c9217167c6f645a1832602cc4bd837d0b421dc649e894f05b60e7a2d0cdef0b3e2a5c6f6432186421dc42d087351efe376416d87908b430df40598477003a006c5d68dab194e002c09480490bc6179c6928ddb0b420ff42d6477186fa012c059800a86430c841be8dd90b3e007479983290bde2a5c79a432180960df416d859f1e6617bc54b8f3509420c821cfc01d0e723e9c3b8849d02de0e7a085c52f155e042c485498985b63f421cfc777073e2624124499b841a0a2481f4991a02616f40b54849a0ae350a2d6c38f109216b43f5432184ce3eec1908fac92d30b7c297896892f70df4583496f80361d024b0c04b12c1258e37c905e871300141c4486f81ae37fa075c0d71c5902ce05980eb01ae38c2075c0b30b4625bc4378081016603ac2f880170022258c16d852d01d625bc2f680b31e662b041f989190f721fec0878b9692c739f461c812919e521be43780b30b4521be4bd80eb12de17b42f880b31e660b6c43789631cf921be2968ac107e621ba4bdc0eb12de17b40598f3301d625bc2f8897b016607ac4cd89911e49266e0f58a29123126462598eb892f703ac4b785ed0be202cc16d897b0a5a3ccc0f587a292f7167c790496f92de02cc79b496f81d60204004903492ab1cf43b0494b9efe3e9c51049498a161a8a492c1bb037a074c4cf480b854a085c0e346c18e3a1c7c36047a387e62a7a075c0eb01663ce231bc0150e8103ae06c80b31d7a03ac06b82e10f4602cc79a8e310c6e00447408285158a33da31bc52f139a16b443086c50c6e1e5c3e181110e791e8e25089f1101e20547bf87c704960a2443a4301841a23ca075c0eb002e167c0598f3281d702cc79b85f501b20b840048081124a11dc03286ad0bde022c323852f01660204075849d0f461fec3d88f1f03ca18e445540eb860214bc05989f114f22b8c405871f01d61f8c4bc811f04d60fd478f4925860202cc79a47a39f4e217412487a30d8521be3dc810d06592036297852d1e4d1b6e2978f26816711dc05945c183fa189a059c0d901650eee25086da816702e41dd85c1124a3b244378015129205bc4068d59094202ca4a4c5ef12f602e46e1486f8bde25ec05c80051b8621bc2168c0905f1034e11e80d29287164438945c181720bdc0408edb0b82202476f45c181721704770492585ee3b6a43aca7111e520360048edd1d9217bc54b8ede8c77) (q (ReplayFast.packedGroup 6 0x60c06d836706be0ba4010851f14aa0c0c5fd8c15091f00541708777174e05c45ff430385b6060c010851f14aa2a143748c33091e016c48786c30bde0c0a02dc85f10c21e143a187c702b2078c4cb805b0e79123e027836706e2123c10046e983060b6c542804f06ce0dc451c85ef0dd22a3c10046e985b6008428f8a55033a066431286e910e629dc0f4881a94ef2a3c5fb48738d86217c430878510e6184a51cc0210a3e0054027836706e2081c51c8a76950b013c010851f06ce0dc42ef8207121e28e400a8a7794aa1ddc5dd8171188128e61fe81ed1471243e52a8197033630a40f687df13620414487462d8c5a1802538c1e903c129be039837106be0864023860894db001c3044a6b8bda0de48024a6583920eb403d463381b618ca461c5c90332170c0cd88c301fd295e0ce81990a020f4a461c4c701b614a2457c64f0d4500a60ce81970336230c01488ae94ab05e41b6836706e20d7c5e74a018b76170c1be837f0a85182e3058032933b02cc602491788620d5218fc24d0a5105e60bc831e9067005c0d544298bc218920d8c19d033218240d8807e863f10a418f8bfe88530c7c2148c108f9314a482e80f8829706740cc808500fe01240a5475386ce0d7c29f8a48863f0c7c3e480df032e066c09782a718911aa603980848c6706640cd84b701f11866206874489d70bac1fb83d2863f0c7c0cc819b01ae03e4294849d04c2065c0cd812f02620a242648acc863f30ec2148c6885d716ec175407380e630f2073c64f07b501ce1b3835f0c320b9c01085bb0b9a039c35484dd1fae112c216851f18a60f443ff87430c3213ac03981e7033a065c0c18633000a0c7a354c61907a513ae328864f09d510a60cb819b01ae13a409840e783061aa432a837f01ce01cc1b3837108521aa432a80e700e629cc06d86328d530f4c2dd85c30a8616ec2e4817909de039c0c1865700e6079c0ce819906ce0dc401082d30d520dec7eb863307b610b4002820700fe0fb48058c528d53039c0c180730cae0d9c1b88a73000e10a602384288c670d9c1b8837b1f0610a230cc76900e5039e039876906da0d7c07386190552071a30cc3d30f923122305c7530e6115061f68a9e89d716ec1b385c306be0ba42a080208853081c1edc5ed11290f4e2dd85c307a501ce1b3837104060804039842902960de42f083da885306740cc800500fd052e039837106ce0804101819d0332052c03f800707b7060c2f684470bb90f4e2a18a6e82e726740f0414b83ce0dc41b383d30ba6080c2ef8beb0306185c2e885c90332170c0cd80f9093a131c0a58c3d0f9205ca0a5c5c9033a17340cd83ad078a295c0a541738b7606741b8819b007e0e9c1d486cf085a137410681730dbe1b74169851f03be3f343d98bcd0d3a2d9a1e9c07306e20d9c100820303ce06740cd8bdd14ce0014023818317520f6c01082d303c61eac3cc83d3001e14a45b1826115c200f21e9c3d303590f6e2f68bdd0b76170c2a1865507b6177c616844f17f610a4553801d02f22f22214c51f183a2f742e4819d033217340cd800f16c600fc01e852901f20f040e482610c66069c7eb879f085a20ca1edc0bd1831060e2dd85c30a8e0952039c2b706e20d9c101820108422f74305861900e629ac0c18b63001e05e41ed41838b9206742e6819b017a1aa2039c2b706e20d9c10182010842307403986190c1617240ce85cd03362fec0c18b63007e28041e0800b017a295424f8c208307060c15b837106ce080c100842117ba003c1edc2b703ce0fb41b38371040608042108bc9183a006c3a0873d0ffe1ecc53841838b760d9c2e1837106be080c100841507b6245c06f82e703050f6e2e485bb032e066c1bd800906fe04bc09882a709d50f4e1308528856f0e041b385cd0b860dc41af81b1040e109c30c82b707a610a215bc2b706ce0dc40d882070c16170c2e68381084e079c1f6836d033a065c1af83db000a02cc1f580ab14ca14fc5b48bb314b22e3a532c5bb0b86036c2a24a5b85b61dda247c2850a510f6e2e185cd070206c4213837d06e20d9c103861906be002c1ed842980420bb41b082e6856f06c415b43d9833a066c01f42b786e20d9c3bf820084ab00841b3835f05d908962e481990b86066c29480f9050a131a0d8c073070209540fe8a6d036225ec0b882250166008461d836706be038417341b181ce09543bf8073070207f453682b70852172461e892d0386002c0d880b305ee02f42478c62856f0d9c1af83d90be229a212ac07304aa0d9c1b88203082a182c30c8a5a84ab0e040f383ed0b9a170c1e38425084e07f4305861900e6095453282b714e716ec0ce81970b9a11140554a6584aa0f1c2dd85cd06e20d7c2228a650432070c0e48f9f0f3e1e6c3fe8f7f14e30f3c0f1851f05a60082223ca6b0b76170c53784470b76170c2a14a6f86ce0d7c5244a6b8b760d9c2e1835f0cae19642a08a6985da008212ac37b017a002c0598a5517ce02e400b8c0504aa297252ac36706be295215bc2b71749296e1b3835f18720dec05e800b0166313c52ac0e1092229261738020948b051425f80f887f7204c3fe83fa947b28ec57d8a7d011928ee25e84c3011928a6329825a944f04fc0af860f125d288619b82ec8fe724bc0de81d10fe5287e2c784ee9437145458a4a13940e071c19f806c941b) (ReplayFast.packedGroup 6 0x6c402380730336066400280f9093a0fb45974073870e295202fc057184a0adc2e185cd084e29b4212836d03320d9c0cd81b1000a111c0c1805f07a614a407c84b907b60a1a02fc5cd033a170c02b8427033630940d8803f000a00f40e483ad03321da429480f904c2127403d8bea80b3196425c827b0d11015e6128057002e0054008805900b62df43bf8b5a80b706740cc86a880b3015c00a819d03320164252825480b3016c3a98057002a005c0828b7d00ae00541b6836706e20d7c08283030449015e52a836706e20d7c0398059009e017c00e816f0e6a015c3c08201040e03a408182e70042147c43e822505b621ca081c07300be0dc41b38059009e29540b780570402081c2f1836100b503a62f1817b00b5017e02c804f00b601cc52a81990336017c002804b01d22ecc0858ba701f217241b385c30336131c13d89da81d317c40bc85bb06da06740cc85cd06e20d7c0cd87530a7e1fbc01083e3043211340e383a3049a00fc4e1405f80b601cc0c0805f176605c461d405f80e629541b8835f0216017c0b88ba70432073a02fc0b300e62954085805b0be20fa40c081790b9216ec2768c4917fe193c4dd829f0d0901665c8810500e5015e02b819d032e066402c894100aa231202cc19d032e066402f8059116d01ce074810300b601cc08f814b0c4e18dc3ff81970332082c1fa88650a3e14b41cb811d03d22f9a105c1990336315c5f187d5146a208a08fc0e9020618dc3ff81990336047c07f82610652208c5f182e904150ca60cc819b0ed223f41e942e997e21bcc2508be7138a2f8c28f8864823f03a408186370fd6016c2e485c3093a131c3ea837f0caa036c174811f07ea31640f48329154e3002174cb2f07ea2f8c1ed8c5684170fd4597414b8bbe258a081c19d033201cc0428b9081d3016c52a85bb06da06740cc83670b860dc41af819b003601cc04280e902960b4c010854302062d6c16d877f170240ac05f82610e7600f401f849d14c9040e169819703320fd424386550042280452a801b05b607a40f6810316c20f6c5b741038efe2f642fc8bf481d306740cc8073010a295400d819b17162d9c3bf8be303d2015c08180e8829706740cc814b00e602140cb836706be082c05480ab14e6083421682e907ea3f3428f852d00422e3417380e120210ba610687a8841706740cc805b00e6021452a801b0b9a0dc4105877f16b60fd417481ed0c862dbc2f68912841706740cc8073010a295400d820b16b62d841fa81e905d1082e0ce819b007a00fc0e483ad033a0664039808517220fd41c587eb0f422fac0028367033606ac13089da8297295400e801b00b606740cd8bad16be2ebc3bf8ba5041600f401f81c9075a120c5dd85a902962ddc1fa8bfd0fd6230c3d086f4829700140a5448394aa007400d8b5f0efe2e945d68973175d082e52a801d00362d7c3bf8ba5175a0dec02d836706e2066c5338b7707ea120c2d4820b177607bc488810300ad120e3bf8367118617ec0054387803600745af4255802e18fa0d6c5310eed016e0ce8199035a016c5c28085020a01ca02dc05b030503a612a88b080af06740cb8199136a24d402b88be80b729540d6805b01d20e1c5d4801d131e004c3b48bdc870f05c460c41ad835a060a174ca55032e066c0f18911136a0ba43d9435383d23f8c12242558332066c4728057122106b612a801501d229541a9848300b609540d6835306fa013c1b385c306e20d7c10c8bc10ca61b142f78a97112a1c0410083868d8b013c1b38371040e2eec0f683fd1449120e00e891486a708340d6805b0426073e0e3829f178106b612a80e900b606740cb804b039e05c400a8a5502f216ec1b6836706e20d7c0f287b30f561e6434e8b650efe1c5c5f081e9189206b44dd829f04c20e941a9425580b61b14241825516ee2e240b8818284ab16ec12a85c313e606c2362c5bb033a06642e180170c7e09544f9807e8c7f1da45be448381d222e452a40e980b60b4c010863f0b76170c4f9854700960b4c07480bf04c229541708b9f178a00743b48823090518fe02d82d301d20384247c37f0015120e1708bf6870f17341b889e281d300842dd80e8860702cc5c742e982061cf204ac0950e69016e247890f05d60dfc181836706be0ba40c1805b020a2e645cf82dd0042147c1c381e5041a120c3e2885f1f5a171c5be8b950bc6416a082c19d0332129202dc18314aa123c48785c306ce0c0c380835f05d2008428f8105185a30cc16d805b0b8e30a42f7861317ba178c294862504c2079c4c4461383d2113a082c18305d60d9c1af82e9002a2954010851f05b61ddc0828bc502e2312a082ca550042147c0cd810500b61b1431f87850c2605640ad810300be246a31fc7b30c7d123e1b3835f05d2008428f8a5517f630540c1848f0dd1243e06d82ea86070c0c1754873933a2fea430d08505550c0e06d836706be0ba40c183030dd20b6c430474d96961d32430c19d033221842528b8490c306740cc8861094a2e7a430c37f004206740cc810503ce02141c381e5041a120c3e2881b95e20aaa241c51f14aa06740cb878510fa2ddc02580a8870f2954010851f0f661e1443e8b0716ed041652a80210a3e066c22987df0f661ec43c28fa702b6265c082810f0e7a246c49083870906247a374c18317f62e0402481b08607)))) (q (q (ReplayFast.packedGroup 6 0xbca431c58908ca01ca424c58f05a90b0602481f682f30cc40de81bb058205e2417c5e9139d20b628a894889f717c427d45af86fa16ba3f9c58f0f691f5607e830f0ae91f26133801303d2291a128c24d04a23ffa3dcc299054a066a3dac39d07fe119415f478f874e0ea4232817c8eff0c742b98379001606f4038831302d51dde2f8864901791da61d48329026205141e24753854e022484581368e770fc449646f592a20a8c19f812e8287050c07d80f910d61bd239bc043007a11d41e046f586260a1a379c51f20790dae1b2836b050d1ba627482a702660544351402d8ba61384016853a8d8b1b1472084df1e491b1626e84e11c591ab684a80f88c1b183407c405f8ba6017c24d46a99fae2ac403d46998a7e12622a5c3430a951a1611f82c100d90ac61848331056119f618d80fc889b171428783a9089919e61ac8365043119d63dd822f06b20862334c3b7074d18fe2c4844a8c6710c433e4609895e0e84257860907360e8c2e885d3093200141f486988c4b174c24c46098926174c1d045fb87c617e62e883a08b9b192c25c89a88b9308fc43c45c389fe0e0c47b45bb85ba3bd22a5c599030d14a62808e8303da350a280c1eb03d235ca090c46d02be1acc32381210d1113ae32884d9093512ee184833300d912960de81bb04ae411c0bc44878386071449789e105d70ce4175420f88b61784107808d0c31120e2558072832b3f0c1468194888f103c08f442b8022005464742638a560b7446d847f101e3dfc42d826303c9109e1b58642884b138c7eb44239c7e38041338e1287b7043c71043d98a26125a1e9c52d05b61ee21cbc1e900262ec21c8c9ef03110e2e1ae82e6870f1ecc3c2815886eb187411dc23b0c850dc617082db1abd0db606d84b700410d9e19c802e86bf1fac3d087e51efe0d360f4866886933f5c558858900e501ae035803c8653035c0a08130863f0b843da430783ae076403642ab85120aaa181c64b096a008217ec73703c50b1e1b182c713b50be62f889608043008424b42f184be096c82a830900d90bbe2e981b309be017a010c02110c50bae010898285d300842a542d58042212215fc02114750af601087f2856f00844fa42b58042259a147c02114790a3601088d684db008415f42558042284a129c021124908ae0108422844b008417c4211804220b2105c02111fd082601082bc83ef00841a641ef804207da0e7c021097506c601082b4833b008416a419b8042267a0ccc021135d065e0108a1083070084115418180420a3a0bec021042105e6010878e82e30084146411f804209b2017c021005d046e01082fc820b0084178410380420bba046c02102f901ee010890280e70084046406d804201b202fc0211fae162455884970aaa0d22016c2a7038a1a8c16786750059016e010843d011a15b402d405d881a1bb202dc61d0c4a08ec43c40578a562ae2028c2a1136500a61bc85e50d59008e2f083fe8043008c0108c48804f0984827402186ce00841af8a4900ae16ec2e1802902f2008c0b8835f06da008415483710cf100863b485bb00a2066c02b819d0396170c1b8835f0d9e009c01089c90a85009e0cd8057033a072c1b8836d03b60714129831e8047015c3198023004e016c02b85f102f217242dd836d06e20d7c14f84fb0d6a22bc27681710cf1016e01380230b76170c2a1802100ae05e42e485bb06da06741b8819b053e071402d84ed03961da40ed405b853e015c2e4836d1fb226ec36a84fb0d69014e20685ef0c39009e1af836714d2015c2dd85c30c661512011c02706da015c2f483670bca0a1c29480570bc217a40028053038a0a2402d80231811016e02b85e518e9008e5f5802314a6079c3048b9103de31c2029c0570bd20db40ce83710336076c0e58c3c80a318cc02b402780ba015a011c0270046015c0cc819d0a02016c2108051000a292a028c051004e015c1b6819906ce066c3e4405180a20084013802300ae06640ce850100b610845258005063e008c02b8199033a140453781c680a3008c02b8199033a14042dd85c3005318cc2a1402780ae18cc02b80230ed2295a011c07300462e4402b8a5502f217242dd836d033a065c0cc835f033618cc3b48029055213bc01340298ed2015c31985e909d5009e0138029020e046c02888b2805306740cc896d00a22342013ca55033a065c0cc819b021e0dd40288208804701cc02980230efe2daa011c197033600a4011802711f5014e039805f1722015c2e485cd001a014c1c8876900f6040c3bf83c282071da426480570b920db40ce81990336072c31980ff050a0bac35a88af16e501ee02b85e902f20db41af82a900bb18cc2754053833a065c0cc805d116e014c4a0405d833a065c02e80511189017e5c8805f001a015c0bc85c90b7601ec31984ec80f7015c0ce819b03962daa039cbeb00262e4202fc19d032e06644638051128d015e02f805700e6105461e8171184a2e445db801500f6040c1d683d882072954612882f00ad01ee6128a5500be30f40b88bb7003a015c03984151722005439a8ff702de17242e683c516d602d403d40e98eba42141a2407b94c2024a039cc2500be170c2e680570856172415b85bb060d017e2e185cd00ae109c61282b70306111c02f8a6d084a01cc00b801107b62d82039c05f0b86173402b8427184a) (ReplayFast.packedGroup 6 0x62646885d30d9902ae00280b101560b440c4908685a3001447e908885970b6c1c381e4856b265c0f481eb1a55093616d891481a3034401f42418b1e01cc26a8444846b143423a8072832f135403940d180e6144406880cf047a065a0c4c4710739058e2c888e0815b19242ef85ed0bba1f3c05683110c92177c37c86810bda0df41bd837906fe08d41208163099209341ae8188849b0b2c324806d04da0cdc19086a70d6616f428442418bda1b9436f858b0a8616fc2b28374846b25c4236851c82c71f3c0568163066a062613d835682c7192437c87cf0bbe1a04056837f00120dec18885f50cba1adc13d828505ce405c1ae833704020c840278163063a106c07c85870d4e0b420b1c37f00120dec11a8163031e143c561812f01de170c0c488a5115a227c38e85850aad062613588830312220211ac88d1126222c444818989fe0e0c2ac4163911e227445388a3113222a40c785850e3e155a056c6490bbe1be434085ed0296187c23785a106fa0dfc12682b50b320d0c05686e50df601cc3578774815b09340a585a106fa0dfc15a83430b3217b42ef86f90c3e058c3248681000e1f3c165830900da08d412080ad03110ad619085652059093632485df0df21a040a585ed0c3e11bc2d0837b06fe161c00487cf0596093421382b50dca1b7c2c5833d06a10ad61848331056a1a140e1424d88de17b437c8649026e1a4c36f8309049a0e2a349c33d0d2a1c2c38c45878a1e13c419086930ee513c62b2858700e5109e32485df0df21a042d0842706fe0dec278850f15861a4c1904427884e1bbc41e49718a320f0241ec5a106fe0df40a5883d0aca150a41ec14b0bda177c37c861f08de1f3c549830907151bbe13d87ce884f052c2f685df0df2187c23786490d021f3c16585b5084e1a9c35945598ab212a44b886ee8b4317b42d044278b6a109a3fac5650b12272a1c5c38b0c851c2e2f686f90c921c2c2c586df049a0c2480b470b8b6a0c8438590968a6f162429b843700e51b2e06c84b70cb20082114c65901c21ffc3a187f50f3207ac41e40c384520a7c06144f38b0e13cc2de854680a30dec150865300a21b2c2ee460d854a0a6403642758c1a125a138c27104ea01b24cdc27b097203ea4cbcd2103da36ca3e8cd751aa635cc4748d4288b710c47d487d082231784206845b022225da424c849075117e600285f907d1126e328849a9307114c170838692ef0e841ce8467057d0e2602483890015226e1bd80b900151ed621e8437057e1ed443fc17107411f8e0a0803e89fb02ac27e80ac86071794181467d801e2c72033c7550fc6019c1c7815d1511008e0f8839b004615c47f6867d1341170e43f826b1135109e38584270d65155e22c85570b8525ce6bf81eb1a891b46368892892db037c32c829d12cf030c12d49638b6e171427649518be20f8a4a4c40500e51f3e32485df0f9d0c8632485ed0641251e1f1828d1fad25061d280c39242030a49ac4b512ed249621b86e292430c2482a8a071205247e13985fc83ef012c0fb491b89361264489c4d7095e01ca488c3f315360f3a487c40b080a10f40b8893700e5240e435806c8d0f17442eb868691ff0ecc03948fd88ce11d405548fb85120d1233bc5d30d4619dc12d48f988720f9a472c3a9143e0e9a46dc65506d9235e0a0812e91a3402406b829d04ee1292463cfa717791fce7da87f3074d231626180fa84af0bb412b456f8ad601ca256c16900d9123e2b784c687b309ec521409d87b212b4247809d002200546848c9919ee012467f88f9093e344466e827702c10f66247800500220e0468a83d919ed230e0e288bf9336070a45cc5d30f7707140dd81c305d606e2256c09d091e00143dd88b90bce0a1425c811d0c9612b434480fd0636240245cc0111a251eee0088d130f76004400a8c988f7702742f3828504a609fc24780050c4e01bc4e182a301fa12740fc81e712a20954106813709922dec0088d08895b00143138285097201bc07e4279a0de09dc366825d04b6270c1988179061a028c2f18279036e070c0f987ba813b22e42648011002e12b4665848f085601246648005198e14b4565849f1fae330c21683550ff63ee4425847f199e127413d864d04b6027407d8293202922e600b8011091e10ac0248cc9095a332c0238ca108622b1a256c0170022331c00b8011091e10ac0248047000a12b47eb8ab10c7e126c3288cd0895b137466844a7925a16f42da84ad094d0f6632884dd07520f6449648b79016281c03648b38526270a247c011091e02cc8088cf688670544219440184ee1002458c21712a1166e804859a8d9b09dc04e448f8022123c06d8d08891f123c36647158b0e151a366d011002233d22cdc253050201b2293c2dd1fa10c661be905684f30744036424f86320d044d2906f049e1c5c2cd87150b6a149c35a85e704f206f2127c24f068222c418c86d50d9a08c450581c504a206da127c341134a0c6413b825904ba06fc1274319868241bc117806d063206640cd89d3005e269412c829f037e1dd438a88570ba21b92458c2e320de01b20cacfd70dc60652014c02902a122be2c6908a8977194c14ac29508020a7c505825f0976071a43cc4dd10e7126c2b1c4971fae2ac42c48563137e01ca365c5d71fae1a9c2ca833714590826024820884db0c2413642f38d96)) (q (ReplayFast.packedGroup 6 0xa9c1f8850f0a3a029c2d9908a8323099c293405f9a7218042e889611a52007401481910e821cf440a87eb0ec21edc6c682f51b0a017c26e8d8e832317444b08d29002e02746a48191153a0a2410683050f5a079447982d305b6364480d8d588c0318f4300864905b63562324c26f1b1d18f62e88961042634a2300cd8f00c20d340f287b11f4e3eb41378d588b0f137402f434d8baa174c2e88d8b112a35220c8c1c503aa35220abc18f0322055a0eec71f0e42199a030c94d069a2074030885503ba007446485fd05de209424f886c83bb21dc3a5801703ba161c12688248b0f07741a6881d10ee1d2c00b81b10bfa0a2434288c883bb180441285fd119208340e3828900c221541a6881d10ee1d2c00b80290ba60d140b78739154e13243c181dd00be161c0ad4601841a070c0e481c7051221dc3a580170e7a1e7c3e28b491f3d161e296886c869b21dc2c3879f0f66172c1a686008b9700a42ea8f828b0f018442a874b005217542c383f51f0618022c3c06110aa21dc3a5868d1299077e1fa81df0d1a07243d981c3041a29c2122c0172065077e1fa869104890186014806106321802030c0610c7a192443b874b002e00a40f481df0b0e23242fe882505b62534177886d129e12740a080fb04c21e9c3d745878ba200742c341df90ee07a43a580170052174c001873510461e647bf8261048a07240e1820d03be0b4c12e82db1049018643b874b002e00a400f85cb0cbe20741a780490c0202d40f48661104a17f40d882930006208c3aa826100c205744e1466183d20b6c00187350f323dfc122822703bd0d3e014834e8c93192440e865f805225ea324c7c70f4221dc3a580170052021c3248019003a18f446485fd104a104c13081410b5e276c3008365048a07243e6464990ee1d2c00b87408c7b344c2ef8d108c0320646c545fd853a06c22e5c5d10032161e40e896112990b160708659092e0e9434582c50d2e172a2a0c7eb20f50cce2c3825a85cf0ccc33c82e688ab143427640a186ba028203fc307038501f603e807f03ce15021efc397044e09121b4ce810bc63cca178c43104263f32137c29f0363281c01485d304de0bc20cac5fd100a0a4c0364069805200142078fc31022065403487a5137e0ecc21f843d06d201ca0cac02903620f7c0ca4425805200147e1881115ae0dcc289841f888201ca040c6ef005200141d3842502e201cc2d283e48053036432485e9010200a4734439383da2962136c3b509a20ea2014c0290c9217a40408e80813f127c6d640298052020432485e9112100a604f8243010219242f4802901cb127c746409f810219242f48ea28103027c04085a2813f036404f40a1847a200a04fc0db013e0e4c0408dc312fa3b4c764845519ba1b34191409f872602046e180810c920edc31e81eb074e3ed42c785e50bc217a44be843b057e0e6c1f382110ae615c420f8205013e05440728edd014209b4527866514bd09b6331866114a102865198a310cbe28ba04fc0db0c920e6c3fa83ed03d6035c02180ff007e072411e82610142027c0d381c70f3609b44c58f7f105212240f086310c010f9e2de8511119a05fa1c9c0810fb60f9c29680810c920c8c565839307660edc22a8787010e00140b7893d02ae261437c43e7810218f40f583e68917007424543e784262d3c76484550f5a0f9c00e816f0eb51be6007801319211bbe1da8936830b1c6c0c285971fad1b7e4b58da28c7b19242f08eda8a6f14dc76c85311d8d14de296852f1da110d60e387330d9e0d74154402987ce10f43248925057e25f42f285e90052243c1b5886b07360a1c1db820b8cf21b3a040c08101b6082c3f386490bca1d2c79a81eb093e26247a7826100523dba105c20b04ce19242f088e91e66127c16d8f4d04921a0c31e420b8c921784474888481db006421a40298c92174c2e88005124a0f9c21e890f04160fa41cd83b5074614dc0768723005203fa35bc2130d6d1b461db8aca87f714b41fd46cd801e25ba35dc35b03b518f632485e10c7a3cca293c1eb0a4d1ade00e898c8d67035c71046838d061f0221ac0030e7a1e6421a422b8456188a34cce710bc63bba34ac00f19651a4e0098d228d131aec22946498102192406c82db1d611a1618287308d073dfc3c84649810223b40408eed0c923be4191849f0e863ac4788829f14fd19260408eed12fa374410980810c92389c776897d1ba205bc00e83e7085a1d7a324c0811dda001423743e7874e17440028fd707d6060c1f340e3800a3f5c07184fc8c3f0c7407f42398bd203cc13e901507fd01d611c8075212109d613a80fc8b8714cc03945158d061a2428a90968b0f248412f45858e2e193c38c41278676049a052c0a520d915662b2866f0a8d155e10a860d116d147615381368a1f1aa435345098bd21dfa27fc4bf10d1113628c844c857b17a415e43378bda0cda168c2d1209d014606e805088e30edc3f9446f81ae4042222c0d7148904ee2f4813a87130df41c4442b81b6266a213c6550d31106e06c84ba8717005c2154181850a0602029c5e100a50e1e00b838c86eb119c4fe435781b2247a1a8c30f0da10d0e2b2886285df037c17743378c921fc219ac6a30b221a8209dc13b084207f401581610b924144168432188ea00e4069431192ba070a168c9e10dda03043b285c90c45) (q (ReplayFast.packedGroup 6 0x1e323a4c8871e05101e3f7856d09ae1344203456d884e1fbc32a853f0be219ec26b856c8e3f23a4795456d8e9215b4372871f0db91c5626280ac87830f0404246fd8e9e04122e6c0e100b2047426085cd061e24a22e6c059023a173437e8714843b07a4553407b843a09b426e8a7b1562173c4db807a8c0b14ac7d14555874e23942c785c5089514ee0e48604844f0b742aa41a98f3e1ecc0d4822711cd111606e84ba82d717940f884c501ae400c29d83a108da0f0c2de8145088a1ab40b2816a8cef037414e83328c4b006c3bc41438be602f20a0c3b7074e3ed406b8141007e050c272846b057d171e32a81b28b171ffc43245558032003c14840ed84ce003c07643af86f60a9c1d74547832e24e2279c2dd05230a448428914805b1384016425b81ba195c14e825b147d13c60668560819319541ab806d0192121629a8f94846709ec25c82328193135c26880730fc60854064848489d7006c58d44d983c62a042e344ab839e1a021dec4210dd900862f083bd004212bc255807309b213ac2c585ce8543037427482a10cee0142122c3f3048904d63a5813482ff0bec25b80db08e23ed43a7817f0aaa135c278862500e5134e17d837909be1edc484413581c2196425b85ff026a13cc26984db0a8e16fc1b78569073625941e1474b81c2196417d84b70bfe0dbc09a84d70a8d12d607084b5121624d43b28714843b1d2c10e412b899204aa412c4df0ef5161e0f583f3002e161a40ec0471fb5161e1148587079e127428f89c48ac720741d441b389be06cc06f85628cc70984331475383623fea097c12f11ba04ca38dc5e903321c9c82743af838e035c1d784e90e36002c05385970ea5093e0e38653049e26e23c7c78f0181208e142862703e24054249445f850a189c262845e8dab0a7c329837904de071450584711fba076c1b1886b059e0d0c12c46d384de3f72353c60d00da15fc0e3461f850a189c0f8803b092514ee2f2837902823edc06b84c50742259407d831302d50d46274835100a1124e262861f10cd00b6328837f01be14ec153802d09361a9c2ee858b0da6424a0bcc27702f10d0e35086d514410876249821d04da0d0c7eb474b89ba135c26885e5096a1d943a580728ef7192c06f85630ef520763f183a69033038432c880589be158c0d947f58cb2259a1d2c4dd0c1105e61d28179017d1fce3288878814b27a4194833b014a3f5a12dc92104b515be232856e82d715cc038816a819719544d4403d8196075c01e47f189be037c24a47e7874200a407e47e59bb210c478f47e389a208423edc1e921351c4e2ca87128f9f163c03947cd8b2a112a1c8c1eb03d2356a098c39102611a7e1dc80728b9f1a7c2e786a68f97178482882d0885317bc2144575863615d238dc4e9026d19a62398618892f119c03d44398bde188220fc439083d0e8e0608867105e144c1e143998cd23ed421e839885f712dc24b839b076e0bea1ccc43707460afc1cd42fb873212dc06d84d709be0e6c1d083b30746174c48d80730ad20bea24bc4b701b60e842e984968c370cf44f3883a87c70e641f146098cb2038443945fb81be3f12107c049041d104629986090bf50e6625583b50e4615541cc43e38c3624941f18411087a1c6a30dc7750ba20e8425584af07520ecc30d80728f6f1dfc25b80db0aca162443847af82121c0c18a904e8f5b0b6c1708ec48f4f146c35643eb8bae0faa3d2c2e11e611dfe25b80db0929124e25a864b09250f0623683c08eeb1dd426b84d10e4210dc1d1891307351dd637184d709a21c8448984110bf50f8e492841107c51dce3b98d8703d23a623b9c1ed03d6351a3b3c237142913f60348318846b012c27e8235074d142e01489ac87cf143428583e68ecb179432588bd0ae208720bfc3b70e9e2d4c391839b02fe174c1b74625895e18943ad475f883203023adc4af15f51d560f582fc8e970ecc3a583988e9f0ecc1cd874b88ca1b8a3a4cff102c62fca0cbc4e3032d1cce30380fc83070e840c183fe8e4700a41ff40d589fa0354843835d20d51c8620589488e3f13740b1471d809623e238dc60900e50ef620b83bd0e8915063ff85408e3319441b6470b8c3e06f217dc0fd05f603e237dc2e10f951a4600a83fd0d21170e00b89948a7307b4384414f93ca25fc0a78ae8882314e42e144078822101c03946cd85c21d2234bc019072d053640f814d10711a4656481228ccf199c009800d1989199e6a0800f1925199600b801119950bee16482fa8cc707ac59c81a68afb00a4002806d0afa094a330c1d103a601b2324c1d103a6179c129828300d90f7e7c483de8c7b07a43d087430e9d18060ae80848bbf38d42508e2e8b0f0e3c59d87e504c23dfc57f80be898309ec4ec422b8b8a16dc115437386e6144c03941a783d6069a12ec0290ba62a7413b8b2313a6097205dc0bb1669123e826838681770e9c01490110fc6026c05d448387720e9c235804088df14e4299848302690d4615083508133050454e81d50131118607d80f7137e123a1a8c02910a2054423042338052174c24c85df04ba0d441624099808600f404c82330ecd0d361ac82e313fe1b8202fcd7100be11bc69c405f80c2362c2f08d670b0e36142508d71069a005c080805f098235f22c3cd8f1ae2143e014858688df00a42e98d8f011204f427483af08de) (ReplayFast.packedGroup 6 0x37c052406b80d60f1c1144011855e005c0088cc2855f39840078cd480d70abc30d82af0c3e01ac019809d1ba50abe15785f3078e05fa2f9c06b1b6e01ac01980171ba516e641480170d250abe0358033055e0f1c28a826d062f0bec18b8419137a01cc26b877e8a2b02746d4800f19490abe157800f00263232157cca1001a3482035c5b90a2a01ac2dc82af0a2b14542dc83c7008a00cc04e8e288a2b16e428a806b0a2a0abc2dc45158a2a16e401983c70be6339400880451d6d1bf60088015192117ce28a85b9078e1bf40228033078e02742f946fd80660f1c04e80450ccd1a0666e800d1ab1199e66a800d1aa118ae3158cef002a3272315c00d002235a228ac5b90a2a186e1e3804581b6011228ac5b90a2a186c30fc2af00d7273c0ea8a9d069e071419c82a9124e40bc035461b8066027478d45158b72145430d42af83aa0abc54e90810389186e019861b013a33ba30dc033078e00340088d690be70c5c0c289bd00ca1b340b788ca8b9b027401945b9806616e4705800f002e0f1c714817f197d16e62c38e6d0066161c2dc83c7001e05fc67145b99cda005c75a458788621ada2b3c4311fc9128e07e84838376269c0de42518bd6128a0cac29305360654036831504a102fe32c80e106660a6c30484d709a20d5c2428307090601ca019c0bf006515362498e528a13196413c827702ea2c8c18582ec84170d9410544c19ab6017c2f680bc808b17a40bf826d201212dc17d90130a1203e2019c143006601146f844b58bd2236a022c5c70e8e394a019c1431be200cc00e80190982011470b84b519b913060198019003a13042a642299212137c558844b0b2e134c114454d878e01142a682ef139e134c676454d9c4e20bc65d44c1898200ca28aca9d03aa0b7483a44c1808a007400c84c11caa12d468b44c18702006400e85150982178c4e78cbb09be037c338892d0b6a04c628d81308a2b0fcc7be8d150a172a7410688de8983393c68884b585de273a019c74100061ffc3a884b5098201147708eb10bd2121c238826d0f1e072466e83ad076600cc05a8d590eb601cc45584d7159d130625a80450e7a1f143d984f31e2617a451144b5808a3b7c39e87c50f6612d43158f6a896b178c51144a58bd211c2052c00b09be0292013c7c50f660b740f1824903ce009a251c5f30bb9124e3048941099223ea0d4c1eb03510d0e2eb8342849f0a7c1274229956208a20d8d06f036108ce11985cc88d30dec3a9414d82ba0532118c5950c35028611880a0815700a4055427981b209e2163c2cd058d119e2d98566889b036c37e44298926189a12ec5e304b90f9e2e283e6882315c43d7419585ca065214ac0d905290f662da844c8717187c3b84351881a10a2150c2a106a10cbe1bf850a8637102c208430f8716199a161c0d711ad008e391802280a313a402840598466016215cc029101109d606c83d8845f03642604067802a019a02dc46700b5048616781208453035c3b441b1836212920c7c18f0945080606d82748287036c3f9413585be20fc45540bf81c21fd414486090fe625b42648e53068a37c2022c32f01c225b430487f509920a240228e05068a36c2022c3c701c21fd414d860909ae13443f9896d0cb208041d3844b136e41042358469137a271409a865d05860ae402281c903ae0c1c13880bf05a60c3c28a875500c104d607087f505360a4c30484d709a21fcc4b68659026a05fc0a181ef2022188c02687010636021209ac0e10fea0a6c3f98659045204d40a14229845219e410c822f0a9908a60e186c706ca08dc2a642018c12134407087f50fe60f1c84b84d70cb2080432e84b505860ee4039856709621a04030858704523c4c3bd88aa8403080407087f505360a4c30484d709a21fcc4b68659078e16e41db83b9028601cc448c1ef06de159c31145b981c21fd414d860909a21fcc32c83c7026a22440a142018b920c420f7c5b903de0804117807e8acf159c15b89c491230f142df889903861b1c11b8365112122661e285bf0cf2086411788918e022b7a215c2fd03d607a402f42c3858610aa3bdc4311ba1050e2f58142865f224444c84df1fae10b4461881b1d4a072416d84df0ef60cbc7b8481b915614143fd820d1f4e206a44cc89105b6226472a8da3113b14c417848998e8e224e06d87f31be1224644980df1121224e6e1843104261d1c2828e1e835b0b840d648918fe63b7a371c6e31946007465846e38032006c6ce443b88761b8a23dcb3f08f5210e7c18d8e8f1714b416d903f108623ac3c5488f83d22622446cf831ab1222e2d68d7e8dbb011c7db41638dba058c37248898e821ffc1fa8fa110c9221e00b80131ac922161e68f97071d220e47381eb1559046e25b811b0832041237ec4b70df90dae1b2836b13b50ca626f8328890b195424248819e6a23a479948799efe2a2a43bc3ed16f10cb6130847885af0b5c24e83a107da0cb2438c64f14d521b632b8a6a90d30fe4196485590aa02f20fbc86303ed0b061608863805205ea424c08d10210e461c882b2907b00a4424483b83d20aca41cce71021637fa414cda9002a34823f1ce79002a35323c6c78d04111ede0068d4c8e671784206905088f3127423c87328f1b103c1da84bd07350f5e1eb83988e3b005c0098d66884b103c38e84248ef3012c0884765802e))))) (q (q (q (ReplayFast.packedGroup 6 0xdec08b8ea305b6005c0b88105108505c67ae8d991eee2834281413187ea3e74432412d969606a208bc8430c263a8a074c9751a3502fe32a800101b612142d688730ac6134426b83ad00e60ee408c86ad093a18ac788838d0fd61d04019c01b1a29009621a855f042a085c48189da800300cc01280e100020c640354025912600cc05f811701d2009409680df1ca504b608b80e9004a00cc0008e5309be0bbc55889090ce2273c1e2843d026100960a18024822b0d6c38b40e98ca213740008a7b0752143c49c8ab1139e0f641e2409181ea120a012c0010202187c0198117004a027400e8091000a00a417b80e90bde02f41978491075223041f440e9822a3b92048c0010202187c0198117004a0c6404883a9125a16f428987a68123027449e87eb0202132426880e9023210b40964025803a3ad467786cd022a1e44109816f004a0242096c3a712be0eb42df85210d5904668179012822f00cc08b817b0066000401485e30ad9045e01985f1142e000203fc2dd0d3a24543e28860806700cc0a18f5080f724943ba846f0369000600080bf000201ec03f40bf8eea0f8c1d48fd7087a05c2000c001074a02fc6f84103863216e205fc001017e040c08b896d0186124c705411781c21fcc18c87e2820702fc00080c312da040c00b854c820703844b680c31c52124c00983191ad102fe0008819000200cc0818dad1c0205bc00e8e7301c21964304833309261324144809d02321dbc7bf821311e602fc74a4103800200cc06186091bc61b1477f8017092501fe0198f50800301fc0008103022e036c3f98e6c822f036c1bd87f30632002c6e381171d6a38743388909075a0f843f88d5d093a0d7c1c34117803a045c109812d002e058e1708914825b0e5c6a841179d6e357c00b883a8207040c09681171b36037c0b14117822e04b6096810300fe11dc0ba802901be23c417b887b0bde02f43288e0a82eb04b408180010fe63aa416f82130f860a240e3908d067e17ec705412d820601fc00080db0fe60c640968175002e0b7c10987c30512071c52e908d03d20cfc2fd8d3a82eb38a46b488250c263c62096ce5f1b3220940f4844f1eed040e03f8103025a36a40b1802905ee36cc2f780bd0ca236da0b1c7f31b6d04b6081811780fe000406d87f3063216e46fc8d2d020b07a452e82892135040e03f8001020a045c06d87f3063200743f18102822f045c00b801d0229045e000807f01b600743f983190d9a263c0098d68820b036c082411585b6263a082c7f306323aa400e8f1b002e0f7c6cc410385ba263a03fc0db000200cc3f9807f0d8a21cc7eb8ab10c96112431f8495093a3a4c01986c507520eb46f18eff002e0e1c3f58ecf0f8e1e8445d841304ce108c1948d0280ff1fcc0198e93020613244398fd71562192c31f8495093a378c749810309920ea41d6801d00fe24f439e87eb070e3ab43c98efc8207378c00e807f068a1cf414487b3038e083408188f31da1040e7ae82df0f2101fe00b8efe8003000443180010caa14fc2f884270fde19ec26b8163056e10dc4a884b9080d000606d837b0016013406d8001058200cc3f9807f1bc6195443981b30fe6132401984351c760d1414480cd940e071435d908c80ff0b0432a81b3000200cc71d8de10caa21cc26b84d1099205bc00e83450e620a244d18a07038e04541739021027213c40828103056e1b82000c7f30caa201401982c10caa21cc0ba8001031a12e426b84d1058219541bd848500e60ee406684f1074e0104078904103ae021403f85ed0bba185c0b1407f84062a541ac830b0d91000601982c1022e05d432a887309ae132408284990a3e0ee406684f100fe0e9c51581390b5210b40968001038e083471d82db168d0006264803305120aa41ac828701fa057400086c482eb027477f407f822e0ee406684f1074e28ac0208139085a41040eb812d00fe071c106867904061804165407f85120aa403f835902ba2d7208bcdcd002e36b203fce3b000300040b7857b022d01ae32c817904ba09e201fc25d139d00ce03580e1006640441e3804c806f0ecc3af4033878e01ac01980970e9500ce01b806b01c2196401980010c120ccc13c809d0cee13241448515045205bc08c876f1fee33b400080250862024a01bc3c702fe01ac0708659031600dc0ba850906620cca01bc06b0cb2038419982930536182426b84d1078e062c11989f706521fcc1bd8037138a3e5403983b9019a0e9c128803f0ade07bc0788084806f01ac32c80e106660a6c30484d7078e26f4849836f0ad215244db80f904e60e9c01b807f05d602120c5c0bf00d5046e37e866680d7050c03540cb8caa036c24284b70bfe032c10086ad09a224041b19012812f036c08d406b80d611341578097014a187a04bc033012e062c06d82af00d6121432a88730b8e132426884d700e60ee41d3842d08d600fc09c812c8317369c00b8dba825b00040c58017025a37ea0c5ce0f025b05bc10981150fda122a04bc0db055e01ac2428655006621cc2e384d109ae01cc1dc83a708d6119401f8a2b027204b46f883a7085a036c43984c9012e1adc7134097802e38141d3842d000205bc08a876f1fee025c10681c70552415416d879d070a2752096c18b025a0d6412a42af8b9a3c42114c69515e501ee328807a80d7050c03540a586f6) (ReplayFast.packedGroup 6 0x44600281108397035c1538850836b046481782a70aa60dda09ec0d7027a13a4153873a836707a47e8418d80320f7a0c5c2130d2d05fe24f808e82f302e47814155800235944ba8d86811f023c0008e96811f023c0aa87971696201a047c08f02aa003c06288c303920b6c17e879703d22d2c00081791406062a0bcc0011bc905561e38243003e0552047c3c70486007c000808f017233ac73a88d911dd023e1e38243003e00040478ccb1cea00043cb869d1d360ebc70140c585b600643ca408f878e090c00f8001018a19940ef89750f2e1cf40bc808f0d3a05fc0c5cd37075e36220bfc3c7048603143cb8001003e199439e808f0cfa1a74000817f075e39120bfc0010b5a37a2047c2db0f2e1e141ea81df078e090c00f800106f6325c68685a11a1e14c440d815b011e16b465441798002342c34e8e47075e3d92062c3c70486007c0008ceb02e23c140628dcf0b5a35940f487090f662d2c71283af1e11031600083c70486007c675822701da03120b8c93b051200d20aac0011a1105461db8471017702ec01141438b523d5a011c3b700023ed401183a682832a1c3e44131850a128a011c58f11ca171401140d183d2078a064c52b07ea04c4821805680f704f41bb82a700762142011c5110b7a034200fc01f1d92050400f802308e217a4746402382820edc0a180c9003e0dec0cf812508e220847da83a7087617442e980290bca1324120800b1406029c04d8583058e0afc011839b0aca15cc07e82870612071c3728289155e01ea092c3b700020dec23883a9074e00a42c783e7001613bc053809b038e04940e54143819205041db8fb5074e13240a1849d108211f20a1c58f0e9e112a0a0c141003e3b220a0c01f01923be40858e3b075e3d42064c01f00023d0a00fc0c90da2007a064c0011da6007c252801f01920edc23883a9074e00a41f3842d2006084405381c70512130c1cd83ed0ae60f3407e88c70ff50326000801f076e0dec23883a9074e174c01485e50b1e112c820800b0b8a1d3c2358561009a0504078858314560544472808503ae1a9c0f38679012f071c1448a36803f03240a18097003e02cc296837b15960eb4098888c8287025c08ac0011da503267588097893e025c052801f0192000405c85ad05b6230c0e48e9706a63612062cf0b0b523c1a04bc7d3012d00960008024812f007c00080c9017216b42e187730e121ecc3a18507004b3a644698d86803f025c012801f018a3b7c4e78a9d03aa0ebc2f3820d038a0a246e189170fee1fec1828fb91096386a062c0251d61025e012801f00023abc6e08097014b178c4e7409780023b541f9809300022a740ea83af041a071470a8289060a1fdc46740258fa6007e0128001003e14dc0528097018a0ebc08a8e6f1b4e37ec191878705c221f208ac3af002e050a062c01f1dbd025e00085371cce370400b8093075e18cc70a409380023b5a00fc025014a127c0008de50002022c00f82691d3a0b7c04983af030a380c0b7806513bd024e0008e9a803f0004045801f012e0ebc00b809305be061403289df1036023c14840938002296c726401f800214c408a83af1c9a005c00e87351fee1ce43c181cd0f6605bc291801f20660fd41f783c90eba024c11080c50ec60b6c3848feb0756055208ac0011ecd02960008025138e02947888eb1075e0c8c3c38dd11e260b7c43e8e26814b00047858dcf1d5e0b7c05283af1c4a05bc2b340a580023c22012c171004a02941d781151cd2042c7024171804a029408a8017075e127c0a1cdc30a5a18cc70b4115804a038624f8eb0804b000474b80a500023b4c1d780c901c217d400080251c8903860008017075e0dec7af85ed0b4240d407083f500be07fc3a38e4481c3005c346879f0f8a123403040c980023c0a052c097093e3b7a04bc0011ec500960008de51ebe3a5c00e82448003009426f8001128a032404b80a5004903262698024812f009406f84df094d011628c804480f73a547ad86131b0500960a18024808b173c08a86b4804b00940708001008a280c03d86590d9605fc17d85ff0bc2025c2ac406b85c214c42d8404580d601140128171008a05e401280e10cb200042d6862b0192062c6828e931c82360400d821c83173a8c7b982e10a62140c6c741799cf201146778e290036003c01280e10cb200042d6821d1ad101ae000802501c20dec7c1806a82eb0ff482940a1842a02840e140c981c21964000860905ca0ccc14980c882e300042bc843f0c12257c2df8234808b05c401280e10cb200043048941140a260402284d109ae0a4c14d85bf112105c601280e10cb200040b88045009610fc299836f07c905c6070865900020dec3048941140a0114149829b0b7e119c036817104a214d41a6417184e212c41624131802a04c208bc0db200503a64a187131fad032e00a8888812f025c0654045808a21ca05fc5ef12c1011626b84d100021a7c2b1403381d23342012c033004a394a019c001087e25844a285d709ae08d42998f94804b00cc05f800104da036c0bf8045062e046401240bf889a00ce05f81171dbe0b6c0b88409013a3dcc01984f282e30b6c000837b1e363bfc40d8409085a33bc7eb83a70036134431d829101c63e0c315411781b602fc00081171cda3b3c75a8ee70a620b8428185ad1ab9045e78880010b5a)) (q (ReplayFast.packedGroup 6 0xa43bc8fc3093a04343d68ebf13e207ac03c410d80ae01ac06480291f86127445040c980ae02cc77a8ec500ae01ac3bc80291f863a0479e88e9098a3cfa035cebd00d63a0403ec1d91ae101ae1ea8e8080af015c03585ad12f6032403e40e9868a3d22064c3530137007c03f82e101360ebc1a6808f1aae336c1978e14813701fc1a28ec703b235ea03fcf4b011e3b6203ec05712f601ac15b84bb1d3501ae02b897b00fa01ac032808b00fe3e0c79882e10db6225a03fc07f1e3a35bc3d686db0a0501fe79882e11d763c746b78eeb0db6184c0f48a911e5a2a7c79583ed039901f602b8e7e80d712ec7974057813601ac2d6897b00ae005c03e807f0a5e03a41dd80c915960c8c1d687870f421d0c488852f05c223cc0ac820d04d6070c53c86c30392217c0d5881304c211e445a40e989763d4203fc4bb1eba12ec0ef8d9880fb026c02b806b12f6022c2d6801f002e019403e852f00fe208440583af0e2e03a45658323077603241d6878706e224440ac8aeb04d61b0c42f87fd0c6a22aa074c01701d20e341af40e9802e042c0828d3480ff005c03f817f0192357203fc36f1d9d01f61c3810b074a0ebc0bf8f5c80af01ac4bd82690b5a026c03e84bb1d5203a4191878705c201fc1068a4102b635347058057021a18da074c09b00d616b44bd82cb00f901fe479874306463a4a03ec381003e0c3c1dc83c9075e01fc143406b834e12ec4bd808b1d0e03a429784bb05c201ac7c18f250bb6225c03e867706660ac419882ed061a22ca074c0e9034f25ec045809b00ca3a0436d87ad112e069c7c18d71002e04142818eb8834f3c9c7628503021635e436e8e3681d312ec7a0409b813612ec0f185ad12f6022c10d80e91dfe0c8c3a1830a81d312ec074812504ae0a4c14e829b034e08dc1918743060214bc10842378a5e03a4108820d11e61ecc68a8b4b1c81084611f86cf06ca0bb41708aeb14ea18c457241a7824a16b47ae8acb064640543a181a7041a29c46cc41a786461e8456583b5047e10ec2d681c30d9e07244fd8365046e261c4ed84430422098415f81a701f215d42b986231ee9086e04d81e312f612ec134821b1cf212ec19187430f0e2b2c092825705260a7475490150602049421d85ad038627ec4c38443057e03e40ae82e102b1086e165809a83c7026c4bd81e31dda12ec5018f4100d714bc25d82e11e4a35dc06887b100d6217452641e38736026e13181e312f6022c18b801f0b5a019404d81579d921a240f48d5881370b7c29785ad0652127c3cb84c90f0a056c0b6809b1ac60f8c1c2409b86521e5c40989f109f20b7c297878502b2156c0ae815b0b02055c2648fd7010e400c23c8a8b014e026c11f86cf04c2216c46a8ae5043606cc360846314390c5e0f1897b1dc2127c7a941e384c625ec1eb83e10a5e0b8418b8eb91d56354c0f480d115222a7c3d98ebf07da204c0f186ec862f0b8429787970f0a1ff4409815b02b2055c45a89f102da156c264849d062e147419688ab13820fb422883e71ac21bb41d085e50fa10cb629782e102b60cb408787db1ad90cb669a832d03650c5e3cb8813116a27c4170852f0f0a05642ad815d02b6055c3fe83e511562704228831707cf13e4264858102da1f6c3098289021e23dc09b8bca87cb35b443c80d087c704dc14487da87c3098c4bd83d507af019404580471406002c36689c7112d0f5676282db1af2004c482426384c616b44bd808b079b09a4032801f07720b841e4882110160ebc0c389df079a127c69f8cc3001a0a1a1e6c01f1cca39cc70083290dde041c08c892287933a4c24f8e6c877339bc24f8e94875739841948e7a84c70194131804714061b344bd800b138e022c44b42639d121eb47318e711a8614bc4bd8e7d04c62a4424e8e830dda0fb44e087fb0ff21e0c3038a8a874b390c0ef8d3c80af0fd402b439b89763a1a15bc2b71ccd0e366aa82fd19b10a1e6fd8cc3050e39921c3ce6f1abe077c768407f80fe13cc0648c8f003634ba03fce0100fe33221c2ce231ac60cbc674436f820a36021afce1f1a62384c1af852b0b150d7e31e8d3083b3004c0824043a05e21ac0ec80430ed6144c39b435389763d8a1a6cec71c72236467e4345811e3b5a197c1e90e990ca645a8aaf101e0a247bf8874862f35dc5018ef28467203c7bf8a7e818f1ff43cb407d9f06011c063889700fa415411943118a021672114c37d04510c2e6b48f1b03d2114a12bc1c5038e281c0ed821706c621ac12b43098d3a1d82183c2e103dd0bf600d83de85f73bd42938eee85df012c2db844121110b9e1bd86d2858b0a740668a40815710fc16284fd01550b2e25d897b1d250b1e00d82d6858324941db83a707ae0b0211fc311047e260203fc01b00fd0b1632f847085830dec1db883d00150ade0478e8a855f0e9c301895e8553127c74942919a8a07b47474133854e04ca143c52b0c4909ce2f580bc84e3183426a86a4812b006404a426da02200a41ff8a7d15f6208447f425186fe037c58341338a3a04cc8178254848b179432386af0955090628f82db05e1089e270808906ee147419f8226846b3e0c187422189c2022411088af0a3908ce18682ec845317bc54b42278cf20c1a110c4e1093508063db8cd0812b003404a41ef9056003439f41e3893a27c20ebc5e50c960db20e6c4c50dd9) (q (ReplayFast.packedGroup 6 0x44e0598e7301b2127c73040ff81fe044c1f9803500fe0dec01c82f901d612ec00f8235075e40cc04b8cc3003637ea04bc09701fd0496667801b1c11044e01a8e7681ff01fc01c82f91d1903ae01a803900fe0be41bd80ff022603ac7a28f0502fe077c76a881d02a9044e74b80ff806a03ac07f80b31e2903fe03f85ad00fe0284751803501d63c540ef8d9481d701fc7518035014225d478840a1807201fc04dc2f91ea1025e24f807e806b00e403f82f9012e026c050808f01d61b5400f8ed519b6003c01a81a9054e2d2c70a40eb812e3d8a050c097007201fc17c8f428137025c01c807f05f20adc36a8e9a812f01fc05086d501d605fc76d80eb00fe025c04d80a10daa05fc06b802908e203fc37c81a919ba2d2c70b40ff80fe10ec07f40eb80fe028401c86d505f23b2401c807f012e026c17c8f4d00fe00a4238803905f205c467f40a180fe026c0148471000a00e404b82f90226096c05086cf041a3d4409280eb1c9d049629681eb11ce05cc3d9842d0ffa204c7eb845d099211ea089c0c91ea1026e03f80971406044c09286d5007201fc17c8ec91db6026c6ac4125807201fc17c8097024a044c76f825b1a2a003c729812d1ed5044e501803900fe025c17c8243003e044c377817f036a072c0a5ccff1afa38ec00782fc824f1e5c0b88b4b1c79044e01c807f05f205fc7a8409780fe10ec01c82f9012e044c0148471024e035c36a88211bf6330c7328e6b00360a3c69f800d10d1049e06c8e6c8227025c03f81130daa39a2089c03900fe0be404b8e6d0cae0ccc149825b1c160b940928a0308760d5c0368215038627ec4c3842d1d260d543ff820112de334207fc821051d025e03f81130052025c10a803905f2090c00f843b024e208437781b500e60afc1d0857301fe098443581db038a0a2412387c507f63a32093c03900fe0be41544113812e085410b803900fe0be4121801f2006029c1d38fd7076a3a8c21d8821032e06d415f88c501f221ac2564097807201fc17c8243003e070c0e38097000a1b1c11e89870152110c093409780fe00e417c8a03012e127c14840bf8026003c64a407f817e01fc087c4bb1e6d043614f81c7038a0b8c1a182cf0aad02fe06c807f9e523af403f80b3000a021c05f810f18363ba416d852d0219043e3cb87fd10263c7c083c02908ba14b443b40bf80fe02cc05f81111dd902fe03f80b31dda01fc01c85f1017e109427d87d105b6004c18840bf800a21bc16d80bf1cfa14b43c582891506071c087820d203d02fe0148009007217c4056d0351d0d01fe03f8f288137004c1fc80bf035101fe75e803900fe026c79b864f14d614b416d8a830f2e02b426487850ffa204c0ad835508fe05b428e8107021e18e481f41078bbe388205fc7fd08b902b629680ad093a115c23f83ed101e27440a5409b92f63c7a03fc97b00fe3c7c04d852d05b61e5c54187850ffa204c264815902b6117423f815d02da0fb424e851d017e041c777810b1c65041e49d891907b502fe5018529131209843f3409b8a5a3a0c16d8a83152213246a18a03107239c428e83f302da0f4a03fcf251d0e01fc296808705b61e5c77985030f0a1ff4409810b02b2056c22e8919106e11fc2ad858107de310c27c818f068e044a03fca030a5214b416d879713121e144098261106e11e423f4057802e003c674403b86a208ec029403980ae036402b8039013600ec0558749017e007c03f81071d5e3b1c3b28cdb03be355c06b8e151696006c81d87b320661e041f6853700f1041e04780b91ded02ae73380b91ce9026e02b80d90072015c01d80ab005211c421d82b701ae026c1a6808f051e208476b40e38a6227041f6807880773ca401cc0570076041c01c80d90166271c06b80e3003e055c7078ead0022189466a41578f2e127c6748b4b1c45038e0598e731cc219fc73d403980ae036402b8005007610fc1d38603128a132405f810701661b34032812b01ae0284071864513ae02cc3668eb71e2e05c437f803919e104ae05983aa820f015c06c810700ae00ec0558029087604ac0c3817f019220841478156830f04ac0838057007602ac014843b1ea2035c410880b0dde1c5c03985a500ca061c297828f057e0e8420e85730ae20814244881703d225ca095c057005200ec09586ef0876208403985a5015602cc14783cc8257015c01d80ab0791041e02b803b0156041c36a8f5302fe3b82083c0d9020d03ae0758d14820f3d74064c17f1dbd02ae21d843f128a02ac1d380810a1a419a035c243016623d4479831f0f661c1c409812b137500ee02b80d900d6015c0598005010e00ec77a8c1b1d5616ec774852b0f2e1e2c45087850ffa204c0ad8159079e0f4441b8581064e156c22880c8807706440358e8100ae2034045806500763af2075c029001e0b1a01dc2e1005222843cb849d0f0a1ff440987230742056c45a83ed138203ac5a5810719e6248c01d86fe832301ac02b8005010e3b146268f27101a0b6c086c7970f161e143fe881302b605641aa848108fe1604193855b085e032608784f9031d01e600282e108a60b640ac406b80ae03640358e8100ae02cc06480790d9a3aac02780b3000a14bc3cb88a10f0a204c0ac88b502ba13e405b84150a7a339c5a586b2816f156c77782fb0322099405b84a880f303240358e8100ae) (ReplayFast.packedGroup 6 0x5c66f813d019a006470c82890d09026e76f809b003e336475680110032255204dc1eb0eee00a4089807b0632026c076411383d6004409e86e3043d018e0318057019a16a40198edf054e3b6c0f58cdd1c2e003c15940578066370c019811500ae00cc09283c70127007c66e40618e7a06a476d405b8df233740c68d5880af000401980571d8e024c32783f700521ba470a805b1d5e005c030823f0002370400e821305660e5c0f38d57041242742d5841507b21354179862280c317ac1fb405b8002370403184fd02ae336a02bc0331b8600cc02b805b003e336400c8ecf10e20184756405b8bea00cc02d8edf0c9e0ae43748eb1002e0c64260810783d203b61598e1680c3005c3a088150fd60bd476e405b8bda24942f0840d00ba1d144df805a80af00cc02b801f19b203b4765405780ae0fdc2f583f70052018c27e86ef041606d4066836b0c19015e76f803380ae00cc74040578066376402b803300c2041c09380db01ae044a093c0db1e39041e3cb87fd102602cc78f81071dd9044e2c38e2e815b1c7c79640618066015c03080ad024e044c16d812d1e523bb43f282410426161c3d48be51c620fcc26d8221066e3cca096c2db1e6e04b43418fac825b3cb411385871c69049e0938f370c9e29ac440412786063ca2089c15d19ed02b602b80331e3d018601980571e3e0b6c29682f080af00cc030805706fa17c401480ac80af0df42f8806100521ef4030803300ae17c4089812701663bb2093c37d0be200a481a817b1e5d015e019805680c300cc7408061063213ec1be803305b6168418880171dd9040e05a860a81d31ecc5a7406180660182072c01700263582030c31900af3cd43098d70806700cc072805700c103960198057000203a407282b681db19f410981eb163d03a602b801f01d216a40bf80d7024e052a074c05702fe007c7a780ed0295023e06b86b71bf9015e000802907ee043405c8f10806700cc02b806182fe378202bc033000237940198db10066015c08180611ba2064c6f7405780c613f411f80cd051228dc0f38733056900ce000813902b2007c019808f025a0adc67e8057003203a42d489551e8903a6000808f003e33f40aa82b6806704e40ac801f01d2056c2d4849f00660064739809d10a500ce6628cc9199a02741f98033206604f400e8cae82b7056400f815b0032127c739809d0e8239cc36c8e9082b7007c24f8cc881d304e40ac801f01d205742d4815a81d3007c074815d8cfa1e5a074c17f01d1056e24f80570b3e34020acc00102b23a5c00081590632221c0ad80618cba01843bb415b8632056c00086131b09056e0008f6082b3056473b810b1d460ebc7024129825239da0acc31902b219743bb871d00c3167c030415986321c7418c81590326184c6b3415984260c6416d87c305121f646c641578cfa1ecc109818b11ce017a0aac0ed1e8d052e0bf8cfe8273018c0668289042640fa066c0cd038d04960078146822700a40028ad7081e21241f4410d805200142f88925044a10f441e837310fd03fe0598ef081d7005c0078ce680b7016c4a340e9800233a467e81931a05018e160801e8063127407e80fb02ba04e403183830061032600e801b194d02861fa80668137005c0098d50812f0b6c215407f806a00e60008f36806b00e403f80250bda00d404b82e71ec5025e01a807f0072009417c82b7012e21c415c812d1e86023c0ef85ad1aad025e01c807f05f203a401ac039004a17b403f85a90bea0dec01a865705ce11a453580bd0052065410a8a05038608d411e8987085a025c788809b014200a40ef80fe81433a842508884813700e403f8025006a17b4173865714d602f401480971e2217d41fa80fe812f01fc01c8035004a17b4173809a806b00e401285ed00fe17d417c8035012e028432780c902fe0be42fa85ed0c9e032405981df0b5a1302064cec903262152050c07f012e00d401c802501920be42d48ecf03263d6204bc03900fe009404b80a110e205fc75840a180fe032404bc03900fe0be401280a110e23be201ac03900fe0be400f80250b520dec04b809d1d1a00d439483af01660be400f85f501d603fe2d6805e81d70fd435e90330942049204bc07f007200942fa837b006a1afc3944035812e39b2012c03900fe0be401a80eb0c9e202c07f81130296090c25d82e714160a7c3b28005021a071c0e28259041a0724130886b0c2206ac036879f0626220c7a28f05004a2a64346414b81fe00e403f82f902963d140478ed4829701fc01c82f9006a03fc09680eb0c9e044c00f83af12ea33f41848e38825b3bdc0478eae82270a5415b40ff80fe03ac01c864f006a0be408980ff052a02cc77d849f1d6503fe096803500fe0dec01c82f901d612ec00f8235022603fc1d7814b03be16b40bf8d5a8297007c6808e3d00360f7c445412d806a01fc01c82f901d612ec0898efb02fe3aca089c03900fe0be401a80eb075e03fc089814b06f600a481a864f025a0a7c08681c7038a096410681c90cc504b6059801f093e0044707812d19a9052e0598ef8822703fc03f80eb0072044c4ba82f90976007c2d683af05f2052a089c113006a01fc1bd803905f203ac25d801f046a03fc1d781a902aa33545a58e0e82ab05fc03f4113806a01fc01c82f91df103fe03f803500720be408980ff1d3d)))) (q (q (ReplayFast.packedGroup 6 0x26c02880290c520bdc7ee85ef104d0146008807d001e005c25d8e4b053a29742d78050813738bc2228f2e80a701f4007801100a6007400b873d0f66263c169809b0ca60a7c0e2825903920f2a04dc8311ecd014e00e807d001e005c00885f106c200a4029829f13da0b4c4c74053803a014c7974023853e008a03ec00f0166004425d807d1be1024e25082e1046627c203ec011001e01f40478e5280fb3cdc00e80170e6a3dfc0018799127a02cc14580930c9a01f410e83191b29024e3f58017102a0bd405983df0632365a03ec5ef073d01ae12d8e5280a71cc4234828904260c12011c023145101460f48d888047097c13082d300a5003e00780111e6e090c2d184ba801f004420d8f1100a2004436a800f011e008c36a8d1480a301440358dd880f737cc36f86b11bc101ae0288dd100a2004436a8df08047008c1db8fb509fa1552029c9151f16083429d405180a2014c03d806b1e520044222807d1c62007478f87e50c0901f679387471c6d01ae03d805100a60044222806b088a38c4109801d02c501ae77a8e370426007430a839700d501ee0288f3680d735e41078f3c80a301ec0298011048608fc03e826f00a20a7c25d86d5038e083404589c7030a42341a080930efa01ac715409382de1d74504862f141d01f603d80531ec6023c729801d1ee61ac47a8407b80a601f4788807d0022194c1378051053e071c0e2908d0392415412c82611f1606ac00e879b00f638aa047c011058a290414e854f0cf20954161407d80221b5403e808f1ca501f603e8010811f004436a84fd003a0f7c6c7407d858a17f4238405380a601f4776801104b6389c00e893d0e621ffc7e38f1106f609bc14f87290966071c0f5820d1df6116c48a407d80fa0044047825b1c61023e3a38f1e80fb004432b8a6b04b61b5403e8e4b0c2a1d1c7a2407d9ca624f41918f5080a7004402984fb011e3bb2029c5f10022014c436807d1dd9014e2f880110cae014c1398eec80a7004402980110be2195c3c680bd021a0b9c23482c105ca082c27a82d3085607240e1820d03ca1ecc33e8d14811f17c403ec2e71e21014e1b08029021d00ee02986690075019606f822080b71c0430e40498092045a019c5d10bae0db2008c0331d0200cc73480010066016c15b809f0066016c008806500fa0b7c000808b04d20adc04783af0551023e0c289df02de127c700405b80b600cc008808f09fa0124000889b1b51023e00084fd00920c6444d80ab011e2b6409540618dde01ca02dc03300b6007c03e8db100c204a410988e30fae0a240e3854f0cf209541618e0480fb00cc0088ea480b700cc6d8805b019a0a2416d824b0f8201ee7bf883080b700cc0088db91a9e334c00680c4806700cc02d8ebc80f30224153812e80c70cd427686a280b700cc6ec8079002200cc02d807b00c61eb444e407b9e4e0b7406d87971e4a1e1432882211c5a007443e873d0a3e005c24c84b71dd101e603c80331e5101e6031803300b63c7c16e852b05e1018e00880331e71016e03d807d00f201ec024804f06fa00cc00880630632026c02d85ef213a16ac0b3893080b7024c02d8f2b1dd61bdc392405b81663bbc02d81eb02de25a429789830e5a13e405b40939e6202cc77a406380f201ec02480330022026c07580ad012642742d5858901fe018c67a801905ba03b207fc5890b76339c00c80eda0ee0bfc2a24093815a03ac07680631e5633d416e809281db03ac2dd8eef19ce024e0f58092815b3cc40318ef48137103c2014093803241da03cc07b00920df47f9807880fb01241be8ff280f300cc00882db00f63ce4049831900fa3eb43e287c10f0a3dfc04d84150b56147c03c409b80fa099c17d80b30159024e79c831900523f0c24e88a11e5101f607f8f2c80f700cc008807d1e71016e7db8e2080af146c1e140338066370c01980011da600cc02b805b00f6024c007801901d9024e019805b012601ee000807b1da5016e019805700b6356400b81e914ba3b7c153810680b7000402d8ed30136006400f86f901db1ac4764409b803e1be464881e914ba338c15386e307bd016e758805b01363b7a05dc8150fd6123a03dc4fd1d62018e059831880c311c41db809b0175015e0088ee10067004402b806102fe37840008033002e02e408283191a5100ce11f82dd00c6033414487df0fb600cc27e8dd080670ad40198d2280c737c404d8dd080c3015c0088df280af015c0088213003e05fc06682890fae3d4a02bc0110002018400b80b900ae0b743c887ab0f621e647d382ab038a29740e4831903d207ac4198d8f1b16099c1148d8c80af018403180010172005c1c08f7300ae01ec0f482b31ca9018e03083811a2e062c02b406180c20b743c887b11f4e0aac0e3908d067e415433c8a07019a3eb4031809b1e1e08a41618f0d0406389c0f5816f1361018e16e87910f623e9c15580cd00c63c42030c0611ee63c4c04dc9251f6a065c205839880c713f40a840619a2e3c4c0c584fd1b21017600c810280af00047898d9101720c62019c37b0bde1784206805d00a619ac21c4011802200cc7344011802200cc75e40118066370c01980011da6015c2d4803300c6026c1e3801f002203b409e86e300c103b677289751d69026e2d48edf01363b2c75980b3002e03b403d831907223862076c2131d66) (q (ReplayFast.packedGroup 6 0x1c5c2e7409393ba202c014864704fe01b442b8283037a0af426289f8811b023c01a8045105e05c40468117080a1044049811900fd0326064815a822f100c047408d811e20bc014800502de0fb41ce80818c060e8a022c029000a24940a5811701020234487817d087a17e408f81cf0bae011449c417181b2385a0b7c16f02da38d20b7ce591b4a0e4c660416d9c6602e637581ed0e5e02e2047ce270166001406c816d011e1b5a0b6ce15000238420b1c9cf19d9032604380c9003232d20afc01919cd05560e881b882a700d41bf8152825b193c152812c82a71ca403e41519a2a01746c7414d8bc20ecc20b839c8287053440f895702a6256a094c143202503767c1837f01b9001e0038339067602a206ec5d5139e00d2052c9cf0021026e4c58fd715621654118844a80f740bc08c9015126d016e0ea906f02aa0714591825d0536066a01dc92d2106026a015cdd9007637bc00880a500f600ac1ac80ea805700ec6f78011047e037402d802b03a209fc03d812902c207f41158df10cda19cc35341298aba257c22585b50f9e24b206ec0110b52014205dc349051a060a03dc05b007637bc2d48df1075e01ea052c03b1bde08a46f8405b814a004201dc0111bb2016c09485ef0cba08fc0b780011172074c04f819900760a6c152865a813f178c378403b9bb2071c008865d013e00446ec805b025222e40d7816f0cf2074c01d85e3139e0e2432e80010cb60ebc6e180bb1baa32946cf810f1a4502ee02981068057178c0e1802b038a06e40dd822d06cd016e01d8dd902de19746f88011047e178c4e7805b05320a940b686610332054439383150bae188c0b1846520821f342c785b50b9d016e00881c503a6281c0e38219068207144dc805b0d1e057c1d4405b940e071c10c83411372175c33c823f0022178c05d86a5074e138c4db904100b502ee11f80110bc6273c0e3867904320d0435386a504e2175c1ba83c502c616fc02d403b9bb205bc008865d007605c406e407b817601ea0b9c011090e07440e9878f0b92289c1d9871b0332175c3e58219083a151c2bb4171802204ec02640dd82de004432e803b02760dec00085e3139e002c6f98de50176378403d802701ba370a04fc09f1be105be2f6837b0022178c81a8df082db00442f181c3067208640fa81b8827b178c8048199027a06e20b3c5e32012066409e89e080f7000403d8de482c726641d3415d869e273a087c00d0036043a0adc0c91b4105660008dd882af0d04330415583aa06ea0a8c5e3037606f40fd8660829700043c78034827b178c09e414385920b340dd40eb8bce09fc32480ea827b19840cc8b0e816f00040528034804f009c29580b681a3011c03084c304d90166117827b01b2016425c87d4814307a406880a10f5504e619c857e80731bac01c412f99ee00346b8412d8e1a2132095c96308aa0b5201dc5e9081a00ec1d0890d05a104a61be85ef1129049e8278767125d049606980848243169c50c9076822f10fc040897a80cf20ac0f683fd00cd04561308988807300e405c4107820e276a089c4a10655043e39c873505ba252a084c28103f206f2083c9911385019e03387aa81ff1fa43fe80fe8207005409187430a8103fe00a83f50de62192076c319003d03ae0cd81b881bf12f453e40cd8be2111a041c3bd084207f40b080f50105030e54685e9037a0c747d540618876208403040bd9bb63e0c6b940518276008c262862703e21dc4201828508be042402840bb9a52003465540b985ba20aa05bc7fd10260f3c5928906815b04fc35a40ab8bd2418204fd06f049d026e00088e480bb003402e40938b6a0912040c9250101023e000889a80ff0a14214407d80fe0042012c025002101ae257831a80a7000405c400f833e003a01ac03500210086181802080a3146409040238bc2008a01ccfd510b1008e20e84c3074100762f087188023004420d8ea3001f00440078017818600e2007c017003a003c6f580511bbe00446eb808f053e071c10689cd0116423411f905506820b84282884f15c9003e00b801d1bae004432b801d00a2005c6ef800f12ea077c6f380231a4d005e00e8051001e005c008805300d6026c78e81ad1e6101ae029801d00a2004403e806b011e111414f8e4d038e10c41068504811f00747b1406b9c720a847a44053803a014400780170022096c0298f1d0e8e38ba029c01d00a2003c008807d04b6392c02984bb057201aa03ec011001e007402880170e8e090c7a48933097501ae4ba8e4680a7096c71c40238b5217b40ff80bc803b003c0598011097637c400780b3002212ec008800f003a008c029800f003a01ac01180b3002201f43268333053a394a03ec01700fa0eec0478e5e80fb023c72d406b801e02cc00884bb0022003c00e806b0047005c3a3401d801e02cc028801100fa007425d8f5d1c820a74199864d0126027a00ec07d0156194c00e807d0166005c01180ab802e1bec7ae407d816601f412d84bb1c8101f632b80b3002e007449e86ab102a1fac423807d0156027a03ec0b3002e1aac2508b9b135607741c7847f00fa133426584590aa230dc3ee821d100102ae25d81431e49027e25d8f5880fb005c3a080ba80a73cdc2228e3080a301f40288dd700a201f400780111bd20b9c25d85ef05ee379a028c05300fa0df400780110486) (ReplayFast.packedGroup 6 0x1684791405f80420984007801300be00041bf80a50016012c0828ef501423c9a052c0011ae200cc00740a3803613ca035c00106fe02ec6b640218026024c000802100d606cc04b82490f8a1efc3e087991efe003c46f8b4b041a070c0e488331ac202ac673409780023ce2035c243004200043d6403386fe02ea010c021001e004c02f837f0b420b6c0d9803280bf00041bf80bb01c900ce192802700020dfc05e4021911e0004007837f004202ec6ba40218026003c1bf8021051207140e381c9041a02ec00080e503561e6c7bf85248043004c0cf800f0002008405580e50a2e294c0e481eb0a52070c02f8153041a1f5c6bc40218026067c007809300020dfc07e8cf7003601aa009c00f012600040eb8023002607240e181c5041a0a240198021017e025c2758c94812f0e5c3e4801b19f500ce0cf807d0392071414c800f0386085401181d70ca200041308267034635d408284b700663eac79f89a90aea028c0bb4013801e008c0eb819f00fa194400080a504ce35d41b68013012d0296007802303ae024c0008021017e0e540524021801e008c0cf802100f9029664a81e9034a1e7c5a5814119f500860eb8651033e090c0008021111e1f42035c2671635012603584b70186012411c80e280cb17a4052402d805a09440324131853617da06cc29b01b104b614b82a300d9049e0e9872a82230004088411f80a2044208bc3790015001600281308223001423040a1800a028207fc00501fd041e002810680cf00140334103800a040a086c005069502f600280bc81db00140764031800a00c203cc00500f1010e00280428203001409940fd800a08d207dc0050b5903e600284788043001401040f7800a1502071c0050d590376002901081b7001437a40d9800a06c206bc0051435035600283be81a300144e140cb800a13fa05dc0051f0502ce002897a8157001406e408f800a0fc2043c00501f5020e00281368103001407c407f800a03da034c00501f9002e002800a80b300140654055800a0c62028c0d1202501161ad812c80531c540284027810e003a012c005045e09d40c0803506fe01647c1801080470014501400982c21a1c34588450e05001602a80b3005202044e7808f000a058c67f80451a2900160478081004e015404180b3004600a40028f111ea204340348f73021e363a002c08f00aa02cc01480091df20fdc789808305ba023c02a80b31df200a40408027139e11dc0118005004a416c297891d1ba10026011801b011e020401380d503a2020c02a84770052052c03f83b3144e01140048f4d05b607bc0558d7c808b009c040810d008902ae14781090b36138c388860d0d49023e0138055093e020a040c05508ee00d2013c08f1e72015423b803501663bb404180230052273c67b8027021e3c7c0408d70811f3cdc02a8477006a02cc776808300520fdc0558f1e8107036475e80db01063b2408880d68107036406d8ebd0296015423b80350046040424381d300f6289c0418029139e337400d83b503a220dc16b82bb09921a0424e8fd71dbe166c57d8497011d020e01180d90052015423b80351d7a273c66e801b01b6052c1d9848703a2074c05d8101000a203c40a87811efe1fe403d87410d0201a414780830b36042476485b320aa1c140718ee10e1e1b8206dc05501660364758400982960ecc24381d103a6015423b8023020201fc00440d78052015423b8035139e008c06c810d00d201146718ee51dce357400d830680ab036c02a40d580521eea03dc38b10450156794805502f21f8202acf630dde00d424381d300fe1ad40e881c902960ecc1d68029139e01ec03081970d521a94152857d00a901ee01a84870052273c01181011ec601ec06a80d71016198206bc4c30502045a06ac5b3006a121c0a583b303920eb401489cf051e015203fc0350046040403f40d1a02a14441d440cd835e071417581c28047035c011409b843219d40e889e0810300d400280cd0101023666e849f19fd01566f28d8500ba3422029c97915a22b9446a892315ce01541d84025887e0be41574023804a008c71080b30dad0096011817100a6389a011c0931ca6026c06c8e170046023471d40238046009472280271ca9026e3278e31006a121c0e881d3029601fc513812d076620bc04d81c713260cd410c817d000a034406a409b8c9e121c0e881d3029601fc51386a7025a0ecc05d882f0052008c00281bf0b360a044fd8127057a200c04d86e080ff20bc03f81f10a36046208bc0290e160e82073c5970b263f5a05dc14b07660ed401485a50175008e08b80231ca50026377823f0296002407380d9144e04fc20e806100e6047c3888172827f052c513800901ce00a41d082d10c4207ec2eb86a6823f01840cb8173011f0a9435240238012039c011816700a20a940e3808f0682052c0a68a27032e1a9208bc035003a01f2047c08d1c5a03647088e37004e1c92046c08d1ca502060408034811b023c088808d01270004718408d805200244ac808d006a023c0228d33010300a4002840f01022042046c08f006a05c40278029105e0114046880b0126045c1f6811f0b6a04fc09587170d4a0a240ad81ed1cb205b472b415ba136395208fc40b000a1c8420f82ef0a9616342c983eb0b9d045e0228029000a047c1ce83a10746175c28985b712c6))) (q (ReplayFast.packedGroup 6 0x54076903f1ab10056000803504ee016a008c003002a00441d78d8e8023000400180151b0a326400b809d1a72006c3a08953129e363424e8010802f005400180051acd00560008005002e015400a8f0301c23be200ac001013a015407d8005002e00547648ed31b86051c66e40158002027407d80151bca03146844015813a015407d8005002e023424f8797163a3782001c001009e00d40028003002a075401f89cf153a01dc05b801f0cbe083433c822d05d201041d68edb0d223ac200ac005002e000c00a8ede802f000401a906f004a062413b811e802b00040278003002a00d40028401075e046c6e186e319ba007439e80230f660a9409e801703a21dc40e1820d02463acc4a98ee2803b00047694015800200d400289dd002a3b7c1d7880b002d00560008035031200b400b40038002013c06e8005003a0ebc7b18f11005234540018df10166127c7a84003802a006405a80230e6a000c3a082890eae1d444a78021163500a600080990069007600080350fa6000401a804f000a007400b81d1117e281a00bc001006a04f400b805100da0a0401985e70221008e0e281c9038e083404a8a6300b90076002804f06b6014400e82a5038e08341ac810704c20b6c7e781e4803b000401d85bd137e038a00bc001006a0d8c10381268023000401a827f050a0144043400f85b607b408a8066800b0014000882f0069001600b8f370002005c0078035000a17a4804801113ba202c059813d00da0a04827848303ce0344044820d000207843d987fd10263c7c5938f28800b17a42628029000900460008035002e17a4804800f015a007401880110112281c04783c30b7e11cc2368023027a026a011c001006a219c04485e906b2036c02281390e0203cc2eb861d040e413a008c001006200d42f49009015a004400b812b0d4a1a8c2c28359004500c600080350bd2402400782a5054e04f40188281006500c600080350bd20a94306866102aa03344974023800200d445c8157038d00760008011006a03040d084bd0e42003c02681168023000400b80350bd240242db85b5078607c40568011054e139c352859901050046000801d006a17a480480170b6a16dc1e181f1015a030400780cf01a20a040118619002200c435287110cc2026c0e04031800200d430680cd02a9004600080170b6a16dc1e181f1006a17a430c840101820fdc208900901a204a4056838106f2164c2c8801107ba002a008c001158600d400883f70bba1a6c49080cd028612243d6814f00a61ae479c4023800200d42f49009015a16dc00783790cde04f4394835d054a1c4435085d7000200d432180cd013d007600080350bd2005c2da85b7078603041f681a1001e024407a802b209e079c6b8801d0eb203a200ec22319ed005e00780dd0046005c026800102960ecc01a85e901be121c405882100c20ebc33082bf02d2043200bc001006a121c0e8814b076617a406f80dd002e00c4221819d014e0afc4bb81c70ae6043403482810259005e000802302960ecc01a85e901be121c06e800f1fae005c2778073057e219c2b9806905020074330401780023f5c0a583b3006a121c2f49009001e039c2728031002e009c10b8281027a00ce24180d08063003c6c7800102960eb401a84870392345402e8df08047000401a84870392052c1d983ad0bd2037c00780b30f6a3f5c01184e302a237c2011c2bf0e42219a007c00f006e3cdc00084010bd2402401c807b015a00dc011813b105e04241c08055022e00c411c80cd006627840aa80810eda198430684bd127e011449081c701160d04352814312c6034c1e1800101161b6c3d68052807300dc011813b105e17a408485af02d63cdc1bb8101011201e433084e7041a011401c841910ce03040788475010a079c0f087b31e3e00045968f2d1e621e944f584d91e5500e602b82d4806f17a40848487006e1984147893f0072139415180828073008c243814b064217a406f80dd201220bc01880cd006613dc086403381ea01c44334031a09e01bc068402d84ee0362010c2610061005e05780b1008e27ea008d0650c81003e01180108003005c0008ebd0002003c0168f36803b22c4026401381de0f02007c001001e35c402a8013001e00046b8401380023c7c000837f017637642c38092801f003c00080130caa00740108015006600440a981f71d0639f407b87430a7100ce01080130caa024c00080390066075478f8059003633da01cc013003a05ea019c0210002004c32a81c3041a3c7c07f87b30a49009e10a821700d90086007801d0042009c0008eec804f12d40094021800201f438c8e70803b003c000801d1d0217a4776401d802a004c32a800f012600041b481ed07fa0acc0ac81f71e3e03fc08188350c59004e0008f390002003c0098e81003a045c025806500910076000800f01263a040278eed004e0da415683fd0171004e0098097009e003c0498001004200742e98027939e33dc09780a2803b003c00e802101260004776805901fe006c3d9850b19ed00860008e80803b003c00081d7004201f4742801d00723a0a010c093000217a4417810f19ed004e0008f1e801f0b6c010826704c2003c009802700020dfc02f81f7014201ac0198d751ac204742d0851f017a14043d140a1801e07dc0008eed00020dfc03380a11e42) (q (ReplayFast.packedGroup 5 0x354c66b80131b7a02d400c87350eae00340ba8ebe801b00041be80350bc61ca41148ec502263b02002c001006a002405980070022000c0cf800505b6003c6738d611b9600340af812103de1a62007c011000633dc0078011013a0312007c0090166001c0018d250056003c6ed40098002000c79480030012002c75e4009800200540018007006a001416d80171ac2042c69980090f2e210454182810f0a03e415d401780020b6c00a852d0006004401a819f000a2a4400b8ce71dde1a64006813d02420d6400d80091c41005e29680c710c900560008007000600d40028ee91e3a35b40058eb90216003c7168f2100120d6409e401380063b0a005c001006a10040018f36800f00040088035000a001c2d7800906b20354140810902ca07e407581450b9601a40db84c70b7e15ac0924009800200d40c48011000600147768f37013a04041bb82a7011213240e988b7041a3764004824d1d79002600080030022006467a8cdd150633ca003c0010022000c01a80130b7a16d40048007019201544ee80bb0b96011c2a185d90bb640242cd8279004e24fc4059055038e02c47928289067a10b475e86e7026a3d02004c3630502059406840078002004c0048003006a001c3308f37002a094c0db85d303e6005a003c001006a002c0034015800200d4005c27704c2007a003c001006a00541ad801101a2001c2e9800a800f004c1ae80090006001c79b801780021834219882d010d001e000803506b60044003400b837a01bc005401580020d6c00880350baa176c82a8131003e0984003c16101a206f40f38075000e0092004c0010b7a00d407582850bce12fc1ac80d70196176c00440138002004400180350026035400b81d30cc2005414286270b82034403780750042008a012c011000600147768dd9013a087a011c00103ce00440018035000a3bb479b809d0f72071c39e820d163d001e05d8027000e071a010c0c9127e009c0544015800200d400980d5002e19840088003000a00541308277003e03244058f36803f000c008801d013a1e2475e401d8006001477640178386000401a800500261dc400a82770c1e09f413080d50022000c10680270192005c0dc85d3003a0a2402a8eed1bb2027439a8b1b1fee3844495848a803b000400180631e6d005e000800300220324106803504ee09f4002802f1dda3cdc04e80450e7a1ecc3d681e4802b000404384cf00fd004e08c80118002000c01a800503aa2a7403b8043067200440cd8b23050201b4174803d008205240094011800200d4001800502ba3bb401480151e523af40858e308007000401a800300222a7403b820d0512) (ReplayFast.packedGroup 0 0x40018f29001202cc00180070022001400e809d0016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37924 : (runProg 6 (evenMask 217) (s37924,get4 s37924 0) p37924).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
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
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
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
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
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
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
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
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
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
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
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
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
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
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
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
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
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
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5950 := (m.poolC false [60] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6259 := (m.poolC false [10, 34] [63] 0 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 53] [63] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 60] [63] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [15] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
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
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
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
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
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
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h9 h13 h21 h50 h51 h55 h57 h66 h67 h74 h77 h83 h85 h116 h119
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u13 := posOk (f:=f) (i:=13) ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mpr h13)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := posOk (f:=f) (i:=83) ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mpr h83)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u21 (R u13 (R u1 Z211 1) 13) 21)
  have u10 := (R u74 Z459 74)
  have u19 := (R u83 Z936 83)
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
  have u52 := (R u55 (R u51 (R u49 Z2576 49) 51) 55)
  have u59 := (R u55 (R u51 (R u49 Z2586 49) 51) 55)
  have u35 := (R u55 (R u51 (R u49 Z2587 49) 51) 55)
  have u81 := (R u113 (R u83 (R u65 Z872 65) 83) 113)
  have good : Claims4 f s37924 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3672,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1142 u85 85),Z5290,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z1948,Z6502,Z1948,Z1948⟩,⟨(R (R Z2757 u50 50) u53 53),Z7312,(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨(R Z296 u66 66),Z4156,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R u74 Z1350 74),Z5559,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z6684 u59 59),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z2993,(R (R (R Z7533 u35 35) u52 52) u116 116),Z2993,Z2993⟩⟩,⟨⟨Z512,Z4930,Z512,Z512⟩,⟨(R u32 Z1532 32),Z5795,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2254 48),Z6858,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3207,Z7747,Z3207,Z3207⟩⟩,⟨⟨Z749,Z5147,Z749,Z749⟩,⟨Z1712,Z6058,Z1712,Z1712⟩,⟨(R u48 Z2408 48),(R Z7014 u59 59),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3445⟩⟩,⟨⟨⟨Z146,Z3756,Z146,Z146⟩,⟨(R u32 Z1209 32),Z5414,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1969,Z6542,Z1969,Z1969⟩,⟨Z2783,(R Z7353 u35 35),Z2783,Z2783⟩⟩,⟨⟨Z336,Z4620,Z336,Z336⟩,⟨Z1402,Z5583,Z1402,Z1402⟩,⟨Z2144,Z6734,Z2144,Z2144⟩,⟨(R Z3047 u115 115),(R (R Z7554 u52 52) u116 116),(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨Z544,Z5006,Z544,Z544⟩,⟨(R u32 Z1574 32),Z5833,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u13 Z2302 13),Z6887,(R u13 Z2302 13),(R u13 Z2302 13)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7771 u35 35),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z894,Z5195,Z894,Z894⟩,⟨(R Z1763 u66 66),Z6100,(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨(R u48 Z2461 48),(R Z7059 u35 35),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3496⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3832,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨(R u96 Z1247 96),Z5473,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2018,(R Z6582 u35 35),Z2018,Z2018⟩,⟨(R (R Z2888 u116 116) u119 119),(R Z7375 u59 59),(R (R Z2888 u116 116) u119 119),(R (R Z2888 u116 116) u119 119)⟩⟩,⟨⟨Z377,Z4773,Z377,Z377⟩,⟨(R u96 Z1444 96),Z5679,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2179,Z6778,Z2179,Z2179⟩,⟨(R (R Z3127 u53 53) u57 57),(R Z7702 u35 35),(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩,⟨⟨(R u74 Z593 74),Z5064,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u96 Z1607 96),Z5866,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2342,Z6949,Z2342,Z2342⟩,⟨Z3327,(R (R Z7796 u35 35) u59 59),Z3327,Z3327⟩⟩,⟨⟨(R (R u83 (R Z984 u81 81) 83) u115 115),Z5224,(R (R u83 (R Z984 u81 81) 83) u115 115),(R (R u83 (R Z984 u81 81) 83) u115 115)⟩,⟨(R Z1865 u116 116),(R Z6162 u59 59),(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u112 Z2479 112),Z7121,(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3557⟩⟩,⟨⟨⟨(R Z268 u5 5),Z3872,(R Z268 u5 5),(R Z268 u5 5)⟩,⟨Z1307,Z5507,Z1307,Z1307⟩,⟨(R u48 Z2048 48),(R (R Z6632 u52 52) u116 116),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2959,Z7512,Z2959,Z2959⟩⟩,⟨⟨(R u65 Z452 65),Z4903,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u21 (R u13 Z1486 13) 21),Z5731,(R u21 (R u13 Z1486 13) 21),(R u21 (R u13 Z1486 13) 21)⟩,⟨Z2231,Z6836,Z2231,Z2231⟩,⟨Z3154,(R (R Z7722 u52 52) u116 116),Z3154,Z3154⟩⟩,⟨⟨(R u13 Z680 13),Z5104,(R u13 Z680 13),(R u13 Z680 13)⟩,⟨(R u96 Z1647 96),Z5974,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2364 48),(R Z6992 u35 35),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3392,(R (R Z7820 u52 52) u116 116),Z3392,Z3392⟩⟩,⟨⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),Z5264,(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53)⟩,⟨Z1912,(R Z6366 u35 35),Z1912,Z1912⟩,⟨(R u113 Z2554 113),(R (R Z7146 u52 52) u116 116),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3684,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1146 u85 85),Z5303,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨Z1954,(R (R Z6510 u52 52) u116 116),Z1954,Z1954⟩,⟨Z2769,Z7317,Z2769,Z2769⟩⟩,⟨⟨Z308,Z4216,Z308,Z308⟩,⟨Z1360,Z5564,Z1360,Z1360⟩,⟨Z2116,Z6708,Z2116,Z2116⟩,⟨Z2997,(R Z7538 u35 35),Z2997,Z2997⟩⟩,⟨⟨Z522,Z4934,Z522,Z522⟩,⟨(R u96 Z1546 96),Z5807,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2261 48),(R (R Z6863 u52 52) u116 116),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R Z3234 u59 59),(R Z7752 u59 59),(R Z3234 u59 59),(R Z3234 u59 59)⟩⟩,⟨⟨(R Z774 u77 77),Z5163,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨(R (R Z1733 u33 33) u50 50),(R Z6066 u35 35),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2429 112),(R Z7020 u59 59),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3452⟩⟩,⟨⟨⟨Z156,Z3761,Z156,Z156⟩,⟨(R u32 Z1218 32),Z5427,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z1974,Z6550,Z1974,Z1974⟩,⟨(R u55 (R u51 Z2792 51) 55),(R Z7360 u59 59),(R u55 (R u51 Z2792 51) 55),(R u55 (R u51 Z2792 51) 55)⟩⟩,⟨⟨(R Z347 u67 67),Z4692,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨Z1409,Z5597,Z1409,Z1409⟩,⟨(R Z2162 u10 10),Z6741,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨(R Z3075 u59 59),(R Z7566 u59 59),(R Z3075 u59 59),(R Z3075 u59 59)⟩⟩,⟨⟨Z551,Z5031,Z551,Z551⟩,⟨(R u32 Z1579 32),Z5846,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u13 Z2310 13),(R (R Z6895 u52 52) u116 116),(R u13 Z2310 13),(R u13 Z2310 13)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R (R Z7776 u35 35) u52 52) u116 116),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z5199,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨(R (R Z1815 u67 67) u115 115),Z6130,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u48 Z2466 48),Z7085,(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3515⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3854,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5484,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R Z2026 u119 119),(R (R Z6594 u35 35) u59 59),(R Z2026 u119 119),(R Z2026 u119 119)⟩,⟨(R u113 Z2924 113),Z7380,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z389,Z4779,Z389,Z389⟩,⟨(R u96 Z1451 96),Z5701,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2189,Z6798,Z2189,Z2189⟩,⟨Z3133,(R (R Z7706 u52 52) u116 116),Z3133,Z3133⟩⟩,⟨⟨(R u74 Z606 74),Z5068,(R u74 Z606 74),(R u74 Z606 74)⟩,⟨(R u32 Z1628 32),Z5871,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R Z2346 u77 77),(R (R Z6953 u52 52) u116 116),(R Z2346 u77 77),(R Z2346 u77 77)⟩,⟨Z3335,(R Z7801 u59 59),Z3335,Z3335⟩⟩,⟨⟨Z989,Z5236,Z989,Z989⟩,⟨Z1873,Z6254,Z1873,Z1873⟩,⟨(R u112 Z2483 112),Z7127,(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3564⟩⟩,⟨⟨⟨Z275,Z3876,Z275,Z275⟩,⟨(R Z1328 u10 10),Z5518,(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨(R u112 Z2064 112),(R Z6646 u59 59),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R Z7516 u52 52) u116 116),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨(R u74 Z491 74),Z4910,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R Z1514 u85 85),Z5745,(R Z1514 u85 85),(R Z1514 u85 85)⟩,⟨Z2235,Z6840,Z2235,Z2235⟩,⟨Z3158,(R Z7733 u35 35),Z3158,Z3158⟩⟩,⟨⟨(R u74 Z716 74),Z5122,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R u96 Z1651 96),Z6002,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2378 112),(R Z6999 u59 59),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3397,(R (R Z7834 u52 52) u116 116),Z3397,Z3397⟩⟩,⟨⟨(R u21 Z1101 21),Z5268,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z1922,Z6376,Z1922,Z1922⟩,⟨(R u113 Z2558 113),(R Z7156 u59 59),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3703,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u55 (R u21 Z1163 21) 55),Z5307,(R u55 (R u21 Z1163 21) 55),(R u55 (R u21 Z1163 21) 55)⟩,⟨Z1958,(R Z6526 u59 59),Z1958,Z1958⟩,⟨Z2775,(R Z7344 u35 35),Z2775,Z2775⟩⟩,⟨⟨(R Z321 u5 5),Z4236,(R Z321 u5 5),(R Z321 u5 5)⟩,⟨(R (R Z1385 u19 19) u59 59),Z5571,(R (R Z1385 u19 19) u59 59),(R (R Z1385 u19 19) u59 59)⟩,⟨Z2128,Z6720,Z2128,Z2128⟩,⟨Z3029,Z7543,Z3029,Z3029⟩⟩,⟨⟨Z532,Z4957,Z532,Z532⟩,⟨(R u96 Z1556 96),Z5811,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2275 112),(R (R Z6869 u52 52) u116 116),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3256,(R (R (R Z7757 u52 52) u59 59) u116 116),Z3256,Z3256⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5178,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1749,(R (R Z6078 u52 52) u116 116),Z1749,Z1749⟩,⟨(R u112 Z2433 112),(R (R Z7026 u52 52) u116 116),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3458⟩⟩,⟨⟨⟨Z163,Z3810,Z163,Z163⟩,⟨(R u96 Z1232 96),Z5440,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u55 Z1993 55),(R Z6564 u59 59),(R u55 Z1993 55),(R u55 Z1993 55)⟩,⟨(R u55 Z2796 55),(R (R (R Z7364 u35 35) u52 52) u116 116),(R u55 Z2796 55),(R u55 Z2796 55)⟩⟩,⟨⟨(R Z352 u67 67),Z4736,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u32 Z1420 32),Z5643,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2168,Z6768,Z2168,Z2168⟩,⟨Z3101,(R (R Z7691 u52 52) u116 116),Z3101,Z3101⟩⟩,⟨⟨(R Z560 u67 67),Z5056,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u96 Z1599 96),Z5854,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u13 Z2315 13),Z6921,(R u13 Z2315 13),(R u13 Z2315 13)⟩,⟨Z3319,(R Z7781 u35 35),Z3319,Z3319⟩⟩,⟨⟨Z922,Z5211,Z922,Z922⟩,⟨(R Z1844 u52 52),Z6140,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u48 Z2471 48),(R (R Z7089 u52 52) u116 116),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3522⟩⟩,⟨⟨⟨Z258,Z3862,Z258,Z258⟩,⟨Z1284,Z5492,Z1284,Z1284⟩,⟨(R u48 Z2032 48),Z6604,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u113 Z2933 113),(R (R Z7385 u52 52) u116 116),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z403,Z4843,Z403,Z403⟩,⟨(R u96 Z1458 96),Z5712,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2217,(R Z6804 u59 59),Z2217,Z2217⟩,⟨Z3141,Z7711,Z3141,Z3141⟩⟩,⟨⟨(R u13 Z628 13),Z5072,(R u13 Z628 13),(R u13 Z628 13)⟩,⟨(R u32 Z1635 32),Z5934,(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨(R u48 Z2350 48),Z6982,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3351,(R (R (R Z7806 u52 52) u59 59) u116 116),Z3351,Z3351⟩⟩,⟨⟨(R u83 Z1016 83),Z5253,(R u83 Z1016 83),(R u83 Z1016 83)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R Z6272 u52 52) u116 116),(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2507 113),(R (R Z7131 u52 52) u116 116),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3579⟩⟩,⟨⟨⟨Z282,Z3880,Z282,Z282⟩,⟨Z1337,Z5534,Z1337,Z1337⟩,⟨(R u112 Z2071 112),(R (R Z6654 u52 52) u116 116),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2984,(R Z7522 u35 35),Z2984,Z2984⟩⟩,⟨⟨(R u74 Z498 74),Z4922,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R (R Z1518 u77 77) u85 85),Z5749,(R (R Z1518 u77 77) u85 85),(R (R Z1518 u77 77) u85 85)⟩,⟨Z2239,Z6847,Z2239,Z2239⟩,⟨Z3180,(R Z7738 u35 35),Z3180,Z3180⟩⟩,⟨⟨(R u13 Z736 13),Z5137,(R u13 Z736 13),(R u13 Z736 13)⟩,⟨(R u96 Z1655 96),Z6020,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2388 112),(R (R (R Z7003 u35 35) u52 52) u116 116),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3427,(R (R Z7841 u52 52) u116 116),Z3427,Z3427⟩⟩,⟨⟨Z1121,Z5274,Z1121,Z1121⟩,⟨Z1927,Z6390,Z1927,Z1927⟩,⟨(R u113 Z2724 113),(R (R (R Z7161 u52 52) u59 59) u116 116),(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3710,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R Z1198 u85 85) u119 119),Z5362,(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨Z1963,(R Z6534 u35 35),Z1963,Z1963⟩,⟨Z2779,Z7348,Z2779,Z2779⟩⟩,⟨⟨Z329,Z4568,Z329,Z329⟩,⟨(R u83 Z1395 83),Z5579,(R u83 Z1395 83),(R u83 Z1395 83)⟩,⟨Z2134,(R (R Z6725 u52 52) u116 116),Z2134,Z2134⟩,⟨Z3037,Z7547,Z3037,Z3037⟩⟩,⟨⟨(R Z538 u9 9),Z5001,(R Z538 u9 9),(R Z538 u9 9)⟩,⟨(R u96 Z1560 96),Z5816,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2285 112),Z6875,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R Z3262 u119 119),(R Z7766 u59 59),(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5186,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1759,Z6090,Z1759,Z1759⟩,⟨(R u112 Z2437 112),(R Z7036 u59 59),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3488⟩⟩,⟨⟨⟨Z186,Z3827,Z186,Z186⟩,⟨(R u96 Z1241 96),Z5455,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2007,(R Z6570 u35 35),Z2007,Z2007⟩,⟨(R u55 (R u51 Z2806 51) 55),Z7370,(R u55 (R u51 Z2806 51) 55),(R u55 (R u51 Z2806 51) 55)⟩⟩,⟨⟨Z357,Z4757,Z357,Z357⟩,⟨(R u32 Z1430 32),Z5652,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u74 Z2172 74),Z6772,(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨Z3108,(R Z7697 u35 35),Z3108,Z3108⟩⟩,⟨⟨Z565,Z5060,Z565,Z565⟩,⟨(R u96 Z1603 96),Z5862,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2332,(R (R Z6926 u52 52) u116 116),Z2332,Z2332⟩,⟨Z3323,(R (R (R Z7786 u35 35) u52 52) u116 116),Z3323,Z3323⟩⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z5217,(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨Z1851,(R (R Z6148 u52 52) u116 116),Z1851,Z1851⟩,⟨(R u112 Z2475 112),Z7094,(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3530⟩⟩,⟨⟨⟨Z263,Z3868,Z263,Z263⟩,⟨(R Z1302 u81 81),Z5502,(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨(R u48 Z2041 48),Z6618,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u113 Z2939 113),Z7391,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u74 (R u65 Z440 65) 74),Z4879,(R u74 (R u65 Z440 65) 74),(R u74 (R u65 Z440 65) 74)⟩,⟨(R u21 (R u13 Z1480 13) 21),Z5724,(R u21 (R u13 Z1480 13) 21),(R u21 (R u13 Z1480 13) 21)⟩,⟨Z2227,Z6831,Z2227,Z2227⟩,⟨Z3150,Z7717,Z3150,Z3150⟩⟩,⟨⟨(R u13 (R (R Z643 u5 5) u9 9) 13),Z5093,(R u13 (R (R Z643 u5 5) u9 9) 13),(R u13 (R (R Z643 u5 5) u9 9) 13)⟩,⟨(R u96 Z1643 96),Z5951,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2360 48),(R (R Z6986 u52 52) u116 116),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3378,(R Z7815 u59 59),Z3378,Z3378⟩⟩,⟨⟨(R u83 Z1023 83),Z5260,(R u83 Z1023 83),(R u83 Z1023 83)⟩,⟨Z1905,Z6358,Z1905,Z1905⟩,⟨(R u113 Z2516 113),(R (R (R Z7139 u35 35) u52 52) u116 116),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3616⟩⟩,⟨⟨⟨Z289,Z4056,Z289,Z289⟩,⟨Z1342,Z5540,Z1342,Z1342⟩,⟨Z2084,(R (R (R Z6668 u52 52) u59 59) u116 116),Z2084,Z2084⟩,⟨Z2988,(R Z7529 u59 59),Z2988,Z2988⟩⟩,⟨⟨(R u74 (R Z507 u66 66) 74),Z4926,(R u74 (R Z507 u66 66) 74),(R u74 (R Z507 u66 66) 74)⟩,⟨(R u32 Z1522 32),Z5785,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2243 48),(R Z6851 u35 35),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3189,(R (R Z7742 u52 52) u116 116),Z3189,Z3189⟩⟩,⟨⟨(R u13 Z740 13),Z5143,(R u13 Z740 13),(R u13 Z740 13)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6032,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2403 48),(R Z7008 u35 35),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3436⟩,⟨⟨Z1138,Z5283,Z1138,Z1138⟩,⟨Z1934,Z6400,Z1934,Z1934⟩,⟨Z2749,(R Z7172 u59 59),Z2749,Z2749⟩,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33),Z3675,(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33),(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33)⟩,⟨(R Z1143 u85 85),Z5291,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨Z1950,Z6504,Z1950,Z1950⟩,⟨(R (R Z2759 u50 50) u53 53),Z7313,(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨(R Z298 u66 66),Z4164,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨Z1351,Z5561,Z1351,Z1351⟩,⟨Z2110,Z6688,Z2110,Z2110⟩,⟨Z2994,(R Z7534 u35 35),Z2994,Z2994⟩⟩,⟨⟨Z517,Z4931,Z517,Z517⟩,⟨(R u32 Z1533 32),Z5797,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2255 48),Z6860,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3208,(R (R Z7748 u52 52) u116 116),Z3208,Z3208⟩⟩,⟨⟨(R Z771 u77 77),Z5152,(R Z771 u77 77),(R Z771 u77 77)⟩,⟨Z1723,Z6060,Z1723,Z1723⟩,⟨(R u48 Z2410 48),Z7015,(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3446⟩⟩,⟨⟨⟨Z152,Z3758,Z152,Z152⟩,⟨(R u32 Z1212 32),Z5417,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z1970,Z6544,Z1970,Z1970⟩,⟨Z2784,Z7354,Z2784,Z2784⟩⟩,⟨⟨Z340,Z4652,Z340,Z340⟩,⟨(R u83 Z1403 83),Z5584,(R u83 Z1403 83),(R u83 Z1403 83)⟩,⟨(R Z2158 u10 10),Z6737,(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨(R Z3049 u115 115),(R (R (R Z7555 u52 52) u59 59) u116 116),(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨Z545,Z5007,Z545,Z545⟩,⟨(R u32 Z1575 32),Z5834,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u13 Z2304 13),Z6891,(R u13 Z2304 13),(R u13 Z2304 13)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7773 u35 35),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z897,Z5196,Z897,Z897⟩,⟨Z1796,Z6108,Z1796,Z1796⟩,⟨(R u48 Z2462 48),(R (R Z7062 u52 52) u116 116),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3509⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z3842,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨Z1254,Z5476,Z1254,Z1254⟩,⟨Z2021,(R Z6583 u35 35),Z2021,Z2021⟩,⟨(R (R Z2891 u116 116) u119 119),Z7376,(R (R Z2891 u116 116) u119 119),(R (R Z2891 u116 116) u119 119)⟩⟩,⟨⟨Z378,Z4774,Z378,Z378⟩,⟨(R u96 Z1445 96),Z5686,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u74 Z2180 74),Z6795,(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨(R (R Z3130 u53 53) u57 57),(R (R Z7703 u35 35) u59 59),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨(R u74 Z594 74),Z5065,(R u74 Z594 74),(R u74 Z594 74)⟩,⟨(R u96 Z1608 96),Z5868,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R Z2343 u77 77),(R Z6950 u35 35),(R Z2343 u77 77),(R Z2343 u77 77)⟩,⟨Z3328,(R (R Z7797 u52 52) u116 116),Z3328,Z3328⟩⟩,⟨⟨(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115),Z5225,(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115)⟩,⟨(R Z1869 u116 116),(R Z6164 u59 59),(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u112 Z2480 112),(R (R Z7122 u52 52) u116 116),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3559⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3873,(R Z269 u5 5),(R Z269 u5 5)⟩,⟨Z1311,Z5508,Z1311,Z1311⟩,⟨(R u48 Z2050 48),Z6634,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2962,(R Z7513 u35 35),Z2962,Z2962⟩⟩,⟨⟨(R u74 Z486 74),Z4904,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨Z1499,Z5733,Z1499,Z1499⟩,⟨Z2232,(R Z6837 u59 59),Z2232,Z2232⟩,⟨Z3155,Z7724,Z3155,Z3155⟩⟩,⟨⟨(R Z697 u10 10),Z5110,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u96 Z1648 96),Z5990,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2375 112),Z6993,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3393,(R (R (R Z7821 u52 52) u59 59) u116 116),Z3393,Z3393⟩⟩,⟨⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),Z5265,(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53)⟩,⟨Z1918,Z6370,Z1918,Z1918⟩,⟨(R u113 Z2555 113),(R Z7150 u59 59),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81),Z3697,(R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81),(R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81)⟩,⟨Z1147,Z5304,Z1147,Z1147⟩,⟨Z1955,(R (R Z6512 u52 52) u116 116),Z1955,Z1955⟩,⟨Z2770,(R Z7318 u59 59),Z2770,Z2770⟩⟩,⟨⟨Z309,Z4220,Z309,Z309⟩,⟨Z1363,Z5568,Z1363,Z1363⟩,⟨Z2121,(R Z6712 u59 59),Z2121,Z2121⟩,⟨Z2998,Z7539,Z2998,Z2998⟩⟩,⟨⟨Z529,Z4935,Z529,Z529⟩,⟨(R u96 Z1547 96),Z5808,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2269 112),Z6864,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3249,Z7753,Z3249,Z3249⟩⟩,⟨⟨Z775,Z5164,Z775,Z775⟩,⟨(R (R Z1735 u33 33) u50 50),Z6070,(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R u112 Z2430 112),(R (R Z7022 u52 52) u116 116),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3454⟩⟩,⟨⟨⟨Z158,Z3762,Z158,Z158⟩,⟨(R u32 Z1219 32),Z5429,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z1976,Z6552,Z1976,Z1976⟩,⟨(R u55 (R u51 Z2793 51) 55),Z7361,(R u55 (R u51 Z2793 51) 55),(R u55 (R u51 Z2793 51) 55)⟩⟩,⟨⟨(R Z348 u67 67),Z4720,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨Z1413,Z5603,Z1413,Z1413⟩,⟨Z2164,(R (R Z6742 u52 52) u116 116),Z2164,Z2164⟩,⟨(R (R Z3077 u52 52) u59 59),(R Z7688 u35 35),(R (R Z3077 u52 52) u59 59),(R (R Z3077 u52 52) u59 59)⟩⟩,⟨⟨Z554,Z5048,Z554,Z554⟩,⟨(R u32 Z1580 32),Z5848,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2312,Z6896,Z2312,Z2312⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7777 u35 35),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z5201,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨(R (R Z1817 u67 67) u115 115),Z6132,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u48 Z2467 48),(R Z7086 u35 35),(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3859,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5487,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R Z2027 u119 119),(R Z6598 u35 35),(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨(R u113 Z2927 113),(R Z7381 u59 59),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z391,Z4802,Z391,Z391⟩,⟨(R u96 Z1452 96),Z5704,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2193,Z6799,Z2193,Z2193⟩,⟨Z3134,Z7707,Z3134,Z3134⟩⟩,⟨⟨Z616,Z5069,Z616,Z616⟩,⟨(R u32 Z1629 32),Z5872,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R Z2347 u77 77),Z6954,(R Z2347 u77 77),(R Z2347 u77 77)⟩,⟨Z3337,Z7802,Z3337,Z3337⟩⟩,⟨⟨(R Z1010 u19 19),Z5237,(R Z1010 u19 19),(R Z1010 u19 19)⟩,⟨(R (R Z1892 u33 33) u53 53),(R Z6259 u35 35),(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R u112 Z2484 112),(R Z7128 u35 35),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3566⟩⟩,⟨⟨⟨Z276,Z3877,Z276,Z276⟩,⟨(R Z1330 u10 10),Z5519,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u112 Z2065 112),(R Z6648 u59 59),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2978,Z7517,Z2978,Z2978⟩⟩,⟨⟨(R u74 Z492 74),Z4915,(R u74 Z492 74),(R u74 Z492 74)⟩,⟨(R Z1515 u77 77),Z5746,(R Z1515 u77 77),(R Z1515 u77 77)⟩,⟨Z2236,Z6841,Z2236,Z2236⟩,⟨Z3163,(R Z7734 u35 35),Z3163,Z3163⟩⟩,⟨⟨(R Z721 u77 77),Z5127,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨(R u96 Z1652 96),(R (R Z6006 u52 52) u116 116),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2385 112),Z7000,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3399,(R (R (R Z7835 u52 52) u59 59) u116 116),Z3399,Z3399⟩⟩,⟨⟨(R u21 Z1102 21),Z5270,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨Z1923,(R (R Z6378 u52 52) u116 116),Z1923,Z1923⟩,⟨(R Z2574 u116 116),Z7157,(R Z2574 u116 116),(R Z2574 u116 116)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3704,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u55 (R u21 Z1164 21) 55),Z5308,(R u55 (R u21 Z1164 21) 55),(R u55 (R u21 Z1164 21) 55)⟩,⟨Z1959,(R Z6528 u59 59),Z1959,Z1959⟩,⟨Z2776,Z7345,Z2776,Z2776⟩⟩,⟨⟨(R Z322 u5 5),Z4248,(R Z322 u5 5),(R Z322 u5 5)⟩,⟨(R u83 Z1388 83),Z5575,(R u83 Z1388 83),(R u83 Z1388 83)⟩,⟨Z2130,Z6721,Z2130,Z2130⟩,⟨Z3031,(R Z7544 u59 59),Z3031,Z3031⟩⟩,⟨⟨(R Z533 u9 9),Z4965,(R Z533 u9 9),(R Z533 u9 9)⟩,⟨(R u96 Z1557 96),Z5812,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2279 112),(R (R Z6871 u52 52) u116 116),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R Z3258 u119 119),(R (R Z7758 u52 52) u116 116),(R Z3258 u119 119),(R Z3258 u119 119)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5183,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1750,(R (R Z6080 u52 52) u116 116),Z1750,Z1750⟩,⟨(R u112 Z2434 112),Z7028,(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3460⟩⟩,⟨⟨⟨Z164,Z3813,Z164,Z164⟩,⟨(R u96 Z1235 96),Z5441,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u55 Z1997 55),Z6566,(R u55 Z1997 55),(R u55 Z1997 55)⟩,⟨(R u55 Z2797 55),(R Z7365 u35 35),(R u55 Z2797 55),(R u55 Z2797 55)⟩⟩,⟨⟨Z353,Z4739,Z353,Z353⟩,⟨(R u32 Z1424 32),Z5645,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u74 Z2169 74),Z6769,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨(R Z3103 u116 116),Z7692,(R Z3103 u116 116),(R Z3103 u116 116)⟩⟩,⟨⟨(R Z562 u67 67),Z5057,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u96 Z1600 96),Z5857,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2326,(R Z6923 u35 35),Z2326,Z2326⟩,⟨Z3320,(R (R (R Z7782 u35 35) u52 52) u116 116),Z3320,Z3320⟩⟩,⟨⟨Z924,Z5212,Z924,Z924⟩,⟨Z1845,Z6142,Z1845,Z1845⟩,⟨(R u112 Z2472 112),Z7090,(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3524⟩⟩,⟨⟨⟨Z260,Z3863,Z260,Z260⟩,⟨Z1292,Z5493,Z1292,Z1292⟩,⟨(R u48 Z2035 48),(R (R Z6606 u52 52) u116 116),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u113 Z2934 113),(R (R (R Z7386 u52 52) u59 59) u116 116),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z404,Z4848,Z404,Z404⟩,⟨Z1466,Z5720,Z1466,Z1466⟩,⟨Z2219,Z6805,Z2219,Z2219⟩,⟨Z3145,(R (R Z7712 u52 52) u116 116),Z3145,Z3145⟩⟩,⟨⟨(R u13 Z634 13),Z5077,(R u13 Z634 13),(R u13 Z634 13)⟩,⟨(R u32 Z1636 32),Z5942,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2351 48),(R Z6983 u35 35),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3352,(R (R Z7807 u52 52) u116 116),Z3352,Z3352⟩⟩,⟨⟨(R u83 Z1017 83),Z5257,(R u83 Z1017 83),(R u83 Z1017 83)⟩,⟨Z1899,Z6276,Z1899,Z1899⟩,⟨(R u113 Z2508 113),(R Z7135 u59 59),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3613⟩⟩,⟨⟨⟨Z283,Z3881,Z283,Z283⟩,⟨(R u74 Z1339 74),Z5535,(R u74 Z1339 74),(R u74 Z1339 74)⟩,⟨(R u112 Z2073 112),(R (R Z6656 u52 52) u116 116),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2985,Z7523,Z2985,Z2985⟩⟩,⟨⟨(R u74 Z501 74),Z4923,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨Z1519,Z5752,Z1519,Z1519⟩,⟨Z2240,(R Z6848 u35 35),Z2240,Z2240⟩,⟨Z3181,(R (R Z7739 u35 35) u59 59),Z3181,Z3181⟩⟩,⟨⟨(R u13 Z737 13),Z5138,(R u13 Z737 13),(R u13 Z737 13)⟩,⟨(R u96 Z1656 96),(R Z6022 u59 59),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2389 112),(R Z7004 u35 35),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3432,(R (R (R Z7842 u52 52) u59 59) u116 116),Z3432,Z3432⟩⟩,⟨⟨Z1133,Z5275,Z1133,Z1133⟩,⟨Z1930,Z6392,Z1930,Z1930⟩,⟨(R (R Z2731 u85 85) u119 119),(R (R Z7162 u52 52) u116 116),(R (R Z2731 u85 85) u119 119),(R (R Z2731 u85 85) u119 119)⟩,Z3660⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z3712,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1201,Z5368,Z1201,Z1201⟩,⟨Z1966,(R Z6535 u35 35),Z1966,Z1966⟩,⟨Z2780,Z7350,Z2780,Z2780⟩⟩,⟨⟨Z330,Z4584,Z330,Z330⟩,⟨(R u83 Z1397 83),Z5580,(R u83 Z1397 83),(R u83 Z1397 83)⟩,⟨Z2135,Z6728,Z2135,Z2135⟩,⟨Z3041,(R Z7550 u59 59),Z3041,Z3041⟩⟩,⟨⟨Z539,Z5003,Z539,Z539⟩,⟨(R u96 Z1561 96),Z5830,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2286 112),(R Z6876 u59 59),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3264,(R Z7768 u59 59),Z3264,Z3264⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5189,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R Z1760 u66 66),Z6092,(R Z1760 u66 66),(R Z1760 u66 66)⟩,⟨(R u48 Z2456 48),Z7054,(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3491⟩⟩,⟨⟨⟨Z187,Z3828,Z187,Z187⟩,⟨(R u96 Z1242 96),Z5459,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2010,(R Z6574 u35 35),Z2010,Z2010⟩,⟨(R u55 Z2807 55),(R (R Z7371 u52 52) u116 116),(R u55 Z2807 55),(R u55 Z2807 55)⟩⟩,⟨⟨Z359,Z4763,Z359,Z359⟩,⟨(R u32 Z1431 32),Z5658,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2176,(R (R Z6773 u52 52) u116 116),Z2176,Z2176⟩,⟨Z3109,(R Z7698 u35 35),Z3109,Z3109⟩⟩,⟨⟨(R Z588 u10 10),Z5061,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u96 Z1604 96),Z5863,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2333,(R Z6930 u59 59),Z2333,Z2333⟩,⟨Z3324,(R Z7788 u35 35),Z3324,Z3324⟩⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z5218,(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨Z1853,Z6150,Z1853,Z1853⟩,⟨(R u112 Z2476 112),Z7118,(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3531⟩⟩,⟨⟨⟨Z264,Z3869,Z264,Z264⟩,⟨(R Z1304 u81 81),Z5503,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R u48 Z2044 48),Z6620,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2942,(R Z7395 u59 59),Z2942,Z2942⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z4898,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u21 (R u13 Z1483 13) 21),Z5727,(R u21 (R u13 Z1483 13) 21),(R u21 (R u13 Z1483 13) 21)⟩,⟨Z2228,Z6832,Z2228,Z2228⟩,⟨Z3151,(R (R Z7718 u52 52) u116 116),Z3151,Z3151⟩⟩,⟨⟨(R u13 (R (R Z644 u5 5) u9 9) 13),Z5097,(R u13 (R (R Z644 u5 5) u9 9) 13),(R u13 (R (R Z644 u5 5) u9 9) 13)⟩,⟨(R u96 Z1644 96),Z5954,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2361 48),Z6987,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3384,Z7816,Z3384,Z3384⟩⟩,⟨⟨(R Z1041 u116 116),Z5261,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨Z1906,Z6360,Z1906,Z1906⟩,⟨(R u113 Z2518 113),(R Z7140 u35 35),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3617⟩⟩,⟨⟨⟨Z293,Z4124,Z293,Z293⟩,⟨(R u74 Z1343 74),Z5541,(R u74 Z1343 74),(R u74 Z1343 74)⟩,⟨(R (R Z2105 u9 9) u33 33),(R (R Z6670 u52 52) u116 116),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z2989,Z7530,Z2989,Z2989⟩⟩,⟨⟨(R u74 (R Z509 u66 66) 74),Z4927,(R u74 (R Z509 u66 66) 74),(R u74 (R Z509 u66 66) 74)⟩,⟨(R u32 Z1523 32),Z5788,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2248 48),(R Z6853 u35 35),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3190,Z7743,Z3190,Z3190⟩⟩,⟨⟨Z741,Z5144,Z741,Z741⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6040,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2404 48),Z7009,(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3437⟩,⟨⟨Z1139,Z5284,Z1139,Z1139⟩,⟨Z1937,Z6494,Z1937,Z1937⟩,⟨Z2750,Z7309,Z2750,Z2750⟩,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z3677,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1144 u85 85),Z5293,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨Z1951,Z6506,Z1951,Z1951⟩,⟨Z2763,(R (R Z7314 u52 52) u116 116),Z2763,Z2763⟩⟩,⟨⟨(R Z299 u66 66),Z4172,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u74 Z1353 74),Z5562,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2112,(R Z6702 u59 59),Z2112,Z2112⟩,⟨Z2995,(R Z7536 u35 35),Z2995,Z2995⟩⟩,⟨⟨Z518,Z4932,Z518,Z518⟩,⟨(R u32 Z1534 32),Z5798,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2259 48),(R Z6861 u59 59),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3210,Z7749,Z3210,Z3210⟩⟩,⟨⟨(R Z772 u77 77),Z5160,(R Z772 u77 77),(R Z772 u77 77)⟩,⟨Z1725,Z6062,Z1725,Z1725⟩,⟨(R u48 Z2411 48),(R (R Z7016 u52 52) u116 116),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3447⟩⟩,⟨⟨⟨Z153,Z3759,Z153,Z153⟩,⟨(R u32 Z1215 32),Z5422,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1971,(R (R Z6546 u52 52) u116 116),Z1971,Z1971⟩,⟨Z2785,Z7355,Z2785,Z2785⟩⟩,⟨⟨Z341,Z4668,Z341,Z341⟩,⟨(R u83 Z1404 83),Z5585,(R u83 Z1404 83),(R u83 Z1404 83)⟩,⟨(R Z2159 u10 10),Z6738,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨(R Z3050 u115 115),(R (R Z7556 u52 52) u116 116),(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨Z548,Z5008,Z548,Z548⟩,⟨(R u32 Z1576 32),Z5836,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u13 Z2305 13),(R Z6892 u35 35),(R u13 Z2305 13),(R u13 Z2305 13)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R Z7774 u35 35) u59 59),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R Z904 u17 17),Z5197,(R Z904 u17 17),(R Z904 u17 17)⟩,⟨(R Z1812 u115 115),Z6114,(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u48 Z2463 48),Z7067,(R u48 Z2463 48),(R u48 Z2463 48)⟩,Z3510⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3847,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨Z1255,Z5477,Z1255,Z1255⟩,⟨(R Z2024 u119 119),(R Z6584 u35 35),(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨(R Z2892 u116 116),(R (R Z7377 u52 52) u116 116),(R Z2892 u116 116),(R Z2892 u116 116)⟩⟩,⟨⟨Z379,Z4775,Z379,Z379⟩,⟨(R u96 Z1446 96),Z5692,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u74 Z2182 74),Z6796,(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨(R (R Z3131 u53 53) u57 57),(R Z7704 u35 35),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨(R u74 Z595 74),Z5066,(R u74 Z595 74),(R u74 Z595 74)⟩,⟨Z1624,Z5869,Z1624,Z1624⟩,⟨(R Z2344 u77 77),Z6951,(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨Z3331,Z7798,Z3331,Z3331⟩⟩,⟨⟨(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115),Z5227,(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115)⟩,⟨(R Z1870 u116 116),Z6166,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u112 Z2481 112),Z7125,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3560⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3874,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨Z1312,Z5514,Z1312,Z1312⟩,⟨(R u112 Z2058 112),Z6636,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2965,Z7514,Z2965,Z2965⟩⟩,⟨⟨(R u74 Z488 74),Z4906,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨Z1505,Z5743,Z1505,Z1505⟩,⟨Z2233,Z6838,Z2233,Z2233⟩,⟨Z3156,(R Z7725 u59 59),Z3156,Z3156⟩⟩,⟨⟨(R u74 Z714 74),Z5111,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u96 Z1649 96),(R Z5994 u35 35),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2376 112),Z6994,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3394,(R Z7825 u59 59),Z3394,Z3394⟩⟩,⟨⟨(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),Z5266,(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53)⟩,⟨Z1919,Z6372,Z1919,Z1919⟩,⟨(R u113 Z2556 113),(R (R Z7152 u52 52) u116 116),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3699,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1148,Z5305,Z1148,Z1148⟩,⟨Z1956,Z6516,Z1956,Z1956⟩,⟨Z2771,Z7319,Z2771,Z2771⟩⟩,⟨⟨Z310,Z4228,Z310,Z310⟩,⟨(R Z1381 u19 19),Z5569,(R Z1381 u19 19),(R Z1381 u19 19)⟩,⟨Z2122,Z6713,Z2122,Z2122⟩,⟨Z3026,(R (R Z7540 u52 52) u116 116),Z3026,Z3026⟩⟩,⟨⟨Z530,Z4936,Z530,Z530⟩,⟨(R u96 Z1548 96),Z5809,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2273 112),Z6866,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3250,(R (R Z7754 u52 52) u116 116),Z3250,Z3250⟩⟩,⟨⟨Z777,Z5167,Z777,Z777⟩,⟨(R (R Z1736 u33 33) u50 50),Z6074,(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R u112 Z2431 112),(R (R Z7024 u52 52) u116 116),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3455⟩⟩,⟨⟨⟨Z159,Z3763,Z159,Z159⟩,⟨(R u32 Z1221 32),Z5430,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z1977,Z6558,Z1977,Z1977⟩,⟨(R u55 (R u51 Z2794 51) 55),(R Z7362 u35 35),(R u55 (R u51 Z2794 51) 55),(R u55 (R u51 Z2794 51) 55)⟩⟩,⟨⟨(R Z349 u67 67),Z4732,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u32 Z1414 32),Z5621,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u74 Z2166 74),Z6743,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨(R Z3078 u52 52),Z7689,(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨Z557,Z5050,Z557,Z557⟩,⟨(R u32 Z1581 32),Z5849,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u13 Z2313 13),(R Z6899 u59 59),(R u13 Z2313 13),(R u13 Z2313 13)⟩,⟨Z3317,(R Z7779 u35 35),Z3317,Z3317⟩⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z5203,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨Z1818,(R Z6134 u35 35),Z1818,Z1818⟩,⟨(R u48 Z2468 48),Z7087,(R u48 Z2468 48),(R u48 Z2468 48)⟩,Z3519⟩⟩,⟨⟨⟨(R (R Z244 u77 77) u85 85),Z3860,(R (R Z244 u77 77) u85 85),(R (R Z244 u77 77) u85 85)⟩,⟨Z1281,Z5489,Z1281,Z1281⟩,⟨(R Z2028 u119 119),(R Z6599 u35 35),(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨(R u113 Z2928 113),Z7382,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z392,Z4812,Z392,Z392⟩,⟨(R u96 Z1456 96),Z5706,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2202,Z6801,Z2202,Z2202⟩,⟨Z3135,Z7709,Z3135,Z3135⟩⟩,⟨⟨(R u13 Z621 13),Z5070,(R u13 Z621 13),(R u13 Z621 13)⟩,⟨(R u32 Z1632 32),Z5879,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨Z2348,(R Z6957 u59 59),Z2348,Z2348⟩,⟨Z3339,(R (R Z7803 u52 52) u116 116),Z3339,Z3339⟩⟩,⟨⟨(R (R Z1014 u19 19) u52 52),Z5242,(R (R Z1014 u19 19) u52 52),(R (R Z1014 u19 19) u52 52)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z6262,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u112 Z2485 112),Z7129,(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3572⟩⟩,⟨⟨⟨Z277,Z3878,Z277,Z277⟩,⟨(R Z1333 u10 10),Z5520,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R u112 Z2067 112),Z6650,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2979,(R Z7520 u59 59),Z2979,Z2979⟩⟩,⟨⟨(R u74 Z495 74),Z4916,(R u74 Z495 74),(R u74 Z495 74)⟩,⟨(R (R Z1516 u77 77) u85 85),Z5747,(R (R Z1516 u77 77) u85 85),(R (R Z1516 u77 77) u85 85)⟩,⟨Z2237,(R (R Z6842 u52 52) u116 116),Z2237,Z2237⟩,⟨Z3165,(R (R (R Z7735 u35 35) u52 52) u116 116),Z3165,Z3165⟩⟩,⟨⟨Z724,Z5132,Z724,Z724⟩,⟨(R u96 Z1653 96),(R (R Z6008 u52 52) u116 116),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2386 112),(R Z7001 u35 35),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3424,(R (R Z7836 u52 52) u116 116),Z3424,Z3424⟩⟩,⟨⟨(R u21 Z1105 21),Z5271,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨Z1924,(R (R Z6380 u52 52) u116 116),Z1924,Z1924⟩,⟨(R u113 Z2712 113),(R (R Z7158 u52 52) u116 116),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3653⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3706,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u83 Z1180 83),Z5309,(R u83 Z1180 83),(R u83 Z1180 83)⟩,⟨Z1960,Z6530,Z1960,Z1960⟩,⟨Z2777,Z7346,Z2777,Z2777⟩⟩,⟨⟨(R Z323 u5 5),Z4512,(R Z323 u5 5),(R Z323 u5 5)⟩,⟨Z1390,Z5577,Z1390,Z1390⟩,⟨Z2131,(R Z6722 u35 35),Z2131,Z2131⟩,⟨Z3032,Z7545,Z3032,Z3032⟩⟩,⟨⟨(R Z534 u9 9),Z4968,(R Z534 u9 9),(R Z534 u9 9)⟩,⟨(R u96 Z1558 96),Z5813,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2280 112),(R (R (R Z6872 u52 52) u59 59) u116 116),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R Z3259 u119 119),(R Z7761 u59 59),(R Z3259 u119 119),(R Z3259 u119 119)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5184,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1752,Z6082,Z1752,Z1752⟩,⟨(R u112 Z2435 112),(R Z7029 u59 59),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3462⟩⟩,⟨⟨⟨Z184,Z3816,Z184,Z184⟩,⟨(R u96 Z1236 96),Z5442,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R Z1999 u35 35),Z6568,(R Z1999 u35 35),(R Z1999 u35 35)⟩,⟨(R u55 (R u51 Z2804 51) 55),(R Z7367 u35 35),(R u55 (R u51 Z2804 51) 55),(R u55 (R u51 Z2804 51) 55)⟩⟩,⟨⟨Z354,Z4745,Z354,Z354⟩,⟨(R u32 Z1425 32),Z5648,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2170,(R Z6770 u35 35),Z2170,Z2170⟩,⟨(R Z3104 u116 116),(R Z7695 u59 59),(R Z3104 u116 116),(R Z3104 u116 116)⟩⟩,⟨⟨(R Z563 u67 67),Z5058,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u96 Z1601 96),Z5859,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2327,Z6924,Z2327,Z2327⟩,⟨Z3321,(R (R (R Z7784 u35 35) u52 52) u116 116),Z3321,Z3321⟩⟩,⟨⟨Z927,Z5213,Z927,Z927⟩,⟨Z1846,Z6144,Z1846,Z1846⟩,⟨(R u112 Z2473 112),Z7092,(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3525⟩⟩,⟨⟨⟨Z261,Z3864,Z261,Z261⟩,⟨Z1296,Z5499,Z1296,Z1296⟩,⟨(R u48 Z2038 48),(R (R Z6608 u52 52) u116 116),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u113 Z2936 113),(R (R Z7387 u52 52) u116 116),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z405,Z4854,Z405,Z405⟩,⟨(R u21 (R u13 Z1474 13) 21),Z5721,(R u21 (R u13 Z1474 13) 21),(R u21 (R u13 Z1474 13) 21)⟩,⟨Z2223,Z6829,Z2223,Z2223⟩,⟨Z3146,Z7713,Z3146,Z3146⟩⟩,⟨⟨(R u13 (R (R Z639 u5 5) u9 9) 13),Z5083,(R u13 (R (R Z639 u5 5) u9 9) 13),(R u13 (R (R Z639 u5 5) u9 9) 13)⟩,⟨(R u32 Z1638 32),(R Z5946 u59 59),(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2352 48),Z6984,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3372,Z7809,Z3372,Z3372⟩⟩,⟨⟨(R u83 Z1018 83),Z5258,(R u83 Z1018 83),(R u83 Z1018 83)⟩,⟨Z1900,Z6284,Z1900,Z1900⟩,⟨(R u113 Z2509 113),Z7136,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3614⟩⟩,⟨⟨⟨Z287,Z3885,Z287,Z287⟩,⟨Z1340,Z5537,Z1340,Z1340⟩,⟨(R u112 Z2074 112),(R (R Z6662 u52 52) u116 116),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2986,Z7524,Z2986,Z2986⟩⟩,⟨⟨(R u74 Z504 74),Z4924,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u32 Z1520 32),Z5760,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2241,(R Z6849 u35 35),Z2241,Z2241⟩,⟨Z3182,(R Z7740 u35 35),Z3182,Z3182⟩⟩,⟨⟨(R u13 Z738 13),Z5139,(R u13 Z738 13),(R u13 Z738 13)⟩,⟨(R u96 Z1657 96),Z6026,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2390 112),(R Z7006 u35 35),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3433,(R Z7848 u59 59),Z3433,Z3433⟩⟩,⟨⟨Z1134,Z5280,Z1134,Z1134⟩,⟨Z1931,(R Z6394 u59 59),Z1931,Z1931⟩,⟨Z2734,(R Z7170 u59 59),Z2734,Z2734⟩,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3715,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u32 Z1203 32),Z5389,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z1967,Z6538,Z1967,Z1967⟩,⟨Z2781,(R Z7351 u59 59),Z2781,Z2781⟩⟩,⟨⟨Z334,Z4600,Z334,Z334⟩,⟨(R u83 Z1400 83),Z5581,(R u83 Z1400 83),(R u83 Z1400 83)⟩,⟨Z2136,(R Z6729 u59 59),Z2136,Z2136⟩,⟨Z3044,Z7551,Z3044,Z3044⟩⟩,⟨⟨Z541,Z5004,Z541,Z541⟩,⟨Z1572,Z5831,Z1572,Z1572⟩,⟨(R u112 Z2287 112),Z6877,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7769 u35 35),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5192,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R Z1761 u66 66),(R Z6096 u59 59),(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨(R u48 Z2457 48),Z7057,(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3493⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3829,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R u96 Z1244 96),Z5462,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2014,(R (R (R Z6578 u35 35) u52 52) u116 116),Z2014,Z2014⟩,⟨(R Z2866 u52 52),Z7372,(R Z2866 u52 52),(R Z2866 u52 52)⟩⟩,⟨⟨Z360,Z4767,Z360,Z360⟩,⟨(R u32 Z1432 32),Z5662,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u74 Z2177 74),Z6776,(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨Z3115,(R (R (R Z7699 u35 35) u52 52) u116 116),Z3115,Z3115⟩⟩,⟨⟨Z590,Z5062,Z590,Z590⟩,⟨(R u96 Z1605 96),Z5864,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2335,Z6931,Z2335,Z2335⟩,⟨Z3325,(R Z7790 u35 35),Z3325,Z3325⟩⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z5220,(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨Z1857,Z6152,Z1857,Z1857⟩,⟨(R u112 Z2477 112),(R Z7119 u35 35),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3533⟩⟩,⟨⟨⟨Z265,Z3870,Z265,Z265⟩,⟨(R Z1305 u81 81),Z5505,(R Z1305 u81 81),(R Z1305 u81 81)⟩,⟨(R u48 Z2045 48),Z6628,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2946,Z7396,Z2946,Z2946⟩⟩,⟨⟨(R u65 Z446 65),Z4900,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u21 Z1484 21),Z5728,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨Z2229,(R (R Z6833 u52 52) u116 116),Z2229,Z2229⟩,⟨Z3152,(R (R Z7720 u52 52) u116 116),Z3152,Z3152⟩⟩,⟨⟨Z671,Z5100,Z671,Z671⟩,⟨(R u96 Z1645 96),Z5956,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2362 48),(R Z6990 u59 59),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3385,(R Z7817 u59 59),Z3385,Z3385⟩⟩,⟨⟨(R u21 Z1044 21),Z5262,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1907,Z6362,Z1907,Z1907⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u115 115),(R Z7142 u35 35),(R (R u113 (R Z2521 u81 81) 113) u115 115),(R (R u113 (R Z2521 u81 81) 113) u115 115)⟩,Z3618⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4148,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R u74 Z1347 74),Z5555,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R Z6672 u52 52) u116 116),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z2990,(R Z7531 u35 35),Z2990,Z2990⟩⟩,⟨⟨(R u74 (R Z510 u66 66) 74),Z4928,(R u74 (R Z510 u66 66) 74),(R u74 (R Z510 u66 66) 74)⟩,⟨(R u32 Z1530 32),Z5792,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2249 48),Z6856,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3201,Z7745,Z3201,Z3201⟩⟩,⟨⟨Z743,Z5145,Z743,Z743⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6046,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2405 48),(R (R Z7010 u52 52) u116 116),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3439⟩,⟨⟨Z1140,Z5287,Z1140,Z1140⟩,⟨Z1943,Z6496,Z1943,Z1943⟩,⟨Z2754,Z7310,Z2754,Z2754⟩,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z30 65),Z3679,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1145 u85 85),Z5298,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z1953,Z6508,Z1953,Z1953⟩,⟨Z2764,Z7315,Z2764,Z2764⟩⟩,⟨⟨Z300,Z4212,Z300,Z300⟩,⟨Z1355,Z5563,Z1355,Z1355⟩,⟨Z2113,(R Z6704 u59 59),Z2113,Z2113⟩,⟨Z2996,(R (R Z7537 u35 35) u59 59),Z2996,Z2996⟩⟩,⟨⟨Z519,Z4933,Z519,Z519⟩,⟨(R u32 Z1535 32),Z5801,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2260 48),Z6862,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3211,Z7751,Z3211,Z3211⟩⟩,⟨⟨(R Z773 u77 77),Z5161,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨Z1730,Z6064,Z1730,Z1730⟩,⟨(R u112 Z2428 112),Z7017,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3449⟩⟩,⟨⟨⟨Z154,Z3760,Z154,Z154⟩,⟨(R u32 Z1216 32),Z5423,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z1972,(R (R Z6548 u52 52) u116 116),Z1972,Z1972⟩,⟨Z2786,(R (R Z7356 u52 52) u116 116),Z2786,Z2786⟩⟩,⟨⟨Z342,Z4688,Z342,Z342⟩,⟨(R u83 Z1406 83),Z5586,(R u83 Z1406 83),(R u83 Z1406 83)⟩,⟨(R Z2161 u10 10),(R Z6739 u35 35),(R Z2161 u10 10),(R Z2161 u10 10)⟩,⟨(R Z3051 u115 115),(R Z7559 u59 59),(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨Z550,Z5028,Z550,Z550⟩,⟨(R u32 Z1578 32),Z5837,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u13 Z2308 13),Z6894,(R u13 Z2308 13),(R u13 Z2308 13)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7775 u35 35),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5198,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R (R Z1814 u67 67) u115 115),Z6126,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u48 Z2465 48),Z7084,(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3512⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3849,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5480,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2025,(R Z6592 u35 35),Z2025,Z2025⟩,⟨(R u113 Z2921 113),Z7378,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z380,Z4778,Z380,Z380⟩,⟨(R u96 Z1450 96),Z5697,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2183,(R Z6797 u35 35),Z2183,Z2183⟩,⟨Z3132,Z7705,Z3132,Z3132⟩⟩,⟨⟨(R u74 Z605 74),Z5067,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u32 Z1627 32),Z5870,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R Z2345 u77 77),Z6952,(R Z2345 u77 77),(R Z2345 u77 77)⟩,⟨Z3333,Z7800,Z3333,Z3333⟩⟩,⟨⟨(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115),Z5230,(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115)⟩,⟨Z1871,Z6168,Z1871,Z1871⟩,⟨(R u112 Z2482 112),(R Z7126 u59 59),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3561⟩⟩,⟨⟨⟨(R Z272 u5 5),Z3875,(R Z272 u5 5),(R Z272 u5 5)⟩,⟨Z1316,Z5517,Z1316,Z1316⟩,⟨(R u112 Z2061 112),Z6644,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R (R Z2967 u50 50) u57 57),Z7515,(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨(R u74 Z489 74),Z4909,(R u74 Z489 74),(R u74 Z489 74)⟩,⟨(R (R Z1513 u77 77) u85 85),Z5744,(R (R Z1513 u77 77) u85 85),(R (R Z1513 u77 77) u85 85)⟩,⟨Z2234,(R Z6839 u35 35),Z2234,Z2234⟩,⟨Z3157,(R Z7732 u59 59),Z3157,Z3157⟩⟩,⟨⟨(R u74 Z715 74),Z5114,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u96 Z1650 96),Z5998,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2377 112),(R (R Z6995 u52 52) u116 116),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3395,(R Z7832 u59 59),Z3395,Z3395⟩⟩,⟨⟨Z1095,Z5267,Z1095,Z1095⟩,⟨Z1920,Z6374,Z1920,Z1920⟩,⟨(R u113 Z2557 113),Z7153,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3701,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u21 Z1162 21),Z5306,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨Z1957,Z6524,Z1957,Z1957⟩,⟨Z2774,Z7343,Z2774,Z2774⟩⟩,⟨⟨Z318,Z4232,Z318,Z318⟩,⟨(R Z1383 u59 59),Z5570,(R Z1383 u59 59),(R Z1383 u59 59)⟩,⟨Z2125,Z6717,Z2125,Z2125⟩,⟨Z3028,Z7541,Z3028,Z3028⟩⟩,⟨⟨Z531,Z4955,Z531,Z531⟩,⟨(R u96 Z1549 96),Z5810,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2274 112),Z6868,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3253,(R (R Z7756 u52 52) u116 116),Z3253,Z3253⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5173,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R Z1737 u33 33) u50 50),Z6076,(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u112 Z2432 112),(R (R (R Z7025 u52 52) u59 59) u116 116),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3456⟩⟩,⟨⟨⟨Z161,Z3764,Z161,Z161⟩,⟨(R u96 Z1229 96),Z5436,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u55 Z1980 55),Z6560,(R u55 Z1980 55),(R u55 Z1980 55)⟩,⟨(R u55 Z2795 55),(R Z7363 u35 35),(R u55 Z2795 55),(R u55 Z2795 55)⟩⟩,⟨⟨(R Z351 u67 67),Z4734,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u32 Z1419 32),Z5624,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2167,Z6765,Z2167,Z2167⟩,⟨Z3081,Z7690,Z3081,Z3081⟩⟩,⟨⟨(R Z559 u67 67),Z5053,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u32 Z1582 32),Z5852,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u13 Z2314 13),Z6918,(R u13 Z2314 13),(R u13 Z2314 13)⟩,⟨Z3318,(R (R Z7780 u35 35) u59 59),Z3318,Z3318⟩⟩,⟨⟨Z920,Z5205,Z920,Z920⟩,⟨(R (R Z1839 u35 35) u52 52),Z6138,(R (R Z1839 u35 35) u52 52),(R (R Z1839 u35 35) u52 52)⟩,⟨(R u48 Z2469 48),Z7088,(R u48 Z2469 48),(R u48 Z2469 48)⟩,Z3521⟩⟩,⟨⟨⟨Z247,Z3861,Z247,Z247⟩,⟨Z1283,Z5491,Z1283,Z1283⟩,⟨(R Z2029 u119 119),Z6602,(R Z2029 u119 119),(R Z2029 u119 119)⟩,⟨(R u113 Z2930 113),(R (R Z7383 u52 52) u116 116),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z401,Z4825,Z401,Z401⟩,⟨(R u96 Z1457 96),Z5707,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R (R Z2214 u35 35) u59 59),Z6803,(R (R Z2214 u35 35) u59 59),(R (R Z2214 u35 35) u59 59)⟩,⟨Z3138,(R Z7710 u59 59),Z3138,Z3138⟩⟩,⟨⟨(R u13 Z622 13),Z5071,(R u13 Z622 13),(R u13 Z622 13)⟩,⟨(R u32 Z1633 32),(R (R Z5930 u52 52) u116 116),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2349 48),Z6958,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3341,(R (R Z7805 u52 52) u116 116),Z3341,Z3341⟩⟩,⟨⟨(R Z1015 u52 52),Z5247,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R Z6270 u52 52) u116 116),(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u112 Z2487 112),Z7130,(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3578⟩⟩,⟨⟨⟨Z281,Z3879,Z281,Z281⟩,⟨(R u74 Z1336 74),Z5531,(R u74 Z1336 74),(R u74 Z1336 74)⟩,⟨(R u112 Z2070 112),Z6652,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2982,Z7521,Z2982,Z2982⟩⟩,⟨⟨(R u74 Z497 74),Z4921,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R (R Z1517 u77 77) u85 85),Z5748,(R (R Z1517 u77 77) u85 85),(R (R Z1517 u77 77) u85 85)⟩,⟨Z2238,(R Z6846 u59 59),Z2238,Z2238⟩,⟨Z3179,(R Z7736 u35 35),Z3179,Z3179⟩⟩,⟨⟨(R u13 Z735 13),Z5133,(R u13 Z735 13),(R u13 Z735 13)⟩,⟨(R u96 Z1654 96),Z6010,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2387 112),(R Z7002 u35 35),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3425,(R (R (R Z7840 u52 52) u59 59) u116 116),Z3425,Z3425⟩⟩,⟨⟨Z1114,Z5272,Z1114,Z1114⟩,⟨Z1925,Z6384,Z1925,Z1925⟩,⟨(R u113 Z2713 113),(R (R Z7160 u52 52) u116 116),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3654⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3708,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u83 Z1191 83),Z5312,(R u83 Z1191 83),(R u83 Z1191 83)⟩,⟨Z1962,Z6532,Z1962,Z1962⟩,⟨Z2778,(R (R Z7347 u52 52) u116 116),Z2778,Z2778⟩⟩,⟨⟨(R Z326 u5 5),Z4536,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R u83 Z1394 83),Z5578,(R u83 Z1394 83),(R u83 Z1394 83)⟩,⟨Z2133,Z6724,Z2133,Z2133⟩,⟨Z3035,(R (R Z7546 u52 52) u116 116),Z3035,Z3035⟩⟩,⟨⟨(R Z536 u9 9),Z4974,(R Z536 u9 9),(R Z536 u9 9)⟩,⟨(R u96 Z1559 96),Z5815,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2281 112),(R (R Z6873 u52 52) u116 116),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R Z3261 u119 119),Z7762,(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5185,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1755,Z6084,Z1755,Z1755⟩,⟨(R u112 Z2436 112),(R Z7034 u59 59),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3465⟩⟩,⟨⟨⟨Z185,Z3823,Z185,Z185⟩,⟨(R u96 Z1238 96),Z5453,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2004,(R Z6569 u35 35),Z2004,Z2004⟩,⟨(R u55 (R u51 Z2805 51) 55),(R Z7369 u35 35),(R u55 (R u51 Z2805 51) 55),(R u55 (R u51 Z2805 51) 55)⟩⟩,⟨⟨Z356,Z4751,Z356,Z356⟩,⟨(R u32 Z1426 32),Z5649,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u74 Z2171 74),Z6771,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨Z3105,Z7696,Z3105,Z3105⟩⟩,⟨⟨(R Z564 u67 67),Z5059,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u96 Z1602 96),Z5860,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2329,Z6925,Z2329,Z2329⟩,⟨Z3322,(R (R (R (R Z7785 u35 35) u52 52) u59 59) u116 116),Z3322,Z3322⟩⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z5214,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨Z1848,(R (R Z6146 u52 52) u116 116),Z1848,Z1848⟩,⟨(R u112 Z2474 112),(R Z7093 u59 59),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3528⟩⟩,⟨⟨⟨Z262,Z3866,Z262,Z262⟩,⟨(R Z1301 u81 81),Z5501,(R Z1301 u81 81),(R Z1301 u81 81)⟩,⟨(R u48 Z2039 48),Z6610,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u113 Z2937 113),Z7389,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z4875,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u13 Z1476 13),Z5723,(R u13 Z1476 13),(R u13 Z1476 13)⟩,⟨Z2226,(R Z6830 u35 35),Z2226,Z2226⟩,⟨Z3147,(R Z7716 u59 59),Z3147,Z3147⟩⟩,⟨⟨(R u13 (R (R Z640 u5 5) u9 9) 13),Z5091,(R u13 (R (R Z640 u5 5) u9 9) 13),(R u13 (R (R Z640 u5 5) u9 9) 13)⟩,⟨(R u32 Z1642 32),Z5950,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2359 48),Z6985,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3375,(R Z7810 u59 59),Z3375,Z3375⟩⟩,⟨⟨(R u83 Z1021 83),Z5259,(R u83 Z1021 83),(R u83 Z1021 83)⟩,⟨Z1901,(R Z6288 u59 59),Z1901,Z1901⟩,⟨(R u113 Z2515 113),(R Z7138 u35 35),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3615⟩⟩,⟨⟨⟨Z288,Z3886,Z288,Z288⟩,⟨(R u74 Z1341 74),Z5538,(R u74 Z1341 74),(R u74 Z1341 74)⟩,⟨Z2083,(R (R Z6664 u52 52) u116 116),Z2083,Z2083⟩,⟨Z2987,(R (R Z7525 u52 52) u116 116),Z2987,Z2987⟩⟩,⟨⟨(R u74 (R Z506 u66 66) 74),Z4925,(R u74 (R Z506 u66 66) 74),(R u74 (R Z506 u66 66) 74)⟩,⟨(R u32 Z1521 32),Z5784,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2242,(R (R (R Z6850 u35 35) u52 52) u116 116),Z2242,Z2242⟩,⟨Z3184,Z7741,Z3184,Z3184⟩⟩,⟨⟨(R u13 Z739 13),Z5141,(R u13 Z739 13),(R u13 Z739 13)⟩,⟨(R u96 Z1658 96),Z6030,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2402 48),(R (R Z7007 u35 35) u59 59),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3434,(R Z7852 u59 59),Z3434,Z3434⟩⟩,⟨⟨Z1137,Z5281,Z1137,Z1137⟩,⟨Z1932,Z6398,Z1932,Z1932⟩,⟨Z2748,Z7171,Z2748,Z2748⟩,Z3663⟩⟩⟩,⟨⟨⟨⟨Z141,Z3716,Z141,Z141⟩,⟨(R u32 Z1206 32),Z5413,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z1968,Z6540,Z1968,Z1968⟩,⟨Z2782,Z7352,Z2782,Z2782⟩⟩,⟨⟨Z335,Z4616,Z335,Z335⟩,⟨(R u83 Z1401 83),Z5582,(R u83 Z1401 83),(R u83 Z1401 83)⟩,⟨Z2141,Z6730,Z2141,Z2141⟩,⟨(R Z3046 u115 115),(R (R Z7552 u52 52) u116 116),(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨Z542,Z5005,Z542,Z542⟩,⟨(R u32 Z1573 32),Z5832,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2295,Z6882,Z2295,Z2295⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R (R Z7770 u35 35) u52 52) u116 116),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z883,Z5193,Z883,Z883⟩,⟨(R Z1762 u66 66),Z6098,(R Z1762 u66 66),(R Z1762 u66 66)⟩,⟨(R u48 Z2458 48),Z7058,(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3495⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3830,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨(R u96 Z1245 96),Z5463,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2016,(R (R (R Z6580 u35 35) u52 52) u116 116),Z2016,Z2016⟩,⟨(R (R Z2887 u116 116) u119 119),Z7374,(R (R Z2887 u116 116) u119 119),(R (R Z2887 u116 116) u119 119)⟩⟩,⟨⟨Z372,Z4769,Z372,Z372⟩,⟨(R u96 Z1440 96),Z5671,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u74 Z2178 74),(R Z6777 u59 59),(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨Z3121,(R Z7700 u35 35),Z3121,Z3121⟩⟩,⟨⟨(R Z591 u10 10),Z5063,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u96 Z1606 96),Z5865,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2338,Z6948,Z2338,Z2338⟩,⟨Z3326,(R Z7795 u35 35),Z3326,Z3326⟩⟩,⟨⟨(R u83 Z967 83),Z5221,(R u83 Z967 83),(R u83 Z967 83)⟩,⟨Z1859,Z6160,Z1859,Z1859⟩,⟨(R u112 Z2478 112),Z7120,(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3553⟩⟩,⟨⟨⟨Z267,Z3871,Z267,Z267⟩,⟨(R Z1306 u81 81),Z5506,(R Z1306 u81 81),(R Z1306 u81 81)⟩,⟨(R u48 Z2047 48),(R (R Z6630 u52 52) u116 116),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2958,(R Z7397 u59 59),Z2958,Z2958⟩⟩,⟨⟨(R u65 Z447 65),Z4901,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u13 Z1485 13),Z5730,(R u13 Z1485 13),(R u13 Z1485 13)⟩,⟨Z2230,Z6834,Z2230,Z2230⟩,⟨Z3153,(R (R (R Z7721 u52 52) u59 59) u116 116),Z3153,Z3153⟩⟩,⟨⟨(R u13 Z679 13),Z5101,(R u13 Z679 13),(R u13 Z679 13)⟩,⟨(R u96 Z1646 96),Z5958,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2363 48),Z6991,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3388,(R (R Z7818 u52 52) u116 116),Z3388,Z3388⟩⟩,⟨⟨(R u21 (R (R Z1063 u5 5) u17 17) 21),Z5263,(R u21 (R (R Z1063 u5 5) u17 17) 21),(R u21 (R (R Z1063 u5 5) u17 17) 21)⟩,⟨Z1911,Z6364,Z1911,Z1911⟩,⟨(R u113 Z2553 113),Z7145,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3619⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4152,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨Z1348,Z5558,Z1348,Z1348⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z6680,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z2991,(R Z7532 u35 35),Z2991,Z2991⟩⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z4929,(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨(R u32 Z1531 32),Z5794,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2253 48),(R (R Z6857 u52 52) u116 116),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3206,(R Z7746 u59 59),Z3206,Z3206⟩⟩,⟨⟨Z744,Z5146,Z744,Z744⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6048,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2407 48),Z7011,(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3443⟩,⟨⟨Z1141,Z5288,Z1141,Z1141⟩,⟨Z1946,(R Z6498 u35 35),Z1946,Z1946⟩,⟨(R (R Z2756 u50 50) u53 53),(R Z7311 u35 35),(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩,Z3670⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37924 ok37924)
