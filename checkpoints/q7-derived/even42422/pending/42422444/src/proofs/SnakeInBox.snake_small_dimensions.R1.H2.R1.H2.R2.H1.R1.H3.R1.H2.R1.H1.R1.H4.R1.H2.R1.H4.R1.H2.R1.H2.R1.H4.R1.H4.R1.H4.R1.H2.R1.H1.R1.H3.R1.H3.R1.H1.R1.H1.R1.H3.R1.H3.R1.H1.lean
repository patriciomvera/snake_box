import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s40229 : Store4 := (node (node (node (node (node (node (lf 2113540) (lf 3309867) (lf 945847188998209574) (lf 2113540)) (node (lf 125906229469349) (lf 954848891365916700) (lf 125906229469349) (lf 125906229469349)) (node (lf 8412670172895966150788) (lf 1157532865501102088) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1826977) (lf 891787500795248648) (lf 1826977) (lf 1826977))) (node (node (lf 7379454317793767399558) (lf 3309933) (lf 111058594201674) (lf 7379454317793767399558)) (node (lf 7315234853) (lf 8043681228427855724584) (lf 7315234853) (lf 7315234853)) (node (lf 8634058123378647646346) (lf 738678859641421846) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 132507057873069) (lf 1071934784559497230) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 10182981046451145187332) (lf 8043492064049366286352) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 64325255864357) (lf 8043708253324154880046) (lf 64325255864357) (lf 64325255864357)) (node (lf 117661972979906) (lf 1157540564095877158) (lf 117661972979906) (lf 117661972979906)) (node (lf 8523817079) (lf 7748380190965030502422) (lf 8523817079) (lf 8523817079))) (node (node (lf 87421711769739) (lf 6346436649659320827928) (lf 87421711769739) (lf 87421711769739)) (node (lf 16980091053) (lf 9298086866831360507980) (lf 16980091053) (lf 16980091053)) (node (lf 14564270233) (lf 127554154299496) (lf 14564270233) (lf 14564270233)) (node (lf 3383707) (lf 8781713113267584204826) (lf 3383707) (lf 3383707)))) (node (node (node (lf 2483200005) (lf 3178821) (lf 891820486144081988) (lf 2483200005)) (node (lf 96218610196615) (lf 7379481342685233922078) (lf 96218610196615) (lf 96218610196615)) (node (lf 8486466157489772093634) (lf 141296371941384) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 15638241445) (lf 1071931486024613896) (lf 15638241445) (lf 15638241445))) (node (node (lf 1207006483456327684) (lf 3408249) (lf 1071986461471785068) (lf 1207006483456327684)) (node (lf 4228243495) (lf 9150566937645734903848) (lf 4228243495) (lf 4228243495)) (node (lf 120960038027460) (lf 141297311465494) (lf 120960038027460) (lf 120960038027460)) (node (lf 1957999) (lf 738671710668357652) (lf 1957999) (lf 1957999))) (node (node (lf 7822230220957885309060) (lf 7527055287578597376016) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 65424633159703) (lf 819754096684089396) (lf 65424633159703) (lf 65424633159703)) (node (lf 121510330785941) (lf 1157540566109143108) (lf 121510330785941) (lf 121510330785941)) (node (lf 113643749955258445950812216) (lf 8560235088593331830806) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 4093878299) (lf 819738703521300504) (lf 4093878299) (lf 4093878299)) (node (lf 12819292319) (lf 9298239990318203011150) (lf 12819292319) (lf 12819292319)) (node (lf 14967070931) (lf 639585921662042120) (lf 14967070931) (lf 14967070931)) (node (lf 3178773) (lf 7748515306650433257508) (lf 3178773) (lf 3178773)))) (node (node (node (lf 11208417415) (lf 3162443) (lf 1071964471239229508) (lf 11208417415)) (node (lf 57727649128485) (lf 7600977379558972555294) (lf 57727649128485) (lf 57727649128485)) (node (lf 99135754527527676485877768) (lf 1157536164438687758) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 66527500509225) (lf 7231862345302922264590) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 96217938927759) (lf 927848737299611694) (lf 96217938927759) (lf 96217938927759)) (node (lf 855780697969049742) (lf 7527172396562072010796) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 100949364644900102929465414) (lf 88521021751322) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 8855513644349823500462) (lf 891794097865015316) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 118208171532423) (lf 7600977371862391160848) (lf 118208171532423) (lf 118208171532423)) (node (lf 12416639145) (lf 900819989488533558) (lf 12416639145) (lf 12416639145)) (node (lf 65426780905495) (lf 1062958374515998790) (lf 65426780905495) (lf 65426780905495)) (node (lf 14020102025498824769596) (lf 7748371185964799000602) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 52228882882575) (lf 1116976278928293912) (lf 52228882882575) (lf 52228882882575)) (node (lf 1548465) (lf 1135024762298269782) (lf 1548465) (lf 1548465)) (node (lf 16980353243) (lf 7748308125674411048968) (lf 16980353243) (lf 16980353243)) (node (lf 3244315) (lf 909817292601770020) (lf 3244315) (lf 3244315)))) (node (node (node (lf 92918464454791) (lf 3539291) (lf 1062958371630317638) (lf 92918464454791)) (node (lf 128105521160357) (lf 7600842277067709333544) (lf 128105521160357) (lf 128105521160357)) (node (lf 1663051) (lf 738678859507204116) (lf 1663051) (lf 1663051)) (node (lf 9150666052578913616040) (lf 882783600209592334) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 3288473615) (lf 7895891089861657165840) (lf 3288473615) (lf 3288473615)) (node (lf 11879702697) (lf 1135001672554086444) (lf 11879702697) (lf 11879702697)) (node (lf 1071978770998018190) (lf 1044925284308811812) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 1153054011731837104) (lf 81371780251668) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 101715094462613) (lf 7526974227183351070744) (lf 101715094462613) (lf 101715094462613)) (node (lf 1532059) (lf 9150503904843137646664) (lf 1532059) (lf 1532059)) (node (lf 5973401685) (lf 111061479882826) (lf 5973401685) (lf 5973401685)) (node (lf 3187075) (lf 7748524308352129875994) (lf 3187075) (lf 3187075))) (node (node (lf 270365) (lf 8855211860285916020764) (lf 270365) (lf 270365)) (node (lf 1459212463857270853) (lf 141302814277665) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 14967070927) (lf 7748380183268449107976) (lf 14967070927) (lf 14967070927)) (node (lf 3326245) (lf 8707745999584586399782) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1138823) (lf 3424565) (lf 1044926380934758438) (lf 1138823)) (node (lf 810742502202318980) (lf 6346436652957855711262) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 1468220762757857351) (lf 1157536164036034568) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 2105561) (lf 8781559980984648679432) (lf 2105561) (lf 2105561))) (node (node (lf 13624369291) (lf 3285391) (lf 1044950570190569554) (lf 13624369291)) (node (lf 7315234853) (lf 900812292907139112) (lf 7315234853) (lf 7315234853)) (node (lf 59928551710789) (lf 891801246972297238) (lf 59928551710789) (lf 59928551710789)) (node (lf 139104396091597) (lf 7748308132271480815636) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 99516339658901) (lf 7379454313390888255504) (lf 99516339658901) (lf 99516339658901)) (node (lf 11363716799950966136868) (lf 927837189206294574) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 64327135158341) (lf 1157554857747251238) (lf 64327135158341) (lf 64327135158341)) (node (lf 69827109511223) (lf 7453367393773962166294) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 120407060603019) (lf 7895963151853741735960) (lf 120407060603019) (lf 120407060603019)) (node (lf 4228341807) (lf 9150548943038434689100) (lf 4228341807) (lf 4228341807)) (node (lf 52232909905947) (lf 1157555961956515948) (lf 52232909905947) (lf 52232909905947)) (node (lf 3326217) (lf 1071941381629263898) (lf 3326217) (lf 3326217)))) (node (node (node (lf 11074084997) (lf 3342661) (lf 909834884653596740) (lf 11074084997)) (node (lf 127004935774343) (lf 8855220868584682405918) (lf 127004935774343) (lf 127004935774343)) (node (lf 8486466157489704943750) (lf 1157507577135939598) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1062977070777794724) (lf 666610817961197582) (lf 1062977070777794724) (lf 1062977070777794724))) (node (node (lf 25840603766799) (lf 3506553) (lf 25840603766799) (lf 25840603766799)) (node (lf 7449600047) (lf 1116985075021316136) (lf 7449600047) (lf 7449600047)) (node (lf 1695823) (lf 1157532866709061658) (lf 1695823) (lf 1695823)) (node (lf 69826438094895) (lf 8560036929110215540756) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 47832447000599) (lf 8043564121643404345360) (lf 47832447000599) (lf 47832447000599)) (node (lf 12819292311) (lf 927840487741177908) (lf 12819292311) (lf 12819292311)) (node (lf 990910679573217476) (lf 1157554859760517188) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 140754200363192) (lf 945838393039405078) (lf 140754200363192) (lf 140754200363192))) (node (node (lf 121506572230805) (lf 8043681219631762702360) (lf 121506572230805) (lf 121506572230805)) (node (lf 516153) (lf 9150548947436481200212) (lf 516153) (lf 516153)) (node (lf 120410684874907) (lf 6124985639985762959368) (lf 120410684874907) (lf 120410684874907)) (node (lf 3293461) (lf 882795694837497892) (lf 3293461) (lf 3293461)))) (node (node (node (lf 13745036271621) (lf 3293515) (lf 8781560015069509140550) (lf 13745036271621)) (node (lf 97318121824421) (lf 8043708244528061857822) (lf 97318121824421) (lf 97318121824421)) (node (lf 110514274869385) (lf 1157552657113350158) (lf 110514274869385) (lf 110514274869385)) (node (lf 1621361843598065704) (lf 8707601871202370748430) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 113811198697611) (lf 963886881576763476) (lf 113811198697611) (lf 113811198697611)) (node (lf 8781505959783715618958) (lf 8855355984270085161004) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 113813078204559) (lf 84671053348890) (lf 113813078204559) (lf 113813078204559)) (node (lf 1974385) (lf 909808496508747796) (lf 1974385) (lf 1974385))) (node (node (lf 963857191877664902) (lf 8043708236831480463376) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 12416622745) (lf 954863185017077814) (lf 12416622745) (lf 12416622745)) (node (lf 119311441748119) (lf 108862456627270) (lf 119311441748119) (lf 119311441748119)) (node (lf 16980484285) (lf 738675009203240986) (lf 16980484285) (lf 16980484285))) (node (node (lf 86441664369572614550798350) (lf 7526983236581629083676) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1515681) (lf 1117012562812010586) (lf 1515681) (lf 1515681)) (node (lf 14832803997) (lf 7231817306008113594376) (lf 14832803997) (lf 14832803997)) (node (lf 3391773) (lf 945846089486581796) (lf 3391773) (lf 3391773)))) (node (node (node (lf 110512261111943) (lf 3440993) (lf 8560235117180634153034) (lf 110512261111943)) (node (lf 8560118009301034123428) (lf 9297942731852075089960) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 181425459003467) (lf 891801246838079508) (lf 181425459003467) (lf 181425459003467)) (node (lf 1958123) (lf 909805197973864462) (lf 1958123) (lf 1958123))) (node (node (lf 97316511015049) (lf 7600761199080276983824) (lf 97316511015049) (lf 97316511015049)) (node (lf 11879686289) (lf 8855256906177794457646) (lf 11879686289) (lf 11879686289)) (node (lf 5436448841) (lf 1157555957124677668) (lf 5436448841) (lf 5436448841)) (node (lf 958547) (lf 8559982887014198624278) (lf 958547) (lf 958547))) (node (node (lf 7969714099905612644488) (lf 8855139800492854706200) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 4094074925) (lf 8855365006862502707272) (lf 4094074925) (lf 4094074925)) (node (lf 5973385241) (lf 1044950573076250706) (lf 5973385241) (lf 5973385241)) (node (lf 3252619) (lf 891797396399898650) (lf 3252619) (lf 3252619))) (node (node (lf 1319069) (lf 7895990175650529263644) (lf 1319069) (lf 1319069)) (node (lf 117111747322053) (lf 725157614459142152) (lf 117111747322053) (lf 117111747322053)) (node (lf 14966972575) (lf 747672312719130632) (lf 14966972575) (lf 14966972575)) (node (lf 3260711) (lf 7453376409769309945894) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1089541) (lf 3350935) (lf 1071947978564812838) (lf 1089541)) (node (lf 1026919682631049348) (lf 7600815249972386922526) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 118211393167559) (lf 1157552656710696968) (lf 118211393167559) (lf 118211393167559)) (node (lf 1925349) (lf 8707809033486695284744) (lf 1925349) (lf 1925349))) (node (node (lf 3020136465) (lf 3408241) (lf 1071972167820623954) (lf 3020136465)) (node (lf 103365905588388) (lf 7896134297435675148328) (lf 103365905588388) (lf 103365905588388)) (node (lf 5436448837) (lf 1157540563022135318) (lf 5436448837) (lf 5436448837)) (node (lf 130307497500845) (lf 693635714260353044) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 117110136316053) (lf 6420241635954756255760) (lf 117110136316053) (lf 117110136316053)) (node (lf 12416622741) (lf 8855419035764380090414) (lf 12416622741) (lf 12416622741)) (node (lf 51132995510293) (lf 141298385190950) (lf 51132995510293) (lf 51132995510293)) (node (lf 7986667575) (lf 882787998256103446) (lf 7986667575) (lf 7986667575))) (node (node (lf 120409073868939) (lf 8855211858086892765208) (lf 120409073868939) (lf 120409073868939)) (node (lf 8523341879) (lf 1080976069211586636) (lf 8523341879) (lf 8523341879)) (node (lf 104575551798932480008470554) (lf 141303217029230) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 3326221) (lf 7453232293481722200100) (lf 3326221) (lf 3326221)))) (node (node (node (lf 13221798021) (lf 3293511) (lf 8781596042767016542276) (lf 13221798021)) (node (lf 1035927981531660455) (lf 7379517371482252951582) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 57729259987013) (lf 1157515273717448718) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040911047) (lf 8559964868217642598414) (lf 16040911047) (lf 16040911047))) (node (node (lf 1216014782356914191) (lf 3391869) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 91277957943850287122137102) (lf 7822203208151649861676) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 52232104534087) (lf 1157536165243994138) (lf 52232104534087) (lf 52232104534087)) (node (lf 132507192090799) (lf 7305793440084505690132) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1252047979033067543) (lf 7896026197850478526480) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 3825655833) (lf 9150666023434607001652) (lf 3825655833) (lf 3825655833)) (node (lf 990909030104334484) (lf 107762945015876) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 15772377275) (lf 1062931983217033238) (lf 15772377275) (lf 15772377275))) (node (node (lf 990895282853224602) (lf 7822347312344609701912) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 466993) (lf 9298239993616737894484) (lf 466993) (lf 466993)) (node (lf 6241869909) (lf 8559955857719852957704) (lf 6241869909) (lf 6241869909)) (node (lf 3326231) (lf 8781541981979301953572) (lf 3326231) (lf 3326231)))) (node (node (node (lf 40133852274697) (lf 3277139) (lf 8781596043866528170054) (lf 40133852274697)) (node (lf 97318121824393) (lf 9150666011339979096094) (lf 97318121824393) (lf 97318121824393)) (node (lf 128107668906181) (lf 1157555955648282638) (lf 128107668906181) (lf 128107668906181)) (node (lf 132506789388457) (lf 7453232281387094294542) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 6420178585566483398790) (lf 138551552360572) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 3288719377) (lf 8855364991469339918380) (lf 3288719377) (lf 3288719377)) (node (lf 131406606491847) (lf 882795697723179044) (lf 131406606491847) (lf 131406606491847)) (node (lf 111225898279995991999184976) (lf 945837293393559572) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 1253401) (lf 1080943083862753296) (lf 1253401) (lf 1253401)) (node (lf 1531963) (lf 963870384271835190) (lf 1531963) (lf 1531963)) (node (lf 118211661586583) (lf 945866983227408458) (lf 118211661586583) (lf 118211661586583)) (node (lf 1056895) (lf 747682208323780634) (lf 1056895) (lf 1056895))) (node (node (lf 122606218043535) (lf 6346436651858344083484) (lf 122606218043535) (lf 122606218043535)) (node (lf 2105505) (lf 1135039055949430896) (lf 2105505) (lf 2105505)) (node (lf 6376087631) (lf 693629117324804104) (lf 6376087631) (lf 6376087631)) (node (lf 3359007) (lf 1062939679798427684) (lf 3359007) (lf 3359007)))) (node (node (node (lf 92919001391241) (lf 3539297) (lf 945866980341727306) (lf 92919001391241)) (node (lf 163831125229612) (lf 7379517376979811090472) (lf 163831125229612) (lf 163831125229612)) (node (lf 113813212455051) (lf 1157552657516003348) (lf 113813212455051) (lf 113813212455051)) (node (lf 68727060930637) (lf 945833994858676238) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 96767761850504) (lf 702640715162943504) (lf 96767761850504) (lf 96767761850504)) (node (lf 16174686353) (lf 8855337970971087274030) (lf 16174686353) (lf 16174686353)) (node (lf 5436416017) (lf 141298250989604) (lf 5436416017) (lf 5436416017)) (node (lf 8121131061) (lf 7453223278585886048278) (lf 8121131061) (lf 8121131061))) (node (node (lf 1269787) (lf 6346391613663047041048) (lf 1269787) (lf 1269787)) (node (lf 12685107381) (lf 8855401035659521736776) (lf 12685107381) (lf 12685107381)) (node (lf 14564384981) (lf 1157555960211685458) (lf 14564384981) (lf 14564384981)) (node (lf 3318163) (lf 8560235090792355086362) (lf 3318163) (lf 3318163))) (node (node (lf 1315079681447624741) (lf 7896044218846057807900) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 117111478853765) (lf 725162012505718792) (lf 117111478853765) (lf 117111478853765)) (node (lf 761945) (lf 7748515291257270468616) (lf 761945) (lf 761945)) (node (lf 3424553) (lf 891803993469665318) (lf 3424553) (lf 3424553))))) (node (node (node (node (lf 4630585349) (lf 3473729) (lf 7748524331441874059332) (lf 4630585349)) (node (lf 161631296618535) (lf 7527046288075924013086) (lf 161631296618535) (lf 161631296618535)) (node (lf 127007083520135) (lf 1157555955245629448) (lf 127007083520135) (lf 127007083520135)) (node (lf 1925315) (lf 8707908112678497615880) (lf 1925315) (lf 1925315))) (node (node (lf 5167620101) (lf 3506545) (lf 1062977063327989864) (lf 5167620101)) (node (lf 129754989961380) (lf 8855392010868080934952) (lf 129754989961380) (lf 129754989961380)) (node (lf 130305886871749) (lf 1157555956185153558) (lf 130305886871749) (lf 130305886871749)) (node (lf 8855504637150434525356) (lf 7305649324896429572116) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 954848893111279748) (lf 7895981161854204739600) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 101716973625493) (lf 1080959576537169966) (lf 101716973625493) (lf 101716973625493)) (node (lf 102762974726248130400518164) (lf 1157533969039278148) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 66528440393785) (lf 8707773012386257649686) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 981886983818403978) (lf 7379517368183718068248) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 12819325111) (lf 8855401038958056620110) (lf 12819325111) (lf 12819325111)) (node (lf 121510733439131) (lf 17247944820) (lf 121510733439131) (lf 121510733439131)) (node (lf 3408145) (lf 747687705881919524) (lf 3408145) (lf 3408145)))) (node (node (node (lf 13355786375) (lf 3424585) (lf 1044942873474957380) (lf 13355786375)) (node (lf 1384489) (lf 819742002056183838) (lf 1384489) (lf 1384489)) (node (lf 57729259986953) (lf 1157532865903755278) (lf 57729259986953) (lf 57729259986953)) (node (lf 1908841) (lf 8559982882616152113166) (lf 1908841) (lf 1908841))) (node (node (lf 96216999387275) (lf 3506557) (lf 96216999387275) (lf 96216999387275)) (node (lf 105015105872015) (lf 783720901618548780) (lf 105015105872015) (lf 105015105872015)) (node (lf 61028197556239) (lf 1157552657918656538) (lf 61028197556239) (lf 61028197556239)) (node (lf 131407411798191) (lf 882786898610257940) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 118208171548823) (lf 7600959357463881646096) (lf 118208171548823) (lf 118208171548823)) (node (lf 8120639541) (lf 1135006070600597556) (lf 8120639541) (lf 8120639541)) (node (lf 65426781003847) (lf 945864784204152902) (lf 65426781003847) (lf 65426781003847)) (node (lf 138554170359994) (lf 82471291879446) (lf 138554170359994) (lf 138554170359994))) (node (node (lf 34636696870935) (lf 8855401009271242670104) (lf 34636696870935) (lf 34636696870935)) (node (lf 1564849) (lf 9150666042126304673878) (lf 1564849) (lf 1564849)) (node (lf 6241820701) (lf 666607519560531976) (lf 6241820701) (lf 6241820701)) (node (lf 3473689) (lf 8560199067492894195748) (lf 3473689) (lf 3473689)))) (node (node (node (lf 9740205143287027277828) (lf 3473749) (lf 1044943972986585158) (lf 9740205143287027277828)) (node (lf 128104447402121) (lf 7527046293573482151976) (lf 128104447402121) (lf 128104447402121)) (node (lf 972888033719779464) (lf 141296774594574) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 9150666052579048063144) (lf 7748515294555805351950) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 7600842271574581174406) (lf 6420151563962208682000) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 3288670225) (lf 8855392013067104190508) (lf 3288670225) (lf 3288670225)) (node (lf 1071978770998051014) (lf 909817295487451172) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 132507192107241) (lf 1062930883705405460) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 84628054252200188107210772) (lf 6198808653873847435288) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12685107355) (lf 1135007170112225334) (lf 12685107355) (lf 12685107355)) (node (lf 999917878962176150) (lf 1062960573539254346) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 2105597) (lf 8560172040397571784730) (lf 2105597) (lf 2105597))) (node (node (lf 8191210140627843104910) (lf 7379472334386467536924) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1663171) (lf 88521021857818) (lf 1663171) (lf 1663171)) (node (lf 6376054815) (lf 738665113464373256) (lf 6376054815) (lf 6376054815)) (node (lf 3195173) (lf 90167873273892) (lf 3195173) (lf 3195173)))) (node (node (node (lf 6198790635083801870468) (lf 3309929) (lf 1062960570519355466) (lf 6198790635083801870468)) (node (lf 19998916654) (lf 819747499614322728) (lf 19998916654) (lf 19998916654)) (node (lf 120410416439435) (lf 141297177231380) (lf 120410416439435) (lf 120410416439435)) (node (lf 1639378441600868396) (lf 1044913186795225102) (lf 1639378441600868396) (lf 1639378441600868396))) (node (node (lf 46731190542357) (lf 7379409277394614468624) (lf 46731190542357) (lf 46731190542357)) (node (lf 1523892) (lf 8855355985369596788782) (lf 1523892) (lf 1523892)) (node (lf 6107619411) (lf 1157533967026012198) (lf 6107619411) (lf 6107619411)) (node (lf 68727597867093) (lf 738672810179985430) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1270046982769180699) (lf 7822131139562495524888) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 12685058221) (lf 1080973870188331080) (lf 12685058221) (lf 12685058221)) (node (lf 14564368585) (lf 141301337997394) (lf 14564368585) (lf 14564368585)) (node (lf 3449251) (lf 945840592062660634) (lf 3449251) (lf 3449251))) (node (node (lf 99517413531813) (lf 7600977378459460927516) (lf 99517413531813) (lf 99517413531813)) (node (lf 8412670172896167502018) (lf 738678858701897736) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 106390194915959185433296928) (lf 882780301674709000) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3162411) (lf 909818391979180070) (lf 3162411) (lf 3162411)))))) (node (node (node (node (node (lf 1106053) (lf 3326251) (lf 945847189132427302) (lf 1106053)) (node (lf 125905424130181) (lf 1080949680932519964) (lf 125905424130181) (lf 125905424130181)) (node (lf 1630279) (lf 891801246032773128) (lf 1630279) (lf 1630279)) (node (lf 1810649) (lf 891787500929466376) (lf 1810649) (lf 1810649))) (node (node (lf 7379454317793767399556) (lf 3342701) (lf 8707908153360427843666) (lf 7379454317793767399556)) (node (lf 499757) (lf 8855337967672552390696) (lf 499757) (lf 499757)) (node (lf 8634058124478159274122) (lf 1157515274254319638) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 130307900154029) (lf 78073245368334) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 10182981059645284720644) (lf 711647914417700880) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 64325524299813) (lf 8855364992568851546158) (lf 64325524299813) (lf 64325524299813)) (node (lf 119860996235458) (lf 1044926383820439590) (lf 119860996235458) (lf 119860996235458)) (node (lf 8121147479) (lf 747680009300525078) (lf 8121147479) (lf 8121147479))) (node (node (lf 102815008792731) (lf 6641584554839210524696) (lf 102815008792731) (lf 102815008792731)) (node (lf 16980091037) (lf 8855392030659290234956) (lf 16980091037) (lf 16980091037)) (node (lf 9150562459341049888920) (lf 141302814376040) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 3178761) (lf 1062934182240288794) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4630683653) (lf 3195205) (lf 891820486278299716) (lf 4630683653)) (node (lf 127005338443943) (lf 7600842271570151194654) (lf 127005338443943) (lf 127005338443943)) (node (lf 7896134315035445444742) (lf 725160913396727822) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15906676933) (lf 74774710485000) (lf 15906676933) (lf 15906676933))) (node (node (lf 1207006484530069508) (lf 3424633) (lf 1071986461606002796) (lf 1207006484530069508)) (node (lf 3154436111) (lf 9150666016837537234984) (lf 3154436111) (lf 3154436111)) (node (lf 129756131049668) (lf 738678859909857306) (lf 129756131049668) (lf 129756131049668)) (node (lf 69826572574799) (lf 7231871355800711905300) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1237015) (lf 7600842263873569800208) (lf 1237015) (lf 1237015)) (node (lf 12416639143) (lf 7527172400960118521908) (lf 12416639143) (lf 12416639143)) (node (lf 117112149942421) (lf 1044942876494856260) (lf 117112149942421) (lf 117112149942421)) (node (lf 113643749955258445145505848) (lf 8707809041183276679190) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 6241361947) (lf 7527172385566955733016) (lf 6241361947) (lf 6241361947)) (node (lf 12819226783) (lf 1080977168723214414) (lf 12819226783) (lf 12819226783)) (node (lf 14967070923) (lf 639585921796259848) (lf 14967070923) (lf 14967070923)) (node (lf 3195157) (lf 8707745998485074772004) (lf 3195157) (lf 3195157)))) (node (node (node (lf 13355901063) (lf 3195211) (lf 1071964471373447236) (lf 13355901063)) (node (lf 57727112224777) (lf 7896125284738862252062) (lf 57727112224777) (lf 57727112224777)) (node (lf 99135754527527676485861384) (lf 945844441963970574) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1621361844068098120) (lf 7305649321597894688782) (lf 1621361844068098120) (lf 1621361844068098120))) (node (node (lf 113810124972175) (lf 107214598553654) (lf 113810124972175) (lf 113810124972175)) (node (lf 1071961176731410598) (lf 8855337969871575646252) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 100948774286038799349235726) (lf 141297579884570) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1080995317913600174) (lf 891794097999233044) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 118209782210711) (lf 7896125277042280857616) (lf 118209782210711) (lf 118209782210711)) (node (lf 12416639129) (lf 918834387998048310) (lf 12416639129) (lf 12416639129)) (node (lf 103366625961301253300994070) (lf 1157554859894734918) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 14020102025498287898684) (lf 8707601877799440515098) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 86440483642843358226989070) (lf 1134990677437808664) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 1548449) (lf 9150666044325327929434) (lf 1548449) (lf 1548449)) (node (lf 14832853149) (lf 8707538817509052563464) (lf 14832853149) (lf 14832853149)) (node (lf 3277083) (lf 8560235096289913225252) (lf 3277083) (lf 3277083)))) (node (node (node (lf 110510650499207) (lf 3318163) (lf 1071965570750857286) (lf 110510650499207)) (node (lf 128104447385737) (lf 7895990182247599030312) (lf 128104447385737) (lf 128104447385737)) (node (lf 50033081294923) (lf 747686058761961492) (lf 50033081294923) (lf 50033081294923)) (node (lf 16040960235) (lf 891790799330131982) (lf 16040960235) (lf 16040960235))) (node (node (lf 5435957263) (lf 5829873768000938803216) (lf 5435957263) (lf 5435957263)) (node (lf 11879702673) (lf 810743598894448686) (lf 11879702673) (lf 11879702673)) (node (lf 5436465225) (lf 1157552658589745188) (lf 5436465225) (lf 5436465225)) (node (lf 1153054011731804336) (lf 6051225692985136201750) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 119307280507017) (lf 7822122132363240767512) (lf 119307280507017) (lf 119307280507017)) (node (lf 4094124077) (lf 9298077857433082495048) (lf 4094124077) (lf 4094124077)) (node (lf 8120901719) (lf 141300801110090) (lf 8120901719) (lf 8120901719)) (node (lf 3195139) (lf 8560181047596826542106) (lf 3195139) (lf 3195139))) (node (node (lf 270361) (lf 774704906270769180) (lf 270361) (lf 270361)) (node (lf 1459208065542299652) (lf 141303082745889) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 14967070879) (lf 8560036922513145774088) (lf 14967070879) (lf 14967070879)) (node (lf 3162407) (lf 8781532975879558823974) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1597575) (lf 3359035) (lf 8781713119864653971494) (lf 1597575)) (node (lf 1026919682631073957) (lf 6420223629252828135454) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 179225630408775) (lf 945844441561317384) (lf 179225630408775) (lf 179225630408775)) (node (lf 1777825) (lf 909801899304763400) (lf 1777825) (lf 1777825))) (node (node (lf 111061010333835) (lf 3309935) (lf 8781713144053909782610) (lf 111061010333835)) (node (lf 7315365933) (lf 8855355982071061905448) (lf 7315365933) (lf 7315365933)) (node (lf 5167996997) (lf 1157533965952270358) (lf 5167996997) (lf 5167996997)) (node (lf 139104396091565) (lf 675621315750838292) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 117108525703317) (lf 7600815242275805528080) (lf 117108525703317) (lf 117108525703317)) (node (lf 11363716799950966136852) (lf 8855401021365870575662) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 46734814781461) (lf 1071947981584711718) (lf 46734814781461) (lf 46734814781461)) (node (lf 66528440148023) (lf 7748515298953851863062) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 120409073885339) (lf 6420241640352802766872) (lf 120409073885339) (lf 120409073885339)) (node (lf 4228341791) (lf 9298122895628379537484) (lf 4228341791) (lf 4228341791)) (node (lf 52232909840411) (lf 141303082811500) (lf 52232909840411) (lf 52232909840411)) (node (lf 3178765) (lf 84670315135002) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13221568645) (lf 3162439) (lf 909834884787814468) (lf 13221568645)) (node (lf 100617059360903) (lf 9150368773764572102686) (lf 100617059360903) (lf 100617059360903)) (node (lf 1646665) (lf 725164211931660302) (lf 1646665) (lf 1646665)) (node (lf 16040927463) (lf 666610818095415310) (lf 16040927463) (lf 16040927463))) (node (node (lf 43432789811215) (lf 3187075) (lf 43432789811215) (lf 43432789811215)) (node (lf 7449468943) (lf 1134999473530830888) (lf 7449468943) (lf 7449468943)) (node (lf 44535523139655) (lf 891801247240732698) (lf 44535523139655) (lf 44535523139655)) (node (lf 1648386740367253582) (lf 8781397857995132813332) (lf 1648386740367253582) (lf 1648386740367253582))) (node (node (lf 47832447049751) (lf 8855220860888101011472) (lf 47832447049751) (lf 47832447049751)) (node (lf 12282290327) (lf 9150539922645040398388) (lf 12282290327) (lf 12282290327)) (node (lf 8117540287063797563540) (lf 1157555959272161348) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 140754200232120) (lf 8707908120375079010326) (lf 140754200232120) (lf 140754200232120))) (node (node (lf 121508719730837) (lf 900803496814116888) (lf 121508719730837) (lf 121508719730837)) (node (lf 516145) (lf 963886876946251860) (lf 516145) (lf 516145)) (node (lf 14698569883) (lf 7231790284410349322248) (lf 14698569883) (lf 14698569883)) (node (lf 3326229) (lf 7748524313849688014884) (lf 3326229) (lf 3326229)))) (node (node (node (lf 40133315338245) (lf 3342667) (lf 909835984165224518) (lf 40133315338245)) (node (lf 101716168335525) (lf 954849990877544478) (lf 101716168335525) (lf 101716168335525)) (node (lf 128107668906183) (lf 1062938032275816462) (lf 128107668906183) (lf 128107668906183)) (node (lf 132506789404841) (lf 738668411999256590) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 113810124955783) (lf 117660831432790) (lf 113810124955783) (lf 113810124955783)) (node (lf 1071961176664227982) (lf 9150503889449974857772) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 131406606491851) (lf 141297579900954) (lf 131406606491851) (lf 131406606491851)) (node (lf 62129856946281) (lf 8560235087493820203028) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 963870386419859607) (lf 927820696531877904) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 16711622837) (lf 8855401025763917086774) (lf 16711622837) (lf 16711622837)) (node (lf 119311441649815) (lf 141300532674630) (lf 119311441649815) (lf 119311441649815)) (node (lf 1153060608667254972) (lf 7231871359099246788634) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 86441664369572614550765582) (lf 7600770212876601507868) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 2105529) (lf 1135026961321525338) (lf 2105529) (lf 2105529)) (node (lf 16980353229) (lf 7748326140072920563720) (lf 16980353229) (lf 16980353229)) (node (lf 3440925) (lf 945846089620799524) (lf 3440925) (lf 3440925)))) (node (node (node (lf 92918464454789) (lf 3473761) (lf 8707809069770579001418) (lf 92918464454789)) (node (lf 8560118009301034123400) (lf 783718702595293224) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 181425459019851) (lf 909815645347594260) (lf 181425459019851) (lf 181425459019851)) (node (lf 16040943819) (lf 8560235084195285319694) (lf 16040943819) (lf 16040943819))) (node (node (lf 87970662170760) (lf 7822122127965194256400) (lf 87970662170760) (lf 87970662170760)) (node (lf 16174686381) (lf 9150404811357684154414) (lf 16174686381) (lf 16174686381)) (node (lf 7583965261) (lf 90170758955044) (lf 7583965261) (lf 7583965261)) (node (lf 974931) (lf 8707556839604143472662) (lf 974931) (lf 974931))) (node (node (lf 7969822190145161576596) (lf 9150287705672744402968) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 8389107765) (lf 9150512912042392404040) (lf 8389107765) (lf 8389107765)) (node (lf 8120901705) (lf 1157552661676752978) (lf 8120901705) (lf 8120901705)) (node (lf 3260675) (lf 891797396534116378) (lf 3260675) (lf 3260675))) (node (node (lf 1319065) (lf 8855220867485170778140) (lf 1319065) (lf 1319065)) (node (lf 125907840344261) (lf 1157503178686709768) (lf 125907840344261) (lf 125907840344261)) (node (lf 1004422578034032798) (lf 747672312853348360) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3309863) (lf 7748524314949199642662) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 73733) (lf 3375425) (lf 1071947978699030566) (lf 73733)) (node (lf 1368103) (lf 7895963155152276619294) (lf 1368103) (lf 1368103)) (node (lf 127007486189767) (lf 1062938031873163272) (lf 127007486189767) (lf 127007486189767)) (node (lf 1876163) (lf 8781596009781667708936) (lf 1876163) (lf 1876163))) (node (node (lf 5167620113) (lf 3441009) (lf 1071972167954841682) (lf 5167620113)) (node (lf 1062952877965025444) (lf 8855364989270316662824) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 6241755205) (lf 1157552657650221078) (lf 6241755205) (lf 6241755205)) (node (lf 139104127393965) (lf 693635714394570772) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 117108525670533) (lf 7379472327789397770256) (lf 117108525670533) (lf 117108525670533)) (node (lf 12685058213) (lf 981880384734838830) (lf 12685058213) (lf 12685058213)) (node (lf 64327135043605) (lf 91270270599206) (lf 64327135043605) (lf 64327135043605)) (node (lf 69826975031351) (lf 8707754997987748134934) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 837756402579759242) (lf 7600842268271616311320) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 4228243487) (lf 9298276018015710412876) (lf 4228243487) (lf 4228243487)) (node (lf 12765570287955625000986) (lf 130852689199214) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3211535) (lf 7748380198661611896868) (lf 3211535) (lf 3211535)))) (node (node (node (lf 9597689991) (lf 3342663) (lf 945863681672626244) (lf 9597689991)) (node (lf 1035923583082487942) (lf 7896026205547059920926) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 40136939708425) (lf 747686058359308302) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040911015) (lf 675618017215954958) (lf 16040911015) (lf 16040911015))) (node (node (lf 1216014783430656015) (lf 3416479) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 97318524477583) (lf 7895990184446622285868) (lf 97318524477583) (lf 97318524477583)) (node (lf 61028197556295) (lf 945844442769276954) (lf 61028197556295) (lf 61028197556295)) (node (lf 132507192058063) (lf 7748515297854340235284) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1252047979033116695) (lf 819734305474789392) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 8120639543) (lf 9298239976024551850036) (lf 8120639543) (lf 8120639543)) (node (lf 990910679573102740) (lf 141300398473284) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 16913350874) (lf 1062931983351250966) (lf 16913350874) (lf 16913350874))) (node (node (lf 990895282853224596) (lf 7896134288639582126104) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 96718788214909369626001440) (lf 1080980467258097748) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 8389369947) (lf 8707529810309797806088) (lf 8389369947) (lf 8389369947)) (node (lf 3375385) (lf 891802893958037540) (lf 3375385) (lf 3375385)))) (node (node (node (lf 40134926016521) (lf 3342675) (lf 945864781184254022) (lf 40134926016521)) (node (lf 128104984289447) (lf 1080950780444147742) (lf 128104984289447) (lf 128104984289447)) (node (lf 119310502109321) (lf 88520216444942) (lf 119310502109321) (lf 119310502109321)) (node (lf 128108474212521) (lf 8707610878401625505806) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 7600770206283894702214) (lf 5756068777307456864272) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 7583703087) (lf 9150512896649229615148) (lf 7583703087) (lf 7583703087)) (node (lf 122609439662223) (lf 1157532867380150308) (lf 122609439662223) (lf 122609439662223)) (node (lf 111225898279995991998988336) (lf 945837293527777300) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 13745439023113) (lf 1116971880881782800) (lf 13745439023113) (lf 13745439023113)) (node (lf 4094124059) (lf 9150666024534118629430) (lf 4094124059) (lf 4094124059)) (node (lf 122609976533143) (lf 1157540566511796298) (lf 122609976533143) (lf 122609976533143)) (node (lf 1056893) (lf 747682208457998362) (lf 1056893) (lf 1056893))) (node (node (lf 7010483411371519295630) (lf 6641584557038233780252) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 9445588753034933305504) (lf 1135043453995942008) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 8523604059) (lf 7231862342004387381256) (lf 8523604059) (lf 8523604059)) (node (lf 3408159) (lf 1062939679932645412) (lf 3408159) (lf 3408159)))) (node (node (node (lf 110511187435657) (lf 3178857) (lf 8707908148962381332554) (lf 110511187435657)) (node (lf 163831125229612) (lf 7896026211044618059816) (lf 163831125229612) (lf 163831125229612)) (node (lf 129207314784459) (lf 1062938032678469652) (lf 129207314784459) (lf 129207314784459)) (node (lf 68727060930605) (lf 945833994992893966) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1220629) (lf 6198817656675055681552) (lf 1220629) (lf 1220629)) (node (lf 12550856885) (lf 9150485876150976970798) (lf 12550856885) (lf 12550856885)) (node (lf 7583965201) (lf 882796797234806822) (lf 7583965201) (lf 7583965201)) (node (lf 8389566549) (lf 7748371183765775745046) (lf 8389566549) (lf 8389566549))) (node (node (lf 32437673631771) (lf 6420178589958019465240) (lf 32437673631771) (lf 32437673631771)) (node (lf 12685107373) (lf 9150548940839411433544) (lf 12685107373) (lf 12685107373)) (node (lf 14564384969) (lf 115459526393938) (lf 14564384969) (lf 14564384969)) (node (lf 3326211) (lf 8707809043382299934746) (lf 3326211) (lf 3326211))) (node (node (lf 1315075283132653572) (lf 7527172387765978988572) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 125907571875973) (lf 1157507576733286408) (lf 125907571875973) (lf 125907571875973)) (node (lf 761937) (lf 8707745983091911983112) (lf 761937) (lf 761937)) (node (lf 3457321) (lf 891803993603883046) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 172037) (lf 3506497) (lf 8560181070686570725444) (lf 172037)) (node (lf 161631833489447) (lf 7895981169550786134046) (lf 161631833489447) (lf 161631833489447)) (node (lf 127008023109831) (lf 88519813791752) (lf 127008023109831) (lf 127008023109831)) (node (lf 128658297356482) (lf 1044909888126124040) (lf 128658297356482) (lf 128658297356482))) (node (node (lf 5167751173) (lf 3539313) (lf 1071984262448529512) (lf 5167751173)) (node (lf 1062952877965025444) (lf 8855401018067335692328) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 130306960629963) (lf 88520753315862) (lf 130306960629963) (lf 130306960629963)) (node (lf 9298240007368015970476) (lf 7453223277486374420500) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 954862087519273109) (lf 8855211853688846254096) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 103915996881045) (lf 9298276001523035996206) (lf 103915996881045) (lf 103915996881045)) (node (lf 119311307530437) (lf 909834887673495620) (lf 119311307530437) (lf 119311307530437)) (node (lf 66528306077785) (lf 8781559988681230073878) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 981886983952621706) (lf 7896026202248525037592) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 12819325103) (lf 9150548944137946316878) (lf 12819325103) (lf 12819325103)) (node (lf 14832853195) (lf 5460875831733246869512) (lf 14832853195) (lf 14832853195)) (node (lf 3440913) (lf 747687706016137252) (lf 3440913) (lf 3440913)))) (node (node (node (lf 10134610055) (lf 3457353) (lf 1044942873609175108) (lf 10134610055)) (node (lf 22542605918217) (lf 7600959365160463040542) (lf 22542605918217) (lf 22542605918217)) (node (lf 57730333745221) (lf 891801246435426318) (lf 57730333745221) (lf 57730333745221)) (node (lf 66528037642313) (lf 693632415725469710) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 113809185431691) (lf 3359103) (lf 113809185431691) (lf 113809185431691)) (node (lf 131404458746023) (lf 7896026213243641315372) (lf 131404458746023) (lf 131404458746023)) (node (lf 61029271330887) (lf 1062938033081122842) (lf 61029271330887) (lf 61029271330887)) (node (lf 131407143362735) (lf 882786898744475668) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 100615582834823) (lf 8043681215233716191248) (lf 100615582834823) (lf 100615582834823)) (node (lf 8120639529) (lf 7896107283534492270646) (lf 8120639529) (lf 8120639529)) (node (lf 47834326425623) (lf 1157540566243360838) (lf 47834326425623) (lf 47834326425623)) (node (lf 138554170359994) (lf 6125057707475405668378) (lf 138554170359994) (lf 138554170359994))) (node (node (lf 52228882915351) (lf 963853891597418520) (lf 52228882915351) (lf 52228882915351)) (node (lf 1564833) (lf 1080981566769725526) (lf 1564833) (lf 1564833)) (node (lf 8389369885) (lf 5682272789415183171592) (lf 8389369885) (lf 8389369885)) (node (lf 3490073) (lf 8707773020082839044132) (lf 3490073) (lf 3490073)))) (node (node (node (lf 9740205152083120300036) (lf 3359063) (lf 1044943973120802886) (lf 9740205152083120300036)) (node (lf 97318121808009) (lf 8043555127638289121320) (lf 97318121808009) (lf 97318121808009)) (node (lf 1044945627757707400) (lf 725162013311025172) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 8855486620552901755048) (lf 8560172033800502018062) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 7600842271574514024582) (lf 7526956208386795044880) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 7583703081) (lf 9150666019036560490540) (lf 7583703081) (lf 7583703081)) (node (lf 999912930287337614) (lf 1157536165915082788) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 132507192107185) (lf 1062930883839623188) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 84628054252200188107210760) (lf 6346382606463792283672) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1548475) (lf 1080966173606936634) (lf 1548475) (lf 1548475)) (node (lf 972895731106496662) (lf 1157554860163170378) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 2105593) (lf 8781532969282489057306) (lf 2105593) (lf 2105593))) (node (node (lf 8191210140627843072142) (lf 7527046286976412385308) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1728707) (lf 107762945105988) (lf 1728707) (lf 1728707)) (node (lf 6375989279) (lf 738665113598590984) (lf 6375989279) (lf 6375989279)) (node (lf 3227941) (lf 7305793449980110340134) (lf 3227941) (lf 3227941)))) (node (node (node (lf 7379382255801213173892) (lf 3342697) (lf 1062960570653573194) (lf 7379382255801213173892)) (node (lf 1417261) (lf 7527172394363048755240) (lf 1417261) (lf 1417261)) (node (lf 8634058124478226456770) (lf 88520619114516) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1639371844329504812) (lf 1062927585170522126) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 46732801155093) (lf 7526983229984559317008) (lf 46732801155093) (lf 46732801155093)) (node (lf 1523894) (lf 9298077843139431333934) (lf 1523894) (lf 1523894)) (node (lf 1522266157846528083) (lf 909818394999078950) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 68727597867061) (lf 7231871356900223533078) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1270064574955225115) (lf 7895918115857467949080) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 12685058205) (lf 1117002667207360584) (lf 12685058205) (lf 12685058205)) (node (lf 16711885013) (lf 1157554862176436328) (lf 16711885013) (lf 16711885013)) (node (lf 3482023) (lf 8707908122574102265882) (lf 3482023) (lf 3482023))) (node (node (lf 95119098552453) (lf 918820094346887196) (lf 95119098552453) (lf 95119098552453)) (node (lf 7822338331541218279556) (lf 747686057956655112) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1827037) (lf 7453376393276635529224) (lf 1827037) (lf 1827037)) (node (lf 3195179) (lf 909818392113397798) (lf 3195179) (lf 3195179)))))) (node (node (node (node (node (lf 1138821) (lf 3457327) (lf 8707908129171172032550) (lf 1138821)) (node (lf 99517413499013) (lf 1116978477951549468) (lf 99517413499013) (lf 99517413499013)) (node (lf 47834058006599) (lf 1157533965012746248) (lf 47834058006599) (lf 47834058006599)) (node (lf 2105565) (lf 7748542312855034740744) (lf 2105565) (lf 2105565))) (node (node (lf 10403045515) (lf 3211631) (lf 8781695129655400267858) (lf 10403045515)) (node (lf 892973) (lf 9150485872852442087464) (lf 892973) (lf 892973)) (node (lf 1679437) (lf 747686058896179222) (lf 1679437) (lf 1679437)) (node (lf 139104396091621) (lf 7231799298206673846292) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 10182981059645553156100) (lf 6346436645261274316816) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 64324987297813) (lf 9150512897748741242926) (lf 64324987297813) (lf 64324987297813)) (node (lf 119861130453186) (lf 1157552658723962918) (lf 119861130453186) (lf 119861130453186)) (node (lf 8121147447) (lf 747680009434742806) (lf 8121147447) (lf 8121147447))) (node (node (lf 120407194837147) (lf 6715371531134182948888) (lf 120407194837147) (lf 120407194837147)) (node (lf 9298010295745849426076) (lf 954875279644983372) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 1794139) (lf 127554154315880) (lf 1794139) (lf 1794139)) (node (lf 3211529) (lf 1062934182374506522) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4630814725) (lf 3227973) (lf 7748542345840383574084) (lf 4630814725)) (node (lf 100616656707719) (lf 7895990176750040891422) (lf 100616656707719) (lf 100616656707719)) (node (lf 8486430125394151096454) (lf 1157506477624295438) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15906676901) (lf 7231790287708884205582) (lf 15906676901) (lf 15906676901))) (node (node (lf 1207006484530167812) (lf 3449251) (lf 129750291873900) (lf 1207006484530167812)) (node (lf 7449468967) (lf 9298239969427482083368) (lf 7449468967) (lf 7449468967)) (node (lf 129757137707210) (lf 747686059164614682) (lf 129757137707210) (lf 129757137707210)) (node (lf 69826572574767) (lf 7453232284685629177876) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 30238650343447) (lf 7822203192758487072784) (lf 30238650343447) (lf 30238650343447)) (node (lf 12416639127) (lf 900818889976905780) (lf 12416639127) (lf 12416639127)) (node (lf 119311307415701) (lf 1157552660737228868) (lf 119311307415701) (lf 119311307415701)) (node (lf 113643749955257345633878072) (lf 8781596017478249103382) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 85837127663781805736280084) (lf 7822320290746845429784) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 860289795624386718) (lf 1117005965742243918) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 14967070875) (lf 5534689829625983565832) (lf 14967070875) (lf 14967070875)) (node (lf 3227925) (lf 8781532974780047196196) (lf 3227925) (lf 3227925)))) (node (node (node (lf 13356032135) (lf 3244363) (lf 107760059318340) (lf 13356032135)) (node (lf 89464347826477860678582280) (lf 9298077834343338311710) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 119310502125765) (lf 1157540562485264398) (lf 119310502125765) (lf 119310502125765)) (node (lf 1621361844068098088) (lf 7453223274187839537166) (lf 1621361844068098088) (lf 1621361844068098088))) (node (node (lf 96217938911371) (lf 109964250038344) (lf 96217938911371) (lf 96217938911371)) (node (lf 1071953480082833550) (lf 7600977387255553949740) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 122609439695047) (lf 84670314455066) (lf 122609439695047) (lf 122609439695047)) (node (lf 1080995317645164718) (lf 7748542319452104507412) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 118209782145159) (lf 918813497277120528) (lf 118209782145159) (lf 118209782145159)) (node (lf 16711622839) (lf 7896134305132256542774) (lf 16711622839) (lf 16711622839)) (node (lf 103367511432038939215052822) (lf 1071965573770756166) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 114852675792886373586534460) (lf 8781388854094412939290) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 86441664234464075638292494) (lf 6346391615862070296604) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 2105533) (lf 9298239996915272777818) (lf 2105533) (lf 2105533)) (node (lf 14832804045) (lf 675614718815289352) (lf 14832804045) (lf 14832804045)) (node (lf 3293467) (lf 8707809048879858073636) (lf 3293467) (lf 3293467)))) (node (node (node (lf 92919001325703) (lf 3375457) (lf 1071965570885075014) (lf 92919001325703)) (node (lf 128104984289417) (lf 8855220874082240544808) (lf 128104984289417) (lf 128104984289417)) (node (lf 1486237360290627659) (lf 1157516373631746068) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 1941739) (lf 891790799464349710) (lf 1941739) (lf 1941739))) (node (node (lf 5435957257) (lf 6420169578360718196752) (lf 5435957257) (lf 5435957257)) (node (lf 16174686383) (lf 7600878309163263246382) (lf 16174686383) (lf 16174686383)) (node (lf 7583965263) (lf 1157554857613033508) (lf 7583965263) (lf 7583965263)) (node (lf 1153054011597586608) (lf 7231817313704694988822) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 101715094446217) (lf 7895909108658213191704) (lf 101715094446217) (lf 101715094446217)) (node (lf 4094124061) (lf 918844283602698312) (lf 4094124061) (lf 4094124061)) (node (lf 5973385289) (lf 111061479899210) (lf 5973385289) (lf 5973385289)) (node (lf 3219847) (lf 8707755000186771390490) (lf 3219847) (lf 3219847))) (node (node (lf 270353) (lf 7527055294175667142684) (lf 270353) (lf 270353)) (node (lf 1459212463588810756) (lf 17247928353) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 14967038159) (lf 8707610875103090622472) (lf 14967038159) (lf 14967038159)) (node (lf 3211559) (lf 882796794214907942) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1597579) (lf 3473723) (lf 1062940779310055462) (lf 1597579)) (node (lf 1026915284316102788) (lf 6715371534432717832222) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 179226167279687) (lf 1157540562082611208) (lf 179226167279687) (lf 179226167279687)) (node (lf 1153043565163249824) (lf 909801899438981128) (lf 1153043565163249824) (lf 1153043565163249824))) (node (node (lf 1946296325) (lf 3342703) (lf 1062964968565866578) (lf 1946296325)) (node (lf 130304007577765) (lf 9298077839840896450600) (lf 130304007577765) (lf 130304007577765)) (node (lf 6241755211) (lf 909815645481811990) (lf 6241755211) (lf 6241755211)) (node (lf 132507057627309) (lf 675621315885056020) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 99516071190661) (lf 7822176171160722800656) (lf 99516071190661) (lf 99516071190661)) (node (lf 93091568025198314593222676) (lf 9150548926545760272430) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 64327135158293) (lf 1157555957258895398) (lf 64327135158293) (lf 64327135158293)) (node (lf 8523800663) (lf 8707745990788493377558) (lf 8523800663) (lf 8523800663))) (node (node (lf 102815008776331) (lf 7527046284777389129752) (lf 102815008776331) (lf 102815008776331)) (node (lf 4228309039) (lf 9150666036628746534988) (lf 4228309039) (lf 4228309039)) (node (lf 50033349713947) (lf 129753177571436) (lf 50033349713947) (lf 50033349713947)) (node (lf 3244301) (lf 7231871364596804927524) (lf 3244301) (lf 3244301)))) (node (node (node (lf 11074183301) (lf 3211591) (lf 8560235113882099269700) (lf 11074183301)) (node (lf 127005875364007) (lf 783713205037154334) (lf 127005875364007) (lf 127005875364007)) (node (lf 44535120453701) (lf 1157509776159227918) (lf 44535120453701) (lf 44535120453701)) (node (lf 15638257863) (lf 7231799294908138962958) (lf 15638257863) (lf 15638257863))) (node (node (lf 43433863553039) (lf 3219847) (lf 43433863553039) (lf 43433863553039)) (node (lf 61026049777679) (lf 7527055302971760164908) (lf 61026049777679) (lf 61026049777679)) (node (lf 61028331806795) (lf 1157533966220705818) (lf 61028331806795) (lf 61028331806795)) (node (lf 1648379043718479918) (lf 747678909788897300) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 1252030385236410391) (lf 810727106220032016) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 855785096552431766) (lf 954862085505450036) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 990910679573217428) (lf 107762944999492) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 1153058409375531192) (lf 1044917584707518486) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 990879889489084564) (lf 7896125281440327368728) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 499769) (lf 981901275455766612) (lf 499769) (lf 499769)) (node (lf 14698504347) (lf 7305577260705321746440) (lf 14698504347) (lf 14698504347)) (node (lf 3211543) (lf 8560181053094384680996) (lf 3211543) (lf 3211543)))) (node (node (node (lf 40133852209157) (lf 3359055) (lf 909835984299442246) (lf 40133852209157)) (node (lf 92919941079177) (lf 8855401012569777553438) (lf 92919941079177) (lf 92919941079177)) (node (lf 119310502125705) (lf 1157554856136638478) (lf 119310502125705) (lf 119310502125705)) (node (lf 128108608430249) (lf 738668412133474318) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 113811198697607) (lf 131954482593904) (lf 113811198697607) (lf 113811198697607)) (node (lf 3288719405) (lf 9298077842039919706156) (lf 3288719405) (lf 3288719405)) (node (lf 122609439694991) (lf 747687708901818404) (lf 122609439694991) (lf 122609439694991)) (node (lf 62129856946257) (lf 8707809040083765051412) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 963870386017198214) (lf 954842294296150032) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 12416524441) (lf 9150548930943806783542) (lf 12416524441) (lf 12416524441)) (node (lf 122609976631495) (lf 108862456643654) (lf 122609976631495) (lf 122609976631495)) (node (lf 14093889002893308837950) (lf 7748380193164053757978) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 87421577519247) (lf 7822131141761518780444) (lf 87421577519247) (lf 87421577519247)) (node (lf 1450145) (lf 9298276037806919712880) (lf 1450145) (lf 1450145)) (node (lf 14832738461) (lf 8559982879317617229832) (lf 14832738461) (lf 14832738461)) (node (lf 3490077) (lf 1044925281288912932) (lf 3490077) (lf 3490077)))) (node (node (node (lf 92919001325701) (lf 3490145) (lf 8781596046065551425610) (lf 92919001325701)) (node (lf 8560118009301034107016) (lf 7379508369780556333096) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 120410416455883) (lf 945844442366623764) (lf 120410416455883) (lf 120410416455883)) (node (lf 1925323) (lf 8707809036785230168078) (lf 1925323) (lf 1925323))) (node (node (lf 96767761850510) (lf 7895909104260166680592) (lf 96767761850510) (lf 96767761850510)) (node (lf 11879653521) (lf 819750798149206062) (lf 11879653521) (lf 11879653521)) (node (lf 5436448785) (lf 141298250973220) (lf 5436448785) (lf 5436448785)) (node (lf 8389599349) (lf 693636813771980822) (lf 8389599349) (lf 8389599349))) (node (node (lf 7969822190145161576584) (lf 702645113209454616) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 8389107757) (lf 927851482857455688) (lf 8389107757) (lf 8389107757)) (node (lf 5973286937) (lf 1062964971585765458) (lf 5973286937) (lf 5973286937)) (node (lf 3285391) (lf 909811794909413402) (lf 3285391) (lf 3285391))) (node (node (lf 1319057) (lf 7896026204447548293148) (lf 1319057) (lf 1319057)) (node (lf 112713432342661) (lf 725160912994074632) (lf 112713432342661) (lf 112713432342661)) (node (lf 778329) (lf 7305793433487435923464) (lf 778329) (lf 778329)) (node (lf 3326247) (lf 8707755006783841157158) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1409359877) (lf 3408193) (lf 91267384901670) (lf 1409359877)) (node (lf 30239724216359) (lf 9297915704756752678942) (lf 30239724216359) (lf 30239724216359)) (node (lf 113812943986823) (lf 1157554855733985288) (lf 113812943986823) (lf 113812943986823)) (node (lf 1925351) (lf 945830696323792904) (lf 1925351) (lf 1925351))) (node (node (lf 5167751185) (lf 3457393) (lf 115456640712786) (lf 5167751185)) (node (lf 129754184655012) (lf 9150512894450206359592) (lf 129754184655012) (lf 129754184655012)) (node (lf 7315497029) (lf 1157554856673509398) (lf 7315497029) (lf 7315497029)) (node (lf 9298240007368016167116) (lf 6125057704176870785044) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 117110136348821) (lf 7527046280379342618640) (lf 117110136348821) (lf 117110136348821)) (node (lf 12685058197) (lf 9150666020136072118318) (lf 12685058197) (lf 12685058197)) (node (lf 102762089264516544363790356) (lf 141298385207334) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 66528440393833) (lf 7748542320551616135190) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 981871590655615114) (lf 7895990173451506008088) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 8523341871) (lf 1117004866230616140) (lf 8523341871) (lf 8523341871)) (node (lf 121510733439179) (lf 141303217045614) (lf 121510733439179) (lf 121510733439179)) (node (lf 3244303) (lf 8560036937906308562980) (lf 3244303) (lf 3244303)))) (node (node (node (lf 10134560903) (lf 3375433) (lf 945863681806843972) (lf 10134560903)) (node (lf 1035927981128999046) (lf 8855256897381701435422) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 57729796874311) (lf 1157516373229092878) (lf 57729796874311) (lf 57729796874311)) (node (lf 15503777959) (lf 675618017350172686) (lf 15503777959) (lf 15503777959))) (node (node (lf 1216014783430770703) (lf 3441021) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 131403519221927) (lf 8855220876281263800364) (lf 131403519221927) (lf 131403519221927)) (node (lf 43435743043599) (lf 1157540563290570778) (lf 43435743043599) (lf 43435743043599)) (node (lf 132507192058031) (lf 8707745989688981749780) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 87421443301511) (lf 7896044212248988041232) (lf 87421443301511) (lf 87421443301511)) (node (lf 3825639465) (lf 1080962875072053300) (lf 3825639465) (lf 3825639465)) (node (lf 1761367) (lf 909835987185123398) (lf 1761367) (lf 1761367)) (node (lf 16913350842) (lf 1071939182471790614) (lf 16913350842) (lf 16913350842))) (node (node (lf 1302559) (lf 927825094578389016) (lf 1302559) (lf 1302559)) (node (lf 1564861) (lf 1117009264277127252) (lf 1564861) (lf 1564861)) (node (lf 6241869853) (lf 8781316786604770230280) (lf 6241869853) (lf 6241869853)) (node (lf 3408153) (lf 891802894092255268) (lf 3408153) (lf 3408153)))) (node (node (node (lf 40134926082057) (lf 3391829) (lf 945864781318471750) (lf 40134926082057)) (node (lf 101716168335497) (lf 1116979577463177246) (lf 101716168335497) (lf 101716168335497)) (node (lf 128106595131529) (lf 141296774578190) (lf 128106595131529) (lf 128106595131529)) (node (lf 132506789159081) (lf 747675611254013966) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 7600842263877932630150) (lf 5829855753602429288464) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 3288702993) (lf 9298086849239174463532) (lf 3288702993) (lf 3288702993)) (node (lf 131405532684431) (lf 891802896977936420) (lf 131405532684431) (lf 131405532684431)) (node (lf 111225898279995991730552880) (lf 1044916485195890708) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 31337759301653) (lf 1134986279391297552) (lf 31337759301653) (lf 31337759301653)) (node (lf 4228341787) (lf 1080963974583681078) (lf 4228341787) (lf 4228341787)) (node (lf 999917878962176198) (lf 1044946175029739594) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 1056889) (lf 7305793443383040573466) (lf 1056889) (lf 1056889))) (node (node (lf 8191075032088930599054) (lf 7379454319987958022172) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1614019) (lf 88519813898248) (lf 1614019) (lf 1614019)) (node (lf 6376087583) (lf 7453223270889304653832) (lf 6376087583) (lf 6376087583)) (node (lf 3522847) (lf 1071946879053185060) (lf 3522847) (lf 3522847)))) (node (node (node (lf 110512261177481) (lf 3211625) (lf 1044946172009840714) (lf 110512261177481)) (node (lf 19998818348) (lf 8855256902879259574312) (lf 19998818348) (lf 19998818348)) (node (lf 120410282221707) (lf 1071945231933227028) (lf 120410282221707) (lf 120410282221707)) (node (lf 62129722466349) (lf 8707908115977032499214) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 15944596496389) (lf 6346391609265000529936) (lf 15944596496389) (lf 15944596496389)) (node (lf 12483739828) (lf 900815591442022446) (lf 12483739828) (lf 12483739828)) (node (lf 1728595) (lf 1157532867514368038) (lf 1728595) (lf 1728595)) (node (lf 8389566517) (lf 8707601875600417259542) (lf 8389566517) (lf 8389566517))) (node (node (lf 50029859676187) (lf 7379409281792660979736) (lf 50029859676187) (lf 50029859676187)) (node (lf 12685107357) (lf 963880279876485192) (lf 12685107357) (lf 12685107357)) (node (lf 16711885015) (lf 141301337981010) (lf 16711885015) (lf 16711885015)) (node (lf 3350935) (lf 8781596019677272358938) (lf 3350935) (lf 3350935))) (node (node (lf 1315079681179164676) (lf 9150485866255372320796) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 125908377247941) (lf 725164211529007112) (lf 125908377247941) (lf 125908377247941)) (node (lf 729169) (lf 8781532959386884407304) (lf 729169) (lf 729169)) (node (lf 3506473) (lf 8560199068592405823526) (lf 3506473) (lf 3506473))))) (node (node (node (node (lf 303109) (lf 3522881) (lf 8707755023276515573828) (lf 303109)) (node (lf 161631833538599) (lf 8043555122140730982430) (lf 161631833538599) (lf 161631833538599)) (node (lf 118211393151111) (lf 141296371925000) (lf 118211393151111) (lf 118211393151111)) (node (lf 15906709733) (lf 1062924286769856520) (lf 15906709733) (lf 15906709733))) (node (node (lf 5167751197) (lf 3252619) (lf 1071984262582747240) (lf 5167751197)) (node (lf 1433647) (lf 9150548923247225389096) (lf 1433647) (lf 1433647)) (node (lf 130306960629957) (lf 141297311449110) (lf 130306960629957) (lf 130306960629957)) (node (lf 9298226494919463764140) (lf 8781388850795878055956) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 954862087250813060) (lf 774698309201002512) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 846777897163456660) (lf 1116988373556199470) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 119311307530389) (lf 1157536168062566468) (lf 119311307530389) (lf 119311307530389)) (node (lf 66528306077753) (lf 909809595886157846) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1286173) (lf 8855256894083166552088) (lf 1286173) (lf 1286173)) (node (lf 12819325087) (lf 963883578411368526) (lf 12819325087) (lf 12819325087)) (node (lf 14832853147) (lf 7231763262812585050120) (lf 14832853147) (lf 14832853147)) (node (lf 3457297) (lf 7305793448880598712356) (lf 3457297) (lf 3457297)))) (node (node (node (lf 11208351879) (lf 3490121) (lf 1062957271984472132) (lf 11208351879)) (node (lf 57727112241189) (lf 7896107270340352737310) (lf 57727112241189) (lf 57727112241189)) (node (lf 57729259970569) (lf 1157533965415399438) (lf 57729259970569) (lf 57729259970569)) (node (lf 66528037642281) (lf 693632415859687438) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 96216999387271) (lf 3383707) (lf 96216999387271) (lf 96216999387271)) (node (lf 131403384938639) (lf 8855256905078282829868) (lf 131403384938639) (lf 131403384938639)) (node (lf 52232104501263) (lf 1071945232335880218) (lf 52232104501263) (lf 52232104501263)) (node (lf 1080995317913796814) (lf 8560181044298291658772) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 118207768879239) (lf 9150485859658302554128) (lf 118207768879239) (lf 118207768879239)) (node (lf 8120639513) (lf 8855337975369133785142) (lf 8120639513) (lf 8120639513)) (node (lf 65426781003799) (lf 1044943976006484038) (lf 65426781003799) (lf 65426781003799)) (node (lf 15705260218) (lf 7231862351899992031258) (lf 15705260218) (lf 15705260218))) (node (node (lf 52228882915343) (lf 9150666008041444212760) (lf 52228882915343) (lf 52228882915343)) (node (lf 2105535) (lf 9298276023513268551766) (lf 2105535) (lf 2105535)) (node (lf 14832853205) (lf 7231799291609604079624) (lf 14832853205) (lf 14832853205)) (node (lf 3522841) (lf 8781559996377811468324) (lf 3522841) (lf 3522841)))) (node (node (node (lf 9740205152083657170948) (lf 3359067) (lf 8781713137456840015942) (lf 9740205152083657170948)) (node (lf 128104984289445) (lf 8855211866882985787432) (lf 128104984289445) (lf 128104984289445)) (node (lf 1044953874296258696) (lf 1157507577538592788) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 9150634525732254580904) (lf 8781532962685419290638) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 1187857) (lf 7600743184681767469072) (lf 1187857) (lf 1187857)) (node (lf 7583703057) (lf 9298239971626505338924) (lf 7583703057) (lf 7583703057)) (node (lf 1071970524325265550) (lf 945846092506480676) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 132507192074417) (lf 1071938082960162836) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 84628054252200188107194376) (lf 6862891440528599253016) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12819325083) (lf 1116994970625966138) (lf 12819325083) (lf 12819325083)) (node (lf 999917878962077846) (lf 1071967772794011722) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 2105585) (lf 882790197145141274) (lf 2105585) (lf 2105585))) (node (node (lf 1318945) (lf 7600833263271384809500) (lf 1318945) (lf 1318945)) (node (lf 1613893) (lf 108862456733766) (lf 1613893) (lf 1613893)) (node (lf 8523603999) (lf 7231871349203642138632) (lf 8523603999) (lf 8523603999)) (node (lf 3260709) (lf 7453367402570055188518) (lf 3260709) (lf 3260709)))) (node (node (node (lf 7379454313395251101828) (lf 3178861) (lf 1071967769774112842) (lf 7379454313395251101828)) (node (lf 401453) (lf 7600959370658021179432) (lf 401453) (lf 401453)) (node (lf 8043708269824413548682) (lf 141297177247764) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1639378441399271468) (lf 1062927585304739854) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 46732801187861) (lf 7600770206279531741200) (lf 46732801187861) (lf 46732801187861)) (node (lf 1482805) (lf 918829989951537198) (lf 1482805) (lf 1482805)) (node (lf 120410953392339) (lf 1157536166049300518) (lf 120410953392339) (lf 120410953392339)) (node (lf 66528305913909) (lf 7305658333195195957270) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1270064576834273307) (lf 8855148807692109463576) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 16980091061) (lf 1135017065716875336) (lf 16980091061) (lf 16980091061)) (node (lf 14564368537) (lf 1071984265468428392) (lf 14564368537) (lf 14564368537)) (node (lf 3514795) (lf 1044919783730774042) (lf 3514795) (lf 3514795))) (node (node (lf 125905692598437) (lf 8855364982673246896156) (lf 125905692598437) (lf 125905692598437)) (node (lf 8412634141899923931268) (lf 1157516372826439688) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1827033) (lf 7748524298456525225992) (lf 1827033) (lf 1827033)) (node (lf 3244331) (lf 8707809049979369701414) (lf 3244331) (lf 3244331)))))) (node (node (node (node (node (lf 1597573) (lf 3391797) (lf 1044926380800540710) (lf 1597573)) (node (lf 125906229502117) (lf 1134992876461064220) (lf 125906229502117) (lf 125906229502117)) (node (lf 1468220762757857351) (lf 909815644542287880) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1810593) (lf 8560199052099731406856) (lf 1810593) (lf 1810593))) (node (node (lf 13624270987) (lf 3244399) (lf 1044950570056351826) (lf 13624270987)) (node (lf 3288703013) (lf 9298059825442386935848) (lf 3288703013) (lf 3288703013)) (node (lf 5436448843) (lf 882794047717539862) (lf 5436448843) (lf 5436448843)) (node (lf 132507057823949) (lf 7453160227091591118868) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 86321931657349) (lf 6420223621556246741008) (lf 86321931657349) (lf 86321931657349)) (node (lf 11363464596172608667668) (lf 9298086850338686091310) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 1744981) (lf 1062940782329954342) (lf 1744981) (lf 1744981)) (node (lf 69827109511255) (lf 7305793441184017317910) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 102814874558603) (lf 7379454317788934766616) (lf 102814874558603) (lf 102814874558603)) (node (lf 4228341815) (lf 8855401037858544992332) (lf 4228341815) (lf 4228341815)) (node (lf 51133398212635) (lf 141302814392424) (lf 51133398212635) (lf 51133398212635)) (node (lf 3293449) (lf 1071941381495046170) (lf 3293449) (lf 3293449)))) (node (node (node (lf 10000343173) (lf 3293509) (lf 8560199085085080240196) (lf 10000343173)) (node (lf 127005875314855) (lf 8043564129339985739806) (lf 127005875314855) (lf 127005875314855)) (node (lf 8486466154191170060422) (lf 725162012908371982) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15369543845) (lf 7748299121773691174926) (lf 15369543845) (lf 15369543845))) (node (node (lf 1171471) (lf 3473785) (lf 130849803501678) (lf 1171471)) (node (lf 4228243471) (lf 1080956278002286632) (lf 4228243471) (lf 4228243471)) (node (lf 129757137707204) (lf 882794047985975322) (lf 129757137707204) (lf 129757137707204)) (node (lf 62129856700463) (lf 7748380189865518874644) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 47830836387863) (lf 7895990169053459496976) (lf 47830836387863) (lf 47830836387863)) (node (lf 12819292327) (lf 918833288486420532) (lf 12819292327) (lf 12819292327)) (node (lf 121510330671253) (lf 1062957275004371012) (lf 121510330671253) (lf 121510330671253)) (node (lf 140754200363224) (lf 945838392905187350) (lf 140754200363224) (lf 140754200363224))) (node (node (lf 103914386186389) (lf 7896107267041817853976) (lf 103914386186389) (lf 103914386186389)) (node (lf 516157) (lf 1135020364251758670) (lf 516157) (lf 516157)) (node (lf 14698569931) (lf 6051198663690790535176) (lf 14698569931) (lf 14698569931)) (node (lf 3277077) (lf 882795694703280164) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1122313) (lf 3260747) (lf 8560199086184591867974) (lf 1122313)) (node (lf 89464347826477860678565896) (lf 7896134291938117009438) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 128106595147973) (lf 1044923633766301710) (lf 128106595147973) (lf 128106595147973)) (node (lf 1621357445551554600) (lf 8560027918612425900046) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 113810124955787) (lf 1117004870861127756) (lf 113810124955787) (lf 113810124955787)) (node (lf 1071961176731410574) (lf 7822338316140471222316) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 131405532717255) (lf 88521021767706) (lf 131405532717255) (lf 131405532717255)) (node (lf 1076488969238724782) (lf 909808496374530068) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 819742003801809030) (lf 7896134284241535614992) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 12416622761) (lf 927841587252805686) (lf 12416622761) (lf 12416622761)) (node (lf 119311441748167) (lf 1157555959406379078) (lf 119311441748167) (lf 119311441748167)) (node (lf 16980484317) (lf 738675009069023258) (lf 16980484317) (lf 16980484317))) (node (node (lf 86441664369572614550798358) (lf 6420178592157042720796) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1515697) (lf 1080983765792981082) (lf 1515697) (lf 1515697)) (node (lf 16980353237) (lf 6051225685288554807304) (lf 16980353237) (lf 16980353237)) (node (lf 3375389) (lf 8781596025174830497828) (lf 3375389) (lf 3375389)))) (node (node (node (lf 110511187370119) (lf 3408225) (lf 108859570946118) (lf 110511187370119)) (node (lf 6789194545579406164104) (lf 9150368779262130241576) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 181424653697099) (lf 882794047583322132) (lf 181424653697099) (lf 181424653697099)) (node (lf 15906726091) (lf 909805197839646734) (lf 15906726091) (lf 15906726091))) (node (node (lf 82209907429036952849072136) (lf 7379400270195359711248) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 11879686313) (lf 7896026214343152943150) (lf 11879686313) (lf 11879686313)) (node (lf 5436465169) (lf 1071946882073083940) (lf 5436465169) (lf 5436465169)) (node (lf 974965) (lf 7748326147769501958166) (lf 974965) (lf 974965))) (node (node (lf 6789122479188201341064) (lf 8043483061248158040088) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 8389107771) (lf 7896134315027861192776) (lf 8389107771) (lf 8389107771)) (node (lf 8120901717) (lf 141300801126474) (lf 8120901717) (lf 8120901717)) (node (lf 3227907) (lf 8781541976481743814682) (lf 3227907) (lf 3227907))) (node (node (lf 1319071) (lf 7600842270470639566876) (lf 1319071) (lf 1319071)) (node (lf 1459212463857246212) (lf 17247944737) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 14967038111) (lf 8781397851398063046664) (lf 14967038111) (lf 14967038111)) (node (lf 3227943) (lf 882796794349125670) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 106661890015364) (lf 3506491) (lf 1062940779444273190) (lf 106661890015364)) (node (lf 1026919682362613892) (lf 7379454321087469649950) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 179226167328839) (lf 1044923633363648520) (lf 179226167328839) (lf 179226167328839)) (node (lf 1892581) (lf 8560235080896750436360) (lf 1892581) (lf 1892581))) (node (node (lf 5167521797) (lf 3375473) (lf 1062964968700084306) (lf 5167521797)) (node (lf 130304812884133) (lf 918826691416653864) (lf 130304812884133) (lf 130304812884133)) (node (lf 7315497035) (lf 945844442500841494) (lf 7315497035) (lf 7315497035)) (node (lf 139104127590605) (lf 7231817312605183361044) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 117108257235077) (lf 756683910691487760) (lf 117108257235077) (lf 117108257235077)) (node (lf 12416622757) (lf 963865986225324078) (lf 12416622757) (lf 12416622757)) (node (lf 64327672045637) (lf 91270270582822) (lf 64327672045637) (lf 64327672045637)) (node (lf 8523800631) (lf 882787998121885718) (lf 8523800631) (lf 8523800631))) (node (node (lf 120407194820747) (lf 7895981166252251250712) (lf 120407194820747) (lf 120407194820747)) (node (lf 4228309023) (lf 9298239989218691383372) (lf 4228309023) (lf 4228309023)) (node (lf 12765570287955625001034) (lf 141303082827884) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3293453) (lf 7305658340891777351716) (lf 3293453) (lf 3293453)))) (node (node (node (lf 13221666949) (lf 3227975) (lf 8707809066472044118084) (lf 13221666949)) (node (lf 819750800968704134) (lf 810734802801426462) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 48933166964805) (lf 738678859104550926) (lf 48933166964805) (lf 48933166964805)) (node (lf 15638257831) (lf 7748308128972945932302) (lf 15638257831) (lf 15638257831))) (node (node (lf 43433863667727) (lf 3375485) (lf 43433863667727) (lf 43433863667727)) (node (lf 61027123585039) (lf 7600842279266732589100) (lf 61027123585039) (lf 61027123585039)) (node (lf 44535523139599) (lf 909815645750247450) (lf 44535523139599) (lf 44535523139599)) (node (lf 1648386740299874350) (lf 747678909923115028) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 1252047977422454807) (lf 7379517363785671557136) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 3825655861) (lf 963869284760207412) (lf 3825655861) (lf 3825655861)) (node (lf 972894631594852500) (lf 141300398456900) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 16980336827) (lf 1044917584841736214) (lf 16980336827) (lf 16980336827))) (node (node (lf 8117414157133615939732) (lf 918817895323631640) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 499745) (lf 9150666041026793046100) (lf 499745) (lf 499745)) (node (lf 8191345281055680184474) (lf 7748299118475156291592) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3277079) (lf 8707755005684329529380) (lf 3277079) (lf 3277079)))) (node (node (node (lf 22541666230281) (lf 3457359) (lf 8560235114981610897478) (lf 22541666230281)) (node (lf 128104447402149) (lf 963857190132301854) (lf 128104447402149) (lf 128104447402149)) (node (lf 128106595147913) (lf 1071945231530573838) (lf 128106595147913) (lf 128106595147913)) (node (lf 132506789388489) (lf 7231871352502177021966) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 113811198828687) (lf 136352529105016) (lf 113811198828687) (lf 113811198828687)) (node (lf 3288719401) (lf 918828890439909420) (lf 3288719401) (lf 3288719401)) (node (lf 131405532717199) (lf 1157516374705487908) (lf 131405532717199) (lf 131405532717199)) (node (lf 62129856946225) (lf 8781596016378737475604) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 963870386419851398) (lf 963849493550907408) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 16711622825) (lf 9298122883533751631926) (lf 16711622825) (lf 16711622825)) (node (lf 122609976631447) (lf 141300532691014) (lf 122609976631447) (lf 122609976631447)) (node (lf 2105473) (lf 8707610884998695272474) (lf 2105473) (lf 2105473))) (node (node (lf 122606218076303) (lf 7895918118056491204636) (lf 122606218076303) (lf 122606218076303)) (node (lf 2105521) (lf 1117024657439916144) (lf 2105521) (lf 2105521)) (node (lf 6376087639) (lf 693629117190586376) (lf 6376087639) (lf 6376087639)) (node (lf 3522845) (lf 1044925281423130660) (lf 3522845) (lf 3522845)))) (node (node (node (lf 110512261111941) (lf 3514795) (lf 945866980207509578) (lf 110512261111941)) (node (lf 3959808045) (lf 7822230227550390878248) (lf 3959808045) (lf 3959808045)) (node (lf 129206509478091) (lf 1044923634168954900) (lf 129206509478091) (lf 129206509478091)) (node (lf 1941613) (lf 8781596013080202592270) (lf 1941613) (lf 1941613))) (node (node (lf 792721505079378056) (lf 9150287701274697891856) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 16174686377) (lf 7600959373956556062766) (lf 16174686377) (lf 16174686377)) (node (lf 7583965257) (lf 90170758971428) (lf 7583965257) (lf 7583965257)) (node (lf 8121131093) (lf 7231862349700968775702) (lf 8121131093) (lf 8121131093))) (node (node (lf 7969822190145161560200) (lf 6198817661073102192664) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 8389107741) (lf 954873080621727816) (lf 8389107741) (lf 8389107741)) (node (lf 8120901657) (lf 1157554860700041298) (lf 8120901657) (lf 8120901657)) (node (lf 3293443) (lf 909811795043631130) (lf 3293443) (lf 3293443))) (node (node (lf 1351717) (lf 819740902544556060) (lf 1351717) (lf 1351717)) (node (lf 125908377215173) (lf 1157506477221642248) (lf 125908377215173) (lf 125908377215173)) (node (lf 778321) (lf 7453367386077380771848) (lf 778321) (lf 778321)) (node (lf 3408169) (lf 8781541983078813581350) (lf 3408169) (lf 3408169))))) (node (node (node (node (lf 2483101701) (lf 3440961) (lf 7453376426261984362564) (lf 2483101701)) (node (lf 1324087980348211239) (lf 6420241643651337650206) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 127008023060679) (lf 1071945231127920648) (lf 127008023060679) (lf 127008023060679)) (node (lf 1892547) (lf 945830696458010632) (lf 1892547) (lf 1892547))) (node (node (lf 3020136453) (lf 3482023) (lf 1062977063193772136) (lf 3020136453)) (node (lf 129754989985965) (lf 9298086847040151207976) (lf 129754989985965) (lf 129754989985965)) (node (lf 121509793849541) (lf 1071945232067444758) (lf 121509793849541) (lf 121509793849541)) (node (lf 9298240007368016167084) (lf 7231862348601457147924) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 810733705035423876) (lf 7600833256674315042832) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 12148056213) (lf 9298239972726016966702) (lf 12148056213) (lf 12148056213)) (node (lf 102762974726248130400632852) (lf 891820489163980868) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 66528440393817) (lf 8560199059796312801302) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 981886983952629915) (lf 7822230218754297856024) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 8523341855) (lf 1135019264740130892) (lf 8523341855) (lf 8523341855)) (node (lf 14832853203) (lf 10805493876) (lf 14832853203) (lf 14832853203)) (node (lf 3293455) (lf 8707610890496253411364) (lf 3293455) (lf 3293455)))) (node (node (node (lf 11208302727) (lf 3408201) (lf 8707908145663846449220) (lf 11208302727)) (node (lf 1035927981531652230) (lf 9150404802561591132190) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 48933166964745) (lf 882794047180668942) (lf 48933166964745) (lf 48933166964745)) (node (lf 1071984270166769830) (lf 7231817309306648477710) (lf 1071984270166769830) (lf 1071984270166769830))) (node (node (lf 87420906365067) (lf 3473789) (lf 87420906365067) (lf 87420906365067)) (node (lf 131403519221903) (lf 9297942734051098345516) (lf 131403519221903) (lf 131403519221903)) (node (lf 61029271330891) (lf 1044923634571608090) (lf 61029271330891) (lf 61029271330891)) (node (lf 132507191861423) (lf 8781532965983954173972) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 100615985504407) (lf 7527172381168909221904) (lf 100615985504407) (lf 100615985504407)) (node (lf 3825639449) (lf 1116991672091082804) (lf 3825639449) (lf 3825639449)) (node (lf 52232641470535) (lf 1157536168196784198) (lf 52232641470535) (lf 52232641470535)) (node (lf 16913219770) (lf 1071939182606008342) (lf 16913219770) (lf 16913219770))) (node (node (lf 17044242358287) (lf 954846692342661144) (lf 17044242358287) (lf 17044242358287)) (node (lf 1564857) (lf 1135023662786642004) (lf 1564857) (lf 1564857)) (node (lf 8389369941) (lf 666607519426314248) (lf 8389369941) (lf 8389369941)) (node (lf 3424537) (lf 7748542328248197529636) (lf 3424537) (lf 3424537)))) (node (node (node (lf 9740061028098951421956) (lf 3424597) (lf 8707908146763358076998) (lf 9740061028098951421956)) (node (lf 128105521160359) (lf 1134993975972691998) (lf 128105521160359) (lf 128105521160359)) (node (lf 1044953874296258756) (lf 88520216461326) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 9150666052579048063176) (lf 747675611388231694) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 7600842271574581174410) (lf 6346364587667236257808) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 7583703085) (lf 927836089694666796) (lf 7583703085) (lf 7583703085)) (node (lf 131406606491791) (lf 1157533966891794468) (lf 131406606491791) (lf 131406606491791)) (node (lf 111225898279994892218925104) (lf 8781713109969049321492) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 48929945346069) (lf 5829873772398985314328) (lf 48929945346069) (lf 48929945346069)) (node (lf 1414164371881811994) (lf 1116992771602710582) (lf 1414164371881811994) (lf 1414164371881811994)) (node (lf 8191327264458147414166) (lf 1157552661139882058) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1056881) (lf 7748515301152875118618) (lf 1056881) (lf 1056881))) (node (node (lf 8191210140627843104918) (lf 6420241642551826022428) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1630403) (lf 88520216551438) (lf 1630403) (lf 1630403)) (node (lf 8523604055) (lf 7748371176069194350600) (lf 8523604055) (lf 8523604055)) (node (lf 3178789) (lf 1071946879187402788) (lf 3178789) (lf 3178789)))) (node (node (node (lf 110512261243017) (lf 3228009) (lf 1044946172144058442) (lf 110512261243017)) (node (lf 19998916652) (lf 9150404808059149271080) (lf 19998916652) (lf 19998916652)) (node (lf 129207314800843) (lf 88520619098132) (lf 129207314800843) (lf 129207314800843)) (node (lf 68726792233005) (lf 1044913186661007374) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 29139004497941) (lf 6420178585559972954128) (lf 29139004497941) (lf 29139004497941)) (node (lf 1491124) (lf 7822338317239982850094) (lf 1491124) (lf 1491124)) (node (lf 50033618231379) (lf 891803996489564198) (lf 50033618231379) (lf 50033618231379)) (node (lf 7852433461) (lf 738672810045767702) (lf 7852433461) (lf 7852433461))) (node (node (lf 50031738724379) (lf 7600770210677578252312) (lf 50031738724379) (lf 50031738724379)) (node (lf 16980091067) (lf 9298239987019668127816) (lf 16980091067) (lf 16980091067)) (node (lf 14564384921) (lf 115459526410322) (lf 14564384921) (lf 14564384921)) (node (lf 3416479) (lf 945840591928442906) (lf 3416479) (lf 3416479))) (node (node (lf 1315079681447600132) (lf 900805695837372444) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 117111747289221) (lf 1157509775756574728) (lf 117111747289221) (lf 117111747289221)) (node (lf 663585) (lf 882780301540491272) (lf 663585) (lf 663585)) (node (lf 3522857) (lf 8781559997477323096102) (lf 3522857) (lf 3522857))))) (node (node (node (node (lf 565253) (lf 3547567) (lf 8781541999571487998020) (lf 565253)) (node (lf 100617059377319) (lf 6715398556030482104350) (lf 100617059377319) (lf 100617059377319)) (node (lf 127008023044231) (lf 88519813808136) (lf 127008023044231) (lf 127008023044231)) (node (lf 15638241477) (lf 1071931485890396168) (lf 15638241477) (lf 15638241477))) (node (node (lf 1206988891270283268) (lf 3375481) (lf 127551268618344) (lf 1206988891270283268)) (node (lf 61026184060967) (lf 963862687690440744) (lf 61026184060967) (lf 61026184060967)) (node (lf 1062970472097464516) (lf 88520753332246) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 9298240007367613317292) (lf 738671710534139924) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 954862087519248516) (lf 7379481334988652527632) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 1499191) (lf 1135002772065714222) (lf 1499191) (lf 1499191)) (node (lf 121510330785989) (lf 945863684692525124) (lf 121510330785989) (lf 121510330785989)) (node (lf 66528305946681) (lf 909809596020375574) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 1946378261) (lf 9150404799263056248856) (lf 1946378261) (lf 1946378261)) (node (lf 12819292335) (lf 9150666037728258162766) (lf 12819292335) (lf 12819292335)) (node (lf 122610245066955) (lf 7748272096877392019464) (lf 122610245066955) (lf 122610245066955)) (node (lf 3490065) (lf 7453367401470543560740) (lf 3490065) (lf 3490065)))) (node (node (node (lf 13355835527) (lf 3539273) (lf 1062957272118689860) (lf 13355835527)) (node (lf 57727112241161) (lf 9150485867354883948574) (lf 57727112241161) (lf 57727112241161)) (node (lf 99135754527527676485877828) (lf 909815644944941070) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 62129453998121) (lf 6125057700878335901710) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 113809185431687) (lf 3506559) (lf 113809185431687) (lf 113809185431687)) (node (lf 131404458745999) (lf 819749698637578284) (lf 131404458745999) (lf 131404458745999)) (node (lf 61028197523471) (lf 1157555956453589018) (lf 61028197523471) (lf 61028197523471)) (node (lf 1080995317913796782) (lf 8781541973183208931348) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 118209782161559) (lf 900799098767605776) (lf 118209782161559) (lf 118209782161559)) (node (lf 12416639157) (lf 9150485880549023481910) (lf 12416639157) (lf 12416639157)) (node (lf 65427317907527) (lf 1157552660871446598) (lf 65427317907527) (lf 65427317907527)) (node (lf 68727329235005) (lf 7305649328194964455450) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 34636696838159) (lf 1080947481909264408) (lf 34636696838159) (lf 34636696838159)) (node (lf 1548473) (lf 1117010363788755030) (lf 1548473) (lf 1548473)) (node (lf 14832853197) (lf 7453160220494521352200) (lf 14832853197) (lf 14832853197)) (node (lf 3195163) (lf 909817292467552292) (lf 3195163) (lf 3195163)))) (node (node (node (lf 84122371432583) (lf 3473755) (lf 1062958371496099910) (lf 84122371432583)) (node (lf 101716168319113) (lf 7379481348182792060968) (lf 101716168319113) (lf 101716168319113)) (node (lf 1044953874296242312) (lf 725164212334313492) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 9150666052579047833768) (lf 882783600075374606) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 1140973577) (lf 7822104113566684741648) (lf 1140973577) (lf 1140973577)) (node (lf 11879702701) (lf 1080958477025542188) (lf 11879702701) (lf 11879702701)) (node (lf 1071978770998050958) (lf 1157540563961659428) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 1153054011731837160) (lf 1071938083094380564) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 84122774184073) (lf 7379400274593406222360) (lf 84122774184073) (lf 84122774184073)) (node (lf 1564859) (lf 8855355999663247949896) (lf 1564859) (lf 1564859)) (node (lf 999917328870719638) (lf 1157555959674814538) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3162371) (lf 882790197279359002) (lf 3162371) (lf 3162371))) (node (node (lf 270367) (lf 7822194192156302082076) (lf 270367) (lf 270367)) (node (lf 46734412161093) (lf 111061479989322) (lf 46734412161093) (lf 46734412161093)) (node (lf 14967070935) (lf 7453232278088559411208) (lf 14967070935) (lf 14967070935)) (node (lf 3309861) (lf 7748515307749944885286) (lf 3309861) (lf 3309861)))) (node (node (node (lf 7379454317793297612932) (lf 3244397) (lf 1071967769908330570) (lf 7379454317793297612932)) (node (lf 368677) (lf 7896107275837910876200) (lf 368677) (lf 368677)) (node (lf 8634004080183119200394) (lf 725164212468531222) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 132507057873101) (lf 1071934784425279502) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 10182836931263069331460) (lf 7895918111459421437968) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 31339638464533) (lf 7896134300734210031662) (lf 31339638464533) (lf 31339638464533)) (node (lf 981902380739748034) (lf 945847192018108454) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 68727329169461) (lf 7453232285785140805654) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1270064576834289691) (lf 711652312464211992) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 12684992669) (lf 8855365009061525962828) (lf 12684992669) (lf 12684992669)) (node (lf 16711885001) (lf 1157555961688080488) (lf 16711885001) (lf 16711885001)) (node (lf 3547567) (lf 1044919783864991770) (lf 3547567) (lf 3547567))) (node (node (lf 99517145063557) (lf 7896161312436369653788) (lf 99517145063557) (lf 99517145063557)) (node (lf 8412670170696942895236) (lf 882794046778015752) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 2105567) (lf 8707754990291166740488) (lf 2105567) (lf 2105567)) (node (lf 3260715) (lf 8781596026274342125606) (lf 3260715) (lf 3260715)))))))
set_option maxRecDepth 524288 in
private def p40229 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1db615182788ecb4364574862b0c1e19a43ac873506a21ccc2c2875d217e21146b38d870eda1d9413b827b0d2e0a146c747658eba1fec40087650ee21f94424821908d60a7425486c28edb08e48b5823f047a09ec6108cf104ee00a43ff820f0eda0c5c3e1817d18f92c4e01980d2908b2ba43348759162618ac39a83510eba1d6c8ac88450d860a7413c87fb0eca1f94416821d0432462c8c6863f0e1e2f3a8c6cb1315d219a43ac873506a21d7442286c3053a09e43fd8765105a1f9410e87110819462e3858641081946263eb87e2a30f006c0be8001230b43d43e05183805618242ff85230a0204640af855c908b42fc57484a90cd21d6439985850e6a0d44307862b1626456430b875d23061da43fe884504ee11ac13d8697050a356a8c1c82f081610ac21884390dce460c4008771109211ac6b151838eba1d6430286e704ee3074697827b00561a5c25283fca2b31b9c6c150bf96262ba431586170c1e19a43ac87350e6642fc3759158a2a71d743ad9152a2b3460c1a882130eba0f3c1de8d87230a1b0c160808723124564206853b194200ec007801100021d8c3b387650ed21f943fe9186a31320b441887650ee21fec3f5918784e2086413d916aa30b12a42369161081620cc401c2790eeb1dd440151838eba0a7436184cf0dd60a8c62c50bf95d219a43ac87330b4e42fa8c0c77510512c4e5898ae8a2ff20048bec00122f71dc43b74b138c622c4a8bcc46b22ef446413c5175a206102a8b9c7750fd945c63f6840f22df1dd44194793915a1e4a8b6c5510086053a8b5c239047e08f46108cf122d300a410651678eba1d6c32b8659085608e4205821922cb20c443187eaa2c718ac32b5161885610c421c8d33184200ac1fe515f8056003a8aec02d001d456e1ed9159886210e46998c2122af00ac86e51558eba1d6c31f864116a5454e31f864117712c4644e884495d31d645888ae90e65454601281f6a29f00740fb514d804a452e3fe81f30ed21f6a8a1d1431ae145263ba87e095d32ba48a0d141217d451e0fb91458fae1fe28a1c6e91b21450637586e91b3144fe3168d990a72352a89ec19f00360292870c00121c207da3d0c8ab0f4105f60cf817ca27700d40075139806a09aa89bc75d0eb61d645e786fb17a144d630485ff084a10840218558a267111c32b5131854a09d2897c2ad04392ba658887590b4e2ba439a512d9b2a12cc6a7512b833e006c0825129805a047a893c60f0eba1d6c304862d08b21982892c6090c0a00b401885328faf22ac3eb478b91561e2a891c02f0a46047a890c469223f000442290f5913a1d9a866c06301dd2ba68768ae90c1e0d442c2875d0eb2433434a83510b0a121485988010ee2212423490c4a1e71c4c58e50f1804a07ca875c6ed1741433610983bd079e0b0c866862d079e0f1415290b321e243144008771109211a48778297156d433658990b3218a20042598cd3a22211aa55bc75d0eb243cc55b4ae9877a084c1e782c306a20f6c2c286050c3643b487a90eb0c42187c24f8cd315d20f141e782930eba1d646ad90cd19b54476234911ba1fe0f8a574d0b315d24466400911190c62122669c3c5079e0a4c3ae87591a52334c866c2a5219943ae87a8213077a0f3c16190eb22360a9488c911095d30a941ed846908d61224574511b8b0a189c15290b310021dc442491191ac6362c697848908d1446637390f0a22f2e3c88ac6ed1719444e01f800ea1eb084c1de83cf0586188c312861d21ea44443738cf1047a361a888cced047a360a87ad0f5221f34cc886c6e71a5d43d61e583cf042609a487a875d0eb244346788d991b0e0a94859802514ca29a43fc863b0df21d8441083e4a21b43d415290b314d61fec384910b8eca1f9410b50f58eba1d6c5548aa30d4a299a588c7590cca19b45888737218a18142ff85af0b0a084c1de83cf0586186430a90f51b120a94574846b108643de3b287e5192b43dc17d4ae984261d741e583bd095212e42598c4d1a8600fc2148d8f0aa23254196832115d21a8c57651098966441e2359105881e440e8698842a20311a41f390ff908243f64558820a1eb431410983bd079e0b0c87a90eca1f7008c1f350f58b0a43d417d50f984f609d287ac2a521ea1d943f290f7863e087287ac7fb108609d423490f38eba1d6433a8677162d43361408aad156f2adc3388ab4962319b43328731162243166b386e71ac52c463088351077a18543ad90d904260f3c161875d21da0a9485990eb0ff6200411c87650ee219643f2888510922c4486690f1218a0872878c75d0eb61d646c78d991b0e1b2c58a86ed162d431619090c521df1b9c6c550c58dce32746c190c50d96352c25986aca1db43446c850eb854a42cc3fd90c98eca1f9410c4b13a192352a588c75d16222c4c351846aa1d30c8410d50e78076003a872c1f521c70004870c7d711561d7a86fc19f01494376019800ea1b712241f350d999961b9c66150d7804207da86ac80104f1434e456882ca1a31b9c6ca50cf913a1ff2866c58d217d432e85d8278a1931b9c6a750c79a96358c2598d90a18b1864861c5510a0943066a986e91ac542fe6ba86e71af142f685990bb843a42e63fd90b7915a1f9285ac4b3081d42ce1528278a1630a946bf50af89de0b6c31f86d4a15b0f3c1e590ab843e09a2854c41108ad) (ReplayFast.packedGroup 6 0xf441e788a3114e1de43bd88930fe61b5c12384f3008e03c449951e38df2159c2db87250a2e478c45043e183e21d743ac86650d2a121434b827b24a61d6c5ab8b5916920f8463885231b06349437d9181804a46041f343e196921d6c5ab84850eb22d643ae86590c5e198421583e907c21bec92a43e187c248d467a43e187c200948c0c829229207da3f0d18904351da63ef829f90c6209a0f8c75b16ae49443ae82390eb2199434a84850d2e09ec9298b5911860f2c1e2829f164207e418e861b24ae1be45a485230ed2338c69281f1004a1f848c083e68ed31d64332875d0d2e07e43b452579b0618bc92ad2351a210a7e3ad8b57168215ac3ae8b5509de1d64929866f16b21d3c1e783bd0df60ce46c187250cae18bc31588a31a2236443bc88930dae0a7c1618aeca4a3199446192510c9a186a928c6650eb2494c3ad8b5716b2360c37d92511641494e3ae8b550eb62d5c31d8b410c7a29e431c86650cde1d3c30483cf07960f141de82f724a2183c311862508be09a418e804700ea01a403b823701e624cc4d081e505ba13cc19e856f02ba1edc3bc879b1126039c36980a70d420b1a928c75d0eb2473434b524f914a22d2926c75916b21d6c5ab8b490df21d745aa863b168218f453c8077239a04740c45249836627ba672c06f001d31f663e871518e12d1e22f826d1682015453c47fd863a0bda3b4c75b16ae1d645ac875d0c0a0f3c1e282910d2e1a7c30a86670cae12841f48b490df249223b3c27f19c91b163ae87590c0a189401886970d3e199c25046c38d8a18543614189878a18141e881b313de230c2ff8c79033e330c924924d0ece06240078d4b010a022462a84db1ac612d45a3476798f20f1430283d1036627bc924924d003618241e79247134203e45a480010a661d9c313876905f61ff41a8827704f60244106893300c203c2923c60907a20f2c0b5803502dd0626461860507a20f140c48c79036627bc923800f2492493630483d1079644940148b4902de03e44d05249879e0f14926524787a20f3c1e29249010a18d40769247046a24cc126809105222afa0c4c1710eba2d543ac8b5917ca1d3c1e783c501e606244f785bb06de06943e6877d11721d14337867324970a5c55f4189a496493c3ac88c3079e0ef40078187249202140c48635046e0b1c3348738a49f0f3c1e2802d249b33b4148827f157d492e01c803f248d492668883cf077a021462a82c105462bb2923cc5507a20f3c60e80ef01be24ca922c36105f5490e676875d079e0f2c1348d11047a2a9a920c085033548fe3ae87590cc61a52428c00110a222243b5523d86c2064a91dc631085148e6000805d0f061d7a91bc7e30f0722ac3c152358eb21ccc2d587648fdb1fb48b7d16f081948ce1e783bd008a00fc16050efa1de363a918c3cf077a010401d82c0a45f1544214522d808610a2915c085001d435e18290d6a453170c0c481b0831b0e740c681d8865f0e3419783b2a44f0b9c0fc8266a44b1d542b185cf0bf1488e2b1875506660e3438583b30e4647a440b442987ae10a28f7c5ff23dd48861de85ff03b1061e0c3800ea43f0d2417b521d83f20c7290dc1e9036148661a4834305ed485e313820ea42b02b40558972a4270b7c14b521187d21162907c5790a59483635c861aa417088413352098bfe18041e9520787d2171425052058c9a194c30d46e58eba1b92901c5bd0b7e10024bbc9770152264a900c39f05f547fe36586ac9477189c1364a21947602b40558a20947728ec0548aeea3fb099c136862f046d47ee1ea83fea3f30e841ce82faa3ef07e413651f58a06155a8f9c7cd06ae1df440751f187ae105400751ef89b6138433586bea3db04540d951eb8efe21c28f4c779114547962fc87c91166219a2d8c5b10b9e47928f3c34706820bda8efc1e923bd47962b084f70bf2145443391e391662152436c77d10da17e28f0c1e90b9206c28efc5cd036122ee1f485328f7f22f445d47ad8f7e22b43d651dd84d6011422e51db862e476a3e0c89d0f81476e0ce8116a3b3187c1ff51d78c6a186a8eac3b9076a199414b51d386be474619382faa39f199434c51cd85ce0de40fc8290a3970dcc17c51c983d6469c30483d2a38f0fa429451c58c5e186a8e1c61d0c3547061bc82e707a546fe3128627093d059e0f5816683a7079c0e951bd87d2117a8ddc6650c3546e625a840a98cb318c63283d292df079c0f5896e86330c64125820ea253045c8d79128a36f19a48cf51b58eb2172c3a551b39f8246c63738fbea35f15f48d351ad862e045a88cc467223209da8d5c5c50a6546a60f5858102d9469e0f5816ca34b12d480c51a383ce0e740e951a1a33a20ba8cfc6310c35467644e8794a3370cfc196480b917a202a8c8c3db23214666334861a88430f5c2105197863e45628cac7570daa464e1d98895112e206233cc7530eae19e28c8c5230a05463e1ea8447084146363fc887d915621f28c5d11908d145ae15190c922cb1fec13a515986a20bea3f4c7e90f5f22243d74afd8eba1d6458f8b190ce22bf286cc605006a003c01584a695d30f441e780ec8ecb084c3ae87590c0a17fc1e783bd15d219a4399873506a21d9435e86bf053a0b0406480cd099e16bc1ed800f0022211285fd165081520c6431883099e3447c2354845a2fe09e23ffc7670001)) (q (ReplayFast.packedGroup 6 0x1dec453873f179e0b4c16e8b1d0182254a39fc6090c0a0ef42ff83d103ae021429983d50eba1d3c1e583c50e4a1cfc5dd91370aba2cd401f831d224a003a39fc75905a60b5c16d82dd0e7e1bec4aa80c1163d1cfe1e583c50e7e0304496891d243a243a39fc3cb078a2b8c55c921d14d507c61ee85ff07a20ef439f81f103b51cfe3ae875b0e9e294c52a863b08861b5c41c88a5112507c605384f507ba0cc40f1875d0eb61d643a785ff07a20ef40eb8171010a29e42218835107220ec3c087790ef621743cd8893114e039c36b895117a22f3c5dd81f101861c9427e873f17462f1c2e8859294f30f543ae83cf079618e455f863b0c8229e45534abf8c720f543ae875b079e0f2c5e7863f155229e61d8803d001e24ce01885f7805609b21d8c3cf079609a4135802921b907c6053833103c61d743a7879b102e039c1d98951071a030458c41898eba1d6c3ac874f0c1218145ac8b5516ae17dc5a084ef0ad618ec0c481f11342078c19e8a79157e0b5c33986d711261de43db8839126605741d8844296431d743ad820703f219821d8c3dd076124ce0f889a10bee2d04023805124ae24ca0f8ca7903121d745aa875b16ae17dc5a0863b03e21d645ac86090c0a0f441e583c5157e19cc6bd8d8b0df62c840888533063a05bc30f802b1693098c10648c3a48e003a0c4c75d16aa1d6c5ab85f7168218ec3ac8b5911862d2437c91c7249600bc0c4524ba3b2360a8e3c75916b22d243ae8b550bee2d040f88605238e19c41ef8d2896871a9c6c445f7a49a2d0c2fb804707a20f3c078924b126549360f8924d1b1607c43ad8b570eb22d6430286f916920fa4253524d8eb22d643ae8b550ce62afc53cc1f113df0f3c1e282968bef07c43ad8b570eba2d543ac8b59079e0f2c2fb86390c7a29e44f78c1504da19cc55f81f916421bec60e49ef8eba2d543ad8b570bee18f453c8075126627bc5a1924b83e20f3c1e28095249527be3ae8b550eb62d5c2fb863d14f201d4499806f00d207c4461860507a20f1425384a507d2493455f809113de2f8e0d88b478112003a2fbc1f10eba2d543ac8b590c0a2d1c3388b4317c617dc253512783f20a6a5f1c75b16ae2d243ac8b590df230743ad8b5716921d645ac86f90eba2d545a38671168607c430284a708aa360a5a3c1f10eb62d5c3ae8b550eb22d643a78c151af61154893925111261de44518be3168e2d2437c85670e492d1e3ad8b5703e230545f18d7b089e11543ae8b55224e494444987790fe234a46a1842b0a0e2d1c2b1856f134201dc53c8247004a4966206925587ca494e87e882a97c70cec19e8a7900ee26825a3c1f1182a35ec22a875d16aa449c92888930ef2228c3db8be30eb62d5c3ac8b590e9e182430287250e461bec5a385331642056c08889a0a4a307c43ae8b550e9e181436b84eb238f129c5a1512785b60b7453c807512652d1e09181f10c1217fc6bd844f1a8615742a08b508bef07c43ae8b550eb22d641f48b430ce2305422a8d7a876303cc29941f18eb62d5c3ac8b590e9e1824302866f24a607c4311861d17c2361c6c187190df21bec38b8b49164214cc08a80f3022227bc4d085bb06de0ec40ae88370f690ec63ac8b590eb62d5c0f8861d24a6360c37c8b490df62c8431186090c0a14cc08889a10c4a0f3c1e58047168d07c6332875b16ae1d743ac86090c0a1a540f883b10ace15ac5a491c7168117ce16e86d6876307c43ae87590cca1a54929866f0eb62d5c5ac874f0c1218142f980f307621be437d8b49164214a4088811507ba0fa44d089ef168216ec1b785f7106f1ddc45887428bef1d745aa84ef0eb62d5c19e81e30e9e18242ff87b5106e22840ac843f0e46048c2a0855916a10ec6929866f0eb62d5c3ae8b550eb22d643a783d1079e17dc4f785bb06de0f843a283b106760cf44588a7913421ddc44886d709de13cc5a0893300ee03c22fbc5f301e61d74929866f0eb62d5c5aa874f0bee1c9445088a311521ddc3bc877d1162224c3dd91271342078c0ae804724ae24cc924c2dd09e61b5a893c75916b21d3c085810916922c842db88bb86d61d122fbc33d067226840848b208be707c430283d1078a17cc92492530cde1d6c5ab875d16aa1d645ac874f0c120f441e585bb06de1d141f088b107620cec19e877714f22684448816f0dae01dc2778b408be71d6c5ab875916b2182430286f90a5a2d221f0c36f0b761c943a288a1116622c20f8c75d0eb2494c337875b16ae2d545ac874f0c0a0f441e281f114f20cec16d83e101e617dc45d87251142228c3bb87791162224c36b85f30e8a0dbc92448bb87c203cc3ae87590cca1a543ad8b570c1218142b3856b169222ec5a045f78eb21d6c5ab86ed16b10f863ad8b5703e229e419d84f50eb2494c5ac874f0c120f441e591e316920f8492892550e4a1bec59085f7224e495c499804f134204440b7525787a20f3c07851278eba1d6c5f78c110a46449c32c45f78eba2d5416d875b16ae0cec929866f0e9e011c12387f10fe61de43bd88930f721b5c2fb84ef09e605745a0893300e6268292ac74f0eb22d643ad8b5724a613d40f88a790676478c1f08b490eba2d5416d86650d2a19bc46186090bea158c2b586d716a22d0444983e90ef2186c3f88417048e011c22c52518eba2d5416d875b16ae0cec929866f0e9e) (q (ReplayFast.packedGroup 6 0x19c0398503001e254c93192290322021452a8a0516ba136c1c5836f034a2e943e380ab0f021f440e441838eb61d745e7874f0c120f441e7812302be04fc09c80f108ba062452a89530c720e3c0c143a7875e1d6c0638561177e15a44e085f50bda1d745e7802f07aa141c31183ff097612642db874f0c1218142ff83d1079e0f140d88a0506de0e9c2d7874311621ddc448918301e211744a986390be50e9e3ad86090bfe2f248fa875b0eba2f3c3a7860907a20f3c091815f027e04e4078845d031229544a98639071e05d40c1c2dd0dae071c44780cd917a1f42063c75b075e1d745e784bb093200bc1ee83d50b6e03cc3a785ff03060e9c06384ab0bf1031e07984bb07aa0f740178499075e060c283862307fe18141e883c50bde031c0d885b0818f1d6c3ae86090bfe031c5e4926314aa176c5d284d909b6198c042800f019a00cc35f862b08b9498e30483cb031e0614007811900ce04d48d340c78eb617fc2e885d5174a295426d80cb018e003a2d8c5b701e61d6c3a786050bfe16c45e485af09ea14543a1924fa49e215a2d8c50701e61d6c3a785ff07a20ef42d885d5177e29540eb8139023112ae27284f309562e944a984db106f02ec00743a78b6e1d3c41b886683071d6c2db874f0c1217fc1e283a706de0d9c5028b5d23be05c40c58183030e2f2452a85d5095617e42d8886510ce2efc3c087770fa221540e38515024613d42ab44ab8eb61d745e785ff09ca13cc5d28953017e136a1d7c02f07aa141c31183ff085612ec24c83dd090a16dc079874f0df2159c28c885510ae1ddc3bc8867116a1d141d7874f1a96358c2559175a2ea119a255c4ab096217e225dc50709760f5492f44bb8eb21d7433083cf078a12ec3128290a4c31bcc69744bb8eb21d7433082af0eb617fc34a923f0c2a199c26c92610df21bfc5d28b3724c612ec68c8d2b09663472931c75d0eb6473432c52618bfe13643048d4b1a5e36446b183df09662db422b845913f634441529166a4bf188c29bc02f080112ee3ad860907ba0f7c22b8b7a86db0b5c1b68745116222d43bb877910ce224442b85f90da6145c25d8537080d496e1e88237028e031492d525d87a210a40a480c724b70604910513587a20f3c89a807b017603b2928c15f02992d060f8843d16812e466a18d6f0a72363a567c75d0eb22b3c5c88bd0a49b03c44a851ed8c822a9a8f4cd330912359a8eec63d1511471e304845f0eba1d6c4df89c116aa26aa89bc053182144963ac875b17a61d745e8860908be2df431d8051182143763ad875917a61c2c5e04b958bf21c948f48868972319d45704b858eb20f441e783c501e20a6c4aa8b65812a2b82567c75d159d2d5e1e783cb078a0ef401b804123912d5631d81f11a4a2d062198d3e964f1d743ad860908b20cc45bd89c1155201540f84afd8eba1d6c1988bcf137e2a9c5bc864100aa3042567c6710cee2b7a459c75d0eb618241e783cb04ce1164317865686171bec1b5830b0e4a201c45988a0951f11541fe4a7987ce1da63b481f493f71d743ad862f04b21962157c2af11960f3c1e2829b13f528be11d8d04945b013c60849fb855e232c3ac8b970eba2e4456786730ecd0abe46583cf078a0a5c15749af8ade05724a2c609079e0f2c03491dc902f011413542af855e1d745c888cb0eb22e5c56786731b150abe3ad8b950eba2e44157863b16ca18f454787ef128a1d645cb860507a20f1437d86f9164e2e140fc8acf012247b44fd47ef87a20f3c03a80f0855f232c3ad8b950eb22e5c3ae8b910c0a0f441e28a2f164e0abc0fc8a79159e27ec33981b31b16045437c8b84855f1d6c5ca8759172e1bb4516875d0c421d6c32c862b172a2a3c19d833114d628bc59381ef062e1d645cb83c50c0a0f440d989fb06de16ec0f0860907962d044a282af008e013c0b789ae855f1d745c884f305b61d645cb874f079e0ef412387ef0fe21ddc3bc88b10f36205c449874501ce0ecc36a80a7055e0b2457e4b418eba2e4416d875b172a1d3c1e883cf01e2011c0398247135e1fcc2b7877b157f229c3924a79945e2c9c51683d1079e07e41318acf01e202444a24a6b8c421d743ad862f049e1962517c759172e1d6c5ca833906d61bec0f7874f0612201c40487770ef2228445a87250be21d02516c759172e1d6c5ca86ed1b05232e3ac875d11961894496c6650d29243e0428903807a003a465c7590eba198441ac3cf078a0a4239fc3e30d8b1da40f9469f8f9222cc3da469b8ef62252330c69f0c221a6a32fc3cf078a0a6a198c6610c1e197a0f8cc05180210c460840c38e4a110c4538897107502f60918189024a030c09480f30bfe0f441de80bd066207c40ed4331885603cc3ae875b0eb20f2c1e28a5714a62954525863b0df203ec6c58c1d1b0628bc30e866104c60c720f8c3bd0bfe048c1e881d7010a0624079812906620f2c1e282f7063a07c40078033007a2ff41908c20866318242ff83d707b6155c46541f1840a00a43628c1481871d742ff83d1077a13bc27884e314a625445d180c303b502f630486050a6614b4198875d0bfe0f441e783bd03e202f40ed8a5305ba03b448140bd8c12181429983d50eba0f441e7873f14a60b4c16e8a2d120602f405c800f005603c239fc6090c0a14cc1ee875d0eb617fc1e883bd03ae021453c84431076) (ReplayFast.packedGroup 6 0x188c01783d50eba1d6c30485ff079e0f2c1de818b07fa476432b833103061264291862b0c5e13649138555058607241b683ad097616c43538b79080a2eea2d8cb9d16521bec89f8d74897736446b88d950df614e459743ad95ea2c242028b0e86db0ef41e782c31a96351c67c86fb054a2b8a0e4c75d0eb62f3c5bd8ba5177e2c7420286a71a8d062e31180c70eba1d6c3ac8609031607245da418b8c72031c3ae874f0c120f441e783cb0316232c90880f117662eac4a681e509e60b7436b8891112622543bb87790ef622c43db88a310320db459683ad0b6212ec19e8333136e06242f8c13f234d12ee079874f0c1217fc2ae812302b212ec4db45b18e9e18241e5856f0e3e26dc8d384bb821204e409f8a01149606241b7838f07650eb63a7836d165a16c43a283ad06de1c94500856f097516c63a785f10b761c94500833d097704244db436d8df60ce416685f10e49062e06386390c461d743ac860903160726908892c831714d41ea80f30eba1d643a786050bfe0f441e78bb324be1264078894d03ca13cc16e86d7112222543bb877b0f9221ac0e48bad0a0216bc332873502e2062c50085bb06de0692166c6fb117507c619c8724839316cc9124141968207c468c84391a49031e28384bb018e050437c81c9059a182422c875d079e0f2c60e8d2f1a9610cc5bc836d0b622a24136861d116516c63ae875b047218f41988d8286db231401685b1001d0b360e481410ace1be406384bb090a141c3048027059a115c5f28d831a5e352c4308431118a003c1b68ced0b630c5c30283c5023e1f3c8ef436d8eba2de411c80270b6e141c079874f004a0f8c41088270ec21dc441587df03ea07cc17e836d023a13cc038893e859b18744fd8027090a18146978d4b059a185c348815f0b610b364fd8d1117ca18e43ae875b0cae1964215823904c633b401283e31042209c3b087710fc620ac3ef821b043210340fa81f3059a0dac91141c982821be40e48035006e1a466888c9d07960ef41968d99064206222fac317023907260e481410df2031c3ae86090bfe0f441e783cb077a116407785f5030630746c18c551a5e10f4430893f04d608a4110804123de076c51045f5879e0f440e480ef018e182422c81410ace1be425d850701e61d3c1e586910bea2d5c8d3813d0276062419986ff04d61f4408488611a7e349460883e1086627da430c75d10c218ec8f648618eba47745bc47d187960f3c135860908b2000c1078c1d1b0634bc6a58d1119da08ec2188a888dff159c37c875d0eb61d3c1e586390cae0cc48f1913f244e0c2c59745f58c121164001875d0eb604742fa8331164222ca2fac60908b2471c1d78afd16aa24fc1d38a88875f0f3c1e591f6874f18f451641c98006050437c80c70976141c3ae875b0c1218141e883cf07960f141de803b006600f422c91c9023a128407886670392489c57e833116aa24fc544863d1822013c8e341c98c1211643ae8759079e0f2c0c1869704d6189457e8c1d1a2233b45aa823b1511060e3ae875b0eb2187432b86150d2d050606384bb0b6e141c3ad83a7075e27042b481830006046408e85f500121d6c467874f0c0a0f441e783c5094206c433381710dfe05040768483174a254c0c2818b14aa2d742ed80ab071617e40e480cd10c905063ad875d179e1d3c2ff83d1077a11b45e480bf12a60b7427086a10da622543bd886b0bf2173c2ea8bbf14aa05040ed46ff80121d6c467875d0eb20f2c019803d164e0ec4913861d0d2d02fe1e883cf017d17d63ad875d179e0f441e784e509e62e944a980bf817e03b20c1c4bb0306009c3ad88cf0a0e18142d8c4a10ac318141e883c517c60462255c5f90f6e229443441838eb627043ae84bb0eb2182430283d1079e11645938b7b094203c4333895300a207c430e8697116630745908182875f0e9c3ad88cf018e12ec2db80f30c0a12ac502836f075e1bfc59b810d0ac2003c2d88a550bea18142ff83d1077a057c0eb87cf811212822d8c75b0c0a0f441e784a1011216c42388087185a2e9407680ab12a51dfe3bd879c8beb12842f7c75b0c1211645bd80890b6232a4656843317ed15863ad8a05026a29542f78560826b18242ff83d107960ef409a91a70066076a2f7c605094200243ad81b50bde06542368ba48ac3181425084610eb6158452a85ef174a11b45e481750baa32a40d285090f9e16442f9c77f10c117be3ad860907a20f3c1e583c5077a17bc22c80f123922dec4a9813d007602ac5df8405187917be3ad875d179e017c019806700ca254c5bd8aa9066202ac31f8c488ac317fc1e883bd026a075a1d7c75b0976031c2558a0506de0e9c46785b70a0e03cc3a786050e8a22e43be87cd034a12842b0810d0b620ebc00745b182e21d6c1e88475010e2f24910817514a915863ad86091a5e352c08f802708b230742198b7a89571d6c467860507a20f140838109166e1bfc1d7800f094202240d843af9a9634bc30483af00ce11621d7c75d0eb62dec2198431183a360c0328330874f1d6c0f081e3140a27040848be503071bfc59b40c78a0e1d6c1e883cf07aa00bc31183ff075e031c0f181e51382254c03980f0818f1d6c1d7802f07aa141c31183ff097612642db80f30c1217fc1e883cb078a031c2f685f50ac215a45df89c1074e05c40c18557234e)))) (q (q (ReplayFast.packedGroup 6 0x5bc16a82d900520c7216cd24707a20f2c304816f01ba1d74466807d11861d6c3ae8bcf0ac61d645e885bb03c21d3c2ff82d914a617641c985f9163213b427382af17460c2c06484710892136a16cc75d0bfe0f4409b8189070e0e345ad8b19018a063216ac3d1079618240b78047248e1d6c3ae8bcf0ac6219c3cc875917a216ec0f088cd0e9e01dc0368b7909e217e491280e70bb22f1c0538a532442063c00741c38eba038459a88a1102a1d645e8836f03c21d6c5e7874f07a20f3c09c813f14a60624199838f0766070c09e815f022203c45d989510ace0b6416a8725154e2b7c31c83ae83871d740708b350fa607843ad8bcf0c120f441e783cb02de0eac2f6895100e203b44358331014e31c40cf81c28bdb1d7416c82d5154e473456f43ab8eba01cc03b895105b22a9a070c8150fa61ed43ac875d17a20dbc0f0875b179e1d3c1e883cf0df60ce440c89bf104e17b42b1856b17762de464e8139027e294c0c4838f0766072c05380ed12a21d7430483cb07560b640708aa7039601dc5298139234d21ae038807310c1209e1e883cb0eba1d6c5e787b5103226fc304882701e605ac19c875917a21bec3a788a10e4220543e9836f03c20f3c0cf81c5177604e409f8a5303120e3c0e183b3014e038443541c590ce1f4c3ac875d17a216ec0f0875b179e1d3c1e883cf0e16062409b8a530bb217e40e280a701c621ae0768950904f1d6c3ae8bcf06721d645e886fb0e9e228439287b5103226fc63c87590eba2f443ad8bcf0df6327431c875b0eba2f3c19c875917a21bec17e836f0b7606743a783d1079e0f2c0af80f112a2024c157882110c209b40f7830d10121de445a87409043182422f802f07d2047a40cc33903c215bc07b8158865f0cbc65c47f398fa31e23f8c7b9112e1fca3e8c61f0cad1f3e310861a8ef71d748f786c28ee31d743ad83cf079618ac32b86110c42482c35f4761879e0ef411082c08bdf0b64027875b0eba2f3c19e856f03c618243db87f102b6048c2f7845d0c720914109836a8bdf0024001875d0bfe0f441de91f1007e2e8c5f581db0156294a2c4c7590eba2f443ad8bcf022a2cd437d89bf0c1200fc019921116f2014460e436d9766045459a436b8eba18242ff83cb077a15741968bbb0252062219bc6210cad04f63ac875d17a21d6c5e786f90df62ecc0888b3482770aac686410b8eb21d745e8875b179e491c0858bb30df21d6c3ae8bcf027604f40c48bbb0e163662197c71519950c2e3ae860507a20f3c1e284a108ea021c0448471178e03b40d89221174625445018a53015605d461643079a9632743ae86090bfe35d42ab853b177507262188d330a7234820c5d0b11a09060e67c82a51a8d031e06380f30eba1d6c3ac874f0c1218141e783cb077a062c22c81c90c72187432b83310306185430b862b0c5e22cc34a922703de00b41619257094216241858bcf176a254c59b8b1d09de079416e836b0dae224444a87770ef6201c40c832f03120cb418383371382042c09d8a050bde003a185c60908b218ac3178589077a0f3c161836d0ad60c2c571871f08662ff41528c188e3f34ac1528cf4861718e43a78339061516261de83cf05861d6c5bd8b2515ea1bec68882a51b210726304818b08b2031c3ae875b07a20f3c0a08b7916f62dbc0e48d830df62c9408891c70b122a241d380f1127d16260c581410c1211643ad8b7b0392360c37d8b250eba1d641e783cb04da0ebc31285890d2d0726302818b0c1211640a0875b16f623143ae8759079e0f2c430826d04d600b431281c90b121a5434b9257075e24fc59284a10df6037c62a8691810e240a2c4c609031611643ad8b7b0bfe198c33384d916da162459286fb218d16263ae87590c0a07e425dc4a10cc107263ad8b7b183a1bec18b8b2483171d743ad86090bfe0f441e783cb07aa00bc311818b08ba0ff41ff84990a4603c40e48bcf16f6254c2d88aa904d6162438f8c050976306433186330d22136c35e44bb8eb617fc35084bb09b22e9238fc75b0c0a17fc21c80511a7634dc4e080df16ae30f400780850b5e32b42c68bc88b130f2c1e7875b0eba2f3c304845d16f60f4407889530b622aa413582dd03ca13bc079874f0c0a17fc69f8c111ad61b5c21b80df00a2224444a8c4913821ddc3bd803d0222042c3e4886b001e2cdc502808506d616ec0d285af0bf216245e445b18c7e44da0e4c623005e0f54304818b08ba0ffc29183fd093217fc1e783cb0392136c26c86630d2209ac43083cb079e1a4413583d101e2182422e875d1822360c37d85b116f224fc5448b25074e04444d546918eba18cc15e86be8b6335ac69f86090bfe15546c385390b6107261e783d107aa188c01786090316117407883ff0a461d742ff83cb0392198c35e86330aaa09ac4308d3f182235ac6c3853916ea16c64a78053153d07260c5860908ba188c01783d507fe0f3c1e883fd01e2072424c875d075a16c45bc893f03ca0b74348871f0966352c38a8d4e8e3f358c37fc7151acd1a463ae8b7909ca1d3c6c88d471abe1b4c37d871b09622254592877b022a21ac4fb85bb0bf116c63ae863b12a216c421c84bb183116c63ae8d4b180a1bec0288b35022226fa25dc439096630221d6cd3f1aae12cc6bf41c98eba2db45d1894b0c7630446c180510df626d40888b288317) (q (ReplayFast.packedGroup 6 0x3843ac875d17a20dbc2dd81e1119a18141e783c501e606943e387cd0f021df442e88b90b2213d41d5829715be04d4007802d005e129c07141358bfe048c1de83d103b61d7409a803f007a0b32065c5ff01c2048c1de83d1017e02240ce819503b61d7446686050902120c25380cb05b2003a1d5c0bf01121d643ae8bd106de16ec466875b179e1d3c30486050cde199c3a284810df212642948bb2818f19bc06340e581c2048c3ae860907a20f2c0b580e5137d0c360b589be817f1d6405f866d0e6503963ad875d179e0cf42b7875917a20dbc2dd81e10e9e0f441e781a50f921ddc3da886702ba17e402380e5249902fe07081230eba18241e883cb017e0c344df816b027a330a186c75d0eb62f3c05f875917a20e1c5d986f9198502fe3ae83bd0bfe038409183d103ae294c0dd80bf17660eac4df80f906190eae3ae80bf17660ef42ff80e102460f440eb8a53037618241e5816b01e60c3205fc75d01c2048c1e8860907960e1c4df816b0eba0ef42ff80e102460f440eb8a53070e26fc0db813d021e02fc0438c54817f1d7433688cd017e003a1c3c75d077a17fc070812307a2075c5298609024e2eec1b5c4fd0ab10c363ac875d17a20dbc2dd81e10eb62f3c3a783d1079e1be42b38741116222d43bb87790f6a219c42b85f90a321244157846d1746139c271895116f203c43f78073008e2a9c4df833b02b90c2627e852885b31d74017802b07da0fdc5bc8bb305b20e1a071c3c5079e0a443ae8759055e19845678766817f1d741de85ff01c2048c1e881d714a6233418480e3055e11fc05f809312a1038e230875d08da038c5d1430981c206dc184819f184a0c3409e8c54861b03840db819f184a000c8ed430982461d741e783cb078a0ef4019803f007a4724166c36b137d038e3ae83bd0bfe038409183d103ae294c0b98b5b037606dc1e783cb078a038c45788b1116a1e043bb8779109a219c1668033007a03c48e4826712a226fc55385ef15f90b363ac875d17a216ec0f0875b179e1d3c1e883cf01da30c44a8801d09ce00042fc84c30ee6158c2b5916e81c71d741de85ff01c2048c1e881d714a61d645e8875b179e18141e783c501c619bc14d84a715be0b3459a86fb051233b2166c3cb078a0c7400181230eba233430483cb05e6062409289bf234e044409e806716ae4764921924a81c703843ac875d17a20dbc2dd875b179e1d3c1e583c5059a1d1459a831d05e604f40c48125137d03863ac875d17a20dbc2dd874f01c21ddc458830d06121d741e283cf01c60a6c1428ade86131d741e283cf01c60a6c3b38ade81c703843bb88b10eb21d745e8836f0b761d3c186830901c600a4070877710aa1d643ae8bd10b761d6c5e78605079e0f141d584a707ba0fa43138bb30df2159c28c80f9137e01dc1d8c29704190eae15783a98eba0f3c1e2809d052e2b7a184c0e3005203843bb88b10eb21d745e8836f0b7623343ad8bcf0e9e18145bc830917661be43a2866f071a129c15783df1a5d0e3631383fe871719bc30283cf078a022414b830b894a2b3c157430983de03843bb88070eb21d745e8836f0eb62f3c185838d07162cd437d833906110e3607180290eba23343ad8bcf07a20f3c4308331192600d40cf807d197248ac076438b861603cc071802901c21ddc458875d040207e4126826315be0e343ae88cd0c12181429983fd07160ec21c6c75d07a20f3c076809112a10e2e3ac875d17a20dbc2dd874f0c0a021c252830d8cde1d0a185c0e3005207bc0708777100e1d643ae8bd106de1d6c5e783d1079e0b5459a81c512a203b4019830b04c60c5c3f9430b8eba1d6c03f88610662044463841c58eba037404881c515bd0b5637d83390619071601481f900fa020c088924681c703843bb87590eba2f443ad8bcf07a20f3c078895106162ecc1c586fb166a07140488adf03f2038c5bc8afd02220e1a071c75d079e0f44078895101c21ddc04982af06162ecc30480e3237907163ae830b17660f3c1e880f112a2182430280f3038a0b54299438b8eba03843bb88b10eb22f441b785bb0e9e1d020e2c75d07a20f2c30480f302de26fc07b8b35079e03c44a881c515f90e1e3ae83cf07a203c44a88609079605bc5f78051137d0c2e3ae83cf07a203c44a888b110aa1d645e8836f0b761d6c5e7874f0c0a1be42b387450cde0b6428c809307ba129c15742d98eba18241e883cb01e603e40b789be81c71d741e783d101e2254407182d587d2070e04982ae81c718843ae83cf07a203c44a880e10eee22c43ac8bd10b761d6c5e7874f0c12181422c862d0cb202440498adf055e07e42538b350cde0b32070c75d03c21d6c5e783d1079e1ed40708b3501c626fc2b7833d02b6056402380f301e225440278aa7038607160fc809115bd070e1e583c50639038e30483d10796038c0b5813d1939038e450875b0eba2f3c3a783d1079e070c5dd856301c62544078886b02be01c40398aa706620cec6388723033e0712071c75b0eba2f3c0e18bbb0ac6219c3e9875917a216ec0f0874f05aa0ea41998189026e294c2ec85f901c6072a16ac8a10eba038459a875b179e070c5dd85630bda20543ac8bd106de07843a783b305aa04f4390870b031204dc529838b05e62d6a16ac81503c21d643ae8bd106de1d3c2f683b310ce18241e883cb078a) (ReplayFast.packedGroup 6 0x355c26d84b5174d17b63ac83cf07a203bc4aa80630eba1d6c2ff83bd0662019c27084e504420b22272c759174e02f458f86a70e4110563ac83cf07a203bc4aa80bd0eb62f4c0318b7d0c7608ae62480df1821019e3ae875b0ee20cc2031c75d0eb218242f68955045612a420a806300ce117431584e523dd019e11580630d42105405e87590bda255427982dd03ca1d6c5e9874f07a218242ff83bd008e00d4034806703b62aac4e18a570c7a0cec2b786d5112a225c3dc85f502b5139614e875d0eb6182422e84590c3e196411084e50e72459c06f8bfc8e73037c60244e5987a459c61a422b8eb217b44aa8ba70456139491887218eb22e9c3ae8b1f0d8602b462844e58eb22e9c272822b0bda25543ae83d10c1217fc1e583bd02da076c4e18a5701562fac628804f0d861d8455544e5845602f427287590bda255416e81e50eb62f4c3a783d10bfe0ef4023803500d2076c5558a570c7a02ac36a80e711321a7e437879e8bdb0f441e790cc84571d6405e86090bfe0f3c1de86a10d4e2c7c1648b570456010402289c30bda2d62031c5ff082a1382030c75d0eb60f441e780ef00c6018419845f5824e17be2ae8bc08bdb157416645b192aa0e9c5554591892a129c5cb458981222b8228cc58d179513b619d833d1556139e03b89c2818713bc31d856b0185130e29d8bc088fb0b345ac43e18156295a1d4c0bd0eb218241e783cb04da117455583878b622df21b6c28119c50c362a88148861702f43ac86730122281a183c3d7005611241fe42cd8eb243741668bc085b318b422f42d58eba1d6c3168658859b04a465041c58eba1d6430786150c6a18b431886971a1a34143658d08838732e40cf8c70830b0f5c861413d8eb204d6332873481971d743ac82af0cc2032a090c63d0676042e8c986d6820f1d7431886bc81c3085468240cb879e0f1414b80bf817e23c404e891c817f024c04a89e2817b02fc06583d10eba17fc1e783bd017a00cc01b803501da31540ed895114a602a41608b18817b0f1430283d10eba02f450181b3017e009c06581b10eb223340078187071648a46c586650e7102fe05f875d079e0f440788951019618141e280bd140606c40d988cd0c12307406f8c55010a03844df805116f2041c001802f0942129c22c86670992120c0c280d2820f1d741e783d101e225440658c1d0c0a0f1405e8a030362021407089bf009e2a9c05f81b3119a0f2c007803d0b1217d413340e18eba02f450183c50c0a0f440d988cd0c120f2c07040bf8eba0f3c1e880f112a2032c30283c5017a280c0d881b3119a18241e58c1d01be315405f8085154e013c4df80e1a34e041c085800e81970f1430283d10eba02f450181b30eb22f443ad8bcf0df21bec1b640c7810a444a05fc75d079e0f440788951017e0f1430280bd140606cc0d8875917a223343ad8bcf239a2cd437d8c1d01be315404280cb018e00fc007802d0521032e30283c507a21d7405e8a03036202140d982af119a0f3c6c5829b092a00b40fe8d2f001e1004291803f00760c1a05fc2af0eba025456f40bd8eba0f441e780bd01e225440e1875b0eba2f3c1e783bd078a0f2c0708123017a47244df833d0ade0f440788951017e1d645e8836f0b76048437c86fb17662cd4166920716f22bf402880cb012203cc90e8ade824302fc30284a105b21294337875b0eba2f3c1e783bd078a0f2c0708123017a47244df833d0ade0f440788951033a1d645e8874f183a0f840a98051009e18e40488c7916f22a9c56f9207075e048205ec7590eba2f442dd836f008e04d45d982cd027a26fc3ad8bcf0ade0cf406580f7166a03cc05f88cd0c1218142ff83d1079e0f2c1e28533063a00ac31380bd055e0ff404984490752254491f80ed00c613640078ba3010a32c465684b3197d02f63ac875d17a216ec1b78047026a2ecc166813d137e1d6c5e7856f067a032c07986090c0a03dc59a83cb078a14cc015831d017e038446683d1079e0fa42528b79038a19bc05e895105e603b45ad8033001e01fc05c81f9163209bc56f40cb83c2032a09ec2cd017e038409187590eba2f441b785bb03c21d6c5e7874f0c1218141e883cf07960f140b5813d022203cc59a81a50f961f343bc877d101222e416a874503de19bc14d830a859b02fc07081230eba182430285ff07a20f2c1de817103ae294c0ba8bc70b5e0e1c4df816b027a148c6978d630942122c1574135817e038409187590eba2f441b785bb0eb62f3c3a786090c0a17fc1e883cb077a1be42b3813502e2075c5298175178e16bc27a8741116a1de442b851701e603e418641358eb61d745e785670eb22f4437c80bf01c2048c1b785bb03c21d3c304860507a20f2c09a89bf02d603cc0d287cb0f9a1de43be8857117214643a283dd0942125415741358ace078419e80f90197057434f81a4817f1d7405f80cb0b5a2f1a065c0e102461d7430485ff07a20ef406585d10baa173c5d18a531776076c264855c81cb00ac29940cb8b0a02fc044819d0332161405f808902e20384091819d0eba233430486050bfe0f441e583bd032a076c09a816b01ca26fc07b80f9166a2ecc179818902522eec166848101960f7e24c853287570a4434b42cd8c1218142ff86150cce1574264803f08fa109400783f1094d04d62c280bf011206740ca817108c2))) (q (ReplayFast.packedGroup 6 0x2e5a061c5610eb20f3c1e8806101de25543ae875b0a7e0ea430f80c30c5e1b442fa86568da30f3c1de875907a2018407789550bfe138416384e48beb1d743ac83cf07a2018407789550a7e0ea42b0861f0eb6030c31786590c7203cc1ee80bd09e60b740f28bd30e9e18242ff83c50d421dec36a821f052222545ac8ae1112e0ccc07188a70f7221649088bb70ace1c8c39290dd0dfa15742aa8b39024613d40ac8515138616e40848a06818715843ac83cf07a2018407789550752187c3ae875b0796030c13385918c56196229fc759079e0f4403080ef12aa18241de822b08ba29ac061862b05821dea115c759079e0f4403080ef12aa1d6c5e980bd16fa18ec11585610c4e1d641e783d100c203bc4aa875d0eb629ac29f45618eb20f3c1e8806101de25543ae875b0c1211642768b7d028229ac310853fa2c6030a276c60908b21d743ad87590c0a0ea419888b30c3a129c1f0cb85172d0c2e5f780df184901863ac80bd0eb62f4c030863b16fa18f4555807512aa01dc4e1806f0c1218e422b8065008e017c1e88605078a0f8412680c30d420c2c07981b3140e024407b8ae103f22ce2185c0bd09e61d643ad8bd3138615bc19e81e311a21d3c0ae87bb10de22643698443140e0c2c0498ae1172e07e41f48b39023a2edc37e8c7888870f4430283c503620e2c00743e1817a1d643ad8bd300c218ec5be863d155601d44aa84f300ee270c2b7833d03c601bc304863908ae0194023805f11a20f4430285ff078a018c0ae87b7114a1e6c07382450886003c08c85610362136c0c083e1174d110e3ac83cf078a0fa45cb809505222b82122c7590eb61fcc5e940638eb20f4430283cb078a03cc0d9831d140e03dc59c40618eb21d6c5e9806309da018c032806108aa10543ac8ae912aa0794023844310de1e7c073853f1136207c3fb8895112e229c3dd875b17a61d3c1228aab00ee098c4e1856f02ba1c9407981bc8a7f02f43ac874f0c0a1b5436b853f0cde164468c424584721d743ad87590c0a0f3c1e28245048e084c0f780c30c56196430e84a7053617be5b28b9688871d64574895500c6018420a8065008e1d6c5e980bd0e9e1fd444c86d50d42030c109825915560cec12244158eb202f41e883cf082901860318065017a1d643a783d1079e312469f853f00c21b5420ac4f300e303b44aa40618c12018c22b802b1b06019402387590eb62f4c1e583c5112a226c44b881f0fee01c44e1807715560cec12381ef00c2057c0adcc71063a0c1459c40718f72229c5f08d3f0eb21d6c5e9874f0c1217fc19e856f0e46056c2a081230bdd019605e875905b60b74555807512a9018e02387590eb62f4c05e874f16fa13bc2b5806300ca270c0af84151b06312469f8c71097a110c41e886f113214fc36a90af05ba2aac03889548a7f1d642ff86a1097e13845d344bd8eb2182430283dd0a261ce220ac0630eb201944e1815f0eb62f4c5be856b017a13bc3ae874f07960f14198825904c601c418e895516720b7419c80c30d4218ac36a8657112a187c44b81bd157d030e2ff83cf077a1d0a032c06302461d643ad8bd316fa15ac05e84ef008e017c3ae874f02a2078c19e815b0f761ef4437881f115220fc392844307ba01941988263018606f63ac875b17a6182430283cb078a0c74299806796721bf45db40658eb21d6c5e9874f067a2df42b5804700c6048c0f1815b0f7621bc4548723017a13bc3de881f107e1104438889911a20f4430485ff077a312403285f900ce12f429f8a57174e2f040ec84db09c2155404485a90d4219ac24086d10cde4362033cc490eb218242ff85db0bb217540de8ba717822f2c65c84db0b521552032c0bd0eb22df427780470eb62f4c2b5812303c60cf40ad87bd103e20fc22183dd0e9e1eec43788a90e4a054402f83d10c1218141e7850f176e14cc01380ed00f5018e3ac83d10bfe0ef40ed8a5700c6270c03285f5192501963ac806313862df4023805f0eba1d6c198826300ce0194061c02715d201ea032c7590eb62f4c19e80bd0e9e182430283cb078a0c7459c8065018631e41ee80fb0e71019e3ac8063138617fc1de83d103b6295c2fa8c8280cb1d642ff83bd07a2076c52b83050bea3172031c7590bfe0ef41e881db14ae077c05e8b7d09de011c3ae875b0e9e18241e5816b004e0184198825904c601c44aa82dd00c6039c3cf886f11320194337924880cb30c43ac865f15c20a2462640638eb20f3c1de80a905822c7a030c7590bfe0ef41e881db14ae017c4688c491a7e324c0db8cb9001e0224390405f8eb21d6c5e980bd0e9e0f4430485ff077a018c5be84ef0c7615ac0338039006a076c52b8061189234fc64985f51386017c032895515560b74055833b174e138435086d5112a225c45384150e4517d63ac86090bfe17d239cc533176d01863ac85ff077a0f44033803503b6295c0ef80370072011c05e875b17a6018c5be863b09de1d743a783cf00c20cc44aa806505ba270c39c86d50d421d0e27082c909c91ce63ac875b17a60cf42b580bd0c7613bc3a786090bfe225444c889710de229c3dc883d0e46056c22084158a8217ba033c0bd0eb21d6c5e9806316fa18ec1e886090bfe0f3c1e583bd01de255420a8045008605b40ed89c314ae01445f58c110152019c2f6c2c9163d10562f684148e43) (q (ReplayFast.packedGroup 6 0x2f0409382cd17e62d64027832d043e2aaa039c75907a2182430283cb078a0c740b781bd0a662ce44e1807318f101be061807100c21d643ad8bd3017a182430283cf07960f14037831d02b62ce431e8aab04da112403b82450a66270c039c0fb176d01be061807100c21d643ad8bd3017a0f442ff83cf07960ef4039863d155609b403a807712aa270c03781db14ae02a40558b1f174e42b4208847c80df02f402f8071079e0f2c136806f00c211243ac807512aa03cc0328415008e1d6c5e98077138615bc19e83870e9e07940ae87bb10de226436986a104d218d41de832b058e08da039c0f3018601c43ac83d10c120f3c1e58ce30212270c0398c1102da09b41158a2f155504263ac875b17a615bc084422b80e2360c030805f0eb21d6c5e983cf079618d41958d87046a1c5c136810909cd01ce061807100c21d643ae83d10c0a17fc1e783c5077a1124013807302be25540ed8c9314ae06dc0558cb9174e47c4044838b052212843308d7a821308ac0238108845701c43ac875b17a602f41e883cf079603bc13685b082131d643ad8bd3067a360c5f0874f02ba1eec43788a90dce1c8a061c07100c2100c3ac875b17a602f45be84ef0c7615ac06184411076225c3dc81f117c2056c079810913860cf40ae41098eb208ac59c8071017a1d6c5e98b7d0c76030c0f8815b17c23044277856b00c2100c2208839114a21a43a783d10bfe0ef40af81110212076c6498bb7140e295c0e085b90bf108ae06180bd0eb21d6c5e98b7d0c7607c4608807102b603cc5f08d8319c613bc2b580610806110441d88970f7220f4437881b0e9e0f442ff83cf077a0ce4181815d1386057c0ed8c9314ae06fc07683b305ba25520adcd8319c61d641e583c502b507c605e875916fa13bc3ad8bd30ad60184201863b088220f443788a900e21d743a783cb078a18b432b861f04560c740de81f1167108ae3ad875d00c218b432b861d0eb20cc405e8b7d09de2f4c2b584030c76110441d88970f7220f4437889910360f4430485ff07960ef4079822b03b6295c0ef828b183a05b461089c30e320572145c7590bfe0ef41e881db14ae077c038875b17a602f43a783cb04b2197c1968ae116b20b5c199838f0dae0a2c1d9422b8eb61d74030862d0cae187c3ac88d100be109c2a8830b004e057c89a800e81871d641e883cf008e1762038c0610eb21d6c5e980bd07a20f3c11580ef12aa0cdc0388b7d018618ec2b040718886054419b807100c21d643ad8bd30eba10ac2a2862d0c42111c32c82390bda315461c801900ba1e24408882907ca1bf418b8b388bdb1d6419b83cf07a208ac2ecc0ef01be25522b0c0df189115163ac8337079e0f4411580ef12aa1d6c5e980df0a7f3154624871518b1110e02f875911a201c40168443001e0cdc1e783d1045603bc4aa8061138601440278b7d155614fc31a824f224a158420884e5043e496c2a24561879e0f44077925d0a8b046408b83af87d20ebc065453f8eb20f3c1e8822b01de25540f2807101e6110c091875b17a615bc19e81590f7621bc44c8337009e2aac0288b7d00be00b405e84f305ba01843a783cb04d618e422383870dad110e19b8759079e0f4411580ef12aa079403880f300c2100c30485ff07960ef40b681db1386295c028804f16fa2aac2218411174e13940558c29024a2d6425ec21f0581110e3ac875b17a615bc19e83cb077a2f0409385d9193a05643d988bd10b6151438a90dd19262d64535832c866f08ac60e86e718410c2e6008c1d0eb218243028c0d048f14a42848bb6845701c407981ef0eb21d6c5e980bd008e0cdc032822b00ea01cc55589c30c7a0cec12381e30ade1fc40ae422b866e0184224841500ca011c038802d01e6017c3ac875b17a602f43a783cf077a25540f2822b0c7a2aac03b824d1386110c688833d0ade057462a87bb070e21bc44c830b0da5110e3ac83370eb62f4c05e822b0c7a2aac03b89c3049a25540f2806108921054032804700e200b4079805f0e9e0f3c1de871d0e3605743dd87b710de229444c879b01ce0e1c36986a105920aac58f43878eb22344302866f0886129c1d48a0684571d644aa81e5066e1054032804700e203cc0f7875b17a602f43a7822b0d421b5444a889b112e207c3dc87f7048e2aac03b89c3067a26ba123c33b048d08ae0308337089e017c1e783bd0456093431a82c7046508ae6bf8c490eb20f3c1de822b1a090cde0238071005a0184201805f0eb21d6c5e980bd0e9e0f3c1de8b7d09de18ec2b58441107a21bc44c80c318922ba44aa807d05ba093436a8d0506171a84115c2ad0bd9030e3ae875b045501c63ac83d1079e030c038422b8c5a0cda061c0610eb21d6c5e980bd07a2182430283c5018606cc503830b0892113c299822b176e360c63c80fd0c7a024459c8aab03f22b82185c759078a18141e880c3005206cc5038047017a13cc06e80610806017c3ad8bd311a21d3c5be807d0c7615ac13181c3088220f4007886f07162264924422b8eb21d6c5e987f3097a349438a8d3281871d641e883cb0c1205bc4e18061017a18141e281b30616281c07c80f7176e2ce429986270122024c5708b9703f20fa455582d5070d01863ac83d10c1218141e783cb078a01840778955018605bc0d989c3140e0c2c07c8063176e08ac90883a98126) (ReplayFast.packedGroup 6 0xa946af4063879e0f44078806100be1d64468875d0c1218141e283bd0942129c043866700c600fc26480d5020e0b0c31a842508be187453583aa80c719bc05e8759079e0f44078895509e60b740f2806100be029c3ad8bd30eba1d3c30483bd08b213b45be86250c76050432b924914d618ac44c82c310de2c7c3cf871f030610cc073406180be029c3ac88d1017a1d743ad874f07a2182430283cf07960f14030863901de01a40318085010e06c450381e100de03c44aa82dd09e6044c3379249113221bc3cf80e701262e5c086806702de270c02880f916fa48445db410d8eb2181402f806900c602141e283d10362281c1e7875b0eba2344030808700de03c44aa809115c2024c5cb80ef0c3e1824086810f0cb248448e6811e822718141e783c5052e1294065410f817a1d641e783d100be01a403183c50c0a1d6c3ae88d100c2021c03780f112aa13cc16e80850362281c0f080ef0c722f4c2ff83bd0c5e18ac32682c309b22aac58f8ba706761a9c65f8d0d03420a848ca410d80be01a4031808700c203bc30f875911a21d743ad86090bfe0f3c1de8b7d07fe195c291862f0c56155416184d917822c7c5d38405030501be30f845506620ff432b8263094a18541d5406780be01a40318c790eb2181404283c507a206c4503806101de1d6c5e98609079e0f2c078816f17de25544e1804f00a2024c0488aab16fa2e5c5709211239a019a034c7590eb62f4c1e886090c0a0f3c1e583c5005600c401781b301e20c740b78a0712aa2ce44e180f718f22fbc37e8051176e0fc45be40638eb22344031800e80cb1fb410d40638796017c01d803d077a0cb43ac83d10796017c01d8609006605b44e1806101de2d6416686090bfe1572030c7590eb62f4c46880bd0c1201bc03080630c7618f45be8aab08ba01a4672406380c201bc3ac88d100c631c4017800f00be1d641e88609079e0f2c019803d0076304422e826b02da2df455580551385018e3ac806300c201bc02f88d10c1203cc0ad8031071a003c019845c80c7018402f875911a2018c032815b18e200c400780330076491c6088c9302a6270a032c06f00c634fc030805f0eb2234430485ff005e148c0078d6b0076324c2ab84c280c7018403787590eb62f4c46880bd0c1218ec31e8b7d155611741f88069001d0186037805f014e1d643ad8bd3017a0f443048605078a02140d88a0703c2018431d863d16fa2aac22e8075008e019403b8955138613cc19e856f01ce1e7444b87b902ba03e407b8063176e2ce41f481f9019501863ac860500be0f141e880850362281c00283cf03860434291811f062e0182086c05f010e355c0428cb90eb218142ff8d6b0b5e1462038c3fb07fe188c252406f87ba017c3ac875b17a6234405e874f07a218142ff83c5080600fc0388b7d09de18ec2b5843f17c220e441d88a5112e21a442c806f001e02140438cb90362355c50381c30346067c2fc858b179616bc27a85230a2a2eda037c02b006201ba038c44907960f3c3ac875b17a602f4038863d155609ac02f803f00de00c446883d10c1218141e2800f01e202140d88a07021a05bc12289c301f203dc5db83af167104361e583172252031619582f680e3017c01f844900de00c43ac88d107a218141e783cb078a01c4555826b0c6a031418b800f01e202144aa81b1140e20841d440c59822017c3ac88d107a218241e58c7102de270c0a98c930656003c0a380c5046d01c6037862700621d643ad8bd3017a0f441e78239041e01c44e183a701e22552038c3d10c120f2c18b816e80df1d643ad8bd3017a0f3c1e583c504da2aac31e806199c60a4413f8ae080bf1d643ad8bd3017a0f3c1e5806100e201bc02f80ef189218ec31e8b7d1556112413640ef8eba1d6c3168073888e1f4202fc06f00c21d643ad8bd307a20f3c29f805f12aa03bc023844f03e1017e039805f0a0e01c40378c311872009462a81bd0eb2009c087811317d6270c5038051009e024436283e480e701bc62a8071037a01cc03087590eb62f4c46883d10bfe0f3c1e583bd176e1bf459c85010aa2076c6148a5700be009c0868beb13860144027812516fa2aac5ac841104ce087c272407380de30e462a87590c1218141238c4480bf1d64037807314ae017c4688387189a003c03780710eb20f4430283c5026e06c46168a0702ea024c5e58b9708ea128209bc75d0eb218141e783c50112030e14884ba80e701c402f875911a20f442ff83cf078a0ef40ec800f0302281c148858880df01843ac83d10c120f3c1e580c300de113c077895500e605b40ac8139026e2d6486e80df184105660388061018601bc227844707a20f2c3ac83cf01de255430283bd14ae02a40558b1f174e056413382c905aa131c30e849f07c105663ac8a57018601841e783d100de113c077895501562e9c20883cb0c1201cc0b6805f02130cac0a74073879e0184061806f089e1d641e880ef12aa111c03980df061501ce3ac875b17a6270c2b7833d00e20184061806f089e111c03980f3017a0f3c1e880ef12aa13cc16e81e50c5a18e4201805f0e9e17fc1de84f50212048c2a8922f02b22f040a487b30f76076445e886f10b622642a186d50b9e1a845e585a909bd04263ac83cf07a20184061806f089e03bc4aa85ff07960ef40ed8a57015202ac58f8ba70822))))) (q (q (q (ReplayFast.packedGroup 6 0x1d6439985a709b2161439a8351017e1d746b38d87225a36546a7915b038645e209ec6150eb21ccc2ff8c59189231442708c3d027a31042d386eb188904f630a87590e6a0d443ae875b096604f462686cb017a1c045cf45b18a7613922c9c6150eb21cd41b087651a2a18543ac873506c21d943738d108b171c3c23e458986c21d920d8c75d0eb61d640d845619af214ec65045459536454c5b843ff8eb602f443083ff0c7e2dea2a1c709153a454c5b9453f801e0bdc1e783cb078a08bc0ff91fd0a33009c18e44eb8eba1d6c27545158c7a18fc57944ef962a29943208af089db07340a744eb961a298c31e8b0a89cf1504272c40f0987000441688ad0ec511f63ae875b08fa455459e863d167d12ee431876f0022000223ec75d0eb629d453b863b14e1110e318862b088302fc30b860908ae1174015913a887f18cc31580bf0c2e0f3c1e5826904d607fc89d4415805244ea202ca93152a18ec53e43ff8eb62184554415b8eb6056a1f0c75d0eb62c14581863b15dd06265ce86a51731056e0ad81890e121c1c57341898eb6056c0c4870b161d0ebe4568884874f12a423542a1a2e208720dec63b153906c65e68aa50c822dda0c6c0bf0c2e182422b915708b904f630a860f0eba1d6434a8697090a09ec88c40cb9b1212cc6a140bf8c2a183c3ae875907a218142ff83cf078a0ef405f80a7037a0b1c39a87330542063409e847908ea03b40d88695052e032c1d387590c2a1ccc09e85a7037a450a09ec2a10eca18543ac873506a20f3c05f80a7077a06f4163813d0eba1d6c0718d5f19fa0aac317863504f2355c69b87fb097e22b45818b05105a18ec20543a7855607141c589230122279a1c5c6a3125602ac51441c5956a1a8c55741bd817e029c30a875903e206f4041413d854202fc0538461011502fe0e28087017e04f486241c5817e04f430a8759037a310209ec4a9000a185c30a860f0eba1d6430285ff08c2038c042838b09b218d4209813d0d2e12941fe876519ea34240e2848b050a2b221c5c6150c1e1d743ac8633027a1a5c3b287350e6634241a883878b0a0b562478285066504f630a860f0eba1d641e783c504f60a5c34a848508ce2124431880104ee0d4409e40e38bfe07c426f40bf81c60b5405f43379aae359c36580bd0e022b6a16ac087218902fe07186150c1e1d743ac83d10c0a0f3c1e283bd01060b1c6288c41011203b40d882d50d2e313414280bf0e6611d4065822b159102fe3ae80bf156e1aa43528ad085ab0f1430a860f0eba1d641e78297048e1a52089c43107c5038e30a860f0eba1d643028461066e1a5c16a8085094a0e1c3b287350e660d442c280e3055e11a44248863100209dc13c81130d521a945bf4113850a3622071c605078a0f440d8860f0c2a1d743ac8697079e0ef41d380e3053a0b0c8bc86350966123c6a140e38c1e18543ae87590d2e0e9c230838b01c6044c8bc86a3013a27aa089c75d0d521a9404e89fc81c7183c30a875d0eb21a5c30284a5000a0f441e78113159e038c0788d0907530934106438b8eba09dc4008863109211ac1c586a30d522ad21d3c48f1b110e2e05e8acf16862ae21c3c0850c1e18543ae87590d2e18cc361829d0eca1cd43998d0906a21614247918b04f10b5619b8461079e0ef40f882c718a2183c30a875d0eb21a5c62684610c0a0b5425282a5050a123c55643398d9612cc5cf433784f61854307875d0eb20f3c1e282970d2a121439a873306a21614199d18b04ed0c2e35486a701790b5e4908941015e23ea16ac6050c1e18543ae87590d2e12942ff8c41186a31343198635091e137c6288c3d09660912166c2cd120202bc49442cd815602b451342a18c2a0a2e3ac873503221cca123c4750e650916157875d0eb22dfc115c6a3158a19cc5c041f18c2a17fc041863109b5071e57781c396da1a945b441bd88f21cca0d9ca211271068e0db80b50317000487a879481071d741e783bd0d861af431982c08103020c001808083070ba4076416d8d5a119c888888a82b72bac8798b0c82b342e4139414186520bec1ce8146827316fc30641378eae1b52087c1e9036504361748296820f00ac30f8a8e80c704fc1a1806281ef188c20040ef8bf6129203bc03b01a101be0f0836502ee0692034c1e10baa05d409581c70b2617cc3ea4067800246140bc40638aee05aa030c03301d2096c03e405f804e003a023c0610eb20f3c1e28063008e00a40138291037a2b8413f8cec808f181403080470942017c043806300661d64468800e808f017c03180330eb223441e88605079e0f145cb8047052e2b84071809d0052281c91581b0808f02f43ac8b9709d6018c3ad8bd30eba0f3c1e283bd0cde198414886250d2a48fc30a8667008e2554033807504c609345be82c30c76062c58f406780c21d643ad8bd3017a1d7455586590c7a01ba023c063008e017c05387590eb62f4c05e874f07a218141e281e505ba039c3cf879d10de225c44c87b9249218ec31e8b7d155601dc8e689c316720cf42b7815d01e603dc0d98a0680c701843ac875b17a602f43ae83d10c120f3c1e280f112aa018c5cb8069052e0a44033862508be1a545be86670c7601be6ab848b1a4901a63ac85ee80cf1d640318b97079e01843ae83c5077a198430e82910d2a48fc535866705862c7c38f848b19fa) (ReplayFast.packedGroup 6 0xf92114c31f05ed07fe38a8d8a83e3020c30d413d90c61e5a071c027227503862a0840e817f28cc05589308107020c05f8617079e0f2c1e285930c5e08a4113800f05ee07fc28c826c8107020c31a85ff027a029c31984e10c5e18543ac843f0e6a1ccc1d583510b0a110c2028d7f0556173a041c08301c21854071862d246a3412071c3ab027a038c09d80e10c2a1d6422187350e6648d41a8858522f233f2071c13d014e0eac0f840838c720f3c1de813d014e0b0407080bf0c2e1854304860501c6020c09d863707a2106420b800f0a020fc438e40e3827a029c1d580e28883351c3658d42887f18d431780bf0c2e182422b845d082b00dc8af44058eba101420a86410c7a2da220ac75d0eb62e7c31f8b6a87db08fc10d43e18b52120a1d5c0e10c2a070e3ac81898b4e1cca0adc02507cd038609e80a70c2a1d641e783bd01c218c431a82c9031214d409d83ab04720f840ad8d15038608621f0c3ab01c218d431683cb077a105419643ab887e0f8409e80e10c6a18c409d80a7077a0f3c164862d017e185c30a860f0eba1d643048605078a11046c383d1083212ec25c8d6708fe003c1f6845f094e00a41d544bb8eba1d6c5308b050c7a2c0a220c43f07c204f407086350c6204ec0c480a7077a0f3c164875b088212ec3818b1c89771d743ad87070d462c52220c75b16121c1c582443f827a038431a86310276062429a80a7077a0f3c164862d0c2a1d6420983d11a0a361c0ad831f038608721f0c13d01c218d4318813b031214d405383bd079e0b2431680bf0c2e36546868d7f02b60f4418f8419043a1fac25d800e8313038431a83cf0c5a02fc30b83cb031204f407086350c6204ec05383bd079e0b2431683e1082e0f442ec8d8687c304f40538635077a0f3c31882c90c5a18543ac84eb087e34120c4c26904d600a401c800e81c304f405386090bfe0f3c1de80e10c5e18cc2aa82c7031213bc2b0854505560f8425f8d4f02b6089c22083d087c304f4070863303121514155862f09de0f3c1de80a7058e17fc27086150c1e1d743ad87590c120f145818b0507c21b2c31e845d1722298412683aa831304f407086330bfe029c3048555079e0ef416381890452089c29f4189817e185430b85ff027a029c31984e10312110c23f862f0d8a18240de845d0b121b4601b800e831318cc317875d0eb62e645ce8b9b031236546bf87090c7a2d141138a908d8b34fc25f8d7e8a8b15146ca45898c120fb422b4515815a02bc47f43d18eb60f42202c75d0eb61012277cd3f1b0e14e46b544438e721c4c6a340e18c2a1d640708d15087f162439a43d189de1454533863b14bd06d6550863b1501038630485ff0aaa04f405386150eb20f3c1de82c101c204ec0ad831f036a1514362912f03871f9445687fb0eda0d4439a41b58eb62c3c3808b0c82770a8c09d40e1827a029c30485ff0aaa1854307862b010612a40e1844301c20c7c20a843f0d8a0a8c10e87eb0fca218c45687970ff602d40da86d10e4a0be418b83d10e8608321e8c3d10c120f2c001802902de05223a1c13d054643e2392c60f06a20bcc138871f84f6082a368c6150c1e1d743ac88350d2e2e4413a828119be14e466b46c599f214e4680443f837a10fa20ac0bf0c2e0f3c1e58269082a09aa21fc13d1a7e341436282a0837b1d6c0de871e81c3110c31583cf077a04f405382c102b60bdc21f86c508fa1b4407046c5854634120e1c6090bfe15541e583bd065a0bec1e783bd027a029c160815b0d8a18ac1a882f70e4a0c5c15186090c0a14b43ad83cf07960f141de8d051a0234440e18c648e4b0f3c1de813d014e0b040ad8615010612a4315860f0eba1d6c3ac83cb04d220d434b872515762d2c5a78b4d14e619cc31e8d7a8e4b04f439287430ec3103c3a2d0d30ff51d0e1518ccf1a120a0413b4739897212fc69b472599f20c8464545459a8e14e46b841bd8eb615148a981bc8e4328fc57980a912791c4e25a8d5e8da31d6c1ff87090e261b42070c75b0e420ffc0708a888e431c243898b728e3f15145b9863d14fd1c7622f80270a651c6e369882e8e331be454c47178952139236bd0bf04391b562f6882e8da7227444346afa16e208a2fac671055d13be3ae875b09dd17ce000917b0fd517be00e81f289db00ec2764067833e019a2f6c89d110e1aba2dccd950a8232622b0c5610bea353a2b0c5ef0ac106365d28b050d4a2e7a0c4c75d03122bfa09ec5930c5e18cc31a818d0279150e3ad80bd177e18ec5ba41c38a1a1c545d4418d8c6a18242ff81c30aaa00f4319862f0eb606348a185b90bda17cc116822307fe11f438985428da3454c54e45f38c6a14fc19582270be61b162f785f59a7614f464545f387fe13ac35285448bdf14e42a08c908a8b1d742a2453f8c2e02fc29f45ed8c5e17663758d6a8b7318543ac87350e6618cc31a83610386185c8a1862f031a17fc30285af0c1e1d741e783c51b0e353c2dc846d0d2a45846c786cb16ee2d7c33b8297158516e630a87590e6a0d841a8803d0c2e02fc00780110b72162e14e8844838718543ac873506c218d4319862f0e6616141a885ff0b4e13640c681c30b720a7411682230b9e162c1ff45cf9aae0eb48bc45b98c2e00f405f800f07a217fc1e783cb077a036c06a81d706560bdc11781ff00d647f20e1c5ff0c2a)) (q (ReplayFast.packedGroup 6 0x28d2586c04504cd2c2e2ff83bd01aa0364042814303ad2bf62f9821a95eb12cc8ba4af380261caa578c78110652bbe3a28274838b1d740e24aeb8fd6004c8be4ae987aa188c8dd4ae385e60842570c24d15852b7e185875d0eb62c543518b1c95af355c69b84311a392ae6312869481871d743ac8605079e0f1406141c5959e071455c4acf86161d7456886a515ad2b0e01b8232957f0f4418584049577007c55bc43107c62abe929840a9557189430d4aa9863a0be2553c66708fd2a961a286c495430b8c0764a9f8012001407680eb05da01fa0d6c1ad24360dec08e4a9d8b920dd490d4a9b810e003a54ac03107f92a4e1bf82969523011411b4a8f858a0b1c02282e1046929fe2bc8571084129de61b8c390c1929d62d5850294d7130c2054a678856196a532c2f905ee0d4418f90bc94c7036c0698a5785c603c252ac4b308cd294e459882e949715dc0b74a3f891228ce1f38a2f88d228b628385850a0528a68bf8276944f067c0528a078e961ffa502c31705f1280e2838500940318ac30d49fd8b56141240ec27b103927ee254840e93ef0b9c14b49eb87b648aa4f1c4430ed605ea4e1c085033127060eb80da937f0de416f83d2936f18c421249b58e7a1cd42e088ba935f32d465983d293571c543244977a2fe09d24aac5091d59254e189880692a3000487e90da929f15f40b5494d85d61b8249fc62f127d252e187832c927f093c119493d962211a2496c34704d524ae011851321b524a614280a2923b1884131844f0cb521c6438884a9207119c33a86ac92031dd4446486588aa2192478c5850a0923362a888cc8ca3194436048d180321ffa467c29d04f12336213850508962272465c7ff03c22c443d448c5918a006400a8e96918b374c0118da69187140c2808547113922f687181f286ef1cf439983770e2522ee1be871291730d1430b479b896a1e6a45ac7db1167433c13b48b1915a09da3cdc79b081522b61a8873c9157141c454c83907cd229e29085028f5310ac3d448a58b0a228e29a850491430d3c30b489d8b2e1684306489b8b8e1cea33ccfdf05463962037c01f08ce01bc88d41e190720f8a037c467108221f43c58285014a028c33c911903c201bc27891e4913320c42074897802a110a44ac6cb0c8d224e31782b51123094c119488f9eba143474748898c2e0cc2443c13d1001221630b865890ff011442b48758f0a20a2439c321043921c63ba827490df00ac22491fa90d70cf41d948698c5a111c2124867855609d2432c02b0e39215e316885690c7005c8be48618b0a11aa42ec4a9220d216e151821c90b342ec13a4857888e109a42ac65b0cae213e1a7884d8aea185a424d14504e920fe1ea861f0c3520f60af802700fd20ee87f8466907343f4000483586a21db2416c01b22f9209e2c2846890470a8c13a482186fa46d240fc4390819207611c820c903709341044819896a4414233481582a60054409c1310f5e110a408c84b08cd202600a872a900f0d6c17c48058c4e1e7a18dc31b04211fde1a882768feb18cc15a87f3849208ca3f8c01522f91fbe06f80a28fdb0a043e947a98f5210923f2c2ef0dc91f56244850b21f51f4e121801703e51f463ff8001219e1f5c3e6c27703ee1aa61a886a88f97161439d47c98ef220023e3c2bd04650e061c087128f8b08dc11a829d0472452c13a47c3853a1b2436047bd81be004c3ff874b01451eee19582fa8f730cac92247b784ea1ed611c829d04651ece1b982968f63189c01884008f570a14247867c8f5312a423347a786c20be23cfc03104211e7604290e68f37119c3ccc42b090a0ff23cbc1df21a610323cac4490f2300e403d478f891e119a354c2fd05f10b6e25a840e82430b6c090438b8d520e2a038c3d500e101a62da80688f1b48544bb43e181120f823a8c34723811c8e3aa8722834b07840d2474d8ea21d320aec1e302b91d063a987408e572044395478990221ec23c3c8110f551e1640887908f0320443c4477d90c61f123bdc8630f511de6431878e8eef218c3c34773912e213a3b8c89710091dbe45e885c8ed722243e1476391121e9a3afc89d10fd1d2e44e878c8e8722b443a4739915a1e12396c8ab10e517e643285f880031d7c000472b8ee600020efc7630001039e0f280e68397077c0e5418383da060a1c6c03107191ca61b9921280c300a403040f787aa03da037c5b500dd14de1ea85368e4f0f5490147258af2484238ec3d523b10c66016831881e307b407840eb83da03aa0d7c1e9035d0ff61ea83fc81db07b407641ad83d206b223fc3d908fd076e0f381da83af079c0eb46e38eba1b8a370c75d0dc11b7e3ae86de87f70f541fd440187aa1002280c3db0a0113fe1ed84fe87f30f541fc442787ae109a211c3d7084510961eb84248a070f6c281450587b6141223dc3d908f5120e1ec848282df07ac0b7416983d605a20b5c1eb02d512061ec84808e271d643a546c58eb61cb230bc75b0e5517663ad87288b271d6c39341d583ce07520ecc1e703b1041e1ea810680c707ac0314589806a49421d9c3b30bf247ac40e456187660d5c40588128a8b18c426a853f807e10a2165c1cd24810b1616283b90595146686987d889df122468c44eb9ace14e46a941098082042225dd2530819110e3b58000887f1bb437a8b3087e3495420543ab804a) (q (ReplayFast.packedGroup 6 0x7241ed861b0cd2136403181890a6a141439885ab05f61d940c68d471a1a0cac2dc418d88560f3c1de818d0586087c1ff8391080906c603686390186181469b8439094a2b5a0c4c06d0bfe020c0e483db0c3619a426c8063085618e43ae875b0c1206245dc8b9f0aba44b40de8d47164210e40d841bd8eb61d7405e83cf077a06340de82c2831301b42ff808303920f6c30d866909b210ac31c80c30c0a11042188439036210140c486cb094a2d720c4c0c30c0a34ac25281888363030c30284b31a5606c460c41c980da018c21580c30eba1d6c3ac86090bfe15541ca866909b20ce45dc8bbd0a862e6c3518d891abe19c40e443398bfe136419c84ea872b1d6430285ff16590e46386912c839317fc03686090aaa018c06180830eba1d6c3028391093e231c5c68b890c3607243348440872317fc03686090aaa018c21580830eba1d6c1ea861b0cd2136419c854317362ee435191428673030c5c883391a761bac6a743398eba1d6c19c9142836300ac25283fc82770114213406d827601b48a180f300da018c21580830eba1d6c30485ff0d9624cc05e84df007e109c1c881b10ab235e40dec32b0e1e2d4a0d8c42b00c603cc03681b10bfe24cc26f803f0722020c21386cb0dd61d743ad86090c0a17fc2ac87b90b5e06f466543918d961d743ad83cf077a0b0c58a82a51a021ba468841bd8b1a2f0a0d8c06d218104ee04183d7233101b607983d700c610ac041875d0eb61d642ff83cf07960f141de813b1b32186c3348d950d9624cc5e684df0dea1bcc01f8b31175e109c2a884fd19421cdc179836116a61d940eb8d1514a208dc11a8125168a26f4007806d239104ee3738d630dce03cc031842b03620e4409d8395037a08e4215806301060f5c07981b1072204ec31c861b0cd23644365864510f2444423384850912062469741bd81060f2c1de83ff0e1e1c3423e81bd083a1544119832c872b18e440b84048277020c3ae84a915be1094361803f008a04ec62843918c721d743ad875916362c541e886710ce6205c25488708363020c1eb829d2466109430d84a90cd206c40ffc28504e906c63fd83af23fe3642079c0c321dd018e03181b10b0a1d6439b83610eca345438a8b5a80c718ec320863901861d741e783cb078a018c079826d052601bc52e40f3886a10ac0418045084a0f5c2ff81ff01e610d42158083008a109426a81ff053a12a40d885850c761d6439b83510722357c356880311190e463ac81b10b0a1cdc1a881ff086a10ac0418045084a135414e84a90c76030c13c87fb10020ebc88886ad08ce36242428489152a34aa0ffc063086a10ac0418045084a109c0d885850eb217fc1e783bd046e0e4426f81ff0e6e001407880d102860d840eb439181061d7433486be83ff10d40228083046e06c42c287590e6e030c1e783c505e60a5c108406380c610ac31d843507ae011404189ef084a06c40ff8233072201ec1e7883701d90e461e283cf01860a4c05e85d30ad61d743ac874f0c0a009c035810f00de246c56e8ab5132227840f284f105a216cc1ca833d06de0eca0ffc63b0c8227bc1e283cf01860a4c03180bd0362174c2b5875d0eb21d3c30284a500de2b7452e8991159216cc10f81e309d221b455e88bf07221c243a640f3a41a137a031c42b086a0f5c0228083084a018c11a8a9100da003c5a2861a80df0a143b34063885618ec21a80450106109c21281b10ad6018c079802707ae020c30d84a9008a02f406186050bfe003c33484df010a129418381ff0ba601bc197c7011b3101be31c8715065e359c69991e90b0e01ba5a2c5ff0d72032426f49ef8186093401489ef041918663ae875921d510d63ac81b10b0a18ec05e87330c3219a4380843495af10ac56b8b45181110d62ff84d90c7602f40d885d30ad61d743ac874f17ce359c6a78d95225a10d48b08ba1090a16cc0b6886d072a22fc3a641b18c7602f406186050e0206c46a784311a660f542529160875300a41d441b18c7602f43808b6b08562d946cc83d7017a1c0431c80830eba1d642ff86ed0dd206c45e28d790c36205c27e866909be00fc2134b65817a1c04061875d0eb218145b2849f23d236643768b8e8ddf1bbc5d84af9879e0ef4161875d1a5e34446c88489054a2be25b5c0c31b1d205e04183cf0796109401c881696d300fc2124b658186181425283f883ff07fc6c74b5d8856030c21884391a5230545a2c02b07f924ce0418b45031906261fe83cf079624ca061c7590cca1cd40c4866501061d6430285ff06c21ccc2d783db0186186a5adc7651a212d3e3ac8b4e96b345dc2334b57847a08625aac32b028d2d3e39987350b0a0d448bc4b45964a1092061c62301852d0e009917e96830c140fa4b399672360a59fc3e3167b43f43fc473f804a1cfa59cc6e71b0d2cde1ed8aaa966b12a41504b2f85fa0bda596c7350e662ca61b085ae9573198c30d487190e2119a061c1890eba1d6430284a11572030a275c4eb1a6d2c866bf84311a8d06263338b2103112c9e0db80b4964b0f3c1de803f008a0b220c4cd990cce1d6437581891ae92c8637387590dd21ccc2d38d78861318243028308963f00e42134b1d8072017a58cc62523752c5e8a68276961f334c400418d95be1d743ad818c946b1a8c58b45f78c0a0f3c1e5838d0bee01c24cec99d024e) (ReplayFast.packedGroup 6 0x1d6c115848f066d033e2ff84d90186357c6c48d7f03923642036c3cf0186018c02383cb0ca609b4224862880c706c48628047047206c406186050bfe0f3c1e283bd00c6187c310849f01e60a4c067806d09de136403781c504420b0a067c3c5079e030c149875b0eb236446748d2b09120a045668309159501b60318621078a0f3c061829301e606c4302861f093e011c11c8083019e12241158425095201b4676827f21e2119c88887de80db122431083c5079e030c14981b10c0a187c24f806d01861884037422b855e1d743ac85ff09b2091411584b70809033e0678062861709641614309804a1bec37c8a7880db1d6c3ac83911599018e59c804700c608040d88605237e189c30880c321da01b405e8d8b0d962be205ec0c30dd202f43658d6f246a342205ec75d0eb61d6420e8b330de22f32036d0ed0362181403191bf008e189c061824d017a1b9c6998d8f1842122421e806c817b030c3ae8d8b1a5e30743658489087a2d7a031cb3900c633b41e790ed01861d743ad83c500c6362c36580bd052609fc1978ada80c7011c1e783cb04d243b41368037018618a40d886130c22020c3ac86e90dce363c6bc80630e66109c27e85f6831300845a0404781e6062402390ed0d960eb459c8489019f187c8874047a1da0ffc02381890d4a03cc365830906da06c43ad87590bfe0c2c2b38b8115f62a345c984df0822033c19d8b8b148a1c1c2b185d7072e1c8c44f87bf0e99159e0d880c30c0a0fac24f430b8eba1d6c19890ed01e60c2c0c4c3ff01e606240d880c30eba1d641e783c50ace2e3c247829b19b60a2456e4567836213a6061860509490ffe184836d01e6062487681b101861d743ad860507fe127c1d68629066213a405e8567171a2dfc2088b870e0e1bb46cc45678362122488691e889d319cc33881b10c0a030c24f82af087f1a9443843ff8362431418480f3031218443ac83ff19da1ccc39a858506a20a04587827687ff0db41ff86110eb21cd41b087590c221cd404187650dce10742dc8d14883b1d743ad843e87ff187c07990ed06171b2c59c430986da03cc876808309520eb425c83090c3e0c2c20e86cb07fe31241f58b68883b0c241d684a906da03cc0c48083083a00fc21283eb01861d7432f806f091e2b2220ec30b0612187c87683ad097212a41b681890eba1d6c6188c4918aa10741f784490b9e2faa185c30921da0eb418584a906da03cc041875d0eb2011c27486a3164a10941f5848f171d0c260618189061218a225bc281159112b601283e2861306c430280c3093e0eb41b680f3031243b431c85d307fe12e425684b7095206c430280c3093e1d74184856715162a642449260861302f40d886050186127c3ae875b061212242c343098c22020c3ac86090c0a17fc53b803f08520c24399456781861d741e783c50ace2e0c33b829315b1159e3ae875b0e9e16dc9308489171a15ac19d856717ca2e522e9c30b0952020c3ae875b0eb2011c27486a3164a2f345c784290912118c6978bc506121bba2e7c2430e322a8a20ec083084a2c9455f43ff8d4617d21d6c1b121890db60798189018606c487686110eb20f3c1e282930e661cd42c2835106da0c2c20282810ba609cc40087f922221f5c20e83ad1a3a00940fb86f51ac50eb63ac86110e6a0d44876836d0616030c0d880f30312101414082730e6616144009111083a0f141e782930ba61d743ad861f075a358c36583fe883b0f141e780c3052606c420282810ba612cc2348671083a352a202ccdb0966335a1b6c189078a0f3c0618293036217fc26c80f321da1d743ac8605080a2b545d086cb0cea2e0424f861f06d910160c483c5079e030c14981b10bfe136407990ed0c0a173c33b8245093e0fac30f840506d9173e3ac86110e6a0d44399858503120f141e780c3052606c42ff84d901e643b43ae8605159e2b443658671048a127c30f85ce8ba71d743ac80470d462b722dcc2f30a87011411a4189818643bc0d88605237e1884876875d0eb606246b18d570d96150c2dc86770dda1bd456d8207166116e66ab8d630eba1d6c3ac86ff1799150e3ae875b222a150a0c4c62121da2ce42dc84890c4e34bc0d881888b731b2c05e81b10c0a46fc3ae875b0a86161e5c6832f0eba1d6c88a456b8eba1d6c5c686f91705150e3ae875b0eb22e3c546863d172513be1e783cb00722c32275c58508f50db6061836d1af513a6023875d0eb228d4583447d8ebe19ea220c0bd0ce2011a0d8c1b1228110d611c829d15850ce60db817f0f5a04ca0e1c03313d506c630881c2816b221c05a40638d961a84302846100c606c4259841d237e189c2778338883b030c3ae875b0eb20f3c1e2829319ae0a0456e83ff8dda2b6a0d8c6a108c217fc26c86cb03610f463ad875915a61bb456a4395853a2d3a1c8c6ed1595018e03180f3218a030c30285ff09b212940e4c1c9091e0ce6061875d0eb61d64220911683631d743ad81b0839343443ae875b0d9612cc0d8c619173d018e86280f300c6030c3ae86050bfe352c0de81b109b2364436584b3094a2dfa0ded0c5091e03ca0d8cd4b031a12a48ba418d81061d7433486bc83131b9c8f4406d81861d743ad8759079e0f145af8b6316c2062437d863d158201b459141898eba1d645af867316c501b68938a7a80c706c403685ff0106)))) (q (q (ReplayFast.packedGroup 6 0xeec1608633058d21ae1e683bb0d6a1b8c31782c28adf15bc435480b90160d5a5aad11f08cd2d4621e8cb6969f1bac6634b4b89720aac4384b45853a07b40f384a901ae02b46154b3996721cda5a0c60b0792185a59cc3c30c0e1c4a599c66d0c3503f601180fd07cd2cc62e181ae965b0d6417c4b2584fe07ca591c03324552c862be816e963f170c90d4b1b86961b1258ac49909012c4e91d8643136d2c3e8a38276961b199439e4b0ba4aa102205ac0b504f12bee01583fa95f316fc2524adf8e861f6256ec6b30dc514de31385230a6d2b6e2248b1e8d6300643584ad9897233c256bc507023d2b5617c833f05f50b662fe842905b2108a569c66d06ed2b4622291fa893f0cbc282849f0a052b3e3358482871b0f541c64acd84fe44ac0fb87dd8ec61f72565c03f01a52afe31684470c3e196a527c08100f600a41344a4d83da079c1e683bb01ae034c01e82c29373079c0f58b4b149a04944dc49bb83ce07ac5a88a4f024a26ea55ec1470296010c2aa4ab58dd6315a553c03b01a52a8e37586e91b2d2a6629c853b193d2a46303883f0c3618742534a8d83da079c5894a8b981610e46b44a798c1607b40f58079010200ac22b4a7783da079c01f84c901a529c6215807a94df46240f94a5d995610cc5fa430d83ce07ac1864a518c1618043038a770a16310a522c36f0e8128d630586010c6a1572497c1ed03d629c44cc804f125d28361e483cd005a009c13349ef8e72077a4f0c2f3028d276e21e8431180527661ad8734917f0d1c19f823481b3144c21e871507ca22fc32440d781ae002406c42cb810a0734165810f8326170c08749d3889e00e421249bf91fe049447049bd99f60c84646429985ee0dc417d4295852a0f0414c49b38c3a28024c8c4b509c9260e1e383bf067e25ee10782090c4a0a5a2afc2dd09e604da2adc55f0bfa156a4a2c3d707b2179426d49338ae6155248dc93305f6468c1ce81d90a9e246a499c3a10286076448dc5e30a09244e2bc8571084d239e2fd84de919b0a3c14681bc918f0f3c21448c38cce2aaa45fc29f10f1227e04384c908fd227633486c0911b18d402284ef085215cc22f47c7807a18cc3e348878cd6133c23f405b8f06016a3c3c787105121de0a980fe90db18bc11a4837849a00a401b86210c5e24fc10783a9103708d41cf833f008d205e38985c10e79200e22f84268e171c2c119443f8c6610fa385c60f04190d16317824f0c420d2c1a2870b041d1ff62bf857b07191f2635e86c705ca1b923dfc5df038a15cc2b8838c8c87177c32147ad8d9619ea3c4c6310d811e06245883b07cd1da62e6810e8ecf1724087425f8052097c1074765887a0f8a3aec03b0eb7141428185710ab913be02284ee8eb30df4274475180520934391474f807a18cc15e82368e9b17140e24723841a0de41074719849e18bc106870b800608d237fc04508511bee1d4824d0c1e08d237cc37b04211bbe014881a8da71e04414429b89320a6a358c43307c519de01b8255045d19d631a8a908ce7054c02e46718bc2179428244b78b4e1412098c4b70261197e12c8ac28ca70bc407646438ae604e230cc4b908d5125e2df84a083b7125c22281c482870e840a185e703b50dce17383730379183628983e48c13093c317865c8c0b32045f885d783da07ac01b85d68bff32940cf8c628baf00a42eb45f7833e2fb22fac1e703d62d522ebc24d00f1174e01681e903d646b22e7c42b010116e619089848b0f00bc08c456b83d207ac08c456783da079c0f589b311c202ac4bd45638d6e0b9437144ef8c6a1092274c6150c1e1b8c34b44b78f1220ca24fc571088317940e2443f8d7e1f94119441d8b4e1202202d0b721a61034385821a87ff021c336848087a715d4362436b8ae20daa1e8c37923950f3e06c80d50bce050c1d0808503ad0f2e24c8aa6878b0f14049809d12250f164ec809511cd0ef617880f0875b1a0435886e0872b0a1449487c904e90e464c18a6f01f2274a1b6c5a70a050cde31586d90d810cbe2df85c50a050c26290811f02320d248d342af8cca470a023c047137d0a4e02388cc848b011c4614201808e227209cc047027107c60238750838b011c30641bd808e0f4a041c83907c9011e041866d07b2011c0f8418d890a12a423f40f3804a1da41f240c38992120a041c4e901860f3c1e28297037a03cc142875b159603cc10090c501061d7412287011b2a063433486bf09520712122c24515910a2e365864323fe1b4c43b42458d4610fa096c7af025908ae4e7812512c901be03789da84430a1488c4203815602a4438420188820aba0e4c0310419071614e8870836315041908064819f283453981271309011e02383ac81970a043e840bd865a1ff2023c61101061d7402386bd09520e5435f406f82ea2862036c87d1081018e1428870808f01b4023860900c6194c313845f049a08041018945036218442ff806f09be032c3b28b5b1a1a02f468240cb8c2648aa037c06d008e182403186530c4e117c12683cf077a0b0c03a845704022514041842900de2c2c17b406f80c6011c329806d128a080c309806f001e1844145406f80c6011c329806d128a080c0d886130116003a036c0c300de018c023865300da06c42ff84d9078a0f3c06182930ace033c6ad8d8b01960f42067c0cf078a0f3c06182930eba) (q (ReplayFast.packedGroup 6 0x18fc356486d849e21b285ec20f042208e413d8159043142c632e82ef0dc142be00f872a903718bc40d50ad8cce19ac3705073863e35ba52ec42b03d607b403d8a5c9d2f1ba43758f8a9d1f1ba479c4e27a192077a6ccc6d90cb5299e11c8a6699db008c6764d95854639ba6c8c0750db2352a6c7c5f3225d362e2f9885a889b11342114d898b5e2c326c3c01922f905fe0db817e9b07122c13f83329aff1f840f9475f8ebe07ca6bdc7eb043535be0db8d6f088535e618f814a96f710945bd842899a706dc66984429aeb1bac3748fd89ae3007c8be4d6f8f5e04ca6b5c66d0905354e2eb8d529aaf0a948be87eb1002355a5bdca7709922dec44f4d6782a6037c46f46d3804610f411f8b6f0da619ca6b1c6e91db9357e00f8c389ab70a946abc275103a08626a9c75115c209341d48235041e0b7c1cf88bf0379206e49f824f041e206c1064d4f917e011a6a5c4d5057a1efa5c7c66b171d351e80186e72001350e3738f269a7f3b4c69dc6e71da134de7bb86e71ef134ce84986e7212134be83886e720dd34ae25c8cf49a5345fc8594d258a162dbc40488289a430a8c0d14d1d8032346621e81e09a2b144c41c4d118856141c1f24d0d853a0c7c33a4d09a31a19ea682c6e71c2d340667487b699fb0a0413a478789161e1a67cc43d02a6090c91c4cf58556068a676c43d0ce5225656f8894907720ec2564ce989121ea2672c2ab04f1134e26981c499c71f7c3d4c29f22221ea42564cdf8b5a120266dc28919af008c24a819f10ea0f9a60ad17d182911f623e83e698131bac7704977855625da03ac54509aa0af43a787c700ea30241e740758a8a135415e874f0f8e0f3c03a842499a71dac0bf4ccf85121ef2665c43902a608fc02e4cc3847e086265fc6e7206932e6373908e996b123c5bf4cb1803e2dfa656c6e9190532a60118ca18a2622a264ec4b519e10e761ce81d6993312d48834c938dd240f2648cfbf0c4a41e2645cf470c423df2641cfbf0c4241d2640cc830c4a3202641d0730c423eea640c61d1f71204639584b510211e1e895878707cd31f600f8c7988620782638cfd10c463e9a631c285014931761428276984b06dc6124c599f9218948464c559f921884843487590ea0292606c0211819314600e827f21c131362f481d6989308f45924c45850a437a620c01d00363a5a537c23d14de2d5a61ec27f21ad2d7e1828b5e987312544544c3585da03b221fc2bd087d30c628585091db130b628585091da930a624a811289570e7c35f415d89560572612c541026502d625f82ab036e02d2610c5ad09052abe2198aae978f005c5e34c1d890a07823dbc2810fbe20043db90f09833141c272853509fd30564008822982312fc2724c0d860a4382604c2ed17ed3016308860f0f912abe55786b0980308e403c4bfd8dd23e62328c6110c1e0af432887c697ef08cc11b834104d92fce03d8079085608e439f475f8ebe19ea3eec7dd03112fbe00a84330c192fae219840a97cf144c8464be58dd23a2a5f1c6e91d8d2f863748f0e97a714ec3cb4bd1843e2f3e5db807888fb11f44124b6988622abc5b44bcb8866383a5e4c43307e12f1e87187ec978b0b8c0de4bc3802e00846d54bc1854a25da49ec2390f8d20e641c8b6e87470e8c0eb4817902e1cd23eac58d0faa122449e8824977f1634428c85109f52ef629d840c97770c8c11b4bb99cbe1ba472c4bb782ce05ac2c0807c976b06f4904860b0aad2ece218879697630a048704baf869215dc8d34bad856a08c25d5c5710a652ea61bc831c8ebf1d7c3ed44c58a32102a16cc4c50a9a0b625bcc43308192dc65b88b78974f183c5d348e791ce22325d3c54712261402220c44109052e962fd85fd0a652e8e01b82348d0b184430786bd0d0a1cca5d0c5e303a92e7e308860f0db60ad43604b9d868605aa5ccc501173214125cdc1eb03d2045a5ccc5bd0a652e5e2a3844b02752e5633884da972716342344b91971614a25c7c4c709062c4c23f4b8b8b7a17142404b898af6164a5c3c43108192e162d3841d093e120a5c1c5bd03892e0601c844f084d2dfe2c691208a63212c234452f8a62180c2974b7d83d607a408d8c2296f7190c2414b799c4e144c7384b77a34e46a45bac57708412dce08b91af023d2dc6284850b1c512b362428a65885607822b7c2a514c907960f1856e8217079408548c780362b3206cc01901b11d7601f875c852718b414941218eaa048244ec03f118d1efe318889c871f0f543df4069871e01a25b5c62b16d52d863508b60964b007459249838682260a3f7c0130fdd29162dd8a44962b199c58a43378cc60cda1b5c5df06d50eb616f83ac883b19b420e46fb806e1bea38cc6210e3118263108608923b18b448e43e187b60f82186c043061929de0438a768dff18d437f49d38c5a274a09dc635027520de2eb88368ffb0f543fe45758aea22e254ac62715291016202864896df006421e83e496db0f5c8eb4b6b8db219625b4c43109592d9625f82ad05412d8e2a0840c85a70b7c160413785a604da25ec2e1073e12f25b0c21303ce07a41e683bb014e0ab416489c69673007c4544b0d961a2ce2085c2dd09e6042a5afd12b0f4200025aec08709c211ea580c1e703d6000c0a44a498c5620fa4a4c1ed03ce29244a480a9160126ce33189b2959f133c5674b5b879a) (ReplayFast.packedGroup 6 0x12a45464b6987860f341484aa78c5e117214dc3c3079a0a6a532c02503da07ac532823911792a1e25f840e94cb2994040498783da079c553490d99de1bac66e4889848608fc666424797f2303c5b48c02840b1804316862b09c106d655a8c4282170f741e18607079a0a5c25086830d26042c236873282170f341e18291048e00b40da81ed03ce091c00280d3079a0f0c14881fb23ca0a5c34686830c0e0f74250860b0a66042c20f8b5b040a18d422f89db067a176e62986e718ad042e1e683c30522181c1ee84a107b20a5c341810b1555081630583c91111042e1e683c30522091c0fd91e507ba0a5c346860b079222241e1860707ba12841e682970d06091c002848307761a4c0da81ed03ce034c2d382d30d1a1b0c148820503f647941ec81ef0cde182c1e481eb08be1b1408585d50e4210f406f85db1ad230b402a88de8e432fec2b78c168bb707b421e80df1ad230b448645d597d22df46238d251885091e0da860707ba12841ec83cd07860a5c3498683048e003a085c3c9079a09ac1b7810a883f0f6455541b5890a06d41c9c01f03c10dbe1dd82d3067a30cc623823f17d10cf60f681e723b10b7630583c90d8a07b40f38be9181e307c60d87150e4106d61e183cd052e0a448ed91e507ba182c242860709421a0c1ec827b13b600fc555841f0ba62e648ef80010f1622a45b88c090fde302a085c1ed03ce07a40f58a83130e283c4ea8a87150a242452f875705ba0cf42dd836f09e60e4c0f2810b0baa176c0da846d14f9476e242860707ba12841e183cd052e1a0c34691e500060f64148827b23d207e45cd91df14ca0f7430384a107b247a412782391556002430083c903da079c1e683bb0c5a18ac16182f905ee0d4418f832d00ee13848ed91ed1167086c45987e6a3db33dc5fd81b3186547a630583c91556222631684591111479624291e523d12a6e1ec8a9aa3d7133c16151e98c16181c1ee8533003e0f341e1829123d2299401481ed03d601ec040803904c622a43958513105235240898d80a3d3175c01483c903da0f0c1e683bb03d631940f0917d08561fac03d8081006608e40fc8b7d054608628f2c3cd0786174c14851e38a66140a8f0c50b1151276e4ed8c0f086634f28efc01900462fb28eecd4d0dce35220d9c4bf086606ca8edc60109c20f74305845903da079c6a28c17189e10cc8ecca210366475e48f80af11f106ce0f681e70365472630081ed03ce00f406880d3057a13628e3c58506a22c328e1c3d7233d47068e08c4f186621c615284b310e1470625a8b4b10e20a8c6854bf383da07ac01a8bf28a4f149429381c4a193188486451bd85ce09aa54dc033153546ee224844704d546d62e2852ca24f292c89351af861e0bda8d6c22705ed4576313803104b6457404051a988624962880c48b2201468e2bb816aa337141428185710bca15728cac7130b2e171c28142258006089410443d38d8a0f4c8c9c57b0a01462e11a82e1046d462612882b3158546162e387328aef15dc2be8500a26b15f489a470b85d21c2a854c5732151460e17680f0969318845a4517b8ae2171c0e251778cca19a437041d5874205340ea5175807605328b8c035028d2d1e1ec8b46a2df04fc19642e385c61b0a8b3c625041906060c081d8a2c7183c30a8694978b0f1c19648af873e2f12405c80b115d45861cc832c953b189c1064187830e2a728afc74b0f492a4e1738a92a2bb0ba41064d538c6a354a08ac2f30a0a140c08a8197033202140a1515b86f61d9a2f8c3430be1455600d81dea2a708fc21c81b0a29b0a9410c47f385661fca684cd0904e91dde3bb829f00ba0f940a88507023933b61f6823f246e33b28a3c11723c204728a1c35105f14506316861a8da7144c36940d9847e036289fc23915f917c62bb85f0a26f205444b831f0ec60bdc17e8102a26b04440b5512d864e0cac0eb51298c6a156a893c041028d44965d58502a23700c490b4b8b8a0a153c19644419716110288bc6250d2d4456191804122260bda753c2fb23360be24aac9551fbe3f942868ea292ab44544aa8ea6a22b144c2859000a2270c941a48146a21f156c2ac8573084931360688c4d01a9443601e822e8b9317240d7510780820cac1175105873e0b940de43ad849e1884107820b00060eb449f50ff8c62134435e410382a6005408150fb8086152c0b78146888315c422050f58b7a15c42ef81c48c87190c8fd50f3891611a2321c4010c86140a877c5e103891d368fd83fd0ae21d32876c2a305563ffa604c5090a163022875c6eb2139438630e8b328f0f006c3c34d918c623642665c015199501d631880749853007c614410b8eae042a149c04305252cce1ec8b329aa700dc6a94673802a19ca5c2c66d1709431631090c49883007c6204b6b8c3a2daa3cac02b0f29337e0448cde984302246104b818c5a2e022fac0410be92dd62c08b748273112c09c50df854a39fa86ec6af16dd30b62848c2d22ba3f3286dc0530145436611e8d7ea1a3131c91d481b8c42206a5d1c62f04b22e8a58ec3d7163943368d386032435432613190c78052083a862c0070016206a5bdc087099200fc5bd469187b21a4229fc4c90a7d1c6e8ff871b0815430e17e90e094cf434c85b840b14ce0862860c48b1151337e3368cde984319b461050bf8642216a356c2a50432))) (q (ReplayFast.packedGroup 6 0x1aec38486b90472083c03c82f30aea2c3432c858509fa117407b836f13b6346c64c8c368d730b4c004800502b22da413d81ed03d60194459842b06a201ec54a82f903f2196c4ed86b9186d1c2630084d919f6479468546bb8c02136469a91e51a891ae610d87e7219e208a35bcc4f0ade30ca1c5cb6905a600341c542d382b2182c30081ed03ce07ac46082d30d6e00ec03b89870d721aec0a48d790aa91ade35b83bb07860f341e48b690ba631940ac8cf705a609ec6428d130a821c241a882770ff6200486987f1081e2df45fd470987763a9a35bc15905a623045b4827b07761adc33485d318d21c24400827706a23a9a384c1ed03ce45f43f880231806345c0198a8d07aa034435d870890d709dc3aec82d10011ade35b875d05a6002c4e588c107920eec3348709065a45642c2827b03da079c1e183cd066609dc242880122220a5c23584a901ae21ac8b1872f05f51d761698033001605644608b6904f6182c3008607161a0d442e986690e1218ac22e875d0a5a0e3413b880122fa477c8a18c668d6f056416988c116d209ec0f681e701a2034c14e86bb0d6e12a435c90f9161a0d443848613000e0f6c13890bd0ff607e48698a6714f2103c2058a99151543e6300860721f235e42d750f983ce07a40c98ae51af30f6c3844b35853a2cd24e5c2d302b22da40f681e71a6a33ec4e58d79053a035c06884a90066301c64690f90ba631aa87cc809106603846b24d7985a633ec5b490f90ff6200485b82190472174c63581ed03d61fc48be8c07002200cc03c49cb84f607b40f38077130e0a74254916511fb079c0f590d3216e103c10e85351af10cde15181ed03ce07ac86990b710b6086418f82390296272c29a91e9180d0b4e47e8c3f19f60a8c13d827511fa30fc67d82a302b234d430084db07760b4c4608b6907860f343fd90d3216e216c10c82391396301c11f8d55066e0a5a8f4c40d00aa014c46c49cb83da079c0f58029010201e42158035081a32344e3c129025625ca47ec1590c02136c1dd82d316d2176c13d81ed03ce07a447e84b519ee208c15188012222271c47b88e5139611a42c28175032a32aa4e5c27b013230524e3c2a3096a079c0f481eb0f1a02ac4e38c1501ea174c63448fd91fa272c8ed8467162202343ff51db8126272e0f381e913ce02a44e548fd84f607b40f381e907860f3449188fd11d20a8c67b91e9090a0a5c312848b0132476c67951e983ce07a488c835102e6064c65251db80620ff42158a6aa38300d403d48c18c02056426c8a4d079a0eec161827b03da07a446091c123ca35146858c4f096a0a8c8ed51e5a3820f341dd82c303da07a459591e518660a948ed51e5879a0eec16181ed03d20aac8edc9e70126248a460c60109b234d467d8d5d187e12fc15688c123b547068e08c3b169635128edc1ed03ce07a40f58d3519f630fc25f82ad182a279c4c989231446216407a8049024a31ac60380e3191905661e183cd02b20a5a885d10b0ff5325e1eb91b68b7334c43758d1e82b32da40ac83d704f60f240f681e7079a0eec0f585d3163218b43188d7d0586342c63a8d9300363054627803f01ae0344209841b000a01ec0a48c1704d60cb464b8153047e16e28ecc3d70c622b2a5e0cacb07860f3414b4b29852e2b2e3318aaa8d5b07b40f384d515951a5668986e71a1d05661eb8b6907860f3414b8b1916522da413d81590ba647648f291db03da079c1e683bb0d420b0c06b83c3052e47a431284a9000a07ac30a862d0826106c56e8ea700f614141a8872f0b0a1a54242827706661fec6aa8d65180e33ec6b090b70e860ebc38a823f0d5a1922594cb6904f605642e991d923ca476c04281ed03ce0f341dd86a10586035c1e1829723d212a400283d70c16181c0f586651556104c03d852d071a180430385af161a0d4413b87fb100242dc8888aa7178233ec594846a97830a945e0887323be34c28f4c3d703ce07ac0a4841b1631476e13d815916d2174c8ec91daa3cb09ec0ac8b690ba647641e683bb0d420b0c0f681e701a2476e6198c0198460a9413a87fb216e20040f681eb0fe22f048a68be9002230028ecc039007e2fa46198c23002a2f028a1c7f117fd327e58c82968e132da41c5c3c3079a2aac14b41598d420f5c5b483cd02b20e2c371894d0c5a1a0455541598c021a8405384df079a0eec161827b03ce07ac021830d028e0c7c38482f906a22b94166836105562ca40ac821c965333ec67f858d19492b96300860716511c2618f82ab04f609d43fd8801216e4444179912f161a33ec2c2861887170eec30086a10556029c26f83cd0586182c1e481e703d60cb41c5899314462c245728125193e1c2430b8b0495db079c0f58417083205221c5c3c907760cb40f681e709720e2c6b289bd15d9326e0f681eb1326248c0278a60954f326c3738c9e9293182c5b68aa6859b07b40f382cd12912cae25984b918752a160f5807b240a01e24cbc7f110011bf63738d4c872331bc670860b079207a41e1860703d614cc18e8d81060a144c4cb8055072119061e483c3063a07a40f5843d17f2306c5f686fd060a2cac320839094db433c8a182768dfb144c5f68243087a29b437e8a84985b33fc3748d0e9813319c5ff8cd10c160f240f483c30c0e0f340f5861d1a5a14cc18e826d1a460c14121839096fb) (q (ReplayFast.packedGroup 6 0x2bc471456783ce07a404a80ab01262712199d1db045307b40f48917013a23a20fdcc07045234d207ac6cb1a1101a603483db01ea07ec5b485d704f6182c30081ed03ce0f0c1e685d30bea159c8e4855d052e001428085050c4a294c58c86650a0e161426c89491732035c1fe822d090a0bec1a88333191a301c6b28c6b1a6a150489b44f783ce07ac27b899912ea04ac4d344f789ee2cec0938a3089ef04a40928a3c80d307ec30081e703d2181c03485af08c7021491e406981ea2da42b381fb01ea17d45b485d30bae182c30081ed03ce0f0c30383cd2392003414b862514a62c6433284d90c5e252439980d70d2614b41168223152a272c0348c8d180e31ac69a8d51002a2f4a034c9cb0c02182c2ac899b03da079c0f481eb125e1a044d08463009e26944ba895f1352269c27b806888c724e4231893a934329f42318a808d0307b40f58a7b1346013c49b456787860f341eb8635193d0a2e042819483f72da407a860b0c020f0c1e685f50ace0f5c0fd85590dfe137c529829683fb30fc3de8c0683f703d42b38635008a0f5c5b483c3079a0eec0fd823316520b1a0fdca8b01ea159c31a804507ae17d45b485d30bae18040fd81fd03f2093c007861b05ee299c340831f0a0a140c26f85350a0e13bc215828b0c0b31ec3738c76851718144fa91370cca307c6078c171836304c25c82ab0e2a0a2a302c815180d159e07a85f516d2174c0f789a10ace18146138c8d18b6322464784b5002a2a64272456796d2174c07a85f51342182c300855d09b6175c53885671337307c3758c0a8acf2b642e9856718d6308c25a899a8acf2b640a9856703692b6629d85411aed29c66018c3b1a9a31a469c81530a7a159a4d0c60b01ea17d4300855d16d2174c2eb860707b6140428285850a66189c5388c031a6a31a400a89a10c664662538cb690ba6182c07a85f50c02157428285850bae29c454585411aca307c62b8c7b096a00546784a8b81ea17d45534a718c1603d42fa86010aba14142c28a71184e32646464a7196d2174c30580f50bea18042ae85010a0a136c2c285070bae29c42b38c99148f301c0a98c6a932f180426d81ed03ce0f341dd82c7132e291a538cbe9226e308a523ca47128e02a457f4a6787b603d45b481f9235a0be4398861a9397272c4ed8d1694a718cc56549f5984e2fa440a8c22934330ec56c8d4485a70b4c6a8499b80261392114c2291aa921ae127862f04610b4e3748d608453182c30084030872136c22e833c82b3267c4cd8707134103de26c82c301ad03d65b485d302b20b4c004800503d607b407a807903f20be41a8827b01ee21ac63440f782b20b4c00480f7000a07ac0f680f500f227d403d842b047208a46478cff036235da114c0f516d20b4c00281eb001207b403c826301ee174c0ac81f913ea0be41a8807b085609ec529822910d6316a114c53b0452208a529cc8514a62ef24fac60b0c02079c0f58555029103d607b8b690ba60b4c0ac827b0c020f241e18607079a0eec07a8cfb19ee31945fd80150e5645f4425880104ee0d4458685850b5e11ac042877d896a30ca07ac0f716d2174c169815904f6180430380f518d2300c00a917d182a200461d8277010a0d446c440f596d2056416980f70ba6002413d860b0c020f240f38607077607ac07a852d0efa11741c689cb0aaa052419682fb06a209dc3fd880121a645f420691df1532347a3bec00d16d20f0c1e6862b165103de07b84079aca0dbe3738d6081ef0e2c30580f716d2174c07a862b07921b1430782d3001200140ac827b03da079c1e183cd077607ac533832d029214d418f836f19ee31946898ca50bfe006c4fa807900f607e421582f906a209dc3fd880121a61de43be8407014a118c0be49f59a0633dc30581e908ba2fec21c8d0f0e2a27d2533c0f716d2174c07a862b0c1e0b4c004800502b209ec305860103da079c0f5814705ee0bec2ae81f906a2141403c8b990b0a11741fe848506650dbe1e48009000a079c1dd81eb065a05248ee85350c1607b40f58823041e01e4179845d161a161427e838d13960194206882f10662c448b9846b043a12a414e83cf06dd272e4ed8d2308722ffa411c3c903da0f340f5823904d629c4032438b86c216ac58640f585a6056413d80090716079c0f580f50292208c29a8cfb1a1633dc16d82ab15dd03d60f681e70c0213641e683bb0586035c004838b132e03d44e582a30556342a4e5c009000a07b40f381eb04ea264c4918a230ff6434c205840f08560144093807b17e103d61e683bb058607a40f58d45055631a44f3899301ea25da4cbc8c11a6a2cac6a248c1896a12fc6ae48b3824e1392411c1e703d6051c18f870990461ae685c885a871707b40f3860109b20f341dd82c301ae1ae207bcb690ba60b4c004800502b209ec305860103da079c30383cd077607ac1c5868109b20b0c06b80f705ee0bec0fc835100f21cc428285030a6a14cc3848a95085622cc35cc6b9186522ce1e483c3079a0eec459827718ca265c5fd48b390461fec40090d3081a31a43f88c028e130f0c1e686bb8d060a5a07bcb6905a61a0407b83c907760b4c00481eb03ce052419646b99802313a340c00d178103de29a831f071618441698009000a05645b4827b0c1618040f683c3079a0eec0f584d905860f3c14b86830d02) (ReplayFast.packedGroup 6 0xc7c29a860b028a446c24c86e50f7e117419e82dd00ca30ca0a2c60b0c02181c299845f0a0626dc2aa40f9809e079c0f58147063e052429a83cd077603342fa82c107b2182c3008607001e00443368481090612a407c84c70aaa140c28383f7028a174c0718a0d094e1c944d989cb05ba019467b8b0b19e501960f681e7083e01944848a5f141e02a461d441f847608fc670414587ee182c303853281f3013c0f3866d0902120c1ec81eb02920334300860709c2106c399861b0d1e2b4a066c1ed03ce0f341dd803b010e01dc06984cf0bea0b0a027c1ed03ce0f341dd85f5019a013c01d808700ee47ac069404f819a169c2fa81e703d6013c29a8149008603e467f8d130a7233da07cc1eb03ce013c29a8149006a010c004814b063e17d407c814518ae14e461d414583d6079c29a8149006a010c0a5831f028a307c575885a828b14e442d8aeb180503e61e683bb0582310c60582a310b61f9c86780f9083e09e207cc1e703d220d40c9404f879a0eec2fa82c10c1618040f681e703d20f0c30381eb009e000c58081470aaa0c7c0a287950052009c2958291185a159c6218c6d19ba0a8c13f8ab1131603e44eb45678022159a0a2c5f5009e000c61681e703d6051c18f8011028a159c605414583ce07ac0278003028e0c7c0028011079a0eec2fa82c103d205141a881930ace107a2b4c0df04fe24422b3c6eb1b16315a20fc3c903da079c0f483c3079a0eec62189af0546037c472817311ed05160f381eb0006051c18f8011028a362c6214145863e025e37586b918ad013e305860103ce07ac027831f1579013e1e683bb0bea0b0402781b5019a0f0c1e682970cce0a4431285d30bea182c30081ed03ce07a40f58097028a05245a38555083e325c57689371546302c65990ed18da037c0cf88e4828b199c13d8009006a11fc1e5848502161ef45ff409783d6182c30081e7157a03341ec85f5095211e4007913b00860514616809705460a8204bc1ed14e1013e0f5860b0c02079c55e83cd077617d416080cd07b207b40f4804f1866025c2368479001e44ec0a28bfb01be0cce4768919013a250a04bc3d90bea07b40f3826f08ea003c89d814517f6159c06f8515128d013e04b81eb0c1618040f38abd079a0eec2fa82c1019a0f64027800f08ea11e413782d78dd6310a137c1ed03ce07a419982d704de2ab404889e484df02a40568a40809f0f341dd85f50582010c01a814503da15a461d8be90ace013c48c826f04fe0a1449a8c2f0fc6312a027c1eb10ba263c028804f00c921760f4826f04fe0a140488c2f189627c43f1c62515c5159e0f681e90acd15a60f681e90546159e4f4892701222aca04bc1eb0c1618040f38abd079a0eec2fa82c1019a07b46898c570546025c01a814514ce307a04bc85b0fd60a8c1ec81e9001e11d423c917d0666216404b89e4819b17d430081e703d2181c03480cd0b5e48f49228085063e159c16941fb8b0a07ea2b3cc2d079a0eec16081b50b0a216c3f5911103f711a423584a9066503362fa81e70c0e07ac18680cd1a6a33ec0fd803b0292051c29a84fd063e293c0028949180e004c3cb842b086601c468d41fb83ce17d418680cd1a6a33ec1ed806903da0f341dd81eb172a0b0461f82a30ace14d42b48147063e216c15087eb0fc61f9c46088310fae433c206842b03f624dc014808119b208e459241fb987e07ec4d981ff1ab115a603483db061a03345ca83cd077617d41608cfb187e0a8c2b384fd0a6a34d42c281ed03d207ac00180350ad6301c51880df11b2239407c89248acf30fc69a81ed03ce07ac0a48035180e07ec06f856712462be44d988c0819b033418691dc819b15a40f381eb019a00ec0a3831f029213f429a830d07b617d42c281ed149e00144a48a7d10ba035a53ec607079a0eec14e82c3043a1fac3f388312222433c2068469085601c44e581ff091626cc6934a4f807607b40f38077166a034a2b4c5f50d29033618681e700d217d42c283cd077607ac5ca82c1019a15a467b8c990a6a052401a8bfb002632722b4c585149e12c6421884b216e0d563ba817b90b6465c3b640cd87160c341ed85850246077461d8bd7185605ec61b808b091603342348c231082174c07190fd185e2fa421984ac8397008c395417b861a30ec6158bd7024607742c38c23019b16140cf801b0e561ffc221884b0f821d8c234846b02fa05ec246848709620d441aa81cb05f2033417e85f9225615a407f4a7b99ee1ae635c876c94e3300c1518a6781be249a527c33308d128f601281f493e7188c34e477d8efa33ea49bc1ed03d647021e2c1ed03d20f144f9893701222b02518cc9918d526a66358d61187a33622c3c1e903d6148c2c349a78872340a4d2c1ed03ce07ac01a802922e2052403c831f0a6a098c41145d58baa30da351c3c903da0f340f58035149d071e1e686e3079209ac1dd82c9067a30cc6278be9188e071c11f8a830d462a224d1cbe90872311a4d0ccf71a8a18040f681e9079a0eec61d84e105920ab45b088e50156279a4cccca70b1a346a4afc4470e3925260f681eb00f201ec11c842b00c924ee11c8080925f30fc16a8c4a922f122c6544063891e0a8c03146819ac231ac6548d1a8acf07b40f3833301be0b5a199c1ed03ce0ccc2b38681013a23d405789108d0307b40f381e911ca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15426d84470789025e031800b079207b41e681eb006a00ac49b807908aa17d4134406f80c6002c032806903da0f341dd8c3f19b217d413f801d058233ec151856914de301c6aa802b08aa24da031c00b00ca01a40278b0d06a207b430383cd077612842fa82c100c601bc13784a9038e025c67d8c070296336204bc48b012d071e0f68cf317fe33440a5c2a30ad1025e0f68097199a2fe415180df1241025e13f911880df0f341e482670c0e12840348be9185e30cc61f8c3704fe08ec2458a5880c70f341dd85f50582181c03284a1001601a40278b0d06a207b40f381e900c630bc61f8c3704fe360c2458bf3122a2ab40379119000a06545a2406383d6079c03280350292013c1e683bb0bea0b0430384a1001601a430081e904de12a44a284db09be0c3420889370d46001401389b3032a30b40318caf18d6346c6a88d5919b2142c66d40638c0e182c29585b90916018c1518d6d18622bda005c5f5012e0194034804f161a0d440f681e70c0e0f341dd81eb001600d48b88029126e01e41318149063e42a411c82f3042246fc0a580a7058209ba0a5c1ed03ce176c06b829d0d2a085c3f380cda19e09e2005c065012e01a4027860b0c02079c0f48607079a0eec0a58195019a174c20184590722000c005803b0582136c25083c51396188407c826f038d0e4604b860b03ce07a4027814b032a033420185d30c02181c0f58149066f478c2aa414b80ca01a40278b0d0792079c1e681eb000a00240a382f304220824310826a819b0194034804f07920f0c30383cd019a052c135820b0c221894166c7130e65052e0278b0d0776019417b831f012e01a41a8860103da079c30383cd0c4208440028003000e03e425082c301a2137c0a5830d0c5a0abc1378c3f188624bc2c68c2a829729ec61d40cd809e2c341dd80650ba6025c30586010792079c30383cd03d60bcc0a5814721f614cc01d84db1a6a30ec655850305820b342c68d38812f0194034804f161a0f240f381e903d60f540188627041a084404b824f1692174c179814b028e43ec004803b032a03e406689a105bb32ac123c19f18d10336018862700ca01a41068097049e2d241ea85d303ce07ac108804f161a0bcc0a3803b01f2071c1a880cd180e02a45fd41c798662fa46118c4f002a355a07cc62b233103361e683bb00ca01a40188627041a025c12781e703d608440278b0d16920bcc0a3803b058200240f481950c02174c0a583c921f6136c1a880cd19f631ac19b9154819b07b40f484b5015217fc06f88e8815312d4151876d11fa1fea04bc06500d200c43138211041a013c58681e703d627841e483cd008244e2032c04f07920f0c1e683d9019a17d403280090006010c01a866d0902120c04b826b01f2174c0548b150c4e0ec2054c60b08ba0f241e6826b090a079c0f4819507760b044e580a9038e091c679823f17fd091e303810b22ce129a0e3cd2318de32a46c040f98c160194021803507b20334004804f0776079c0f481950cda1204241809708ba0f242fa83cd04d612a424282c101f22c544e581c70152081620f88891a0502a60f381e9141e275454080a902ea30aa0e3c24717fd02a60f681e714be283c054890881f3013c3038ad2812f081454840658bea03341ec804f161a079c30381eb0292051c18f82f301f200145cd866d00ca11ec04b82dd038e08141578ad2838f2c341a88391038e0fda1c8c3cd07860a44336847b07222ccc56e869887ef30cc5f48c23185e311c00a83df84fe43620e3c3cd07860a441e4826703da071c6838bfb199a340c140888901be24120e3c1c7083e086c3f390cf0ed90e4630583c90d8a0f3413383bb0582180430386230a6642a460485030baa155461684c705461c8430586070a66107c52f864107210b761e483c3079a0514135897a828b08143e74097809e2c3407c866d00ca11ec0f381eb028e001418f81490a6a17d406683d906a20f240f683cd126e01e4208920504d2025c53d88230d29025e61989a5187501960278b0d01f2079c0f5814705e600145cd81490bea0f643058601079207b41e6814500ca1a8c03c8269012e155422b83e90a05025e0f6860703d62bb43ca8b19094d019602781eb03ce0524586814701f20bcc0028b9b07760f0c0a28471063e0f3406685f50582118430586010792181c032842b04d6025c35089b70aaa272c27a911b09321c4c19e82dd134630ea16ec2dd05990cf667b89a717f50b760f381dd038e107c19e82dd0ea616cc2e884e30b1e217c3b787730bf210dc260433d94d22a5c0578a14838f2fe400e8d8a812f0f242fa83cd009e07ac0f38149161a051c07c82f3000a2e6c1dd814504d601942158471090a19b418f80cd05820f641a8860b0c0e071c18684250c1e083c04b84990a5630b42ea833d0e41025e1e683bb05820f7c619809718850f7e1e483cd04d61c8419e8d07199e333219ec1ed03ce107c16e82a3120e02ac50542dd83da079c64d890b015228420e3c60b0c02155431b89cb0a060fd430d41458cda0f6430586010c0e2a4431685550a060f7c569406581f211c40278b0d077619b40f381eb028e0bcc0028b9b02920f3406685f505820f64305860100ca2a44316862b0aaa1adc2818725067901960f381eb028e0524305860700ca071c569849908bd01961e483cd04d6) (ReplayFast.packedGroup 6 0xb1c34a827482f31304221876b02f1051600f824106160f341e184c1092206dc3258291052e16c431287ff0f8235c43f583010cda0f241dd85d31666051423d858502fe159c1a8819f05f60c7c4bb885b18ea18cc6324145879a0f0c14882970c4a2ccc26081df0f2606dc053866d07b2002c3058601079207b41dd81eb095205140d180b101be106c35184e108ae18cc19684f713b602048e682f68d4707b40f584c716da104c10b82a3055602046f3441b80160f241e183cd0776106c5da45b18c16181c3b9836c8923090466f866d07b2124420e85a706da1414002800908f6141c395882903da07ac61c83e5197610ac52e807b08362fd41578b508923090466f80768617090466f84c107920f0c1e683bb061630ac0438a770e4a1adc20e8cab095216c44d7430b84820c2c0028009010e124435187bd0c16181c29447bd8982002c305860103ce07a40f581191846067c4b189cd024e15644ff46a383d207ac2838a510232308a248c66d001618041e481ed03d20f341dd81eb0b4e12dc586847b0a6a0d442488a350d460b1c270823708220c7c179807b16e627d2351c5a7098e466a248c4a9186634a462784c709ca30ea185c2410cda07b40f383cd077607ac20e847f095212446218a770e4a34e43958833081610ac2198431181635a4019808106160342248c241092229dc55a46819a520a940ef835121ed124626084910a7a14ec6a64491848219b423f84a909ca1ba46a4426f8c5e4382120c26f04821a0439587ff1096433c2488caf08d21614586835104ee174c13f8ca289231a0424888ab14e91246248826e8d0309bc120848b195e0e2c248c60b03ce07a430381eb0a520464002923c84df0904305860704de122c65785331ac229d43748d5084df09041378491195233040f381e908c5192e18086a2892707a40f5849312c112460f381e908c6317a137c4910e56212c034868108ce11a4254858504de2c3414e856b86a22112249c1ed03d6263404888da8923308c6548c52887713046358c3f033e05e60db8179238e159a20fc5070ad50c060f681e703d20c044e4809111f50c060f681e703d2027404a88e2848301a43058607048214cc180860b0c0e14cc0f681e918d63584340819f0a26107c4754301a15e212c24590f30b0a16342818c6d195235ca120d0af109607a40f5824102360bf42e98c5119b24304675850919ba140c66c858521e50906034860b0c0e141c2948d5f07b609042b486391152122c66c8d59190200b43328b190c960832120cd5f00d242bc4148241218233646ac8d55005a18941f28839086208342158c071a6a175c10b424180d213046b887df215e20a40ee815b07ca122c248849317be35846aa827f18a22c9421d86a306060c0412081bb03720eca3b9c5d30a651dbe31782ae8c97192c34c476d891611a4857884a8e4b021c4434721804e2a6a35bc08714991ab60f681e70e562114425829d08d612a406b46a383da079c0f48a19138a024c47a469584fe0a146688acb1a4d1a3e00d801d18ce174c668464183da07a44a08ac5012227e22fcc1e903d6256c049898c8beb0aac42245d5804e04622dcc1ed03ce07ac05780ad11a916ce331919e8b1f00942b4c27f0fa1159e0db89e28aab079c0f481948a572b6427244e384fe09d2260c00b154d12061a88b0e844700c43138069041903de1ea860103da079c07b8b190c6a088c21bc4d901ad03de30083c903da079c1e683bb03d609ac3ca80f68317062c05943b183ce07a41d8441f812a277a1e2c1e703d20f1204bc5a9012d0fde61e827f11690f160428192876316a41c8c08903290cde215838c861b1b9c698428b933e049c5a642718016329c61b8cd3190d01360f681e703d623e402688d4842f0f240f683cd03d609ac1348039005201ea101c1ed1509071e0f681eb0056115403d41758a4614020a5c00b18fe150466340e58ba62fb2071c5d3048d02a62428a9480ef2d3c659406598da1bac63d406399ba174c636404f800647ea005c04f0c1618040f681e70c0e0f341dd81eb00c600ec0a485f500ca002c03b82c30d5a15541ed850301c6039489d400b809e2c3403185f500ca079c0f5803b028e0bcc0a4800b0c1618041e481ed0c0e0f34002893700f22e6c134844f08aa0cda04bc1e703d20a2a032c1e703d6018c01d8147063e013c586835101520a7403290cb17f5019634a83cd077602a4161829d00160f2413381e703d6018c01d8147063e013c586835100ca00141798b9b012e318441690d4812f09fc11d910b04e101960f381eb00ca018c01d8147063e052429a800b00d2013c0f48195130e1ab452784a919aa09fc11d80968153079c0f580630076051c0a485350016013c58682f303da079c06b84a9015233345fc80130ade139467384d519a902a6586835100df00740374097961a0d440f681e703d2296c50489d1120a024c0ba9119195d018e005804f161a0d4404b806317d230bc009806f84fe28a2031c3cd00160f2404b85f504ce0eec160806f00c60194034804f161a0d440f681eb029633345fc80a90546037c66a890711b2015420f8447123d052e0f681e703d209fc13b88010ff21de43eb814b17f60a8c4888a1713ae024c101414b84fe18040f681e703d6037c2b487ef0fa623d446b8905015e0a8c24282291a06)) (q (ReplayFast.packedGroup 6 0x1542c3800b07920f0c30383bb00ea2c342828351063a0bdc1968a3502962db431182cc829701141e4860b0c2e07ac02a81ed0f2a01241e686110cca19a437091330b162fda03ac0550b0e0f241e180750e622aa203ac5a70b0a01542c381eb03da1e541ea800b07920f0c1e683bb023609b40a5861b063a0be417b8351063e0cb4022823300ea13f41f7813a80eb0a7402280550c46161c26085010a6a06246028075095245e46578339187d062614e83cd07760b1c02482790ff21f5c35689a882970f2402a858700160f0c1dd86350179046e316883e821711d400740fd80aa182c30385d30a5a0e3207dc00900f50396024917c81c7012443b84c0813311a469a408d885606c462b404d98de31dc38a8c7a809712e4233404980aa002c305860103da07ac07d80490036004c2e98bed0f2a157400d801317da07ac02a81ed0f2a31a4260804b009a150463d404d8036004c5f685d700160f241dd832d03da07a44f6808d1261012e26081ed03ce07a40f5812b045602344df404981f6026400d804901ca015402585870c09012e0f5805503da1e54260800b0c1618042ab80e30ba6046a024c1e703d60134024804b12e9026607d80fd00aa006c009809907d2042a08dcc690a7631b2085c53503de015426081ed03d6174c2808bed00c61e5429d8c68813307b40f381e90132238c04789c8813307b40f38099011a23ea07ec0fb00aa002c305860103da07ac00d801301c6174c5f687950ab903ee00e8055003631842c3890c81c707b40f381e911fe02344e7405580aa09c4058c1e703d2019e044923c80ab09c41ec806701c6042c33380550c5a2a4202ac0fb04e2038c53b824101fa311c00f8179033e31bc02a8301004e10ac0c440558482130407d827101c629dc07e8c47003e1ffc8ce81b70c1607b40f381eb08be303c06f88f911aa02c402a84a911e613bc10b40fd81f609c403380e314ee09042428d1d01fa10ac08d818917d2007c0bc85f70236052a0c4c1ed03d61e420a5c24100ce121400f841f1151046e07d824100ce121468e827101c629dc0f481eb0022052c5f488a902f2141c0cf8bed005a046c5fc815b85fa31420a5c01101fa10ac26080fb01c607b40f580810052009c11c821709de04ec25485350296068c6868d6e8297019c138846d01c629dc1208485184630bc0c487df053e056c283850314a103f60338241090a0e4a07dc24104e2019c00f84c101c629dc6158bd9090a07b40f381dd03d207ac395917d10521f7c0a58bf5007206cc040807b047200a40138ca318be12b40ad81f514ca1594288836905fe03ec07e828712ae234c0e081bf09e20eca0d9c24100ce007c566414b81c6090403384851a3a32dc31682710216199c1ec8a908217019c30384a681c7019c30384a70982052c0338241021606cc00f826f0c4a038c106820b005200b417e8c0318d2091c101c153112e1d8c07f40e384de019c0d9814b0482121411c80e31806347469e824f04063532071c241003e019c085860b03da07ac1c8802908ae01ec0198c3b01c605e2137c1b319aa0904033801f090a07b40f5830d047209bc67b81e10476106a137c27100ce0c3411c8241003e121413f826f180623440f0874b21b509be01b826f14f1106e2e78c02861b09045928d710fbd080e2608cf71ae20c846bd41b380ce13040a5824102161214005860b0c0207b40f381eb0366080c39581df22fa20cc41490b70fbe0c342ae8391083610ac040823904b2123403d8033090e15048748ccd186629940db8179012223fa246c1ed03d6130439588331052106c2158081047245f43ef81df216e0014013848701c212a454690e9186617fc0bc4487964a33ba20dc4c10482019c24284ad16c633ba1c8c02916910c36305824100ce080c242800b0c0222a4283855d060210cc60d86e90a02302a101c01f048106ce120801f00ce0904242872b1052044c0f0824100ce12140f481eb13b622a428381b31ad2142c2ea8c6e83670db4138414b8482019c24286071956129c0a5801f18f232da0a5c14b195609c41ec82410c160f341dd86670c3a0c340028009010e30ac07c8203197a0b1c5fa845903650c3613886670296120c2d380768603090460e80668297090400f84a91956052c27242718c0e128403341898312314a120c30d1a5907960f381e9072105ce88f8464828b2894092899480cf13040a2817319be329c0f28c37036e09041e183cd04e2161458683510522174c347806718cd09c60a281e5186e05cc66f8ca7048209ec347817904e2067c1a88c670ba60be48618cd083cb05140b981e5098109060a2817319be329c260864b036e30dc0f2c08714ee1c9435b841d1a2e12a468f853b0d1e13920ddc49303730c2c049817f813a235a0b9c17f060216140a281ed03d2090461b80690d1e1304653864b037206ec68d8bdb03ce1ab4395917d06a20d4c0b9884b10020bec185846908d6049c243848d0952035c14e827504fa02540f288ed0aea23ba180c145048230dc3478d1b02fe182c3038b0d06a20c044cc8d1f0a0645f4400827704fe1dcc668430b83da07a40f5849312b602544694301961a0d443564241898205140bf8ca7036e01a4325417f828a346c0f381e9079a0eec91e8361001a02140348b0d186e1a3c395917d109620040fd829d16b6) (q (ReplayFast.packedGroup 6 0x7b4336804907aa0f240f383cd077607ac2a0812509ca35bc28a842b063e289403d8b5b058e0b048cc883f147608d20a5c0bf0c16002c300804d0aba315c25b82d681ef12d423340bf809a012426081ed03ce02fc6638cab195e1504272917d03be12a425a84b30fd6434c6158cbd02b20af406b40cf8092315c63d819f02f102fe026800b00aa033c2c380490982052c221876303be434c1e4860b017e185c28386010aba07b40f383c300d206d40d98b6301c206fc21584a901ae0af4282858501ee0c7417c8351031103de02691c9000a015430386270c12083454a80f7094906ce0d98d96837f434c37384c10a82358416d8c52836b012402684c10296077c869917d0fd606d46cb8d0f02b242fc62941b5829601a4026800b00aa033c2c380490982110c3b181df21a61ffc3e0917d0fd602fc28381ed03d606cc2a08b6301c20564215877d08760c8487482db127627d20d9c04900aa31ec5af912b19de0bf44024159898201540f681e7079a0eec0f58b6301c210ac25480d7053a0b0c439866914920cf4015803300f5052e0268d49009a1bf2067c0bf0a0e013402484c1019e353469c8cab1a6a14f45df40cf89822b6430086070b5e2c341a8804922fa077c40090d305a6033c02481ed03ce139425482db1886233c06b40cf80922efc5a740bf8c16002c300804d0aba033c27f80bf028b2a8c6bb40bf8c16002c300804d0aba033c27f80bf028a181c02a8623094a187c1b784c115b2012402a81ed03ce1e5c272842b095212d41fd8afb000a000c06989a2828b01340a240bf8c16002c300804d0aba033c27f8b0d06a202fc0a2cd4d02571bac69c40bf8982012456c81df21a602fc0958cc71aee3594024858d0d5904ae260805503da079c20680e1085612a48fd80050006034a05fc4c115b206d4024804d03be434c305800b0c02157402a83d5079207b40f383bb132e466431984e505b60cb405f89bd1ac9049602484c115b21e5a07ec04d009232ac16e81791875033e305800b0c0201342ae8607019b14042d74075824a033a026c05507aa181c03a86270296186c0668b0d009a1ec42398b190949013602a80750062033458683c90776002c313814b05f60cb407e858507aa186c2e981eb03da1e541e6850706d604ec37f842b07d212a423b8c97163245dc17c806905fa083411c812b18de31d463986cb009904ae26081450f461e9439c8b110ce611ac603404d8c160f24362804d18e631ac2478b8c81fb0154005887f06d6257a066c05507aa01d4313814b0c3600c40f581ed0f2a182c1e48607079a06cc1068617037e0f24305807500aa189c1ea814b0c3606cc3cf861705e60bf41a880fd0ba607ac0f687950c0e0f3433a8719053a325c5998b190dc612943d88507025603340268b528297015403a862700620f240f581ed0f2a18d41e6862d04d60834034805503da01d40188627079207ac3ca8635079a18b4135820d0c620f0c14b81590932105c54a40fd80aa01d4018862703d607b43ca83d507920f0c1e680fd0296070408d861b04d6105c1068a95052e126403441c182960f2430580750c2e0154018862703d607b43ca8607079a18540d9820d037f46ec1358a950cae42b433f84a483671854599806882970c7c300800b0c1603f42ac82fb06a20bdc17e80750ba6015431381eb03da1e5433a8b6d053a1cc428185070c0a03360a280cd0f490516260810322562fd2095c4c104f220043bd812b0c0a040c60786cb182504ae65e912b18e903f618f807501fa18d402286ff0cea0154018862707aa0eec64b8a8f0192003a07ec1450c620f240f5805503da1e541e6831f025609ac07e814a828b0f3418f812b07761b8c0df81c103661a9416181448297015403a80310c4e08342e983d50c16181c30d842902961ec429682fb0e6214120a5c60708de1a0c25240fd80aa01d401883c903d607b43ca83cd025609ac313820d0ba60f541e186070296141407e920f08321ec435d861a82970c7c17d803f00aa01d431383cd02560f541dd81c10e62186c31886e3059206fc11581b2825701d402a8627079a18b45a0913322ee046a092c125098104a61028c0f17f208f45fd40758c02002c30580750ab207ac02a81ed0f2a012426083c9079a0eec0a5832d04ce05643348c970a8a18c4524862305821b9436084a90252033c1028bf517d234845fd40cf8982079c0f580ce82530f341e482670982051410b8125824a04ac094896e842f08541028bfa824b13040f381eb13120494509415987920eec005832d00aa0f341618217157e06cc0ac81c1037e08ae352814482b3182c1e486c5098205644dd8ae7169a29cc352863d1af9056630583c90d8a079c0ac8a1f147228dc35287071b25056630583c90d8a13040f58127051605644c2863d1b0906ce26081e703d606cc4ce89b8842f01541ea83cd0dc21b8c0d8c62d055d051626081e703d606c40a241bf898206fc68541c18982079c0f589bb025604a44bf41bf8642364a0d9c4c103ce07ac4dc812b025225f20d8c4c103ce07ac4e3414b8c02002c30580750ab207ac02a81ed0f2a181c1e683bb0c6a011443f8bf702962c342d78a7721a20b1a0a5c6010016182c03a85590dfe0154022813b07aa0f0c303814b16da188c1f98713001e1ccc23c85ae82970d4431a814a80eb) (ReplayFast.packedGroup 6 0x95404b41b38bca06ca0e3d14b04ed07161ed82ae8383113c01c807c837f19b45bd400b801614020dec59b013106ee00c8bc88017002c32141b98016353a0dac00b115d06ce005874c832b002c2934191801645ea0c4c00b220905fe005844082f3002c87a4139801604e20b9c00b218905be005881a82af002c269415580162e120a5c00b171d05160058b128257002c46641298016127a093c00b06e50486005838e81ef002c0ed40478016011a071c00b0525033e0058244817f002c100409d801607c204cc00b0389025e00581bc812b26d417c40938016183c21485e10a022e9c5c14091801611fc24183e921ea1082046c00b10d2052c00490f5090501d624c86230012000c1e591f107f901a600f91a880cf021c567406580622a7488d8621152a47ec34683310af60d2c30b4063851a0bbc54e4057810a073c5314055829201361a1816e8093002c01584490aa2108c213860f028a47ec0c2832f0a3643ba005c04d00921304032808500ae01d4005853b13222ad2005c07500ae01240268065010a015400585870e56212c031848501ee310a02bc04d00ca0224203400b809a0194042808900d2012402a84c103da07ac3028067187e002c69a8795180e291c06f88d703be09fc39c8cd900ae08e4111400b80920134032872b1066022430084030c0a019c0348009000a1304005860b03da07ac6b2855d0a822d8c095842b00f6291a033c049009a0194042872b109645f440080550c0e018c04484a50c4601a40048005090a13040f681e703d207ac23484670b0a065c1a8827704f20a0c13f827d00ce30bc3cf822305fa08e40488be90f2a175c03d8c3b011a1df2048c04903be1ce422187630982054c071809100ad019e2e88055098207b40f381dd03d207ac25784b5054e02bc05685b911c605540a981570b6a0ecc5ee879517a9018e03385db013a019c02680550016182c30081ed03ce07a41e183cd013202241d880970aae16140318095052e0a441e584a9017e048452189cf012623fa05fc055152a10ac0f681eb017e048406788e082432b6426040cf83d207ac4b28093135902fe02484c1024e1cac4198408812b018c02484c10c9602fc05588b301290266005860b0c0201a426d864b013202ac2ae80bf8982192c05f812703da07a419940bf83da07ac249817f06150276201807580ea018a04bc1e5009901d60f381e9009a16141b0819680cf079c0f4804d010a0654033807515ca019c2c280550b0e025c019807506a201a40f681eb0376130402486ad148d025624980950bf102660f486410452025404989dc812f013403a8351010a01240f681e70b16034203ac3c50099019e026808500ce161439284c100c601340428a4d0952025c024852a80cf15540264063809a079c0f4806700c601d4024872b109602740f681eb013201a424281b8813b018c2608127009a01541e183cd013a02fc14b849919bd02fe026806300ea01540f3864b0932350414285ad143902762608063024e01d402480691a6a192c39584850a6101d629a804d0092015426081ed03d207ac3ca8065000a0224034807502761bfc254809d024e192c24283e9023205cc523409d809a0194044806903da079c0f481eb013a255c05f88d4813b14d403a86ff095204ec215804d00ca022403481eb00aa07b43ca804903d2033c46988d70e56077c425873900b202742328c06819f1804026808501121bfc26f84a900d20154004885703d607b43ca83c9079a033c13681eb00aa07b43ca860702520c2c8ec84a4819f01340428089095218d4034800903d601540f687950c1607740f486070466150c2b180cf0252259c4b6895b12d20c2c0c8839709e612944ae866f154a0d8c090896a82530124049809102e607f2067c06903d207ac067895880eb0134032808900d2015429a800910ae00140f581ed0f2a002c1e483cd077609ac54e8129065a01d20acd20f0801052e316918e828b183c20983fc817f02444b840b18c4e0722031c04d0162018a032c04d03ce07a491e4063809a079c0f48463028a052c032805503d207ac017811702320bf428380bf18a2018a0a5c38b00990516260804d00aa07b40f381e903d648f41b0838b248a0024586831f102a05143ca899a828b01a402480551a6a30ec601872b038e29e442584bd03f504ae0f681e903d625944708091131d04963118ab8819f02444c040bf8092214203bc7ff16220e9a026c60b00161804026855d017e12dc067807681cb188c8fd40cf817e182c0058601009a157402484c1019e12dc0928d771a9a14ec07288010e2e01540f6808703ce035c1e5829d03fe3632092c60b00161804026855d017e033c25b8087098201540f6804903ce049456c80e509ca1fac40084a901ae034c1e5829d007a21cc0ff8d06824b182c0058601009a157405f84b7025503f60158a9a819f182c0058601009a157405f805502960494067814501fa161c0954145898206dc02a80490a8205e427284a90796079c0f688ff07860f3404882971435033e260814b036e01540f680bf0c16002c300804d0aba01240f38d4d02f2033c2c38ad911fe024c0488a431436174c14d4125817e182c0058601009a157425b81450c16002c300804d0aba02fc25b812b0c16002c300804d0aba02fc25b8009000a13040a581b700aa)))) (q (q (ReplayFast.packedGroup 6 0x1e047d6861d1f5d1e06312862120ad1df629186288ef70a146844773897e03823afc48f033e006c6314759900e0bdc19180968e9b12cc070471d85f61cec17c837d067e025a38ac315012e0c44389c32505ed1c1e2188a6a8937126c04c44cd899a026237ec4450a8e109a372c23f22991b1e3748fd4825f06dc0a9812f112d1b1637590668997132c04c46bd8dd23d4235dcdcf0dce374235bc2ed18991ac630180708d5b1ba482246a58036110a2cec59d01311a8e638862520791a7e247801b16fd1a5627a8bb88d1f12e42c0467f8dd219fa341c17704ed19fe37590448cfb225c3b181028ce71ba48204657a162195a29ec6730a7a393a339c2a305563f8a171c2e3023d197e24a81e0880b10e411f87430809164636e859084cf0b8410f826683cf16f448981e68a87093c2a14127824e0be20d9cadb089206cc212464b89163472321c243002e07d223cc34108f1110600c8440851b19b4146435980560d62135c3b704d5190633691c28c7b007c3c043d388da0f4a306c03d1b210f1601e83c48c1700a46a941cf806a073a024c0390091018e01880628c0f19a487f4605807a1fca143c341050d161e26a858684df15e413745618c5e197a1a1c01b16bd0cd600c8838860710e411f8343103d0166011815300b10b3e01282810fbe200487881f704ee09d419a82cf06060e242b046018bca1b1a1cac495072917fe2f286bc8a7b0a9472e42f185e21b8a102c2050a7a3fcc29d90028a7b14f42a08fea8bf302fc28245f78b4a02622edc39b008d175e0cf8dcc8b7f180c250441b8b7e177c04c40af8f1a237446a80af11b10e362db841a86b3114c1c6857d00f5069e425877510821f5c14087cc83270cac0208085039a44540c982fb06ba025c1e282b305da03420c9c1a706b2064a171c2e30a01175621983338e561e5c41483328ba719b42d3847a8ba3021c01f814a8b9f02042dcc349226916d613d83908b6310cc2598a6a8b333c0c3738f048b2b1e3c009848f01be21043c589288b0f00fc4db4203802a080a098c54102a610e40988b628af7011431a823280cb098c22a80648747453485c9130852718b4223861f0cae15ec14940a9885602a207dc15f01f5034e06983a301a916061558867120247fa0cec78b21fa02941f3819d15ad14262848e8b1e1e142c79345098a123a242898f0a8a1314342848e848aff1a7c07340fb800a03ea0b7c03102dd15d6020832b048d159e0899253170d1596336847a876310c41d845118a2228122b1c003000a17842f180da82f311ec0bc8428848f091c17b4237a31608dc45f82448aaf187c0f54315862a201a2aac3c7109a1854308822b05de1972298c08702a914ae28285030a4f153428bc51f0131145601786270a230c5c093c12705ed13fe010872a89ef165404c44d388620ccc5c3440988660064204846b0a6a16141f2850709fd04be3d7812e89a3057c8b844c58ae61402050c74b014101664f780588983134404c44bd8e460a5a257c2f905ee0d4418f86b8895b11b418b849305f20bdc5b98399024e0dd4307862508f208249098232893f376c3738dd889270c5c062449184ba0832246c6e71b71121e1ed80f88907007c00d80131b5511e61968249012d09ae1dc832704d511de23b8df1002a3aca23bc023003236ba23ac4bf19e911ce373907088df1b9c7bb446d864646ba232c30f008d0f3612c83cc8187021c06144638a0a114628084290bc216f44898098888310cc0f0443b8b0215f430180710941107e04b860f02561d64108441b8e82493c28b44198afe185a209c62d0dc21962203c5e5013105ce310817323890fce1eb9140824f0e64108820f0682049a1f7c42b0ce50f363178ac3006e0f5422a802b00fa0f2e36880b981722a821e4c48b10750f16159822e8787468c2be8b9d243d0eee3738df687671254142867c8763008c30643978c22183c37286bc866f00c4313879f041a0bf411c81030ce6141c19b438f90ce12fc3a2840a8717125435843738972122c233436f85e61cd21b5c6350a850da621c84c50fa50d8e24c8f0a869f173408c434395e2017219ec03510790ce63f081f4866714d450183e48663010c212430d847a28f20c6c831053e102c0c683e28617044c1f1843d1bf90b4e2a882d28603166445340938126141217fc52314e906b60d6811885c72ebc08c42dd886212ec61442d7a34a3962169c5050086024a0bfc50502fe140a096c12d08850b361778341012d0b261af873c854f178426f429b8a3e140a149c61f12be44cc55f8003069e213442b428d898e120c23d8009001a126c343923b136e43fc145c57301310a1e1cc812685070bc4171427d88a21c720ecc5e303b109c613f82851e8509be2e2809884ab09fc1428fae848f08dc8c588bf05f609161b8839b012d090600e8289091e1b2c3af42358c662eea0dcc031008a18d4119854322362a741cf81b88457184430a88548453213c32d4223848622543f642178c5618746cc42059dfa3c1429c8f008403153404c41d583aa07620feceb518623b320fdc2811f0507c67d1848b1f7507b61a4816683d700bc291800a83d316ac92281150f4d079e37f85e10131003600691b683cb146c04c41dd8036067c2b3404d8292053c2be804c83b7178c2f38504826708743f48132839f057c0a441c984a2) (q (ReplayFast.packedGroup 6 0x30842e88ba101220114096808d01d602ac68c8eca8157054c3ae80ab10a639ca055c0ab0a2607747bb412d9ee639b48478ecd1ffa06dc1908153025901d63008075009e131c004866b08fe12143e440ab92f226c405588de80eb180403a84c71842047402780090c6235ac2cd85a30cd611fc04c8b750b0a024401c85d102721264075869503ba37244478d66827303dc64984c70cd6013c004847f1ad6166c2d180990c0201d431885850ba2024401c814b15a20fac21085350dd613ea03ac11d009e010c5f284c71842013c004804301ee19ac23f803900ea3bac6dd808d09323ba4692813880eb131c0278009008603dc6b5859b0b4619ac23f8099090a02440a587c9027201d456886271e623bd428683428273010c5f040f78c62131c02780091ad6168c02181550cd611fc2428039008a047430085090a6a1084215813901ee0e4c37584770c82078478548539cd60c84676464183c237c47ef902d02a6214a1c9c39308ee078481a43938c8221a41c98df890d300540a981e120763f9c429c23f247119066e28f2f1a4a3c42284c4c7009e00246b5804302aa18042c28c210ba200e428486411d1e13ee61084fb1ba207746d147c9803e478227dc7c909f6143474147c9825e1f2427dc4fb1012214a3e4c50d1f15190670b8f791ce604bc7944509898e19ac027800908fe12140aa8043023a19043e483dd003e142445447c98c82131c02780091ad6166c2d1804302aa19ac23f8099090a024401c814b0ba21bac7178f0b1b822b443138ccf1de51d760228ca9200119063758601009e00240aa8039098e30842e886e71c2a3ddc0978e708c03013c0048155023a09122e5c6eb1a750fa675d86e71d71091669f81bd8dd61d72027c66b098e43440de804f011a18c42128573051a166c122847a851b026425385df08f506f626386310cd619040de86230f9106f62638631084a43442b9811d037a0db48d585d2837b131c31883d9051a2c6408e8c21037a0fa431884250856172c37586008b9b007c43a83e28b97173435685cb0ebb1ba477045cb8a161ba42e58f8a8b9b40d47698f790b9a4252300c6010c0f006c00f8eb28c03180437390328c030f8c412874b0dce3b446228f768b9b144c2e5c28519ad06f631884c7084a43442b9866b090a06f423d45538dd237da294c75d03fd0fa61f48cb921190fa637486eb214907f60fe83e9205e143481e43e98a162f9a146c641098e18c421290d10ae618a414681bd8b4606f21c1cb3f03fd047626386310cd6047423f847b0012168c2cd842505164342137c01d0026374a0bcc6e71ce1051611f8646823b18c4263811d02f205141a78c21029609bc00480911ad6166c0d6434f86922dda137c14502f204742638c21029643441378baf069e06b20a2c4c70c6219ac021922d0a96154c0a282458b961cca0d5c491012d05e608e84c71842052c318866b0072109486881450ae61124137836d02f202642e6811902be15620bcc6310bf6181c30081ad094e1b6c34487370692091208ec14b098e18c429483bf02f2047408f8b7506ea0e0c0d583e90aa6469c01c81450e6d154e916855301310fa631884c716ea19ac23d85a3013105e626386310cd60244868817904df18c421283e904dd024631884c714fe19ac04845298296131c318866b10d229fc2948091801205540488b908a5318c40a58869098e19ac212852907d205e2294c631029621a42638a7f21a219ac13785d308f616f4294426f8c62109453f826f0b8a1534294414b800a000c0a54869898e3084335811f24362c7c2e6847a8897112c04c408d8c3a0f642d9404f898e111c30f808d009e21a2046c66b098e0232413c2a31985208615290bb22611d5e124824b012d15b61918bd089e30f9c8c0882505fa29b20f1d15123021f7c2839111104e140a0aec56d03c613c4028815c8eab1a2441047538eae1d4c3aa8bcc90ff47ec8da83fc90ef0b848554133836e0a8c09948738c2226d242fc61106be025242ec6732061215637386eb2065214678786e71e210e760ed839c909f0bac35f48499ade2294669483f88f20822411c0210fa11ca61408b168ddf0a0442481f68c2700dc3c983230f7a183c3098ae1049a00a441186ef062e0c4c0da8bb68ddf1bbc39482f8895b00b425641e7808a079a41ec0bb18690a1e143866090770be417d8ea7067e0ed418e48358e92276228cc519103d07d601281f521e2191c17e827b0d920be43978660822f20c414f811708191bc63788648875718440c0c7ef0e65045e29a8a03075502de0af803501f601fc17680b704d20edc1a38181022d184e30980290da1208e570824d0171206e18f8d7e89a720cc2694339847a0c8419c40b98012001405c80788fe70d6c39b47efa32a0df4403425184a20f120ccc03f13d5045628182fb05f2066408a915a8ec312fc3b08ce48fd302240aa47e38a6a161464c4187801200143098317023a0be40c381168fc3184c59147cf8e56212c23588a509c910d630787df10022c9421a84e28f830a7427147bf8916338c592456b854645f43f5821d063e15ac17d47bd80820cac3c94237807a08da3d8c0250f471ffc3958b110f3f20a451f47938c1e091a133c34104cd0f2e01b83d508a600ac03e91fb0c1e0f2c11946b787721ada3c8c1c915851e361518e268f03) (ReplayFast.packedGroup 6 0x45c16786d507b6069c2f687c30c52466428a833d004a12c425987b108d23dea2f6c7c30a2a1b9c2ef8f82886b15342a38098822f145416781a70daa10d408b41f588622d8a08bc5750f8600943738f7d1ed23bb4218854124b2045c23485670a0e1f7c43c84b3096a12142818f871c7624f40fa4435859e069c36a83db0cca186c3e18045091609fc3d486e70fbe10d47be87d31b9d179e3738f868bc712cc27345df808a34022c4c0171b9113462a0834289631ec47c04481804245f2234c43107e3102c1f8882f0a0e2c444308502884f12c4235441b914a0b6a134c45504d10f7e1a88c94867b1ec47b242af854a44c43fd90b716ad0a6e152842485271b5c417831f067906ce35e8f4c834f069c07dc6531ea502de07d80b6825b04b40d98adb00722e9c2a6841b053502de26885890bce02da039cabf00e60a4c450412587aa04920d3c2af0daa1f0c1ef84271efe3e2c0d386e91ef1069e5748f850fde08f4140801d0482123c0d381c71f1211a41a886690f9506ce01580390365109e1ef87c3055e2ba43738f7d047a07ec00e881b09010f7e3e182af07be109c237c5e31ef1109e30f83d5038a07ac8cc8f851d263e24152828119fa1fe43eb90d71f150f7e15787c30dd611bc30f83d5038a07ac8cc86e71d2207ec7c38021054a120418f885880e3114c038433d85f6433c1a88278855f0abc186c5151ebd0abe18682af067a3d247bf8f53063e00941ef433d855e0c343e18653063e009437383df1ef90ce605f82c8861b3a5c167c6d5061a33146648f491ebe3de40e28f851f160094167829f222228fa186c51508de1b543e18339004a0cf424481a705020c32150c21d05421f9c38685ec861b28bc2784157807e055c21342af8daa0abc7a48f531ebe177c2f18f491ef207143ee8f84855f0abc32986eb0a2a1ca43e182f705fa0c347b08f7110ea3dda186c6e71ed23df4218830d022e1f7a43ac23d086221d2394c5150f860ce401286e703f6120617b82fb05fa120219cc1c508dd0abe74b82af06723d247a98f5f0bbf3dfc11e802505ee0bf48724339855e177c7ac8f3d1e963d5c17b845105fa3b9400e83388bbf0abc36a85df0f861ca47a78f4d0fbb122417b82fd0502078a394c0250fba3dc47b9823d22b21ca23eec2f705f6114417e8351161e0a047bd83391dd5177e2ef86538dce3d422efc7c3004a199437383d71efa3ddc30d82d31dda2cbc19c42af855e177c2f1c6e91f15177e37582ae8a77122c59c42af8daa0abc7a48f5f1ef200941f587a31f090abe36a82af0a2b1b9c7ae42af855e0cf424487c30dce0a047bb82f705fa078a19ec6e71f050abe1eb82ae86071454502426980560cf42ef816310fd079629d8302838300a413189d3123a070405d865281f703ec19e82ed068209a2083c865020e019407781e48a2300b4288451d8a0214742de81cf0bc60262081c7dd020521d64d58adf14791bee12680370df6176c117486990d6176c38c4303802a054c181485387b626cc1d584868e03254c04b46afa1ba0fb2212cb6f0d5e330a0abc157084911462a8804308a2061236acf6d0dce3dba355d0b509661b5232fc01f0cbd191635587010c8920862548090821700ac1ea85a30b36114c0858afa88a7114c04c4705906645cc415872d047e0fb438286488f9309fc00e8b0e8f873d243738f468da309440e4802b0da2025c8868349017115e62be857900f5094e04b82530659055e2a381568f6709fc410479f854a41fa3b2c1d502911d768718c488d63029434184688bdf123c14285ef003a1f7c0e38779222205de052817708d114ae3c9861a82d315dc0b44465a402119223dc551030a178c28b850087f7199c4f943f98cd6132c23d412d805e148c0ba83fb089200bc1fc85230a9a15441fd8411082e14ac04c85c3025914fe15582a51ca10a2e44f84c90a7e185414544c58af21312296c5fb0bfa14b2320c5270bf10fe628d844507f20fec0018ba68ae715cc28086410a0914fe29f889e80ab01540a746958dce399a0f2c5c503c9070e01581c280d70bb403580f08cab47e40eb46418a3601d229fc6150a7d18061bc82968bbf00d403f45d18ae2145a2b9c5470a4e01d4281450d850a09fc7e242e785ce1eca145c03f05161092284c02b0ae615c435844fb9e3a382c0a98ec689ef00ac22483fb065e01c2263c285074511fe31684470c3e195a069c0d301e2295c1dc89c088970c8409940f5854a03d21f5c62d038905ae5ce921f02d50e4e0789183077a0f1c44243838bbe179423d429b853602621b1c51f0b2e140a1aac099017e153c282434f86fa0dba1a1ca55220642d20f3c84b0f3d077631a850103ce14120a5c62d0896109a0a2d17306a904e600d801d0026369a096c11f069e046208ec6550fc903de00f8495070502ae6548eca8123330c3e18144811b0064357876480eb167c27b404f898e19ac2e88c21023a013c0048045008600e40aa8d6b08fe161407b8075011a02440558ecd1c22005409640ab89323acc7ab81dd1cb102461b18f22811b01d4263866b009e002423f848502aa010c08e808d1d1232a4793408d80ea131c02780091ad616140aa8039023a30842e8808d1b3e372c0ee8dae811b013c01c811d003e01d407b8631098e00246b5859b0b46010c0aa866b08fe02645ba84850b0a))) (q (ReplayFast.packedGroup 6 0x3a403c434ba1e6210442587d703371dd41a5410f821e066a475c4e502f11aae3558e6a91d315ac27248e58b561e9c922836103d21cdc19f831d0e921fba471c31f1b1d23868d08b2687e312cc1f846958d2a39a246fc6e71c552376015862306c6002c0ecc51b06a9013602181850aa216842808765009a2c841db81d88be717cc87448db9cf21b9c73b48d99c6a1b9c71948d79cfa1b9c73d48d59cc61b9c7324163830a15442cb85a10a02058c29948d38dce37e2468c62303d5233e82480e31e3523366fd80e31b7d230606786418a361902006c03900191f8e29191910fc6140245fd041116b1b9c82148b38dce40aa100d0230dce4082006c00d174e00e4100800c839f00e40e741d5807222ca0e7c1850aa2057c0e785a103a922ce4598c96839f15440e748b3974e0806100809290e721cc17c48af9a0a3852455c025206a009442a48a18dd2388a444d02b110b1b9c81448618dd61ba4853481b8dd61ba484047c38cd229222c4c631024905e60bc8e7289cb1bac3748e8283630f5c0d840b790f214c405b87b310f2055404487c2816f206c05b84e510f21cfc2d387b30a0a140c29a851b0a3e16242e983f90952218444244e590f202dc40d85a70a0a228428140b79036100c43c85a70f66084c27288891882141428181550a6a15c4455801f04de02dc777844b1f5122ae43c85a70f66139428285351112206c455889110a63e92455c01f09cb1ecc27288999f4e1b9c7d444e590f2139440d48619132027a40dc879103615cc43c881b0e7e1ecc72188611d31206e3d9881b0a3a21e240dcf9d0f66206a1bbc3eb06ed229600f8bb2914314d42c487178e2e174a44ac4b70ba615242a7849a91232d948cb876080b7016c41545ad8b5a19b4447c3610e79222600f8e40910f007c7d4488580363a720c6c433031921e63d9887590c621c641e8fc890c71ecc6ba4861905a05ea41ec6e71f95208e72686e71c95206e7218d7102f51f9e24284408fbb215481a47d38546027c25f813d164d1f2e0128bc287bf0d7c17d409f90021fac15283df216502060a8809f01ba02023d9c27f003a1f4239fc5a7232116262e284990e7d060633685a70b1206023aece5f0dce398239fc5a715a51ca660c88a88e1f14d428391a882f720043f5817a89cb169c28185070a0a14d427288a9095212142e946f790021f7c1a5454b82b60bda0b1c0390a96058c3b246c58dd63882355c6e91ced1a1e76086538dce3b0a2ffc9330101179e37486c48bc74224373908680bf00cc02f45bf8b4e19b48c283f8816f001422b80b68b13169c28285030ae219b424c83830a2d0dde1b685a70cda0dda28ec4b70a9a169c1b6866d03221cca1bbd18506ed13e600e849509e1134682a86e720a50fd61fa851f07f111be24d86870bfd0df625984e509f233c21b4ce9703c634da1a5c01d04fe1f32149c37d063908f688890f282db05b414941e383c61f0c0b681170c1e1b5411e829306960c3407d81eb0c661c341b486bb0056002c28d851f096611bc74984b180421f3a237c6e71d22008427383551dd90da6259827f06d10f2643184b0869700743ae423d83c61f0c0b681170daa0a4c218823d01f618cc38684b3079108f6218823d04fe122c39f42af880a077a150c02504fe122c27841e38dfa045c31a81e301f50a4e7bf86e71ef9078e08b816d0f8618c414986e71f12078c7bf4293822e05b43e186311efa3e1c0f1c27f055d06ce259811b0a0e18f20b6c1b30daa045c0b6860f03d618ac31687c30dfa078c7c48e9304e3008435e41e38c5e194c315862d0f861bf42f382a503c61eca0b6c16d0367045c31581b31f121bac7ba41b38c5e06cc36a846f04e212cc15281e3054109c63168f6b0dd63d820f1c7110e1e1aaa0b6c1170c5a18ac31786d502da09c40f18f4b1ebe3d6c77283210f6509c679e8f491e7e3d14771848b09a105b636a811702da0c340f1c62b0c5e0d2c38684b3091609fc31e81e310e21bdc7a8411b8a02046c281416d822e0a4c316862b0c5e183c36a8f3d1e763cfc7a282a50966122c438834302da09ec13885350d92473c28285bf0a3a2e62149c6d5022e18bc315862d052616241a586bb061a178c259870d8bce3e222f1c43307e116260128588869718b437e42939e7a3cec79f8f451b8e0a94259843305262faa0fdc61711720d2c17b41a78a4614048c8811b8a6a161488441179d2e045c0d386d5023607ec38643cb84fe453a0fdcd3715d215d43e185e303f63e147bf8f8b050230347498523079614046e885350a3107ee2f186e71efa3bb40fd85410a32373c1e588231d210f2e8e9852323220c5428085a103920f2c2ae45198a321f4a2f1c3d5079a187c2ab80f90bc63e147c58e93050230322f1c6e71dda373c7c380170bc51c3608d86fd9ed61b9c7b4411b834e045c57485750f8634dc0ee811b025a1bf43738f851efe2f1c6e846fd9f063df45e38dce825b011412386fd07aa00ac0968449001e2e74277807b107a01fa378ce930dce3a4208dc447023601cc2aac55522ed1b5e01e82b3112104762c38d4b023a1f1a08bce97022d1af625987ce887f00f421f4643896617b685a8515914a11aa08bcd37022e3d247af86d51f160094245827f03c61bdc27844b184861f7c43c86f10c8511a60ee833d886a0b3e2cb88a6822f) (q (ReplayFast.packedGroup 6 0x184c30541438286065a35bc9530a220c5c167860f0c4a217c17b921b0d6e260c23c8b7324262b0c19648d9812609bc6208b1d08c207a40454641803e1902378c0230de105960b285b911af0bdc8b082f88c833adc00a8df4877f004c6da42ff802636a20d6c2cf05fe148c8c8850105c606b42a38b1f077e469a27bc4610c8213da462c01b1d752146428802500463a82428cfa900423aea41fc01d1f1920766fc88151d7504462a881dd02211f2e3e588c48f1b007c0098ddc8ecb189c0f5801b0026366a35cc0131b4915b6009801f1bf10756009801b1b7106166ed80151d4105862a889fd02c104462a889fd008606142d087650a020b4c071811082db189c0f54093812607540b6856d0dce1a0474041d583aa05b41eb8631120e2b2c31386b90dce39f43d18e608d7305b40ea83d70c622b2c48386271cf61e8c72f46b7862e00b441f82f68c071b9c71e456d8d0239fa260c7eb1002356a0b0c91b0aa2010c1698589030a052428085110b2e15dc2994111805a073c0b08111041e46f4108445f86421ae21ccc3d7007211243ca8a9f001d01562888317140a00b416982f707321c72024c2d300861544018804900aa002a1a7cc15103a1e32143c20f152608420eac7b3104605b62b5809282973be43738ef681f7180c2fe85470295024e07d80450c6a091c191832708a2024c4a98757046606d40b6802908d215b20b6c09301f6011431a8247064e254c3ab81b907ae2c6422884ad02da242c42881e703aa1b9c0e58e8c83ab072c745416d81f6024c02284ad0c6a091c19389530eae06e41eb8b190f6a0c7c0ee853502da075446b416d8de2205435d409381f607742a685470126199405f809903221cca096c323064e1d641a7809681270f5c07d86350f6a11841b4809308a205b446b845f12120a1c096875d09821b9c3d88e4c8983011431a8e4b19d207ca22fc8d909821b9c77c845f1e6d130679a8ef708bf0a0434742878c6a242414386e71b462f1c72642879c962f1c6d0416d81f618d41eb87b508c20da4228816d11b6242447e41d581f618d448487a30eb9024e07d80450c6a091c191832703ba151c0b683d70cd24664049847b0c52245414383c106b61adc2cb81d508bd0a1e0228635048e0c8c19381dd0a8e025c18e8b9f0db60ad417c84c1046606441978286922b18d41eb9199008a091c191832703ba151c18a82cf012e13045cf447b8fea1c0222fc45f08f51e4604b82b50f21235e31a845111ae242448549138dce3c3a481c6e71d75212676d86e71db103ee42b80fb0b1216667f3853d8dce3f9207dc53d01f6166433289128a7b03ec29e89030b310dce373901281f718c4350885701f619bc57483730bbf1b9c7f340fb8b32243442b863107ae466442f8ea706a21ed407d8849063e0bdc17e888b1762245437385df0c4e3e6a48acfe50c4e3e62489c9111207240c07d49118b56223a486ce550dce395a481c9030dce395c6959012920739546959010911722e480747b591ca2c6429e44218a023444210471d93060cb223dc13b09de151c260405583d6146c23d80548a4f1e3c24781ff015a24a2049c9070126149c06745898aa20b4c02489fd03d601321b9cfe520221624806400d859e003458e416d82da095c1b9463987d614f62d583610fde1cda12bc6210c5a0f5c1278b97008a150c119846d0c36095c32c83ad062606221b9c16d0c4223041f5848706e6393c7f0853d1fc645f439589770972222c425890286e705b4310848707d61cac3d1884b1ca60dcc80541c187ae00e401481c1001d05b638e84611182038c3da890d02da1e8c777416d88c21ed448688c10c5a18e43d1816d1c8124361f580e30c5a39244868ef48f6b1ed406583eb01c6242e79986e71e611ed631687b507d6242c46b490d8c7205b6472890902d9242e31c846111ca05b43168909808a0774123853520e51ed6022917d03e70a043ef880103e61ed467e471d87d6230438e88c107d6177c45c86e70f623f9245cc6e720191c767cb87a31f19177e45c8fe68a2f146c28b41a98c0606a21fac51b07e916fe2df836c868318d42ef42538682094a35bc2c90e39164e17086b6832317ec0c8425784ae164a232c46505f1184e31286128a4f146c2934759a3a61d621fdc49907f5241e1ed9198920b0f6c0074877868221da137c01f04dd150e3178542833b007c0ce477780321dda2d8c0190b6101ce31680729203144c08248b98f46403a330c513226d170677d8ddd226e3a8a1e8c3d1065e064433043d187a20a4416f8790832317040c88502838f09fc0e343099df2376c40a8ea084af185c45c825706d506a60d4830891ff1b9c7d345798af202ec211445d898a117247ecf2d0dce3cba47dd09d0dce426a0ecc1850b2e076247cd05b0dce416247bc6e71e39228637588a08b670f5c2d948f5810a0502479c6e90dd63ce2227ce0b0dd238120abc44f02ad23be34086c49197122c46545ed86c21e9c04281cd05960dec91e41b18362414204fc4b3013e20c488885ec8aab1b9c830422b8dce380a0abc62d02ae033c2cb85c70e66155411548ed83f61ccc3088656869714343e842a1854228b41a548578e56212c24590f3145a22a20d0c1a107191f5e82686e720951c563a4831c84cb00fc42b414187aa455a013c02702be050438a826501d3) (ReplayFast.packedGroup 6 0x6640db8ff91fea3a940258dde81d3023c059c19701d101de03b8639011e02cc03b80bd8426012401f862d08c610d40c8854d0382188407d895307d6325c2cb83930e6e23b41af839d0822034c06b80050586484c2484077822201dc059808f0a3a040405e8f09204e37bc11f85f280ef0444024803f011e040405e8199035a14142c28b99098a01dc21141ad811e04040cc8111016614d4489832107d220541dd4199805a1ada088c0b30426023c074c049007e00a448281990d6e03a4088850102d72e642628578822300a43078127061e18544a980490a8e105c0308339012d03a60248029033200fc1eb86b712a6118c0888b190a8e165c3f7816b0e6e0d7c38e82f7061e025c12d80e882671884236824f127e181430b86590572025c18983ac8167023c05980490a3a033c7ee40b3816604061eb82088167023c0598049017a033c77d8f4b1bba1cac8be84430ffe212c40087630e9606b47f086250a223a8c0a9819f020203fc28382fd0a020bdc29a831f026506b624782850d61033e4a9846d23a6025c31a8604817b004435b84828167023c0cb853c811f02cc024803f066a18b42318435032203ec19b8213011e0f5c1f582cf0b2e033c41d81fb0f961fcc283835106be02f41e391e7070e13542c380f90cd210ac32781ad0f110b8e024803f0602148445380d30b8600141714337811e0cd4024803f0c5a118c21a81910a6a03ec1eb83eb0b2e0b3c06781fb0e6e1fcc3e5850706a20d7c19b80bd078e479c2e0838709aa161c07c86690856193c36081ad853a06b413c43878e66184420943378c5a00fc123832304a6025c159857a866b147419a808f11fe1b9c7df8dd90c963f3219ac08f0b1e1b9c6fb8295802e15a208fc04909922232047c08f023e02cc03a87b30dce007c337868110ae3ef464885b280eb01d4024411f816614743d9811f0dce3efc00f87a2823f007c42b8fba81671ecc47f408f8092023c0ab8b80811f0124059808f00eb021c3338074811f02cc08f808f0166047c29e82a1039f1b9c7cc411f809200fc31a81dd048e18348c486e30222153419383d08167012405982570a62023a059c049007e0f5c23082570166017c0e7829509160cd40f382850f0a0cdc89e811e866f1ec474a429588c20cdc08fc8e503c502ce2308257009202140f1811f18820a542c3842b066e122c1f18825053e433c1c3828501661a0c2e643878dee3e5a19bcfe11f1a3a8c3af87790ded0a56620846103c6128c14a86df0a7a122c19a81e70f0a0a1489e8ac91d521b2c755433585423e5a12bc049007e18d40ee82472312044419183270322025c2cb87f282cb007c059411f88d222e40248085000a0b3c3f7811f022218541b782fb06a20e1c399411f862a0b3c90d811f02ca451a046c08d07d9073e008800e80eb012401f84c907c201d20e5d18301a106de00f8856818709ec19b40758186167c03a80d30a8e11320b0c01f220104ce6ee88151d4504be12d91688223012401f843508c502ce245911c809b281c3af40498a3a0122025c5130669012602586950166012c0268049039e02cc0268627009200c402581eb024e002c17e85b90a0e0e640888e0d0cfa3b22088c0b3009a189c01880490016049c2dc8399062616240f5804b07ae325c16282090daa246c0db86e720fa13ec29f8972809b02cc02681c10c4218b4025840301c6241c088812f119e233478480190d0104be08880b3009a18843168907009604bc225902a825f0c8442d87eb22fa007c4424111809a02cc12b804b1fba02cc12b86210c5a241c0258ff707ae0aac0e08ddf0032038c77f82090a221b5475281cb034604bc41484a90a6a1082026c133009a012c0b08f1e809b04cc02682130166012c1eb812320560a8c2258631120e2b2c42f8ea706a212bc0888844889741fc257868102230c5c0884133809604cc318845111ee013410981330c6211441eb80b31596241c42f8ea706a2117a099c04d00960f5c0b082090daa246c47b81b70642084c16282a3026614d42808b890e0628aa104c7b50c2a24420b0c161016504460118ec8809b01340258ffb0c6a1144088416388da11ea026c04b009a023c088c0b312a6012c1eb8635008a11b412391d316321ed404b84790daa15ec14e82df0222004401489091b7e3c2478b8f19087a03da088c20d04120bcc439404d8166154408889fd02c60132059c0b3009615cc3d991b100963f02156c6e71fa906b659e83e48167147402580b30f6639147cf863108a23bc40d68f9108a23bc447281e31f8242fc22587eb0a6a361c23180391ba906b647281e30c6206b20e7c8f71e3d02ce02580b30f663ef47cf804b0aa207747c880e31f7214042838e45055a10946ea88e5039e246c74d916d0046238a059c8e50096078c3d98fbd1c8a3f04778860b1f220c840598d8e8c1718d40d6c0b3121104f620c86588167007c00e8f9e81273fec047c6e71ff1012e305804b035a189c64b404b8126004430581ad0092189c288800b024e0f0c18983990eca13dc0ea858905fe0c841df84b9225e0ab43f5813d222202cc047804a877f006c1df45898c6a011412381b9064e1d5a27bc01b0d710bfe00d82fe835b182c04980110b1213dc0d681388c17024c46c80550036007c1f4414382860bea02ac51100aa011430984ac832f))))) (q (q (q (ReplayFast.packedGroup 6 0x21c26782bd00d50b8e128809685b310e411142d3886210cc703406b807a0354035823283e318940958698838b172428141b3801a044e0898fb4823721d400686a1004e046c7da416b868e0c7208dc00d02271b9c7d94057808a18d437f8057221d04462458af4804f009c0b54109828a109c419841a813720cc4258829081102263178574804f046c43a8089004e026c259846111ca078c0d98eef1c820aac593919d105e1dcc7d4409f8916206204dc089004e21d404f80e311ca246c0848822807718bc0e24027811221d408d8027036612cc2308eef1f521d342a087cf105e44241a190cf0b0a123c0f8809b0cca22c2013c0890966118443a811b0076044416982d911ca078c04f801f0916295442088470f1643f43b581131f2a009c74a875f1f2e0b1c2c2817d06a20bec17c8135064a1c5216cc32b05f60a641a891d30392441c14e848b16b10b4e43a81110112007c24f843307e10b1e33285050587140c39982ad8b8e2eaa088c11b113102268d9808910ea0f6c08880b70cda169c1b684b70a0e14d41568e3f114a357c723876f1c910ab645687608317021c87341098656042417d8535058504462988874811321d408d8f9f055a3bbc044801103162a6c72082ab058e3e3408888910b52228a163ca9b1c8212fc01b8b471f523cf447087728317062c7cf40899f3e3bbc04485311c81022625f8cf51e7a02242d485050a6a1d841a88114855b046c43a82ad016e3e32156c32b05f60d4429884b71c820a2e29a8760831714c46e98e41097e0aac0c5411b823605aa11dc0050006158c32a80da82d70ab47eb411b90ea05ac08d809f01c5046e43a828b058e05ac0d3811b0a3612cc11d85f90a6a42d486986e722aa3a8211dce9f1fb208ec77b42c787aa031419587bd053207ac18e83b7078e19dc36882c682d705ac8d942c386a21d8214dc01b0d790a2e43a816b2366069c259828b0a6a14142c2846b109604e4395428ba16a04e42614257802a077211dc01b09cd080e00d837c8327064c19581cd09da4454893418b8026037c0c541dd96aa1e6453541d9968631720e7c087099a35aa0e0c01301f506b6152821c83330d7417a4197897e29aa0c8c2a50a5105ae0c0887482c300240aa41578a3617e209dc5030e1e1412099c1332365047621c811c826702dc071411f8dce3e6a08ec8210815044679e8eef0fa63902081c431066503ee21c879681d32ff47c940e3839e3e6a067c04b03e50326306811c817b1254151828501ee342431f916a807f122c31a803e816712e431e40778e5645f4000884b10021e2c29340758056112401c800d07ae04ec27785e50a12003c2ac80c9017619d409f879480ab067c480404ba2221e3a024c6cb0ef500fe3df87a9047220043e0857a801b012400685510a020764283851d01c6151401f888900961ecc8d9807500aa41dc706879f08490156024800d0aa21514071851d0a02141c01f81d91112012c3d991b300ea1b9c83a907d0536382a025c00d0aa2147401f81dd012500fe01f800d0aa2140428385050b0a058201fc049001a154428081d90a0a1614071803f0a8a0b4c025805500ea14445cc84c50aee108c0a684a9063e11ac42190b700ee1b9c047d03b07da37e203bcdf720721b948204075809200342a8850103b20b4c01f83d70052003c288816a80ab00342a881dd0a0207642cc404b8f662262006c8c1001a012401f862d08c614d41bb804b00aa01dc03a902b1c1a3c7c7648661210101d6006808f009200fc025862d06ee118c29a805500ee0f5c07d862107e604cc059856d10ae15b475d8df901d201d43f8831f1366200417d903f06a23172059c0bd1d5e3fec48b9014811f01dc02a800d06ee012c04780b3205638347e08f1f1d9208ec84083050a26040a059c04b00aa0662047c07700aa012401f800d0c5a118c29a83770096023c7fd80b30381023e024803f00ee0154025800d0c5a118c29a808f017b3f9c07480b3863e091a03bc049007e0034316815708c501d6340904280ab0034024803f0c5a0cf4231400d8096012400680750ada015403b80b30a62215c70690771e3e42043698ec8816715b4788903b1d7637e4340823f22aa410c39c83ef0b0d01de00680750092012c28e80cf022101d6059800d8096064400680bd00ea1ecc7e78ef91d42376c3698fd880eb0034024803f00ee132403a82d905c6129c1454077809600342b68077032102f60068191009602f408f8196817b00340c8804b009200fc0d680bd0c6a07741238535063e0c2415081c19c1a3c7c40a8ec8835b06440258469032d003602485310096095c006883b06a206b47e0908107ee3b220d6c00d00960666047819080ef1ecc03b400d8096064412b819700961ecc00688870d023f5a0cbc0491f360a842988ffa8323012c3d98fa882233f9c8048ffb0c9637aa074c81d1e2102f64288fe720123e6c7578f0519f237aa047c85110ad01de42b8fc08097012c04780770c7202f203bc0e900ee023c02a801f0096147408881911b7e3c5c74380d91e390646190917d0fd61b9c83a83ed1c15012e03b808f0096012401f83d706ee070431085110c5a118c29a80fb0c3604cc0c88049007e007c4654101833e080a025c1010095064677f8ea51bbe19847fc4111836e01da025c0e900ee0124047851d019e) (ReplayFast.packedGroup 6 0x385a1c3c02d21060c5c5028285033a0d443fc827686fb10c457a43798dd234ba1bbc09110aa1ab404887dc86eb10c408487050e222de214fc29f22220d1a0c3c511062e0b240c382f7243245ba151c2a321bd042600c810907d90d2e00f81ff0eea079a1a3c01f091628ca1a1c4c1106244443214341803e040a19bc4cf066d0cf6502835f062e1e9c17b831502bd085e10b841916d50cde0c58bc5072d057e016815f228d0c2611f843d0eed044e7118113214d0c1600f819d00010b36095820c831b00640c641138032355a064c94d0cb1024610987b3059a07ac3138557001a148c280919102661614307853501920c14038849f02260c2437380911f990c260488fce80e346442d082cf0a461cfc01780708123207c21c882b105e20cc3968b1122e60e9c04843058f6600340254301805e149456842958bf60a5216cc2a51b290b363d9830310e90a562fe83748153189c25984c11062444420580a914a906ae09581aa843308e410d8219063e0a741d2405b81be016c8dc4117805e045a134c62704c609a20afc15f0e390a36015839884fb00343ad4251803e20fa11ac00d2335062e1ec818a84130f6c1044229804e3ec20d1cf93003b007402b4195804a13c204fc09f104506161b0809482eb07fc8c683b2813f027c43a4117832a09f404c409f8366027c23080570265027e02b809f013604ca04fc09f1f2104268b9814c813f038c04dc4b50211015e02b87b31045015e43c87b3001a015c025c0270095015e31985750f66052c3d981b301361ecc04f80572365027e47286330aea026c3d98461096a00fc11a82510f9e14d42a081750309026e3d9882310f2026c3d981b28137218c3d9809b1f42009c3198575013e08a47cf409f9dde3ea42a0802704a2241a04dc7b30136009c31985750295026e3d9809f0136007c0138633120e08a47e0872b029a1b9c641409b91ca009c3198461022e007c25a872b03461c1c419809b053a03842b08fce813720cc04d80e11bb5027e3d988631f96150404f8f41003e1e5c6b7843308620c7c6eb8ba31f85027e3d988631f9615042d6809f1f6d09ce00688d4846b0f6c11a42658dce41e20e3c239038d09460068c990b0a466c34283aa846b022c20a42298cd200fc3198575001a169c1b684b700ae1d6c8cd85710bf61a141464223801a408a110d17d05ee1f7c17e833c83e712d40ee41d1a3a60c5412383230f2106fe3ee88550d59054e2f384d0829b20a42694125891e088208dc4b50b29033e21c9026819318440f54075892a0aac0244057807e169c1fa836c8097046c7d8403f8c66241a00ec03d009618d40df801d00ae2ba46978075107a00fc65f4075809618d40df801d00ae34bc574803d1f9200fc8194057803a012c31a8ae900ae19fc6ba803d007d007600e804b0c6a06fc01e80750192033c835803f205d03ce17a8758819f032403a801d009618d40df8d2f06821f72064c0750096032419b40758096015c079803d003a01d401f8c9280eb012c079801d00ae1bac1a086ac80af012c31a81bf1035007602580c900ae049431a81bf00ea054c0a6801d1c22005c1a5401d8502012c31a81bf00ea032401e801d03e61f143bc81d11c1e384c24780cf0146012425480dd053a0f3c37f41d1809618d40df8075007a007414087c50bc61fb43ed90cf19fa0a742bd9183113a12a40674153829a015c02580c90c6a06fc835906d00ea41c4702812520d21b2c11182430fda10ac3ec84ef0e860ebc2548644829b21c402bc04b01e618d406481bf00ea0494375804b0c6a06fc2ba814d00ae0a5470e4057809618d40df803d06ee033c08b84a900ad0536375907720f62f1c70641258c6a0bd4223826508fe187c370822881e7012c064811b0d8d012e0a9804b10c613440a68633024a1d3c3e38327057a21c411c803d046a074481a9089212a10c41e48e170f220c544038ed305fa144c07941d1829a18cc2ba8d430a82049443888ab0dce421c5d9903282a7218c3d98308818300743cb404b8096218c3e388710472143400e88bc8097218c268886306120304849908f02a6012c838415385021a4400887d08183218c18480c102a61504373906f21224234247834282a715040a981d10dce215484682dd210d07462a0815301fa14343738e150a32421a060c863061203040e88f231e2a3c94025c4b300961bda0e8c7bb018a0d4417e87c88183218c184815303a2350c8e987bb018a0d6c06086e710aa42448468e150602421a0e8c6910022054c07e850d005e07443dd80c506a20d6c17e831d067a0d1c3ed9107219e0a7413941d185b23c920a9c03d23a618bc17a837d0aea091c3ac866d063e0c8c17e8097062a350c0a986e71a7e215484684810f6d054e28683cd027207dc0a987df060a120476741c98cd21afc41a82cc829b18cc2ba86690f8e1d3c8e982f50db2187412987590e920de434b40c1865600f412881c9012e08bc1a49115029a074406085fe86fb00f431782f5025a091a036c7ad00da2952067c01d019d0dde00e848f03e644445c943758b46073a19ec27f03ed0cde08d8fc6866b18cc092432186ea2dca035c06b0d210c260138faa82a73b147028f1520e2054c2a08812860b20c4240874d1da50c06218822285b33c8c79082d91b810bd631786d6827b04f432d406b8c66)) (q (ReplayFast.packedGroup 6 0xcf20d6c0310c4e002c283812705fa033a0bec0cf1d8d04ee0188049015236d2084c031009202a41df40cf835a1a92040c0cf1bdd018600680610dfa018400683db00920c3437881b70daa14c42d3836d096e04ec1cb8ba50a6a0cbc2b284a909c2103c07c8833028a38e2030c00d009201841c980812042215c10c904a820b079c3c2875e81030124006806102121a1c024800d0726020411140ff8dce4132040c513005200343528d5f0ec6015417e81270c4a1552030c109009203fc0308081020a086476341058092122c0828c7d1da9041601483db0092188407c83431db90206024839507be1cac221843110661d8c04081050a6a103c254885702fa41d2030c10901fe01241ca8eb90e561a944198763020a14d420784a900c240a40bec5a70ba60cbc1cb406180920e5475c87ff0e960f7c215882d0fd61a943b1819f03de026c3af86a300c10206864826307220bf404040ff821200a411580ff02fa215c024821905871b9c76442198b4e19b416184b681ff0424115804901fe0ebc45940ff809203fc4814151812e04ac09740ff8136067c352882d07be1ffc3b187eb08561d2c3af80610c4a1b9c81f406192a600a409382fd061e1d7407f803300c2054404b807f23f20d7c10c422b803e012437388c482fb07bc3958ca90d4a0d044198485092a122c3b1876b00aa041417e853505f2049c20783510c22320425484eb02f9020613d819f0d4a0f7c3ff876308561d2c04080fe829b1a941e881c0821304240a6800d0df9059609d85a7036e1b520a6c0490906042418686bb0866053429a8b79105643f41f283e30a0e122c1b686d4829b141425b858502ca1b52084c049090600340a6810904560eb4760880922fa212c41487eb0666003482c8347104e412c2988e6286671a0400683db01f2418a115c14d02120124241800d0456194c00681ef0a261a0422188390ec60eec6af853b00aa1e0419990468777110c3b18513001a0f6c31080f90a760154824833385fa0f22115c00d04550536024848306660eec2ea814c87bf110c3cb83d18ec614d4082414d87b61cac1e880f9029a386a1e8c6811c3d0eee1998049090637dc75c83db08861d8c1dd80f9020a14d40e0903887771a0482043338092120c1dd85d506650f3e3738ede86670124246872b0a261a042218333029a1d8c1e78d5f225614ec70c82fd05a618941e443cf87b6188407c912b0a760bf470483c983ea049a1ddc0491206234c02484830e56110c41987630776041429a83c9081904160cf85010a0a141c2c281050d52461a1e4c4390dce40ea1ddc68107b603e445a43af8b4e12dc1cb8535065e1c5a07cc62101f10eb60068e00874f1c7c51441019eaa3c1c6f681011d610e963358a0085070adc14180d687470a5c496820c873b0ca41ef42238dce088a0e2cb3103890e662818ba504f90e5e8928504857f0afc26b86c2872b007c00d8eb88727007c00d8eb0870f00a413184bd072103d6142848f01e90dde838908f1da61d7c7bc430580ca0c121bac02904c60e448648723033a04341a48bb6867b098c1c890c908aa21940c185ce866f00cc04280d1039a2f3a184c2d50e490c16014826307221154391810d00f90b56242913c854720a41d84217925a02c202ed17d0fd600043c190551ce64224769823f087203ec66583ed00ba14d4794831f02a245d207bc2a501ed07d6002815481ef0a1407b839500a60e8a0d6c763225506761068723021a01e20c6c263042d062e8288e130716422a0c3c18d228d057e73581f51ce5023e8298e151e4e42548a990868093084c2888611011e01242d384b7030e0552024c02d011e0c5c17b85ad062a451c4c1818b005a14443128621011e0c5c257815f06ee28141a886ab00921ba47368495033901267318e7b009e125415180491cfd057e01685110c4a18840478a0506be0c5c17b821302be12bc4758721066e06b4374856f1c2506b62b78e1e83171c840c5818da19a2dca0afc377005a14443128621011e0c5c17b831f140a0d7c3088213061212bc3558087066e06343f581ad21361ba4842408f86ea023c2888625005a084c18b8315140a07a417b914706a2057c19e800d1bf637fc2f888f105a9057e288815f06ea0c5c17b831f005a0c240db830486f31c24272437582be14440168317140a0bdc3d38351063e0dd418483930a22122c0168317140a0d443d3862504260cf41bc86e91962373a1bcce11033b0a1462e819d0ff10c261f683090fd50dd6310862503de0dd424583870dd2425c645858d05a90dd6656906882bf023c048837702130034100408f86f2023c0db808f06f214443128213060a04243738375062e0c540f4885f1c16057c17b4109811e14441bc83050c4a084c18b831503d2217c17b831f0212057c7064305805a07bc6408285092a0c5c182408f86f202442888397140a0d4418b82f70c4a217c0f4831503de1a8c31090390426023c62e815f0ff610146fb43978dce023e2888625012240fc04885110c4a18841bc831510be0c5c17b81e9063e28141a8821302be023c85c8c5c86f30e4c1bc83770a220e5c2458c7c872f188431281ef210e425c18b801f196a1e9c645439386f241bc375908086f30ddc28886210c4a084c37486e706f2423c8448317062a281424482f70f4e0d7c18f808d02be) (q (ReplayFast.packedGroup 6 0x1884019837481f31ba41ca407381ea206c039833101e901ce02d80f501de01cc0088005006203e402485ed11d103e60308049042602a440d868106662172054c953248a1e9c1b0810f061e0e84196407381ea206c02d80ef01ea188403980a922fa130437486eb02264102054c621009219040c884c080e7016c07a80ef04c201cc05480f784562182039c62d00e603e437040a9809203bc07b80a90bcd03de07b81bc83ab00544504191832206f20a2c35105e60e9a07ac05b01ea188412f81430c2a06140ea41438052188407c838681eb016c0778061009203d400880311a5e34fc17388ae81eb075402d826112a6061430a80f9012e0e7407a40f98c42097410682eb027903d60248061067a491418f805b030a1884109871d23aa050a077c0f9000e09844a980f501de025a07ac62b0c4209742c886dd0832196a05ec477055e37c202dc0610406016c02480f5028a02f4199c6eb0dd206f47c587d5214902f619980290c4e1f8405e414580b6051407a4333809205140de82078dd61ba44508d25213d0516313867e81eb016c0308049066603d4014804900c2189c29792450f4e1f8418f82070fba128c2458607028a07f45b882850e1105161f38ac710520a140a28e6c866701840248d3f0092018402d8627115e1f740f7833303fa144c2448d1d18a90cce024806100b6189c3ee847703de0ccc4a88c5886671b9c4a8908e85cf202434088292116424449590308407206c69741918fe2228202dc0490322016c0de41ad8052084410782e705f1016e02d87a7003606b20c8c05b032103be1af80ee832301843d3819081ef005436240ef8cd2205a036c48f00d9016e077881b00b60cc4077405b81ee03bc02d881b00520124199820303790cce1eb8333018e02f637586e909ca427c85280bd2089080e37585e70dd2080c85340f781de03dc40d833180920b6637586e9037a3e2c34f90a484b709ec1bc40ef81de07560308191809203d669f801b1a5e03d4373908d009a3dda07ac01b140e0dda077c0611a5e03dc030805b01de1b9c843908d01ea4242077d245063e0c3c189806101de18048b48239211e131c84940ef8052012412d812f04f6484c086833701dd050e89f820c80b7016c0a1819103aa08fe02481bc83ab00540d6c0010f161bac37490811f161d7c85241919142016a0a1c04900c2016c0a1844f248a0c7c07b819117c5050e02d814301ee0124922831f0322004c3408d628323005457e8681047e43aa0bbc04904d1050e02d80f70092050c6d98db101ea36d20a1c01b11dd03de33481848157006c2e581d4811b355c699405b80b6325c0308049011a41ac762819120d90236030805b192e0d64024808d06f6122c32580ab210d0236030805b192e0d640468049067a03dc0a18f7081ef018407b41439ee603d47ba40f782ee08ac845408d811a016a077c2d910b10236922831f192e01840248213067a0d64077808d20de41a47628347204902361bd848b011a420c07b908481df0d849228c9707ae0c3c189803101de06b406383a307720cb440b80430c2a137c1988429088a16740a1437ba05a40bc07a903086b338447028e0f01ea384a02ec5e3009234fc00a834f00b90d1e28986ae80b70124030833d115e34bc26885e3047e10e402d805d83be101402e43438d0241b219ec013003636ba199c30710de1714252430d87b2230a161c0131b5905660ac83fc85071ff458d42698dd6075207ec0390052189c22480fd10de21fc1ac857d22ba03b212fc30f04bd0986310830f04c2083a061c89703be28a43b18739018508ae01886271aad088e3138269060a00cc19e4219900a0b9c88d41fb8062189c143837b035903be29680ef080106b63b3876908010186024806102fb026c08ac36114ea16ac4fe81150ece05f20a8c62502a105f6042814282771614890410783f621348c9409b86262cb2030c0610062189c04d812705fa002c283800d0092041c04d800d02761b9c7b5413b801a026c03080310c4e049c17e800b0a0e01240678652820f3da40678ec08137041c03080310c4e049c18783130016146c28f81810daa04ec0be809b0cd2088c71d413b8276018401886270302041c36a83430e1904ee0308181020e1b5409d822b0136180a09dc0610f86060408386d50092026c0d686e71d263e1471e801b0432374411f84390e5604ea0d6c6e71efd05f601880a91f0d041e03080310c4e060409382fd0016141c024810702fa0a0c0d680a901363b74714822b04323b646db801302ed0afe00a82ae8507012401886270016141c09382fd030205f43e181ad01523b72083c0610062189c0c0812705fa002c283800d0092084c0838ae9021218dc11580cf0586026c46f422b8cca00c43138127061e0c4c005851b0a3e088e04c80bf03b6135c1648283012d042633280310c4e049c18783130016146c19c81aa820f018408381ad030201241618109006206b402480a9079d04260c08049035a0b0c0d6804901361b9c7158219021104ee43d88830c921bb43d541099db636e40ea8176820f01840d6818100920b0c0d687c3006206040838049027604240548ed702ef123c1428af303b21ffc425874b02ed08660188627024e0c3c189800b0a36147c10c83552345086601980310c4e06743f2825b01320afc04b4035806a) (ReplayFast.packedGroup 6 0xc2c0f08bcb209d02a681a902d017a4062033c007009e018402d86250ab60f641d2805d08b6012429780a900cd0286024805b0c4a0f641d280a0815318941ec83a50cca0edc16485d902ce168c2cd85830131019e109806705f2252c17d4067800e013c02e8049090601842d6805b0c4a254c2ad83d9074a116c2978067061e0bdc23c814480cf199431285d902ce025c09585830db6445c8e787470e5e126c26581cf03a617aa004c62504be0e744a98150800f012402d80070012189412f818d00ba033402d8625000e097c004839102560d7c17d831f0092063413d805d00c2181c047834310b20a9484889171d9d002602e8007001202a40248067019b03e407e406780ba001c00480a900c2012402d862504be19944a9815107720d7c16482f905f6125c17e831f00ce0a9437191cf04f62162054c05b0c4a16cc12f804900c214bc332895302a20d7c1ce82c905f6156c39a831f073e1d1c06685e10d861a2c8b482390152044c57e40a98c0e2bf2042d13f01da2f3a004c05b000e1894042825f01360544922839d063e0174024821300f602a4004814304721ba41ca8afc810b018402e8007021600a402d862504be026c0a882130cca0b242c2804900f6181c69983430982444487980848217016c31285b300c2097c04d8151073a084c33292450592161418f804900f602a430380090216050c11c8d2f043608f43f54143805245a4097c183179d042e8129019206a3c2c16b84e6818f12cc557400780ba0124241800701fa031a07bc6810ce5031e02e80490906001c0308142811f01843409030810b40c481286191cb1019e81890911d9e3dd4289878720d9001e02d805d0092021400389b30142016c31285b3000e26cc0308049018e023c0338472818f254c1ce80c701b30c3c38940c78cca189404b812b0db6445c8e787470941021602d86650c4a021431582610db2254c0d5835f09560bea042c08500ba04ba050c10b0379021602e80610092021481290711c0a41bc83480d91d890216030805b0c4a16cc02e804900cf120c69f87dd0e56122c4148ca90616421a02ec05b0cca189403080490062017424c8159011a1c9c3a382c902560fea02ec05d010a019c024811301ed019e02d80610092019a021c0310c4a1c9c1ea8043001e063c0908148810b021402e80fd02ee0172042c05d0062023402d86250b66179c0bb917d0fd6016c312803112a6199440d81dd0952021417d831f15fa087411c829d01621cd434586c2810b0d441af8845012e0a7403186c280f70d844a982cb010a02a202ec05b15d200c41ea86650c4a0184024821300ba05e4032825f0c6e0c1c43784490072121424e85070a5a46d42be807b22ba037420f80ed06be031c2d7873b0d26201417e8d371a7e44ac00d819f01421e920bcc05d0092018419e81438d0234ca02ec05b00c20124033805c81eb189412f815102560d6c18987490709019e312825f0b6600c4332895302a20d7c16482f905f61cd4393839f00ce16bc29685e108021d5436140678e4e23d42d284db08a61b0c34483fc80bb018402d86250b661344018808d00c2016c024833d07aa26cc0ef805d20e241a42028e0480bb018402d862500920cf401881dd0ad60174254839d00ce05e2046c30f13060bda033c95300b6025c03182b70d850176030805b07aa26cc31285b3011e018402d86250b660f544d980310dce017470b405b8092016c0de805b00ce03f402d808d02f5016e03080491a7e018402d808d01ea00a40c58a9b0285062e01187dc81eb03d402481bd01ea0234033819101f903d607a808d00ce01840248d3f00c2012423b81e50c42062a0f2c05b0cda0fcc030804908ee062a07ac06701ea0234024848301fb1bac3748681214d03d6033808d00c2012423b80f4811b019c02d80610092084c3138b33011a088c07e8636811b0234033804904d203da046c06700c2012419e80310c4e02320d6c02320a21cac1514191804600542a9418b8d02047207ac0010d0243f407a411da10a42448188d151c2503d60c5903080cf019c07a811d009206f4014805b153623a40bdc0230cfd047607a80670052016c0308049023a34fc54d8023028745f40bd8178823b01843ee40f581ea183c03380ef00b6013c3368061009204bc23b88af09a2178c39581df106621ec85b811c81eb03d402481bd028600a407a805b00360d3c54d84e4828703d40778067025f08fc085c6eb0dd2081c82240f580b6019c2d680610092181c07a81ad05fa050c0fe8d3f04260a1400085290f1634dc89e8485092a1c9433c40f58092018402d80ef009e19b407a807386a20252033c12f00e6016c31385ad009206440d682fd037a00c4313834f0dd61ba42728f8b00ce00cc0678507021506460398049037a04bc03980ef00b6013c2f3805b0062189c1a783d90dd6228437484e5213e021c0f290e711e504be02480730227006c0de407380b6189c01880ef0cda16b40308049025e01cc08989b50359050e69b80cf1a7d044e027804909a234dc69f800102260d3c3c58285061205e2097c06100b6013c077862700920d441af835b04320c3c04b807301ea04bc13d8a288227420c84782bf1c2103d645784d103b234fc84182bf211d01ce00d8d3e80b703d402d8621009201cc12f81430c2a061416c881a821f)))) (q (q (ReplayFast.packedGroup 6 0x6a47f8866d00723f9405380a31e06013c1b6918515a5028e0d48ff100fa024c3f48f5100723f9423a80b500460d445028eac803306a47f8807d012600e47f28019121a021c05e87e7083900660d48ff100723f942198019032d01f601c8fe500fa37a405180c70359028e01c848b1fc901f601c8fe5091606a47f884b3036200cc01480391fca119c420878b06fa401c131839104f6007c05180dd00fa10ac08841b1835a06c46f4890d097200e47f2801f09162adc5a585b5200d06c601c8fe5035216c47f84039835a06c46f484030062189c35083031d5a02848008181024e0824005809305fa3d442838039201a0196142848f00b500e601c80650c6d06c605e80310c4e06040f580931d5a12cc12b41ad9fe206a600680bc834f033c7a840838a16020a0cfc19f1fd212e47f7419f897e12d47fb415587b60f541eb8154832311b419381b50e16025a0bdc61302f5063e236832b018a1bec17d4189808a18d41278543031224fa0c6c8e7008a18d444684df0bfa101c401418b807e23aa0c4c189027905163918983012d032e0168625063204ac0a2820c802f005c0654183806214dc0d484a4825f049c236812f0752093488385db08c904be236824d006e05ec1d48317025d048e01f84e51ce1022e1af835b0ead013e25b854f0cda01e4006866f112a013c270406987b600c40078209011500fe13980690306015c104891b008e015401f869480ab254c288861302bd00fe01f80551d020a6c71540558412060c02b891b008e1b9c0914047a3a6254c3ab846d00821ef406287bb09260cac88380470df60152091c03f1cfe060c02b8e330e9a150486991090b0a048c28881790755048e8aa8e28807f00fc0c180570cd205cc1a088da807f060c02b803f0c4e1d72034c00d11aa169c336818300ae0db439985c700d21894569406983060604336816102460db428384b70a6a062c3f4805700d238dc72d818d092638920c6c057019e070417e817b1b3901a60c181810cda0584091836d0a0e12dc29a818b0b4e01a40c682c71abe39d20c6c49300ad062e71680691c61048e0c180570246062c006866d0b4e06041b684b70ae21ccc2ae85c70706129c28882c68317189405d418380f224320bdc24d218d01ae0358056829b1894236876f029a0b3207dc54101f505e63128510829f18941078211051e1d5a0a3c3550a92050202ac147029e292c1a4805481b30e7406c812a82ef03e48cc41458c4a05120b0c53102e6015a0afc46d005a0c5c0c3411d823a378205bc007016d055e28182ad0a090556297855b12aa0814464414d849204ac3ab874909d105261ce87bb018a0dc43ab41458eae04ac18d414380ae00dc3078793231204b20a0c1570a01013e1b6853102aa12dc2d385350ae2013c307814108de0fe43a3873282830db425b85350a0e169c03488532009013e28384870b7e11c402780692009013e243804f07ba16fc22b85c5090a169c0fa81610e7a1ccc29986890d860e6c55082c10a220b84128807d0ace378a099c3811176201208ec6eb1bd5044e13f81f7118e1f7c283877905aa1002085cd4701fb1ba405040f98c6621e400380bd0c661ba407bc6e7200503b67f986e71fe103963738eae817b405437590008177169c006850506da15c42ae85fb15a5017e1ed805e8153069c1388eac80db0a2403640a18dd64052047c7b300c2001c006887480c301342c7804d00c2001c109807f836e04ca026c04d00f3001c3d9809e80cf0d440ec404d8f660134030c00710e9013600380b7009a1ecc0038898809b001c109806103c6019c3d98133000e1ecc048804b006600ac042808f0dce3ecc74f807907be013457e842b00fe3f42047c00701221ecc042804b006600ac7da8ea100f20f7c0268afd08563f4c03fc23900fe039446e83c2810b023c3738084811f006c7504079800e1ecc3e1808f028200cc0158091063e0bdc17d829906a20c748f3834900f201fc05c80bb085613142fc8535081a1b0c415882f0d921cb48678647042a09e2047cfcd0dce3f3a042c01b1d3d019e003806103c602443d9804b0f86019c09c8085000e1b9c7d98e9f057e3f32042cfb51d4205347e740678f66001c24f4061800e239202ec4b51066212c28a82da80b744f48af912a80ab0d3410540498036289a01cc665166d001e003805d00ce028402a805b00120124312825f00520c344a98a9b02a20ee41af82fb063e00e412d83908073084c31b80f90072021202ac04900c2001c2d680a100ba181c033808f0152432417e80010d021e848488ecf00aa3dd2054c061000e017402d80a10012019c0248607011e19948be86810fd6424476790851e4a32a40d684852126227c85f8e6e81430124050805d0906019c07e40a18142017403380490906016c03080490e561a044148e1321223b3c5f781b102390286024805d00ce120c07b805d011d019e003805d00ce028402d862504be00a402480a912a62a6c0a8835f05f60c7c07c917d0fd6216c27240a980c201243038061009e13440ef90d322fa1fac02d862507b20e9402d80090c4a097c014806112a62a6c0a8835f05f60c7c42d815f1c5d028602e8061037d019e033800700ba028402d8665073a03644a980cd090a0124241862507b20e940278061017a02a2066c0970db607c205ec72b1052) (q (ReplayFast.packedGroup 6 0x1860308e9480430ff421581410a6a07ac01080850f2d00860a0853500410206002800301b5008601083fd08561e5a03fc665106901ee004862303d600ec006831d05f20d4403d833500de012a03dc0090c4607ac01d831d06c6051c46b4043876a0edc8e9839d063a235a01dc00906c6188c0f58665005e00c4005817d0a36010c01d833901e9010e08480088077002401886230016146c2fc800915d200ec0068637006202344a986230016199427e82c90256033404b80b1008604a417086c2807700240188ae907b60cd40a640098cca00bc00683db00762aac03f817900120204529817308da474c163814d08b604ac2d385a100f60014001872f0f760bec0b48155045a1364069818b01d602bc05a81b705a603fc27d407b8c4a01ea040c03b02f201fc00f800700720394040848b0126169c1634081994200e2004c03b005e254c0bc81c501ea474c003807f00120e642c285a70eda024a03fc0d90cca00ec0ab8173001a060c22d83db00fe2aac312802f08da05e48e9895307320534241815502561d5c04b85850b4e165c2d080050006128426c820b01a607c417e818b01d60b9408080b5193a020206cc6650076055c312818503ea00b416387bb01b21cbc03d418582ae199401d83db00fe0534555418382ae01fc33283db00762aac014814da3a605320abc03b000e01fc7f1800d1fb63f9c0bc82c70b0a169c04984b308d6210c869874d1df600243c687ce80ff00ec003866507b62aac3198598807700ec3d981570f6600ec03f416b801a017a04ec6bd202500ee8e980570a6200ec0c1860f0c6606141e0819f032e46b404e816b05de473c16784a0833f14c417882e9239e0cbc2504197805e474c02b81850566441c0aa81830c6614c400680d7031308d42f084d8830b060c31991d3007619943ac812d05320bec04b8311058e1cbc14884e88307024402b866507b614ac0c182b30259060e1ed8665012214ac2ba91d3005e015c298800d0466072409682ed0306075c21b418383b619c406b41238246410481e8df7097e10e4155871a828b0514815417d835e0dfc37c41778aaa417a0b0c2b30572025a0acc5310125055e0478f8c82ab076c0eb4151801a03b20a2c00d20461af4821413b8aee2e62050c0a10c42093c317894d02790286310894d014104d66698efc8143092c31780a0824312547f6411d805204ba08dc621031101862018060810700bc0c240238046020a066c663019900d63108034822f19b40b040df844a0242053c0a7013d00d618280330069016621980df00b1045600381118f66009a085cf331e463cac6e18539038102d651091d7127102ce0d1800d1f1d024601e805680271ba4009406380f202d202fc6e71fe5010e018862300c61a3410b82108037006c161402f80860f54574802f0c66474c104801d00620532021c08f008607a41b08a05003a042a021c665008618943d39245067e0a4c1b740438cca1e9c922833f0b5a010c02f8293175201ee24b869c80871994021852f12a61e9c922833f06c2024403d817323a62db409a85d902a2156c3a381ed08b61cf42c185f680f702440038665008616b4049803912aa055403d8177121a1ba47ef80b31ffd02463328043000e1ee4085405f8cca223a028c45b0b05010e1b085ab02ae1cea017c623005e07ac0be88e4805f2ba431183d50f4e49141b0866502ee0dbc3a38043005e18dc08b85a50e7900be021802f0cca0d84311830100be1cf2021c7a7248a0cfc332836115d2188c1ea817706de1d2404887470b5a0c74018811100f61a4c39e82c5054e017c1068121087601443168043051a09ac23c4051921a00c43118637033e088c326825d03560474078832907420814057894700a22d9a048c00701220c72088c159080216f444d40dd800e03f200bceaf0dce005a051c0a3017b24343f180e5002502d600988d101ca028e05180a98302024a051c90d096a028c31384b1013d028e48684b5014600443e740a3921a006c0f940a1868a196203ec6150c0a00f4313803123a6091c2ba895308f2051203bc23700ad017e39385f6809f1b9c01cc0bd002f004c7f2803900463ab400b8f99009e144201cc04f0072404402f8487200d017e0068ff10026040c7f2404f809e00347f880131fca005c7cc86210206401a027c013003e3f92012c48b1021004e00b8f9907aa00c4012900d009e3d4405e800d03023fc4049805f1bd2004c3ce811b1219004e03e805f1bd2004c05e81810126013c7a88025201a005c7cc8f0303063ab40fd80c300ee0d444e1890c80fb02f40c08093004a4034247805f1bd2004c09d405f817a0604049800d1fe2013c7a881c3121a0094806848f103214d44fe404f809e024c0c080bc809f02f400b8f9902da3ab43138025201a00c4093800b05fa141c0324025802e3e64018862707aa00e48088663155603e40b68ead024e002c4a982fd0a0e04540d3401781fa40042b480170042009475688d11fc9005e806828101fa400400b809303020db47f2850709f1005e3d88fe50502005c3e88de9004201c47564039817a006600c8f990072163c7f24039801a3fc400c8f99030202a4049401983523fc403e809300723f9400c8de9014240042d3804f121a021c02f83ff1ad63ab424284a900461ca2027c07d0126028480085a70032) (ReplayFast.packedGroup 6 0x340078177001e00dc020800d0302010c3738fb30482412a021cfb504824132020c00f001a418c3739064806f00dc0078009001a010401f80570086406c80e901f050a1a3c0269016808700dc007804100ae007c0218009001a417402687a32091010e00f800d006e010402b800f007e00240248209009a011c7b280431a563c4a024c2ab001a01d41a5804d208d010601b800f001a010480f801f0012003482e8531041241247b382a1020a08a475f804700a90106007800d040200dc01e800f008214c4021c00f001a1f5a020c29f100222041508009001a010482b8faf00ca192c6ff40418412122c150801f001a0a140f38c5d0f5a1e141a88fad1ec61d7c5028ebc806f003c015c00d011e009e7f7816b0031003e02e800f00ae0184004800d007e0aac25f80270062189c0b681810016137428f8133005608248e9846d07a6254c1e1891b02fa1d5c04b80b105d20b7c08e827b05d6248c5118b07160a2c2453089e71606264c1c787530c76177419d80530b76175c0ae402b8302015c0208068804f009c373800f00ba015c02480092072048c01b8064804f0184007803f097e0124004903f20760a142c04021807a00c403286910c4e00c4005851f0012010c2528a94801f0174010803d00121fbc1048067004e003c30786110f2621cc1d589d902860dbc1918351163e058489182330272071a007c05d004206041048067004e474c01e800d0a960c8c1958155001e0014015806f00fa0acc0c480da80fb1d6409682fd0c2a08cc14e83cb228a138a037c59304d9003e02e802100ce009c004854b06561fbc1ed800b001e21dc113861b00de0bcc39b85a10a2d01be10491d302aa0be43ac873105da08d406b400f804207ac02e81810412019c01380090a960cac0058323129e146c1ed803d001e0da43f7806f100e05841198615017e1cca037c02705fa0dbc30a8233053a02e409c86ef02262122033d1d300121fbc23680310c4e254c03e8127012e1d5c1b783c48043044402e803d00c2012403284ad00de019c010804680cf0024024805d0102120c030808500ce36f4273804d096637ba042c04d0289019e03382fb063e40e475c81311e1d0206241903f206e37cc07d8f0c80df00f403284ad09061b9c02686bd205501962368009005209340bd818f0c26067418b91a280bb020402e808f0092002403786e702b23f9c807816d0062189c093801705fa002c283820900ca3d4a040c05d011e01240378061121a0aac25f86e71fce0b14004800d0062189c0c0800b09ba147c0998127160e0a0c3768b0480bb023c037805d00ff0024036c6e7201d0176047805d012601bc3738061011e009c036900880bb0124030808f0a62009c48682ab00ba12dc13f853510ce1d14543405d921a0024049805d0eea33f47f084ff017901ee003803880df023c01c40618092044445f804f801200c4313816d0016141c02786e721423b74093820903020bf4386806520f9013e01886270016141c0b6800921463b7c0c08127041241fc17e80651f110136104804700c501260258049003e002410481651ef5012e024801f092a012c142804f009a0f9c23e88250d9e1b343a590cf125202940ff8c5d10ce0d9435382a906ae06ec2bf880e809f023c142804b092a012400f804d07ce11f4412874b219e24a405281ff18ba0b441b2838906ae20343b8869b056213cc43380ad157604da026c285092a007c379850f0a2605d41d9888111061de43ba80a518ba0d941c491f30349012e24a8049003e0a146af804b014a1de444083b30b6e20040ff8c5d07120d9c40587408097007c02583b322fa2202025c65f148a22dc34d877f092a110400f842d0862012c5038928809745fc14281ff05a2039c8be88671102157c33d4049803e013424a88a90096013424a801f09ea141c2808535009212ec1f140498dce1254142801f085e1cac44183b3009e1de44008c5d06a601241c6404fa27a0684052404d8096023c027804d036e0182026c04d00c7002405d406180960024132404d82e2007c19585750c66011c11080268097012c00f80091ae21cac08188011052013484c8117036e41ea026c01f1abe1e8c0ff838b0a0e0a741b690770ac23832025c01f0012023c02580930542403c7cd8285020a079c75787750fee2812025c08f003e002429884b706da00fc29a8507201e3044142849505ba404c0ca900901de029a023c7bb06b60e7423680470292025c48d82b3220d00ee2bb91a6805f1b9c7a94021804203141958193039a444c14c82e280430d748e8401182561d5c106400980fe01ec56a835100de002401d807f00f600441e3875907ba003402680e28023002431181eb007601fc03d8ad5078e00bc27a818106d20f74332800d05fa0044010815b05221a5c39785030a0e012c02680b28097033c0304043801a1172010c009007601fc03d82fd15aa0d4400683350041004601d807f00f60bf456a8351001a0044010c7c900950046004862315d200ec03f807b15aa0d440c0802f06d20d8c00686330d6a1acc0a38141004209f42e885850016004411d803f00f2018c09a4021805e002431181eb0076010c1b1814702aa2ba435986b50c660f74332800d0b421ccc3aa8021009a03b2010c009028214d457486330c4600ec0f5806301020ff421580210182))) (q (ReplayFast.packedGroup 6 0x360dc824904960c9c3804005800a0024010801c800b00bc002818b0012007401883270022189c39588331096254c3cd87570406446c33682f3102d00161958009003a00c431380050017002400e8319062e00340054005801202aa001c039007e010c00280030032062c0158021005e0024122832b063e007c01282030b5a1cac22188290f5e00b42198bef00b2008c793402d8012228435d8e17184a3702012c01f004900660018005007200fc0218021003219b41eb86351632007c1938953102e1d5c1a8858b0af50066022846d12a600d408d818c800700140218039007e000c00bc08b05f5003e0fc82f68007005c007862110da1c64001872308da0064050400f801211b401680f904620a64007402d805600241b5802f003e062c3958829048a0bec1a885f511f610c41d880232121005e00f82fb06a2022c02080030b1608ba002c039007e11b4002803d05320bec0b0808b045d00160048033005a11b401e802b004214bc19382f306560c4c0b381610eae08cc2bd86152252005c40b808306de00443a38005189a0ef40f88099052a1282019c02d08da00f449f831302c100b6195802d007a008401983a1008e082c108821f0eae001404d9183189900ce01680210066011e30786050eb100ce01e820b0422087c00281ca805b11b40168327025500b68e587a708da058401e810d13ee0a5c302860f041e001406880d50bd244b2006c0cb076a189418c802d001a0c5c24980328057124c18b846d05f20d840154043801206fa008c46d0021010623691d30023254c3128010807f00e406e80090077001c07b807a8073002443a4033829e00cc0c3403792a6181423691d3012d00a607e80091a8d00860148613004204ba01ad1d302c500ce1938198805f00240a94027804e023c07e802700422282013c08f004e002445740278012351c010c009003a184c014825f00660934006818f0ea22f3c0b08191045d006e004801d00621a4200cc009003a21ac007c2bb00310036004801d062e05ea005c28716e5002600580790036003c00d80090042024c01380390dce1ec47f34009803600e4004806d003600e401385df004e006c01081ef04a20a04004800d0b4e0db425b85070a6a00bc0ca8833090a04844fd8564804f009c00d800b014602a2017c02122921dd43e6402780360542010c00b013e001c00d800d01da002c04f80070036008400480390dce3f9c025900e8043002c04f80070036003401c818101261b9c0518ff2802f1764028400b811e006c005800f80fe00e2005c01b0072002c08f801b02b2002c230820906d2006c0108039001e1b9c3e180171bd6402412185ee802f008400d803900161b9c230820906d209fc038848f002e3abc37986f500b5005e3d588832292066a005c0270062189c09380270062189c00d803905fa07ac0058507002e0824067802e804f006c0ac801b001200840db8fe08043006c01c85df003600e400d800d0096017a00dc209001e008402b82bd0f8e024400d83270c6615d40aa832300120f6c8cc802703a20b3c18a803b0396094c90d80050efa0462013c00f0cd20f6c31991990042015c00480270c3e10fa013c00f07b618cc8cc802100ae1f1c11c806b012215d4004862911260964328875904de12a417e802707321614872814b0e5633c441980e11f81009e87281b2804300840138758805705ec0af802d0641009e010801b001e18cc15a87f501be19a44274021801e006c1898009232a0bcc33487348037003c3a782f70532015c18791d300331d3c02b86330eae2eb404b400f801e006417d82f7004218bc00d402180420454004888b004e008408a8093005612cc00c82fb06a20492015c021022a0dcc01c4027816e009c0c0802a804f006417d8351004214c425b828b007d006601081110032003c3108511000e009c01a82ff007200840c080930dce0272013c019004e001c00780930c421444004802b0b32122c01b8263072200a413d8b4b121a00cc087819d027e04ea01bc02b0042002424580c700963792015c0210012402c0258fe2804f169c0158019001e18842888063064a041c0138615065200342818b8b072e05fc2e28b5c8057003c12e91e700c60ca43804027801e1884004800d0cba0324262839108b1006600780190646009c07980568033002417980190646003c013805705ea024419380890c5e0024006861f079a010200cc8730646003c013805705ea18bc004803704b20062010c043001e00ac31780208087003c015862f00120c8c013805705ea011c12c8043006d011e007802b0646009c02b82f501220c9c044862f00120034023861f008300dc13380f1041205546268041010e0622023c00f00560c8c013805705ea18bc00c80438c2204b2020d18301ad0066083800f0012195c0068018806f1b8409e4027801e00240068837049e041c050860901620062010c2fb05ee006e03b830f10d100662628458801f0034007808f004e006401b80310c4e049c1898303001e0034010803f009e0aac8e98757016209ec0978275003645fa010c019004200da00cc00d001e23e4020808f00860064047800f02d5010e0238043047200dc0078009001a024412a818100921fe443e87ad091e1f5a024c27704ea0d4414e80950c2a08ca023c009001a003c0bb40438012) (q (ReplayFast.packedGroup 2 0x2400e80210012000400e82fb002e0d4412280b104f628a40ea833c8003002400e83d5000a00c4487803d02de006c313832700420cac008800b001a00bc0138001001200740188011048a00dc00a80c30c2a01ca000c00909ee042c00088f3040609143c5875f1dcd0036004800d00390016004801d000a) (ReplayFast.packedGroup 1 0x4780290002002400e400183de00240018001000a023c07440058002001c0098009007600060028009003a0c5c0048001003a446c0078804800b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40229 : (runProg 6 (evenMask 217) (s40229,get4 s40229 0) p40229).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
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
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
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
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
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
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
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
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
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
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [15, 63] 1 0 (by decide))
  have Z5919 := (m.poolC false [34] [15, 63] 1 0 (by decide))
  have Z5923 := (m.poolC false [36] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 12] [63] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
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
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6341 := (m.poolC false [12, 58] [15] 0 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6343 := (m.poolC false [12, 58] [63] 0 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  intro h3 h5 h6 h9 h21 h50 h57 h70 h73 h89 h104 h122 h123 h125 h127
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u85 := (R u21 Z1042 21)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u57 (R u49 Z2496 49) 57)
  have u53 := (R u57 (R u49 Z2499 49) 57)
  have u33 := (R u57 (R u49 Z2502 49) 57)
  have u17 := (R u57 (R u49 Z2503 49) 57)
  have u121 := (R u57 Z2893 57)
  have u61 := (R u125 Z3105 125)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s40229 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),Z3524,(R Z7615 u122 122),(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33)⟩,⟨Z924,(R Z5177 u127 127),Z924,Z924⟩,⟨Z1763,Z5992,Z1763,Z1763⟩,⟨(R u112 Z2476 112),(R Z6853 u122 122),(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨Z192,Z3816,(R (R Z7815 u122 122) u123 123),Z192⟩,⟨(R u21 Z1102 21),Z5377,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨Z1922,Z6238,Z1922,Z1922⟩,⟨Z2764,(R Z7168 u123 123),Z2764,Z2764⟩⟩,⟨⟨(R Z481 u9 9),Z4779,(R Z481 u9 9),(R Z481 u9 9)⟩,⟨Z1322,Z5561,Z1322,Z1322⟩,⟨(R (R Z2133 u73 73) u121 121),Z6424,(R (R Z2133 u73 73) u121 121),(R (R Z2133 u73 73) u121 121)⟩,⟨(R u57 Z3000 57),Z7325,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z646,Z4937,Z646,Z646⟩,⟨(R u96 Z1560 96),Z5794,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2286 112),(R Z6662 u122 122),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3341,Z7479,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3632,(R Z7738 u122 122),(R u1 Z43 1)⟩,⟨Z968,Z5225,Z968,Z968⟩,⟨Z1812,(R Z6024 u123 123),Z1812,Z1812⟩,⟨(R u113 Z2552 113),(R Z6879 u123 123),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u6 (R Z269 u5 5) 6),Z3859,(R Z7843 u122 122),(R u6 (R Z269 u5 5) 6)⟩,⟨(R u21 Z1159 21),Z5409,(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨(R (R Z1972 u70 70) u104 104),(R Z6288 u123 123),(R (R Z1972 u70 70) u104 104),(R (R Z1972 u70 70) u104 104)⟩,⟨Z2787,(R Z7213 u123 123),Z2787,Z2787⟩⟩,⟨⟨Z511,Z4817,Z511,Z511⟩,⟨Z1380,(R Z5597 u127 127),Z1380,Z1380⟩,⟨Z2169,Z6544,Z2169,Z2169⟩,⟨Z3075,Z7377,Z3075,Z3075⟩⟩,⟨⟨(R u6 Z679 6),(R Z5001 u127 127),(R u6 Z679 6),(R u6 Z679 6)⟩,⟨(R u96 Z1604 96),Z5833,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u125 Z2333 125),(R Z6745 u122 122),(R u125 Z2333 125),(R u125 Z2333 125)⟩,⟨Z3412,Z7524,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3661,(R Z7763 u122 122),(R u65 Z128 65)⟩,⟨Z1002,Z5277,Z1002,Z1002⟩,⟨Z1843,Z6140,Z1843,Z1843⟩,⟨Z2648,Z7085,Z2648,Z2648⟩⟩,⟨⟨Z334,Z4392,Z334,Z334⟩,⟨(R Z1195 u85 85),Z5464,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z1998,(R Z6338 u122 122),Z1998,Z1998⟩,⟨Z2836,(R Z7262 u122 122),Z2836,Z2836⟩⟩,⟨⟨Z556,Z4868,Z556,Z556⟩,⟨(R u96 Z1444 96),(R Z5671 u127 127),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2209,Z6582,Z2209,Z2209⟩,⟨(R Z3181 u61 61),Z7404,(R Z3181 u61 61),(R Z3181 u61 61)⟩⟩,⟨⟨Z742,(R Z5055 u127 127),Z742,Z742⟩,⟨(R u96 Z1649 96),(R Z5862 u127 127),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2377 112),Z6772,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3445,(R Z7544 u123 123),Z3445,Z3445⟩⟩⟩,⟨⟨⟨Z173,Z3741,(R Z7789 u123 123),Z173⟩,⟨Z1030,Z5332,Z1030,Z1030⟩,⟨Z1871,Z6178,Z1871,Z1871⟩,⟨Z2680,(R Z7135 u123 123),Z2680,Z2680⟩⟩,⟨⟨(R u6 Z356 6),Z4745,(R u6 Z356 6),(R u6 Z356 6)⟩,⟨(R u96 Z1232 96),(R Z5508 u127 127),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R Z2028 u104 104),Z6378,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R Z2890 u104 104),(R (R Z7290 u122 122) u123 123),(R Z2890 u104 104),(R Z2890 u104 104)⟩⟩,⟨⟨Z594,Z4912,Z594,Z594⟩,⟨(R u125 (R u89 Z1511 89) 125),Z5758,(R u125 (R u89 Z1511 89) 125),(R u125 (R u89 Z1511 89) 125)⟩,⟨(R u48 Z2243 48),(R Z6618 u122 122),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3318,Z7454,Z3318,Z3318⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5098,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R Z1733 u33 33) u50 50),Z5930,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2429 112),Z6811,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3496,Z7592,Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3566,(R Z7621 u123 123),(R u65 Z24 65)⟩,⟨(R Z930 u81 81),Z5193,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R (R Z1787 u3 3) u33 33),Z6000,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u112 Z2482 112),Z6859,(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨(R u65 Z238 65),Z3823,(R Z7821 u123 123),(R u65 Z238 65)⟩,⟨(R u6 Z1114 6),(R Z5381 u127 127),(R u6 Z1114 6),(R u6 Z1114 6)⟩,⟨Z1930,Z6258,Z1930,Z1930⟩,⟨Z2774,Z7181,Z2774,Z2774⟩⟩,⟨⟨Z497,Z4789,Z497,Z497⟩,⟨(R Z1329 u25 25),(R Z5565 u127 127),(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨Z2144,Z6432,Z2144,Z2144⟩,⟨Z3006,Z7354,Z3006,Z3006⟩⟩,⟨⟨Z653,Z4946,Z653,Z653⟩,⟨(R u32 Z1574 32),Z5804,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2308,Z6676,Z2308,Z2308⟩,⟨Z3359,(R Z7484 u123 123),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3641,(R Z7745 u122 122),(R u65 Z64 65)⟩,⟨Z972,Z5231,Z972,Z972⟩,⟨Z1817,Z6108,Z1817,Z1817⟩,⟨(R Z2574 u122 122),(R Z7050 u122 122),(R Z2574 u122 122),(R Z2574 u122 122)⟩⟩,⟨⟨Z308,Z3863,Z308,Z308⟩,⟨(R u21 Z1163 21),(R Z5416 u127 127),(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨Z1977,Z6312,Z1977,Z1977⟩,⟨Z2807,Z7221,Z2807,Z2807⟩⟩,⟨⟨Z522,Z4821,Z522,Z522⟩,⟨(R u89 Z1398 89),(R Z5631 u127 127),(R u89 Z1398 89),(R u89 Z1398 89)⟩,⟨(R Z2183 u122 122),Z6552,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R (R Z3100 u122 122) u123 123),(R Z7381 u123 123),(R (R Z3100 u122 122) u123 123),(R (R Z3100 u122 122) u123 123)⟩⟩,⟨⟨Z704,Z5016,Z704,Z704⟩,⟨(R u32 Z1628 32),Z5840,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2339,Z6751,Z2339,Z2339⟩,⟨Z3418,(R Z7529 u123 123),Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z152,Z3668,Z7772,Z152⟩,⟨Z1016,Z5287,Z1016,Z1016⟩,⟨Z1848,Z6148,Z1848,Z1848⟩,⟨(R (R Z2652 u50 50) u51 51),Z7090,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨Z342,Z4652,Z342,Z342⟩,⟨Z1199,Z5477,Z1199,Z1199⟩,⟨Z2016,(R Z6343 u123 123),Z2016,Z2016⟩,⟨Z2840,(R Z7270 u123 123),Z2840,Z2840⟩⟩,⟨⟨(R Z560 u73 73),Z4878,(R Z560 u73 73),(R Z560 u73 73)⟩,⟨(R u96 Z1451 96),(R Z5692 u127 127),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2219,(R Z6590 u122 122),Z2219,Z2219⟩,⟨(R u125 Z3193 125),(R Z7409 u123 123),(R u125 Z3193 125),(R u125 Z3193 125)⟩⟩,⟨⟨Z748,Z5064,Z748,Z748⟩,⟨(R u96 Z1653 96),(R Z5867 u127 127),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2387 112),Z6783,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3452,(R Z7549 u122 122),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z177,Z3760,Z7797,Z177⟩,⟨Z1037,Z5338,Z1037,Z1037⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z6198,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u125 (R u113 Z2718 113) 125),(R Z7150 u123 123),(R u125 (R u113 Z2718 113) 125),(R u125 (R u113 Z2718 113) 125)⟩⟩,⟨⟨Z385,Z4760,Z385,Z385⟩,⟨(R u96 Z1241 96),Z5528,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2041 48),Z6388,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u57 (R u49 Z2901 49) 57),Z7301,(R u57 (R u49 Z2901 49) 57),(R u57 (R u49 Z2901 49) 57)⟩⟩,⟨⟨Z613,Z4917,Z613,Z613⟩,⟨(R u32 Z1530 32),Z5764,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2255 48),Z6630,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3322,(R Z7458 u122 122),Z3322,Z3322⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5109,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1749,Z5958,Z1749,Z1749⟩,⟨(R u112 Z2436 112),(R Z6815 u122 122),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3503,Z7597,Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3613,(R Z7627 u122 122),Z35⟩,⟨(R Z934 u81 81),Z5200,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1796,Z6008,Z1796,Z1796⟩,⟨(R u113 Z2507 113),Z6864,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u6 Z261 6),Z3827,(R Z7827 u122 122),(R u6 Z261 6)⟩,⟨(R (R Z1142 u70 70) u85 85),Z5391,(R (R Z1142 u70 70) u85 85),(R (R Z1142 u70 70) u85 85)⟩,⟨(R u6 Z1937 6),Z6268,(R u6 Z1937 6),(R u6 Z1937 6)⟩,⟨Z2779,(R Z7199 u122 122),Z2779,Z2779⟩⟩,⟨⟨Z501,Z4799,Z501,Z501⟩,⟨(R u89 Z1336 89),Z5577,(R u89 Z1336 89),(R u89 Z1336 89)⟩,⟨Z2154,(R Z6440 u122 122),Z2154,Z2154⟩,⟨(R u57 Z3015 57),(R Z7360 u123 123),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z664,Z4962,Z664,Z664⟩,⟨(R u32 Z1579 32),(R Z5813 u127 127),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2317,(R Z6692 u122 122),Z2317,Z2317⟩,⟨Z3380,Z7493,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3649,Z7750,(R u65 Z71 65)⟩,⟨(R Z984 u81 81),Z5248,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1821,Z6116,Z1821,Z1821⟩,⟨(R u113 Z2613 113),Z7062,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R (R Z322 u3 3) u5 5),Z3874,(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨Z1173,Z5424,Z1173,Z1173⟩,⟨Z1988,Z6320,Z1988,Z1988⟩,⟨Z2817,Z7248,Z2817,Z2817⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4843,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1419 32),Z5647,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R Z2187 u122 122),(R Z6562 u123 123),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u125 Z3151 125),(R Z7389 u122 122),(R u125 Z3151 125),(R u125 Z3151 125)⟩⟩,⟨⟨(R Z721 u70 70),Z5029,(R Z721 u70 70),(R Z721 u70 70)⟩,⟨(R u32 Z1636 32),Z5848,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2349 48),Z6758,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3430,Z7535,Z3430,Z3430⟩⟩⟩,⟨⟨⟨Z159,Z3703,Z7778,Z159⟩,⟨Z1021,Z5307,Z1021,Z1021⟩,⟨Z1858,Z6156,Z1858,Z1858⟩,⟨Z2667,Z7099,Z2667,Z2667⟩⟩,⟨⟨Z347,(R Z4732 u127 127),Z347,Z347⟩,⟨(R u32 Z1209 32),Z5484,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2020,Z6362,Z2020,Z2020⟩,⟨Z2861,(R Z7275 u122 122),Z2861,Z2861⟩⟩,⟨⟨Z565,(R Z4900 u127 127),Z565,Z565⟩,⟨Z1466,(R Z5697 u127 127),Z1466,Z1466⟩,⟨Z2230,Z6602,Z2230,Z2230⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7420 u122 122),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z768,Z5073,Z768,Z768⟩,⟨(R u96 Z1657 96),(R Z5871 u127 127),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2403 48),(R Z6791 u123 123),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3460,(R Z7558 u122 122),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z184,Z3764,(R Z7801 u123 123),Z184⟩,⟨(R u21 (R (R Z1063 u5 5) u17 17) 21),Z5353,(R u21 (R (R Z1063 u5 5) u17 17) 21),(R u21 (R (R Z1063 u5 5) u17 17) 21)⟩,⟨Z1901,Z6212,Z1901,Z1901⟩,⟨Z2748,(R Z7155 u122 122),Z2748,Z2748⟩⟩,⟨⟨(R (R Z405 u70 70) u104 104),(R Z4767 u127 127),(R (R Z405 u70 70) u104 104),(R (R Z405 u70 70) u104 104)⟩,⟨(R u96 Z1247 96),Z5547,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2048 48),(R Z6396 u123 123),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u57 Z2950 57),Z7312,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z618,Z4922,Z618,Z618⟩,⟨(R u96 Z1546 96),Z5775,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2269 112),Z6640,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3326,Z7468,Z3326,Z3326⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5142,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1753,Z5966,Z1753,Z1753⟩,⟨(R u48 Z2461 48),Z6841,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3510,(R Z7602 u122 122),Z3510,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3617,Z7734,(R u1 Z39 1)⟩,⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5213,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1801,Z6016,Z1801,Z1801⟩,⟨(R u113 Z2516 113),Z6869,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u6 Z265 6),Z3831,(R Z7835 u123 123),(R u6 Z265 6)⟩,⟨(R (R Z1146 u70 70) u85 85),Z5399,(R (R Z1146 u70 70) u85 85),(R (R Z1146 u70 70) u85 85)⟩,⟨Z1956,Z6280,Z1956,Z1956⟩,⟨Z2783,Z7206,Z2783,Z2783⟩⟩,⟨⟨(R Z507 u73 73),Z4807,(R Z507 u73 73),(R Z507 u73 73)⟩,⟨Z1347,(R Z5583 u127 127),Z1347,Z1347⟩,⟨Z2162,Z6536,Z2162,Z2162⟩,⟨Z3056,Z7372,Z3056,Z3056⟩⟩,⟨⟨(R Z669 u73 73),Z4992,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u96 Z1599 96),Z5824,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2328,(R (R Z6704 u122 122) u123 123),Z2328,Z2328⟩,⟨Z3393,(R Z7498 u122 122),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3654,(R Z7756 u122 122),(R u65 Z118 65)⟩,⟨Z989,(R Z5257 u127 127),Z989,Z989⟩,⟨Z1828,Z6132,Z1828,Z1828⟩,⟨Z2628,Z7076,Z2628,Z2628⟩⟩,⟨⟨Z329,Z3878,Z329,Z329⟩,⟨Z1191,(R Z5430 u127 127),Z1191,Z1191⟩,⟨Z1993,Z6328,Z1993,Z1993⟩,⟨Z2829,(R Z7254 u122 122),Z2829,Z2829⟩⟩,⟨⟨Z545,Z4860,Z545,Z545⟩,⟨(R u32 Z1426 32),(R Z5652 u127 127),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2203,Z6574,Z2203,Z2203⟩,⟨(R (R u125 Z3155 125) u127 127),(R (R Z7395 u122 122) u123 123),(R (R u125 Z3155 125) u127 127),(R (R u125 Z3155 125) u127 127)⟩⟩,⟨⟨Z736,Z5043,Z736,Z736⟩,⟨(R u96 Z1645 96),Z5857,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2361 48),(R Z6762 u123 123),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3436,Z7540,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R Z163 u3 3),Z3712,(R Z7784 u122 122),(R Z163 u3 3)⟩,⟨Z1025,Z5318,Z1025,Z1025⟩,⟨(R Z1866 u104 104),(R Z6164 u123 123),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2676,Z7130,Z2676,Z2676⟩⟩,⟨⟨Z351,Z4737,Z351,Z351⟩,⟨(R u32 Z1218 32),Z5490,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R Z2024 u104 104),Z6370,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2867,(R Z7284 u122 122),Z2867,Z2867⟩⟩,⟨⟨Z588,Z4905,Z588,Z588⟩,⟨(R u89 Z1498 89),(R Z5707 u127 127),(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨(R Z2238 u123 123),Z6610,(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7447,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z774,Z5092,Z774,Z774⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5895,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2408 48),(R Z6803 u122 122),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3489,(R (R Z7564 u122 122) u123 123),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z188,Z3799,(R Z7809 u122 122),Z188⟩,⟨(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),(R Z5362 u127 127),(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53)⟩,⟨Z1912,(R Z6224 u122 122),Z1912,Z1912⟩,⟨(R (R Z2756 u50 50) u53 53),(R Z7161 u123 123),(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩⟩,⟨⟨Z472,Z4774,Z472,Z472⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),Z5555,(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,⟨(R u57 Z2095 57),Z6416,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2958,(R Z7318 u123 123),Z2958,Z2958⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z4930,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u96 Z1556 96),(R Z5785 u127 127),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2279 112),(R Z6648 u123 123),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3333,(R Z7472 u123 123),Z3333,Z3333⟩⟩,⟨⟨Z920,Z5157,Z920,Z920⟩,⟨Z1759,Z5974,Z1759,Z1759⟩,⟨(R u48 Z2471 48),(R Z6846 u123 123),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3517,(R Z7609 u122 122),Z3517,Z3517⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3525,(R Z7616 u123 123),(R u65 Z19 65)⟩,⟨Z925,(R Z5189 u127 127),Z925,Z925⟩,⟨Z1765,Z5994,Z1765,Z1765⟩,⟨(R u112 Z2477 112),(R Z6854 u123 123),(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨Z193,Z3817,Z7818,Z193⟩,⟨(R u21 (R u6 Z1103 6) 21),Z5378,(R u21 (R u6 Z1103 6) 21),(R u21 (R u6 Z1103 6) 21)⟩,⟨Z1923,Z6240,Z1923,Z1923⟩,⟨Z2770,(R (R Z7170 u122 122) u123 123),Z2770,Z2770⟩⟩,⟨⟨(R Z483 u9 9),(R Z4783 u127 127),(R Z483 u9 9),(R Z483 u9 9)⟩,⟨Z1325,Z5562,Z1325,Z1325⟩,⟨(R (R Z2134 u73 73) u121 121),Z6426,(R (R Z2134 u73 73) u121 121),(R (R Z2134 u73 73) u121 121)⟩,⟨(R u57 Z3002 57),(R Z7329 u122 122),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z647,Z4939,Z647,Z647⟩,⟨(R u96 Z1561 96),Z5798,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2292,(R Z6664 u122 122),Z2292,Z2292⟩,⟨Z3351,(R Z7480 u122 122),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3633,(R Z7739 u123 123),(R u1 Z44 1)⟩,⟨Z969,Z5227,Z969,Z969⟩,⟨Z1813,Z6102,Z1813,Z1813⟩,⟨(R u113 Z2554 113),(R (R Z6881 u122 122) u123 123),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u6 (R Z270 u5 5) 6),Z3860,(R Z7844 u123 123),(R u6 (R Z270 u5 5) 6)⟩,⟨(R u21 Z1160 21),Z5412,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R (R Z1973 u70 70) u104 104),Z6294,(R (R Z1973 u70 70) u104 104),(R (R Z1973 u70 70) u104 104)⟩,⟨Z2795,Z7217,Z2795,Z2795⟩⟩,⟨⟨Z512,Z4818,Z512,Z512⟩,⟨(R u89 Z1388 89),Z5608,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨Z2171,Z6546,Z2171,Z2171⟩,⟨Z3077,Z7378,Z3077,Z3077⟩⟩,⟨⟨(R u6 Z680 6),Z5012,(R u6 Z680 6),(R u6 Z680 6)⟩,⟨(R u96 Z1606 96),(R Z5834 u127 127),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u125 Z2335 125),(R Z6746 u123 123),(R u125 Z2335 125),(R u125 Z2335 125)⟩,⟨Z3413,Z7526,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3663,(R Z7764 u123 123),(R u65 Z129 65)⟩,⟨Z1005,Z5279,Z1005,Z1005⟩,⟨Z1844,Z6142,Z1844,Z1844⟩,⟨(R (R Z2649 u50 50) u51 51),Z7086,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩⟩,⟨⟨Z335,(R Z4512 u127 127),Z335,Z335⟩,⟨(R Z1196 u85 85),Z5469,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z1999,(R Z6340 u122 122),Z1999,Z1999⟩,⟨(R Z2837 u127 127),(R Z7263 u123 123),(R Z2837 u127 127),(R Z2837 u127 127)⟩⟩,⟨⟨Z557,Z4870,Z557,Z557⟩,⟨(R u96 Z1445 96),(R Z5679 u127 127),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2211,Z6584,Z2211,Z2211⟩,⟨(R Z3182 u61 61),Z7406,(R Z3182 u61 61),(R Z3182 u61 61)⟩⟩,⟨⟨Z745,(R Z5056 u127 127),Z745,Z745⟩,⟨(R u96 Z1650 96),Z5863,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2378 112),Z6774,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3446,Z7546,Z3446,Z3446⟩⟩⟩,⟨⟨⟨Z174,Z3756,(R Z7791 u122 122),Z174⟩,⟨Z1031,Z5334,Z1031,Z1031⟩,⟨Z1873,Z6182,Z1873,Z1873⟩,⟨(R u113 Z2708 113),(R Z7142 u122 122),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u6 Z357 6),Z4751,(R u6 Z357 6),(R u6 Z357 6)⟩,⟨(R u96 Z1235 96),(R Z5520 u127 127),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2035 48),Z6380,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R Z2891 u104 104),Z7293,(R Z2891 u104 104),(R Z2891 u104 104)⟩⟩,⟨⟨Z600,Z4914,Z600,Z600⟩,⟨(R u32 Z1521 32),Z5759,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2248 48),(R Z6620 u122 122),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3319,Z7455,Z3319,Z3319⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z5101 u127 127),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R Z1735 u33 33) u50 50),Z5934,(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R u112 Z2431 112),Z6812,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3498,Z7593,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3589,Z7623,(R u65 Z27 65)⟩,⟨(R Z931 u81 81),Z5194,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z6002,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2483 112),(R Z6860 u122 122),(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨(R (R Z244 u70 70) u85 85),Z3824,Z7823,(R (R Z244 u70 70) u85 85)⟩,⟨(R u6 Z1115 6),Z5386,(R u6 Z1115 6),(R u6 Z1115 6)⟩,⟨(R u6 Z1931 6),Z6260,(R u6 Z1931 6),(R u6 Z1931 6)⟩,⟨Z2775,(R Z7185 u122 122),Z2775,Z2775⟩⟩,⟨⟨Z498,Z4791,Z498,Z498⟩,⟨(R Z1330 u25 25),Z5573,(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨Z2145,Z6434,Z2145,Z2145⟩,⟨Z3009,Z7355,Z3009,Z3009⟩⟩,⟨⟨Z654,Z4952,Z654,Z654⟩,⟨(R u32 Z1575 32),Z5805,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2310,(R Z6680 u122 122),Z2310,Z2310⟩,⟨Z3372,(R (R Z7486 u122 122) u123 123),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3642,(R Z7746 u123 123),(R u65 Z65 65)⟩,⟨Z979,Z5232,Z979,Z979⟩,⟨Z1818,Z6110,Z1818,Z1818⟩,⟨(R u113 Z2602 113),(R Z7051 u123 123),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z309,Z3866,Z309,Z309⟩,⟨(R u21 Z1164 21),(R Z5417 u127 127),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z1978,Z6314,Z1978,Z1978⟩,⟨(R (R Z2808 u51 51) u53 53),Z7223,(R (R Z2808 u51 51) u53 53),(R (R Z2808 u51 51) u53 53)⟩⟩,⟨⟨Z531,Z4822,Z531,Z531⟩,⟨(R u89 Z1400 89),Z5635,(R u89 Z1400 89),(R u89 Z1400 89)⟩,⟨Z2184,Z6556,Z2184,Z2184⟩,⟨(R (R Z3101 u122 122) u123 123),Z7383,(R (R Z3101 u122 122) u123 123),(R (R Z3101 u122 122) u123 123)⟩⟩,⟨⟨Z716,(R Z5020 u127 127),Z716,Z716⟩,⟨(R u32 Z1629 32),(R Z5842 u127 127),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u125 Z2340 125),Z6754,(R u125 Z2340 125),(R u125 Z2340 125)⟩,⟨Z3420,Z7532,Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z154,Z3670,(R Z7773 u122 122),Z154⟩,⟨Z1017,(R Z5297 u127 127),Z1017,Z1017⟩,⟨Z1852,Z6150,Z1852,Z1852⟩,⟨Z2661,(R Z7092 u122 122),Z2661,Z2661⟩⟩,⟨⟨Z344,(R Z4692 u127 127),Z344,Z344⟩,⟨(R Z1200 u85 85),Z5478,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2017,(R Z6344 u123 123),Z2017,Z2017⟩,⟨Z2841,Z7272,Z2841,Z2841⟩⟩,⟨⟨(R Z561 u73 73),(R Z4882 u127 127),(R Z561 u73 73),(R Z561 u73 73)⟩,⟨(R u96 Z1452 96),Z5694,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2224,(R Z6592 u122 122),Z2224,Z2224⟩,⟨(R Z3210 u122 122),Z7413,(R Z3210 u122 122),(R Z3210 u122 122)⟩⟩,⟨⟨Z749,Z5065,Z749,Z749⟩,⟨(R u96 Z1654 96),(R Z5868 u127 127),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2388 112),Z6786,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3454,(R Z7550 u123 123),Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z179,Z3761,Z7798,Z179⟩,⟨Z1040,(R Z5339 u127 127),Z1040,Z1040⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z6202,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2719 113),Z7152,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R Z401 u70 70) u104 104),Z4761,(R (R Z401 u70 70) u104 104),(R (R Z401 u70 70) u104 104)⟩,⟨(R u96 Z1242 96),Z5529,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2044 48),(R Z6390 u122 122),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u57 (R u49 Z2907 49) 57),Z7302,(R u57 (R u49 Z2907 49) 57),(R u57 (R u49 Z2907 49) 57)⟩⟩,⟨⟨Z614,Z4918,Z614,Z614⟩,⟨(R u32 Z1532 32),Z5765,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2259 48),Z6632,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3323,(R Z7459 u123 123),Z3323,Z3323⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5111,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1750,Z5960,Z1750,Z1750⟩,⟨(R Z2453 u127 127),(R Z6816 u123 123),(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3505,Z7598,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3614,(R Z7628 u123 123),(R u6 (R u1 Z36 1) 6)⟩,⟨Z936,Z5202,Z936,Z936⟩,⟨Z1797,Z6010,Z1797,Z1797⟩,⟨(R u113 Z2509 113),Z6865,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u6 Z262 6),Z3828,(R Z7828 u123 123),(R u6 Z262 6)⟩,⟨(R Z1143 u85 85),Z5393,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u6 Z1942 6),Z6272,(R u6 Z1942 6),(R u6 Z1942 6)⟩,⟨Z2780,(R Z7200 u123 123),Z2780,Z2780⟩⟩,⟨⟨Z503,Z4803,Z503,Z503⟩,⟨(R u89 Z1338 89),(R Z5580 u127 127),(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨Z2156,(R Z6442 u123 123),Z2156,Z2156⟩,⟨Z3018,Z7365,Z3018,Z3018⟩⟩,⟨⟨(R Z665 u73 73),Z4971,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u32 Z1580 32),Z5814,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R Z2318 u61 61),(R Z6694 u123 123),(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3384,Z7494,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3651,(R Z7751 u122 122),(R u65 Z115 65)⟩,⟨(R Z985 u81 81),Z5252,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1822,Z6118,Z1822,Z1822⟩,⟨(R u113 Z2614 113),(R Z7065 u122 122),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z3875,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨Z1180,Z5425,Z1180,Z1180⟩,⟨Z1989,Z6322,Z1989,Z1989⟩,⟨Z2819,Z7250,Z2819,Z2819⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),(R Z4848 u127 127),(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1420 32),Z5648,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R Z2188 u122 122),(R Z6564 u123 123),(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R (R u125 (R Z3152 u121 121) 125) u127 127),(R Z7390 u123 123),(R (R u125 (R Z3152 u121 121) 125) u127 127),(R (R u125 (R Z3152 u121 121) 125) u127 127)⟩⟩,⟨⟨(R Z723 u70 70),Z5030,(R Z723 u70 70),(R Z723 u70 70)⟩,⟨(R u32 Z1642 32),(R Z5849 u127 127),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2351 48),Z6759,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3432,(R Z7536 u122 122),Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z160,Z3706,(R Z7779 u122 122),Z160⟩,⟨Z1022,(R Z5309 u127 127),Z1022,Z1022⟩,⟨Z1859,(R Z6158 u122 122),Z1859,Z1859⟩,⟨Z2670,Z7102,Z2670,Z2670⟩⟩,⟨⟨Z348,Z4733,Z348,Z348⟩,⟨(R u32 Z1210 32),Z5485,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2021,Z6364,Z2021,Z2021⟩,⟨Z2864,(R Z7276 u123 123),Z2864,Z2864⟩⟩,⟨⟨Z567,(R Z4902 u127 127),Z567,Z567⟩,⟨(R u21 Z1474 21),Z5702,(R u21 Z1474 21),(R u21 Z1474 21)⟩,⟨Z2233,Z6604,Z2233,Z2233⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7421 u123 123),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z771,Z5075,Z771,Z771⟩,⟨(R u96 Z1658 96),(R Z5872 u127 127),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2404 48),Z6796,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3462,(R Z7559 u123 123),Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z185,Z3793,Z7803,Z185⟩,⟨(R (R u21 (R Z1064 u17 17) 21) u53 53),Z5357,(R (R u21 (R Z1064 u17 17) 21) u53 53),(R (R u21 (R Z1064 u17 17) 21) u53 53)⟩,⟨Z1905,Z6214,Z1905,Z1905⟩,⟨Z2749,(R Z7156 u123 123),Z2749,Z2749⟩⟩,⟨⟨Z459,Z4768,Z459,Z459⟩,⟨(R u89 Z1281 89),Z5548,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R u48 Z2050 48),Z6410,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u57 Z2952 57),Z7313,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z621,Z4923,Z621,Z621⟩,⟨(R u96 Z1547 96),Z5776,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2273 112),(R Z6642 u122 122),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3327,Z7469,Z3327,Z3327⟩⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z5148,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨Z1754,Z5968,Z1754,Z1754⟩,⟨(R u48 Z2462 48),Z6843,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3512,(R Z7603 u123 123),Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3618,Z7735,(R u6 (R u1 Z40 1) 6)⟩,⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5216,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1808,(R Z6018 u122 122),Z1808,Z1808⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u121 121),(R Z6871 u122 122),(R (R u113 (R Z2521 u81 81) 113) u121 121),(R (R u113 (R Z2521 u81 81) 113) u121 121)⟩⟩,⟨⟨(R u6 Z266 6),Z3832,(R Z7837 u122 122),(R u6 Z266 6)⟩,⟨(R Z1147 u70 70),Z5404,(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨Z1958,(R Z6282 u122 122),Z1958,Z1958⟩,⟨Z2784,Z7207,Z2784,Z2784⟩⟩,⟨⟨(R Z508 u73 73),Z4809,(R Z508 u73 73),(R Z508 u73 73)⟩,⟨Z1350,Z5584,Z1350,Z1350⟩,⟨Z2164,Z6538,Z2164,Z2164⟩,⟨Z3066,Z7373,Z3066,Z3066⟩⟩,⟨⟨(R Z670 u73 73),Z4996,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u96 Z1600 96),Z5825,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u125 Z2329 125),Z6731,(R u125 Z2329 125),(R u125 Z2329 125)⟩,⟨Z3394,(R Z7499 u123 123),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3656,(R Z7757 u123 123),(R u65 Z125 65)⟩,⟨Z992,Z5269,Z992,Z992⟩,⟨Z1832,Z6134,Z1832,Z1832⟩,⟨Z2645,(R Z7079 u122 122),Z2645,Z2645⟩⟩,⟨⟨Z330,Z3880,Z330,Z330⟩,⟨Z1192,Z5448,Z1192,Z1192⟩,⟨Z1994,Z6330,Z1994,Z1994⟩,⟨Z2832,(R Z7255 u123 123),Z2832,Z2832⟩⟩,⟨⟨Z546,Z4863,Z546,Z546⟩,⟨(R u32 Z1431 32),Z5666,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2204,Z6576,Z2204,Z2204⟩,⟨(R u125 (R Z3156 u121 121) 125),Z7398,(R u125 (R Z3156 u121 121) 125),(R u125 (R Z3156 u121 121) 125)⟩⟩,⟨⟨Z737,(R Z5046 u127 127),Z737,Z737⟩,⟨(R u96 Z1646 96),(R Z5859 u127 127),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2364 48),Z6764,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3437,Z7541,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3716,(R Z7785 u123 123),(R Z164 u3 3)⟩,⟨Z1027,Z5322,Z1027,Z1027⟩,⟨(R Z1867 u104 104),Z6170,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2677,Z7131,Z2677,Z2677⟩⟩,⟨⟨Z352,Z4742,Z352,Z352⟩,⟨(R u32 Z1219 32),Z5503,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R Z2025 u104 104),Z6372,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2870,(R Z7285 u123 123),Z2870,Z2870⟩⟩,⟨⟨Z590,Z4906,Z590,Z590⟩,⟨(R u125 (R u89 Z1499 89) 125),(R Z5749 u127 127),(R u125 (R u89 Z1499 89) 125),(R u125 (R u89 Z1499 89) 125)⟩,⟨(R Z2239 u123 123),Z6612,(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7449,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z775,Z5093,Z775,Z775⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5915,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2410 48),(R Z6804 u123 123),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3491,Z7588,Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z189,Z3800,(R Z7810 u123 123),Z189⟩,⟨Z1095,Z5373,Z1095,Z1095⟩,⟨Z1918,(R Z6226 u123 123),Z1918,Z1918⟩,⟨(R (R Z2757 u50 50) u53 53),(R Z7164 u122 122),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨Z475,Z4775,Z475,Z475⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),Z5557,(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,⟨(R (R Z2105 u9 9) u33 33),Z6418,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z2959,Z7322,Z2959,Z2959⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z4931,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R u96 Z1557 96),(R Z5787 u127 127),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2280 112),Z6656,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3335,Z7474,Z3335,Z3335⟩⟩,⟨⟨Z921,(R Z5164 u127 127),Z921,Z921⟩,⟨Z1760,Z5978,Z1760,Z1760⟩,⟨(R u112 Z2472 112),Z6848,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3519,(R Z7610 u123 123),Z3519,Z3519⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3540,Z7618,(R u65 Z20 65)⟩,⟨Z926,(R Z5191 u127 127),Z926,Z926⟩,⟨Z1770,Z5996,Z1770,Z1770⟩,⟨(R u112 Z2479 112),Z6856,(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨(R u65 Z231 65),Z3820,Z7819,(R u65 Z231 65)⟩,⟨(R u21 (R u6 Z1105 6) 21),Z5379,(R u21 (R u6 Z1105 6) 21),(R u21 (R u6 Z1105 6) 21)⟩,⟨Z1924,Z6242,Z1924,Z1924⟩,⟨Z2771,Z7178,Z2771,Z2771⟩⟩,⟨⟨(R Z484 u9 9),Z4784,(R Z484 u9 9),(R Z484 u9 9)⟩,⟨Z1327,Z5563,Z1327,Z1327⟩,⟨(R (R Z2135 u73 73) u121 121),Z6428,(R (R Z2135 u73 73) u121 121),(R (R Z2135 u73 73) u121 121)⟩,⟨(R u57 Z3003 57),(R Z7330 u123 123),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z648,Z4940,Z648,Z648⟩,⟨Z1570,(R Z5801 u127 127),Z1570,Z1570⟩,⟨Z2295,(R Z6666 u123 123),Z2295,Z2295⟩,⟨Z3352,(R Z7481 u123 123),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3635,Z7741,(R u1 Z45 1)⟩,⟨Z970,Z5229,Z970,Z970⟩,⟨Z1814,Z6104,Z1814,Z1814⟩,⟨(R u113 Z2555 113),Z7043,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u6 (R Z272 u5 5) 6),Z3861,(R (R Z7846 u122 122) u123 123),(R u6 (R Z272 u5 5) 6)⟩,⟨(R u21 Z1161 21),Z5413,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R (R Z1974 u70 70) u104 104),Z6298,(R (R Z1974 u70 70) u104 104),(R (R Z1974 u70 70) u104 104)⟩,⟨Z2796,Z7219,Z2796,Z2796⟩⟩,⟨⟨Z518,Z4819,Z518,Z518⟩,⟨(R u89 Z1389 89),(R Z5616 u127 127),(R u89 Z1389 89),(R u89 Z1389 89)⟩,⟨Z2177,Z6548,Z2177,Z2177⟩,⟨Z3078,Z7379,Z3078,Z3078⟩⟩,⟨⟨Z694,Z5014,Z694,Z694⟩,⟨(R Z1624 u127 127),(R Z5836 u127 127),(R Z1624 u127 127),(R Z1624 u127 127)⟩,⟨(R u125 Z2337 125),Z6748,(R u125 Z2337 125),(R u125 Z2337 125)⟩,⟨Z3415,Z7527,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3665,(R (R Z7766 u122 122) u123 123),(R u65 Z130 65)⟩,⟨Z1014,Z5283,Z1014,Z1014⟩,⟨Z1846,Z6144,Z1846,Z1846⟩,⟨(R (R Z2650 u50 50) u51 51),Z7087,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩⟩,⟨⟨Z340,(R Z4588 u127 127),Z340,Z340⟩,⟨(R Z1197 u85 85),Z5473,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z2014,(R Z6341 u123 123),Z2014,Z2014⟩,⟨(R Z2838 u127 127),Z7265,(R Z2838 u127 127),(R Z2838 u127 127)⟩⟩,⟨⟨Z558,(R Z4875 u127 127),Z558,Z558⟩,⟨(R u96 Z1446 96),Z5681,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2214,Z6586,Z2214,Z2214⟩,⟨Z3184,Z7407,Z3184,Z3184⟩⟩,⟨⟨Z746,Z5058,Z746,Z746⟩,⟨(R u96 Z1651 96),Z5864,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2385 112),(R Z6777 u123 123),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3447,Z7547,Z3447,Z3447⟩⟩⟩,⟨⟨⟨Z175,Z3758,(R Z7792 u123 123),Z175⟩,⟨Z1034,Z5336,Z1034,Z1034⟩,⟨(R (R Z1893 u5 5) u33 33),Z6184,(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨(R u125 (R u113 Z2712 113) 125),(R Z7143 u123 123),(R u125 (R u113 Z2712 113) 125),(R u125 (R u113 Z2712 113) 125)⟩⟩,⟨⟨(R u6 Z366 6),Z4754,(R u6 Z366 6),(R u6 Z366 6)⟩,⟨(R u96 Z1236 96),Z5524,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2038 48),Z6384,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R Z2892 u104 104),Z7297,(R Z2892 u104 104),(R Z2892 u104 104)⟩⟩,⟨⟨Z605,Z4915,Z605,Z605⟩,⟨(R u32 Z1522 32),(R Z5760 u127 127),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2253 48),(R Z6622 u123 123),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3320,Z7456,Z3320,Z3320⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5106,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R Z1736 u33 33) u50 50),(R Z5942 u122 122),(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R u112 Z2432 112),Z6813,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3500,(R Z7594 u122 122),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3594,(R Z7624 u122 122),(R u65 Z30 65)⟩,⟨(R Z932 u81 81),Z5196,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z6004,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u112 (R Z2487 u104 104) 112),(R Z6861 u123 123),(R u112 (R Z2487 u104 104) 112),(R u112 (R Z2487 u104 104) 112)⟩⟩,⟨⟨(R u6 Z258 6),Z3825,(R Z7824 u122 122),(R u6 Z258 6)⟩,⟨Z1134,Z5388,Z1134,Z1134⟩,⟨(R u6 Z1933 6),Z6262,(R u6 Z1933 6),(R u6 Z1933 6)⟩,⟨Z2776,(R Z7186 u123 123),Z2776,Z2776⟩⟩,⟨⟨Z499,Z4792,Z499,Z499⟩,⟨Z1333,Z5574,Z1333,Z1333⟩,⟨Z2146,Z6436,Z2146,Z2146⟩,⟨(R u57 Z3011 57),Z7357,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z658,Z4957,Z658,Z658⟩,⟨(R u32 Z1577 32),Z5811,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2313,(R Z6682 u123 123),Z2313,Z2313⟩,⟨Z3375,Z7491,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3644,Z7748,(R u65 Z69 65)⟩,⟨Z980,(R Z5234 u127 127),Z980,Z980⟩,⟨Z1819,Z6112,Z1819,Z1819⟩,⟨(R u113 Z2604 113),Z7058,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z310,Z3868,Z310,Z310⟩,⟨Z1167,Z5422,Z1167,Z1167⟩,⟨Z1980,Z6316,Z1980,Z1980⟩,⟨(R (R Z2810 u51 51) u53 53),(R Z7224 u122 122),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),(R Z4837 u127 127),(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R Z1411 u123 123),(R Z5637 u127 127),(R Z1411 u123 123),(R Z1411 u123 123)⟩,⟨(R Z2185 u122 122),(R Z6558 u122 122),(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R Z3103 u123 123),(R Z7385 u122 122),(R Z3103 u123 123),(R Z3103 u123 123)⟩⟩,⟨⟨(R Z719 u70 70),Z5023,(R Z719 u70 70),(R Z719 u70 70)⟩,⟨(R u32 Z1632 32),(R Z5846 u127 127),(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u125 Z2341 125),Z6755,(R u125 Z2341 125),(R u125 Z2341 125)⟩,⟨Z3424,Z7533,Z3424,Z3424⟩⟩⟩,⟨⟨⟨Z156,Z3680,(R Z7774 u123 123),Z156⟩,⟨Z1018,Z5299,Z1018,Z1018⟩,⟨Z1853,Z6152,Z1853,Z1853⟩,⟨Z2664,(R Z7093 u123 123),Z2664,Z2664⟩⟩,⟨⟨Z345,(R Z4720 u127 127),Z345,Z345⟩,⟨(R u32 Z1203 32),Z5479,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2018,Z6350,Z2018,Z2018⟩,⟨Z2843,Z7273,Z2843,Z2843⟩⟩,⟨⟨(R Z562 u73 73),(R Z4888 u127 127),(R Z562 u73 73),(R Z562 u73 73)⟩,⟨(R u96 Z1456 96),Z5695,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2226,(R Z6594 u123 123),Z2226,Z2226⟩,⟨(R Z3234 u61 61),Z7416,(R Z3234 u61 61),(R Z3234 u61 61)⟩⟩,⟨⟨Z761,Z5066,Z761,Z761⟩,⟨(R u96 Z1655 96),Z5869,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2389 112),Z6787,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3456,(R Z7554 u122 122),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z181,Z3762,Z7799,Z181⟩,⟨Z1041,Z5342,Z1041,Z1041⟩,⟨Z1899,Z6206,Z1899,Z1899⟩,⟨(R u125 (R u113 Z2724 113) 125),Z7153,(R u125 (R u113 Z2724 113) 125),(R u125 (R u113 Z2724 113) 125)⟩⟩,⟨⟨(R (R Z403 u70 70) u104 104),Z4762,(R (R Z403 u70 70) u104 104),(R (R Z403 u70 70) u104 104)⟩,⟨(R u96 Z1244 96),(R Z5531 u127 127),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2045 48),(R Z6392 u122 122),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u57 Z2947 57),(R Z7304 u122 122),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z616,(R Z4920 u127 127),Z616,Z616⟩,⟨(R u32 Z1534 32),(R Z5767 u127 127),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2260 48),Z6634,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3324,(R Z7465 u122 122),Z3324,Z3324⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5132,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1751,Z5962,Z1751,Z1751⟩,⟨(R u48 Z2457 48),Z6839,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3506,Z7600,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3615,(R (R Z7630 u122 122) u123 123),(R u1 Z37 1)⟩,⟨Z941,Z5206,Z941,Z941⟩,⟨Z1798,Z6012,Z1798,Z1798⟩,⟨(R u113 Z2511 113),(R Z6866 u122 122),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u6 Z263 6),Z3829,(R (R Z7830 u122 122) u123 123),(R u6 Z263 6)⟩,⟨(R (R Z1144 u70 70) u85 85),Z5394,(R (R Z1144 u70 70) u85 85),(R (R Z1144 u70 70) u85 85)⟩,⟨(R u6 Z1943 6),Z6276,(R u6 Z1943 6),(R u6 Z1943 6)⟩,⟨Z2781,Z7202,Z2781,Z2781⟩⟩,⟨⟨Z504,Z4804,Z504,Z504⟩,⟨(R u89 Z1339 89),Z5581,(R u89 Z1339 89),(R u89 Z1339 89)⟩,⟨Z2158,(R Z6444 u123 123),Z2158,Z2158⟩,⟨Z3054,Z7370,Z3054,Z3054⟩⟩,⟨⟨(R Z666 u73 73),Z4973,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u32 Z1581 32),(R Z5815 u127 127),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2326,(R Z6696 u123 123),Z2326,Z2326⟩,⟨Z3385,Z7495,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3652,(R Z7752 u123 123),(R u65 Z116 65)⟩,⟨(R Z986 u81 81),Z5254,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1824,Z6120,Z1824,Z1824⟩,⟨(R u113 Z2617 113),(R Z7066 u123 123),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z3876,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨Z1181,Z5427,Z1181,Z1181⟩,⟨Z1990,Z6324,Z1990,Z1990⟩,⟨Z2820,Z7252,Z2820,Z2820⟩⟩,⟨⟨Z543,Z4853,Z543,Z543⟩,⟨(R u32 Z1424 32),(R Z5649 u127 127),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2189,Z6570,Z2189,Z2189⟩,⟨(R (R u125 (R Z3153 u121 121) 125) u127 127),(R Z7392 u122 122),(R (R u125 (R Z3153 u121 121) 125) u127 127),(R (R u125 (R Z3153 u121 121) 125) u127 127)⟩⟩,⟨⟨Z724,(R Z5035 u127 127),Z724,Z724⟩,⟨(R u96 Z1643 96),(R Z5851 u127 127),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2352 48),Z6760,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3433,(R Z7537 u123 123),Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z161,Z3708,(R Z7780 u123 123),Z161⟩,⟨Z1023,(R Z5311 u127 127),Z1023,Z1023⟩,⟨Z1860,(R Z6160 u122 122),Z1860,Z1860⟩,⟨Z2673,(R Z7104 u122 122),Z2673,Z2673⟩⟩,⟨⟨Z349,Z4734,Z349,Z349⟩,⟨(R u32 Z1215 32),Z5486,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2022,Z6366,Z2022,Z2022⟩,⟨Z2865,(R Z7280 u122 122),Z2865,Z2865⟩⟩,⟨⟨Z568,(R Z4903 u127 127),Z568,Z568⟩,⟨(R u21 Z1480 21),(R Z5704 u127 127),(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨(R Z2236 u123 123),Z6606,(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7444,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z772,Z5078,Z772,Z772⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5875,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2405 48),Z6798,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3467,(R Z7561 u122 122),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z186,Z3794,(R Z7805 u122 122),Z186⟩,⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),Z5359,(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53)⟩,⟨Z1906,Z6218,Z1906,Z1906⟩,⟨Z2750,Z7158,Z2750,Z2750⟩⟩,⟨⟨Z470,Z4769,Z470,Z470⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),(R Z5550 u127 127),(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨Z2083,Z6412,Z2083,Z2083⟩,⟨(R u57 Z2953 57),Z7315,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z622,Z4927,Z622,Z622⟩,⟨(R u96 Z1548 96),(R Z5778 u127 127),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2274 112),(R Z6644 u122 122),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3328,Z7470,Z3328,Z3328⟩⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z5154,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨Z1755,Z5970,Z1755,Z1755⟩,⟨(R u48 Z2465 48),Z6844,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3514,Z7606,Z3514,Z3514⟩⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3619,Z7736,(R u6 (R u1 Z41 1) 6)⟩,⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5217,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1809,(R Z6020 u122 122),Z1809,Z1809⟩,⟨(R u113 Z2549 113),(R Z6876 u123 123),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u6 Z267 6),Z3854,(R Z7838 u123 123),(R u6 Z267 6)⟩,⟨Z1148,Z5405,Z1148,Z1148⟩,⟨Z1967,(R Z6284 u122 122),Z1967,Z1967⟩,⟨Z2785,Z7211,Z2785,Z2785⟩⟩,⟨⟨(R Z509 u73 73),(R Z4812 u127 127),(R Z509 u73 73),(R Z509 u73 73)⟩,⟨(R Z1359 u122 122),(R Z5585 u127 127),(R Z1359 u122 122),(R Z1359 u122 122)⟩,⟨Z2166,Z6540,Z2166,Z2166⟩,⟨Z3067,(R Z7374 u122 122),Z3067,Z3067⟩⟩,⟨⟨Z671,Z4998,Z671,Z671⟩,⟨(R u96 Z1601 96),(R Z5827 u127 127),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u125 Z2331 125),Z6738,(R u125 Z2331 125),(R u125 Z2331 125)⟩,⟨Z3395,Z7522,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3658,(R Z7760 u122 122),(R u65 Z126 65)⟩,⟨Z993,Z5271,Z993,Z993⟩,⟨Z1834,Z6136,Z1834,Z1834⟩,⟨Z2646,(R Z7080 u123 123),Z2646,Z2646⟩⟩,⟨⟨Z332,Z3881,Z332,Z332⟩,⟨Z1193,Z5450,Z1193,Z1193⟩,⟨Z1995,Z6334,Z1995,Z1995⟩,⟨(R Z2834 u127 127),Z7259,(R Z2834 u127 127),(R Z2834 u127 127)⟩⟩,⟨⟨Z547,Z4865,Z547,Z547⟩,⟨(R u32 Z1432 32),Z5668,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2205,Z6578,Z2205,Z2205⟩,⟨(R (R u125 (R Z3157 u121 121) 125) u127 127),Z7401,(R (R u125 (R Z3157 u121 121) 125) u127 127),(R (R u125 (R Z3157 u121 121) 125) u127 127)⟩⟩,⟨⟨Z739,Z5051,Z739,Z739⟩,⟨(R u96 Z1647 96),Z5860,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2375 112),Z6769,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3439,Z7542,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R Z165 u3 3),Z3733,Z7787,(R Z165 u3 3)⟩,⟨Z1028,Z5323,Z1028,Z1028⟩,⟨(R Z1869 u104 104),Z6172,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2678,Z7133,Z2678,Z2678⟩⟩,⟨⟨Z353,Z4743,Z353,Z353⟩,⟨(R u32 Z1221 32),Z5504,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R Z2026 u104 104),Z6374,(R Z2026 u104 104),(R Z2026 u104 104)⟩,⟨Z2873,(R Z7287 u122 122),Z2873,Z2873⟩⟩,⟨⟨Z591,Z4910,Z591,Z591⟩,⟨(R u89 Z1504 89),(R Z5751 u127 127),(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨(R Z2240 u123 123),Z6614,(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7450 u122 122),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z777,Z5094,Z777,Z777⟩,⟨Z1712,Z5919,Z1712,Z1712⟩,⟨(R u48 Z2411 48),Z6808,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3493,Z7589,Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z190,Z3810,(R Z7812 u122 122),Z190⟩,⟨(R u21 (R u6 Z1098 6) 21),Z5374,(R u21 (R u6 Z1098 6) 21),(R u21 (R u6 Z1098 6) 21)⟩,⟨Z1919,(R Z6228 u123 123),Z1919,Z1919⟩,⟨(R (R Z2759 u50 50) u53 53),(R Z7165 u123 123),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨Z478,Z4776,Z478,Z478⟩,⟨Z1307,(R Z5558 u127 127),Z1307,Z1307⟩,⟨Z2110,Z6420,Z2110,Z2110⟩,⟨Z2962,Z7323,Z2962,Z2962⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4933,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u96 Z1558 96),(R Z5788 u127 127),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2281 112),Z6658,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3337,(R Z7476 u122 122),Z3337,Z3337⟩⟩,⟨⟨Z922,Z5168,Z922,Z922⟩,⟨Z1761,Z5980,Z1761,Z1761⟩,⟨(R u112 Z2473 112),Z6849,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3521,Z7613,Z3521,Z3521⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3564,(R Z7620 u122 122),(R u65 Z23 65)⟩,⟨Z927,(R Z5192 u127 127),Z927,Z927⟩,⟨(R (R Z1786 u33 33) u51 51),Z5998,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u112 Z2480 112),Z6857,(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨(R u65 Z233 65),Z3821,(R Z7820 u122 122),(R u65 Z233 65)⟩,⟨(R u6 Z1107 6),Z5380,(R u6 Z1107 6),(R u6 Z1107 6)⟩,⟨(R u6 Z1928 6),Z6254,(R u6 Z1928 6),(R u6 Z1928 6)⟩,⟨Z2772,Z7180,Z2772,Z2772⟩⟩,⟨⟨Z496,Z4785,Z496,Z496⟩,⟨(R Z1328 u25 25),Z5564,(R Z1328 u25 25),(R Z1328 u25 25)⟩,⟨Z2136,Z6430,Z2136,Z2136⟩,⟨Z3005,Z7353,Z3005,Z3005⟩⟩,⟨⟨Z652,Z4942,Z652,Z652⟩,⟨(R u32 Z1573 32),Z5803,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2304,(R Z6668 u123 123),Z2304,Z2304⟩,⟨Z3357,(R Z7483 u122 122),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3639,Z7742,(R u65 Z63 65)⟩,⟨Z971,Z5230,Z971,Z971⟩,⟨Z1815,Z6106,Z1815,Z1815⟩,⟨(R u113 Z2558 113),Z7046,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z300,Z3862,(R (R Z7849 u122 122) u123 123),Z300⟩,⟨(R u21 Z1162 21),(R Z5414 u127 127),(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R (R Z1976 u70 70) u104 104),Z6310,(R (R Z1976 u70 70) u104 104),(R (R Z1976 u70 70) u104 104)⟩,⟨Z2797,Z7220,Z2797,Z2797⟩⟩,⟨⟨Z519,Z4820,Z519,Z519⟩,⟨(R u89 Z1397 89),(R Z5624 u127 127),(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨Z2180,Z6550,Z2180,Z2180⟩,⟨(R (R Z3099 u122 122) u123 123),(R Z7380 u122 122),(R (R Z3099 u122 122) u123 123),(R (R Z3099 u122 122) u123 123)⟩⟩,⟨⟨Z703,Z5015,Z703,Z703⟩,⟨(R u32 Z1627 32),(R Z5837 u127 127),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u125 Z2338 125),Z6750,(R u125 Z2338 125),(R u125 Z2338 125)⟩,⟨Z3417,(R Z7528 u122 122),Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z141,Z3666,Z7770,Z141⟩,⟨Z1015,Z5286,Z1015,Z1015⟩,⟨Z1847,Z6146,Z1847,Z1847⟩,⟨(R (R Z2651 u50 50) u51 51),Z7089,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨Z341,Z4612,Z341,Z341⟩,⟨(R Z1198 u85 85),Z5474,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2015,(R Z6342 u123 123),Z2015,Z2015⟩,⟨(R Z2839 u127 127),(R Z7269 u122 122),(R Z2839 u127 127),(R Z2839 u127 127)⟩⟩,⟨⟨(R Z559 u73 73),Z4877,(R Z559 u73 73),(R Z559 u73 73)⟩,⟨(R u96 Z1450 96),(R Z5686 u127 127),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2217,Z6588,Z2217,Z2217⟩,⟨(R u125 Z3192 125),(R Z7408 u122 122),(R u125 Z3192 125),(R u125 Z3192 125)⟩⟩,⟨⟨Z747,Z5059,Z747,Z747⟩,⟨(R u96 Z1652 96),(R Z5865 u127 127),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2386 112),Z6779,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3451,Z7548,Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z176,Z3759,(R (R Z7794 u122 122) u123 123),Z176⟩,⟨Z1036,Z5337,Z1036,Z1036⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z6194,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2713 113),(R Z7149 u122 122),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z378,Z4758,Z378,Z378⟩,⟨(R u96 Z1238 96),Z5526,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2039 48),Z6386,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u57 (R u49 Z2895 49) 57),Z7300,(R u57 (R u49 Z2895 49) 57),(R u57 (R u49 Z2895 49) 57)⟩⟩,⟨⟨Z612,Z4916,Z612,Z612⟩,⟨(R u32 Z1523 32),Z5762,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2254 48),(R Z6624 u123 123),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3321,Z7457,Z3321,Z3321⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5107,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R Z1737 u33 33) u50 50),(R Z5946 u123 123),(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u112 Z2434 112),Z6814,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3501,(R Z7595 u123 123),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u73 73) u81 81),Z3595,(R Z7625 u123 123),(R (R (R u65 Z34 65) u73 73) u81 81)⟩,⟨(R Z933 u81 81),Z5198,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z6006,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2506 113),Z6863,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u6 Z260 6),Z3826,(R Z7825 u123 123),(R u6 Z260 6)⟩,⟨Z1139,(R Z5389 u127 127),Z1139,Z1139⟩,⟨(R u6 Z1934 6),Z6266,(R u6 Z1934 6),(R u6 Z1934 6)⟩,⟨Z2777,Z7192,Z2777,Z2777⟩⟩,⟨⟨Z500,(R Z4798 u127 127),Z500,Z500⟩,⟨(R u89 Z1335 89),(R Z5576 u127 127),(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨Z2153,(R Z6438 u122 122),Z2153,Z2153⟩,⟨(R u57 Z3012 57),(R Z7359 u122 122),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z659,Z4960,Z659,Z659⟩,⟨(R u32 Z1578 32),Z5812,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R Z2316 u61 61),(R Z6684 u123 123),(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3378,Z7492,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3645,Z7749,(R u65 Z70 65)⟩,⟨(R Z983 u81 81),(R Z5246 u127 127),(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1820,Z6114,Z1820,Z1820⟩,⟨(R u113 Z2605 113),Z7061,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z320,Z3873,Z320,Z320⟩,⟨Z1168,Z5423,Z1168,Z1168⟩,⟨Z1981,Z6318,Z1981,Z1981⟩,⟨(R (R Z2813 u51 51) u53 53),(R Z7225 u123 123),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4839,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u32 Z1414 32),(R Z5642 u127 127),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R Z2186 u122 122),(R Z6560 u122 122),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u125 Z3141 125),(R Z7386 u123 123),(R u125 Z3141 125),(R u125 Z3141 125)⟩⟩,⟨⟨Z720,(R Z5028 u127 127),Z720,Z720⟩,⟨(R u32 Z1634 32),Z5847,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨Z2343,Z6757,Z2343,Z2343⟩,⟨Z3427,Z7534,Z3427,Z3427⟩⟩⟩,⟨⟨⟨Z158,Z3684,Z7776,Z158⟩,⟨Z1019,(R Z5302 u127 127),Z1019,Z1019⟩,⟨Z1854,Z6154,Z1854,Z1854⟩,⟨Z2666,Z7097,Z2666,Z2666⟩⟩,⟨⟨Z346,(R Z4728 u127 127),Z346,Z346⟩,⟨(R u32 Z1206 32),(R Z5480 u127 127),(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2019,Z6352,Z2019,Z2019⟩,⟨Z2844,Z7274,Z2844,Z2844⟩⟩,⟨⟨(R Z564 u73 73),(R Z4893 u127 127),(R Z564 u73 73),(R Z564 u73 73)⟩,⟨(R u96 Z1457 96),Z5696,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2228,(R Z6596 u123 123),Z2228,Z2228⟩,⟨Z3264,Z7418,Z3264,Z3264⟩⟩,⟨⟨Z765,Z5067,Z765,Z765⟩,⟨(R u96 Z1656 96),(R Z5870 u127 127),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2402 48),(R Z6790 u122 122),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3458,(R Z7555 u123 123),Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z183,Z3763,(R Z7800 u122 122),Z183⟩,⟨(R u21 Z1044 21),Z5345,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1900,Z6210,Z1900,Z1900⟩,⟨Z2734,Z7154,Z2734,Z2734⟩⟩,⟨⟨(R Z404 u104 104),Z4765,(R Z404 u104 104),(R Z404 u104 104)⟩,⟨(R u96 Z1245 96),Z5543,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2047 48),(R Z6394 u123 123),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u57 Z2949 57),Z7310,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z617,Z4921,Z617,Z617⟩,⟨(R u32 Z1535 32),(R Z5773 u127 127),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2261 48),Z6636,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3325,(R Z7466 u123 123),Z3325,Z3325⟩⟩,⟨⟨Z883,(R Z5137 u127 127),Z883,Z883⟩,⟨Z1752,Z5964,Z1752,Z1752⟩,⟨(R u48 Z2458 48),Z6840,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3509,Z7601,Z3509,Z3509⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3616,Z7733,(R u1 Z38 1)⟩,⟨(R (R Z958 u17 17) u51 51),Z5208,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z1799,Z6014,Z1799,Z1799⟩,⟨(R u113 Z2513 113),(R Z6867 u123 123),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u6 Z264 6),Z3830,(R Z7834 u122 122),(R u6 Z264 6)⟩,⟨(R (R Z1145 u70 70) u85 85),Z5395,(R (R Z1145 u70 70) u85 85),(R (R Z1145 u70 70) u85 85)⟩,⟨Z1955,Z6278,Z1955,Z1955⟩,⟨Z2782,Z7205,Z2782,Z2782⟩⟩,⟨⟨(R Z506 u73 73),Z4805,(R Z506 u73 73),(R Z506 u73 73)⟩,⟨(R u89 Z1341 89),Z5582,(R u89 Z1341 89),(R u89 Z1341 89)⟩,⟨Z2159,Z6534,Z2159,Z2159⟩,⟨Z3055,Z7371,Z3055,Z3055⟩⟩,⟨⟨(R Z667 u73 73),Z4984,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u32 Z1582 32),(R Z5816 u127 127),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u125 Z2327 125),(R (R Z6702 u122 122) u123 123),(R u125 Z2327 125),(R u125 Z2327 125)⟩,⟨Z3388,Z7496,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3653,Z7754,(R u65 Z117 65)⟩,⟨(R Z988 u81 81),Z5255,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1827,Z6130,Z1827,Z1827⟩,⟨(R Z2626 u123 123),Z7072,(R Z2626 u123 123),(R Z2626 u123 123)⟩⟩,⟨⟨Z328,Z3877,Z328,Z328⟩,⟨Z1184,Z5429,Z1184,Z1184⟩,⟨Z1991,Z6326,Z1991,Z1991⟩,⟨Z2823,Z7253,Z2823,Z2823⟩⟩,⟨⟨Z544,Z4859,Z544,Z544⟩,⟨(R u32 Z1425 32),(R Z5651 u127 127),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2200,Z6572,Z2200,Z2200⟩,⟨(R (R u125 (R Z3154 u121 121) 125) u127 127),(R Z7393 u123 123),(R (R u125 (R Z3154 u121 121) 125) u127 127),(R (R u125 (R Z3154 u121 121) 125) u127 127)⟩⟩,⟨⟨Z735,(R Z5041 u127 127),Z735,Z735⟩,⟨(R u96 Z1644 96),(R Z5852 u127 127),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2360 48),(R Z6761 u122 122),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3434,Z7539,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R Z162 u3 3),Z3710,Z7782,(R Z162 u3 3)⟩,⟨Z1024,(R Z5312 u127 127),Z1024,Z1024⟩,⟨(R Z1865 u104 104),(R Z6162 u123 123),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2675,(R Z7105 u123 123),Z2675,Z2675⟩⟩,⟨⟨Z350,Z4736,Z350,Z350⟩,⟨(R u32 Z1216 32),(R Z5487 u127 127),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2023,Z6368,Z2023,Z2023⟩,⟨Z2866,Z7283,Z2866,Z2866⟩⟩,⟨⟨Z569,Z4904,Z569,Z569⟩,⟨(R (R Z1489 u25 25) u61 61),(R Z5706 u127 127),(R (R Z1489 u25 25) u61 61),(R (R Z1489 u25 25) u61 61)⟩,⟨Z2237,Z6608,Z2237,Z2237⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7446,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z773,Z5088,Z773,Z773⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5883,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2407 48),Z6799,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3488,(R Z7562 u123 123),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z187,Z3795,(R Z7806 u123 123),Z187⟩,⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),Z5360,(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53)⟩,⟨Z1911,(R Z6222 u122 122),Z1911,Z1911⟩,⟨Z2754,(R Z7160 u122 122),Z2754,Z2754⟩⟩,⟨⟨Z471,Z4770,Z471,Z471⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),Z5552,(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,⟨Z2084,Z6414,Z2084,Z2084⟩,⟨(R u57 Z2956 57),(R Z7317 u122 122),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z628,Z4929,Z628,Z628⟩,⟨(R u96 Z1549 96),Z5784,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2275 112),(R Z6646 u123 123),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3331,(R Z7471 u122 122),Z3331,Z3331⟩⟩,⟨⟨(R (R Z908 u17 17) u50 50),(R Z5156 u127 127),(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨Z1756,Z5972,Z1756,Z1756⟩,⟨(R u48 Z2469 48),(R Z6845 u122 122),(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3515,Z7608,Z3515,Z3515⟩⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3620,Z7737,(R u6 (R u1 Z42 1) 6)⟩,⟨Z967,Z5223,Z967,Z967⟩,⟨Z1811,(R Z6022 u123 123),Z1811,Z1811⟩,⟨(R u113 Z2551 113),(R Z6878 u122 122),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u6 (R Z268 u5 5) 6),Z3858,(R (R Z7840 u122 122) u123 123),(R u6 (R Z268 u5 5) 6)⟩,⟨Z1155,(R Z5407 u127 127),Z1155,Z1155⟩,⟨(R Z1971 u104 104),(R Z6286 u123 123),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2786,(R Z7212 u122 122),Z2786,Z2786⟩⟩,⟨⟨(R Z510 u73 73),Z4816,(R Z510 u73 73),(R Z510 u73 73)⟩,⟨Z1360,(R Z5586 u127 127),Z1360,Z1360⟩,⟨Z2167,Z6542,Z2167,Z2167⟩,⟨Z3068,(R Z7375 u123 123),Z3068,Z3068⟩⟩,⟨⟨(R u6 Z676 6),Z4999,(R u6 Z676 6),(R u6 Z676 6)⟩,⟨(R u96 Z1603 96),Z5832,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2332,Z6741,Z2332,Z2332⟩,⟨Z3397,Z7523,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3660,(R Z7761 u123 123),(R u65 Z127 65)⟩,⟨Z999,Z5274,Z999,Z999⟩,⟨Z1839,Z6138,Z1839,Z1839⟩,⟨Z2647,Z7082,Z2647,Z2647⟩⟩,⟨⟨Z333,Z3885,Z333,Z333⟩,⟨Z1194,(R Z5453 u127 127),Z1194,Z1194⟩,⟨Z1996,Z6336,Z1996,Z1996⟩,⟨(R Z2835 u127 127),Z7261,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨Z548,(R Z4867 u127 127),Z548,Z548⟩,⟨(R u96 Z1440 96),Z5669,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2206,Z6580,Z2206,Z2206⟩,⟨Z3177,Z7402,Z3177,Z3177⟩⟩,⟨⟨Z741,(R Z5053 u127 127),Z741,Z741⟩,⟨(R u96 Z1648 96),(R Z5861 u127 127),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2376 112),Z6771,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3443,(R Z7543 u122 122),Z3443,Z3443⟩⟩⟩,⟨⟨⟨Z172,Z3738,(R Z7788 u122 122),Z172⟩,⟨Z1029,Z5330,Z1029,Z1029⟩,⟨(R Z1870 u104 104),Z6174,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2679,(R Z7134 u122 122),Z2679,Z2679⟩⟩,⟨⟨(R u6 Z354 6),Z4744,(R u6 Z354 6),(R u6 Z354 6)⟩,⟨(R u96 Z1229 96),(R Z5505 u127 127),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R Z2027 u104 104),Z6376,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R Z2887 u104 104),(R Z7288 u123 123),(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨Z593,Z4911,Z593,Z593⟩,⟨(R u125 (R u89 Z1505 89) 125),Z5757,(R u125 (R u89 Z1505 89) 125),(R u125 (R u89 Z1505 89) 125)⟩,⟨(R Z2241 u123 123),Z6616,(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨Z3317,(R Z7451 u123 123),Z3317,Z3317⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5095,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1723,Z5923,Z1723,Z1723⟩,⟨(R u112 Z2428 112),Z6810,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3495,Z7590,Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z191,Z3813,(R Z7813 u123 123),Z191⟩,⟨(R u21 (R u6 Z1101 6) 21),Z5376,(R u21 (R u6 Z1101 6) 21),(R u21 (R u6 Z1101 6) 21)⟩,⟨Z1920,Z6234,Z1920,Z1920⟩,⟨Z2763,(R Z7167 u122 122),Z2763,Z2763⟩⟩,⟨⟨(R Z480 u9 9),Z4778,(R Z480 u9 9),(R Z480 u9 9)⟩,⟨Z1321,Z5560,Z1321,Z1321⟩,⟨(R Z2130 u121 121),Z6422,(R Z2130 u121 121),(R Z2130 u121 121)⟩,⟨Z2965,Z7324,Z2965,Z2965⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),(R Z4936 u127 127),(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u96 Z1559 96),Z5792,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2285 112),Z6660,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3339,(R Z7477 u123 123),Z3339,Z3339⟩⟩,⟨⟨Z923,Z5172,Z923,Z923⟩,⟨Z1762,Z5990,Z1762,Z1762⟩,⟨(R u112 Z2475 112),Z6851,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3522,Z7614,Z3522,Z3522⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40229 ok40229)
