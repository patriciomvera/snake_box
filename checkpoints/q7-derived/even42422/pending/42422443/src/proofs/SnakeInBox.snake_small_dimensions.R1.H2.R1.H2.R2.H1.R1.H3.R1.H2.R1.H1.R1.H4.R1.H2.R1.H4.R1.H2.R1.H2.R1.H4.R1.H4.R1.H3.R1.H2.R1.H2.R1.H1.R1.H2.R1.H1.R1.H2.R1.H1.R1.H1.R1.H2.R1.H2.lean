import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
import Mathlib
namespace Q7.Orbit033355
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
def fstPort (b : Bool) : Nat := if b then 0 else 62
def sndPort (b : Bool) : Nat := if b then 48 else 14
def common (b : Bool) : List Nat := if b then [16,32] else [30,46]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [54,58,60,63]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [6,10,12,15]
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
    (degree : ∀ p ∈ [0,62,14,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit033355
namespace Q7.Orbit033355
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

end Q7.Orbit033355
namespace Cert033355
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
end Cert033355
namespace Cert033355
open Q7.Orbit033355
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,62,14,48]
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
  if b then [7,11,13,19,21,22,25,26,28,31,35,37,38,41,42,44,47,55,59,61]
  else [3,5,9,17,18,20,23,24,27,29,33,34,36,39,40,43,45,51,53,57]
def which (s t x : Nat) := if x = 16 ∨ x = 30 then s else t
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
end Cert033355
namespace Q7.Orbit033355
open Cert033355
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
end Q7.Orbit033355
namespace Q7.Orbit033355
open Cert033355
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
end Q7.Orbit033355
namespace Q7.Orbit033355
open Cert033355
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 62 14 48 = [0,3,3,3,5,5] := by decide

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
end Q7.Orbit033355
namespace Q7.Orbit033355
open Cert033355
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,62,14,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit033355
open Q7.Orbit033355 Cert033355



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
private def s26531 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1080963973643681816) (lf 90117) (lf 90117)) (node (lf 3288703019) (lf 882810541734133802) (lf 3288703019) (lf 3288703019)) (node (lf 134704470319301) (lf 882786895388868628) (lf 134704470319301) (lf 134704470319301)) (node (lf 1153058410180837560) (lf 891820483728162884) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 1206988891270258698) (lf 954855485616783400) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 31339772796967) (lf 122608163815484) (lf 31339772796967) (lf 31339772796967)) (node (lf 12839492372788973043740) (lf 9003001981259928535060) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 9445859000902036996286)) (node (node (lf 14429905047) (lf 12214599734) (lf 14429905047) (lf 14429905047)) (node (lf 138551150198940) (lf 8707493781512778776584) (lf 138551150198940) (lf 138551150198940)) (node (lf 16577781959) (lf 97861903990832) (lf 16577781959) (lf 16577781959)) (lf 3457353)) (node (node (lf 1269903) (lf 1099000913752653832) (lf 1269903) (lf 1269903)) (node (lf 129757137682628) (lf 9002677717688710758412) (lf 129757137682628) (lf 129757137682628)) (node (lf 1990771) (lf 9002920932959310135346) (lf 1990771) (lf 1990771)) (lf 10940022812))) (node (node (node (lf 1597579) (lf 116554675683352) (lf 1597579) (lf 1597579)) (node (lf 1433647) (lf 12818448432) (lf 1433647) (lf 1433647)) (node (lf 9002984002601856041108) (lf 801722104512135188) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 68727329366109) (lf 118760409989188) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 13892706443) (lf 138549740404776) (lf 13892706443) (lf 13892706443)) (node (lf 1515577) (lf 1004413780866187334) (lf 1515577) (lf 1515577)) (node (lf 1827035) (lf 8707709970787567370278) (lf 1827035) (lf 1827035)) (lf 3252619)) (node (node (lf 12550627475) (lf 119860995244116) (lf 12550627475) (lf 12550627475)) (node (lf 1728707) (lf 765686708812726280) (lf 1728707) (lf 1728707)) (node (lf 16040943819) (lf 891816085010481200) (lf 16040943819) (lf 16040943819)) (lf 3318163)) (node (node (lf 1466531) (lf 1004423672578670604) (lf 1466531) (lf 1466531)) (node (lf 1071978770998018190) (lf 891789696731316236) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 8121131093) (lf 7748515317645549535288) (lf 8121131093) (lf 8121131093)) (lf 117658683621420))) (node (node (node (lf 13221666949) (lf 10469343260) (lf 13221666949) (lf 13221666949)) (node (lf 62125695672361) (lf 891817741525762098) (lf 62125695672361) (lf 62125695672361)) (node (lf 136354006221012) (lf 7453331363877431509012) (lf 136354006221012) (lf 136354006221012)) (node (lf 141304224653533) (lf 990902975675990090) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 12013707411) (lf 14227767340) (lf 12013707411) (lf 12013707411)) (node (lf 1531963) (lf 1062960575552520266) (lf 1531963) (lf 1531963)) (node (lf 1876163) (lf 1062942977795948586) (lf 1876163) (lf 1876163)) (lf 3359007)) (node (node (lf 85837127663780156267462668) (lf 138554572243056) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 7047012421) (lf 7231970428395444469768) (lf 7047012421) (lf 7047012421)) (node (lf 16980517101) (lf 118760543928368) (lf 16980517101) (lf 16980517101)) (lf 3244397)) (node (node (lf 8486285992611741450374) (lf 1004411578487455764) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 133605092925651) (lf 972880883000770572) (lf 133605092925651) (lf 133605092925651)) (node (lf 2023543) (lf 1098997068683182136) (lf 2023543) (lf 2023543)) (lf 14631329882))) (node (node (node (lf 92368171745412) (lf 8043708243428550230044) (lf 92368171745412) (lf 92368171745412)) (node (lf 3825623061) (lf 1004411580903374904) (lf 3825623061) (lf 3825623061)) (node (lf 8191345281055680184474) (lf 8707754996888236507156) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 115457138689183988937637950) (lf 129756868477032) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 85771907383428) (lf 138546787385388) (lf 85771907383428) (lf 85771907383428)) (node (lf 9224227823600260169882) (lf 1098993770618060882) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7852630117) (lf 8707746001783609655338) (lf 7852630117) (lf 7852630117)) (lf 3359023)) (node (node (lf 8117414157133615939724) (lf 14966128703) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 14698537163) (lf 8707754990291166740488) (lf 14698537163) (lf 14698537163)) (node (lf 8855513644349823500462) (lf 1098999263142838320) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3219847)) (node (node (lf 101716168335497) (lf 860288695038050342) (lf 101716168335497) (lf 101716168335497)) (node (lf 51132995624981) (lf 990910674673303564) (lf 51132995624981) (lf 51132995624981)) (node (lf 13872528070710259515448) (lf 8707755018878469062716) (lf 13872528070710259515448) (lf 13872528070710259515448)) (lf 981870486713761816)))) (node (node (node (node (lf 9518817189505810874372) (lf 14630469656) (lf 9518817189505810874372) (lf 9518817189505810874372)) (node (lf 4094009387) (lf 122606955855914) (lf 4094009387) (lf 4094009387)) (node (lf 134705007239381) (lf 945837291111579668) (lf 134705007239381) (lf 134705007239381)) (node (lf 8255135803) (lf 8707755023276515573828) (lf 8255135803) (lf 8255135803))) (node (node (lf 1155211) (lf 1116985074618040360) (lf 1155211) (lf 1155211)) (node (lf 93696104730989123407757334) (lf 1004411581708681284) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14832853149) (lf 6936741474914936373286) (lf 14832853149) (lf 14832853149)) (lf 8658067553)) (node (node (lf 10330428900450345598996) (lf 8855401025763917086774) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 516151) (lf 7231790284410349322248) (lf 516151) (lf 516151)) (node (lf 8121098345) (lf 846777889042399280) (lf 8121098345) (lf 8121098345)) (lf 3359055)) (node (node (lf 1564823) (lf 860280996711710732) (lf 1564823) (lf 1564823)) (node (lf 1062970471896088716) (lf 6936741460621285212172) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 16846332147) (lf 97863514849330) (lf 16846332147) (lf 16846332147)) (lf 1135014318951071772))) (node (node (node (lf 73733) (lf 117654187327512) (lf 73733) (lf 73733)) (node (lf 91277957943849737030778894) (lf 122610311200816) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 47834326425623) (lf 7231952420594004721684) (lf 47834326425623) (lf 47834326425623)) (node (lf 114852675792889672658419772) (lf 118760544010310) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 9597722761) (lf 954855486422417448) (lf 9597722761) (lf 9597722761)) (node (lf 31339772715033) (lf 122610043633734) (lf 31339772715033) (lf 31339772715033)) (node (lf 12986944728738600452128) (lf 118758396526630) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3178765)) (node (node (lf 14698373275) (lf 138552693194836) (lf 14698373275) (lf 14698373275)) (node (lf 1026937276495052932) (lf 846751500763267080) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 9224444023324234301610) (lf 103361072824368) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3473761)) (node (node (lf 30239724216359) (lf 1099000914021089292) (lf 30239724216359) (lf 30239724216359)) (node (lf 62128917192783) (lf 990868890009862156) (lf 62128917192783) (lf 62128917192783)) (node (lf 136905641320661) (lf 891813886658396216) (lf 136905641320661) (lf 136905641320661)) (lf 11678277678))) (node (node (node (lf 10134560903) (lf 1080949679992438812) (lf 10134560903) (lf 10134560903)) (node (lf 3959873587) (lf 118760075051058) (lf 3959873587) (lf 3959873587)) (node (lf 16644776150) (lf 846758100785922068) (lf 16644776150) (lf 16644776150)) (node (lf 139104664395965) (lf 120960775323728) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 12013756563) (lf 16107044908) (lf 12013756563) (lf 12013756563)) (node (lf 103916399648923) (lf 14967046224) (lf 103916399648923) (lf 103916399648923)) (node (lf 1892515) (lf 8707691958588081111082) (lf 1892515) (lf 1892515)) (lf 3522847)) (node (node (lf 121506572230805) (lf 9298239990318203011150) (lf 121506572230805) (lf 121506572230805)) (node (lf 7047012361) (lf 972880882732335112) (lf 7047012361) (lf 7047012361)) (node (lf 7584211023) (lf 115454224498736) (lf 7584211023) (lf 7584211023)) (lf 3441009)) (node (node (lf 3288670247) (lf 1004418175557320724) (lf 3288670247) (lf 3288670247)) (node (lf 133604958691475) (lf 882782498147827724) (lf 133604958691475) (lf 133604958691475)) (node (lf 8121147447) (lf 9003074058645175894072) (lf 8121147447) (lf 8121147447)) (lf 16107044931))) (node (node (node (lf 5033517067) (lf 8855392004271011168284) (lf 5033517067) (lf 5033517067)) (node (lf 958515) (lf 122610043519032) (lf 958515) (lf 958515)) (node (lf 1810525) (lf 990873288056635412) (lf 1810525) (lf 1810525)) (lf 2105567)) (node (node (lf 954848892909928580) (lf 102266258800686) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 8389107771) (lf 134155385634932) (lf 8389107771) (lf 8389107771)) (node (lf 958565) (lf 909820588586516522) (lf 958565) (lf 958565)) (lf 3359031)) (node (node (lf 270359) (lf 1004393985495842824) (lf 270359) (lf 270359)) (node (lf 129206509461643) (lf 1098953083654373384) (lf 129206509461643) (lf 129206509461643)) (node (lf 62129722695729) (lf 828760193340211250) (lf 62129722695729) (lf 62129722695729)) (lf 3539325)) (node (node (lf 12349415560) (lf 1004410480183771174) (lf 12349415560) (lf 12349415560)) (node (lf 64327672045637) (lf 747678905225494548) (lf 64327672045637) (lf 64327672045637)) (node (lf 136905775554777) (lf 103361072988220) (lf 136905775554777) (lf 136905775554777)) (lf 11274616856)))) (node (node (node (node (lf 1335429) (lf 16912449560) (lf 1335429) (lf 1335429)) (node (lf 4094042157) (lf 1099000916034355242) (lf 4094042157) (lf 4094042157)) (node (lf 134704738771093) (lf 1062930883168043028) (lf 134704738771093) (lf 134704738771093)) (node (lf 16980598971) (lf 990899676335702084) (lf 16980598971) (lf 16980598971))) (node (node (lf 10537246853) (lf 102265856147496) (lf 10537246853) (lf 10537246853)) (node (lf 135802102669479) (lf 122610043617348) (lf 135802102669479) (lf 135802102669479)) (node (lf 139103053717661) (lf 118758396264486) (lf 139103053717661) (lf 139103053717661)) (lf 17249050873)) (node (node (lf 1269787) (lf 131953878499386) (lf 1269787) (lf 1269787)) (node (lf 1564847) (lf 747672308155727880) (lf 1564847) (lf 1564847)) (node (lf 1925227) (lf 101160438923312) (lf 1925227) (lf 1925227)) (lf 3293521)) (node (node (lf 8191210140627507527822) (lf 860288693293219852) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 43435743043599) (lf 765688907835981836) (lf 43435743043599) (lf 43435743043599)) (node (lf 16577880243) (lf 1098976173398753330) (lf 16577880243) (lf 16577880243)) (lf 107214061027372))) (node (node (node (lf 172037) (lf 1135026961187029016) (lf 172037) (lf 172037)) (node (lf 131403384938639) (lf 129757338239024) (lf 131403384938639) (lf 131403384938639)) (node (lf 119311441748119) (lf 7748461254658811691028) (lf 119311441748119) (lf 119311441748119)) (node (lf 139105067245805) (lf 1098987168514834502) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 9530605704) (lf 1080956277062631464) (lf 9530605704) (lf 9530605704)) (node (lf 8120639513) (lf 1062958376529264710) (lf 8120639513) (lf 8120639513)) (node (lf 843877) (lf 828755793683021866) (lf 843877) (lf 843877)) (lf 3326229)) (node (node (lf 33537050976269) (lf 138552827412566) (lf 33537050976269) (lf 33537050976269)) (node (lf 47834057990151) (lf 118756382998536) (lf 47834057990151) (lf 47834057990151)) (node (lf 13429734148749317144620) (lf 107757508788272) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3162467)) (node (node (lf 96218610196615) (lf 860285395295158292) (lf 96218610196615) (lf 96218610196615)) (node (lf 50033618231379) (lf 9002812825677532119052) (lf 50033618231379) (lf 50033618231379)) (node (lf 136905641205973) (lf 118759604486200) (lf 136905641205973) (lf 136905641205973)) (lf 12483584058))) (node (node (node (lf 13355835527) (lf 113260167282716) (lf 13355835527) (lf 13355835527)) (node (lf 133603213598867) (lf 122607492726834) (lf 133603213598867) (lf 133603213598867)) (node (lf 67626072694859) (lf 7748515297854340235284) (lf 67626072694859) (lf 67626072694859)) (node (lf 9445872513900345000124) (lf 1098999263142838352) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1220629) (lf 1080977167783411756) (lf 1220629) (lf 1220629)) (node (lf 102816351084699) (lf 14966128720) (lf 102816351084699) (lf 102816351084699)) (node (lf 1990851) (lf 972880885014036522) (lf 1990851) (lf 1990851)) (lf 3260709)) (node (node (lf 103914654638221) (lf 1080980466318442580) (lf 103914654638221) (lf 103914654638221)) (node (lf 7047094281) (lf 7305793433487435923464) (lf 7047094281) (lf 7047094281)) (node (lf 16175194343) (lf 129749620490288) (lf 16175194343) (lf 16175194343)) (lf 3277173)) (node (node (lf 57727649128487) (lf 105013293416468) (lf 57727649128487) (lf 57727649128487)) (node (lf 8929206034056162730178) (lf 972886380558991372) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16712130775) (lf 972885284268572732) (lf 16712130775) (lf 16712130775)) (lf 16912769148))) (node (node (node (lf 13624254603) (lf 8855419025868775440412) (lf 13624254603) (lf 13624254603)) (node (lf 466965) (lf 1098983324787834936) (lf 466965) (lf 466965)) (node (lf 68725718605909) (lf 972892978165727252) (lf 68725718605909) (lf 68725718605909)) (lf 2056415)) (node (node (lf 1677910023) (lf 119858445107246) (lf 1677910023) (lf 1677910023)) (node (lf 4094009373) (lf 1098999268176199772) (lf 4094009373) (lf 4094009373)) (node (lf 16443547845) (lf 118758664962090) (lf 16443547845) (lf 16443547845)) (lf 3359035)) (node (node (lf 188431) (lf 891817738707189768) (lf 188431) (lf 188431)) (node (lf 13624713357) (lf 6789068428839538032652) (lf 13624713357) (lf 13624713357)) (node (lf 111225898279995991999184976) (lf 846774591849726002) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (lf 3539327)) (node (node (lf 10994736881380184383498) (lf 122610043371558) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 12544308438262509879316) (lf 7453250299084138692628) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 141303956283577) (lf 990910677894529084) (lf 141303956283577) (lf 141303956283577)) (lf 116553870049304)))) (node (node (node (node (lf 1335431) (lf 1080977167783411736) (lf 1335431) (lf 1335431)) (node (lf 59926672416781) (lf 122608163455024) (lf 59926672416781) (lf 59926672416781)) (node (lf 134704470204565) (lf 7231925398996240449556) (lf 134704470204565) (lf 134704470204565)) (node (lf 16846119099) (lf 972892981386952772) (lf 16846119099) (lf 16846119099))) (node (node (lf 1171591) (lf 119858042454056) (lf 1171591) (lf 1171591)) (node (lf 9076653869361651925158) (lf 1062957277017636932) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 794719) (lf 972878685722312742) (lf 794719) (lf 794719)) (lf 3162371)) (node (node (lf 10537361555) (lf 131955220676686) (lf 10537361555) (lf 10537361555)) (node (lf 680003) (lf 6936741458422261956616) (lf 680003) (lf 680003)) (node (lf 16040960235) (lf 101162049536048) (lf 16040960235) (lf 16040960235)) (lf 3359063)) (node (node (lf 6509830169) (lf 1004410478438940684) (lf 6509830169) (lf 6509830169)) (node (lf 131405532717255) (lf 801717702841729036) (lf 131405532717255) (lf 131405532717255)) (node (lf 9224480056519836713138) (lf 8707709980683172020280) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 1335340))) (node (node (node (lf 10000343173) (lf 6862945485923151052828) (lf 10000343173) (lf 10000343173)) (node (lf 1071961176664227982) (lf 1004403883919212594) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 9076798002144061571222) (lf 8707691946493453205524) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 139105067180221) (lf 1098987168515031110) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1204243) (lf 95663954444332) (lf 1204243) (lf 1204243)) (node (lf 16644513974) (lf 111063492853834) (lf 16644513974) (lf 16644513974)) (node (lf 13060808272824844976194) (lf 93463857463338) (lf 13060808272824844976194) (lf 13060808272824844976194)) (lf 3490073)) (node (node (lf 85835946946058649289785356) (lf 16107044960) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1035941177349128326) (lf 9002812823478508863496) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16175177963) (lf 107759119401008) (lf 16175177963) (lf 16175177963)) (lf 3178857)) (node (node (lf 100617059360903) (lf 860290892853379092) (lf 100617059360903) (lf 100617059360903)) (node (lf 102158438002440724053245970) (lf 9002839847275296391180) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1135043461982863572) (lf 9002956965054864048184) (lf 1135043461982863572) (lf 1135043461982863572)) (lf 13826023502))) (node (node (node (lf 1122313) (lf 131951865233436) (lf 1122313) (lf 1122313)) (node (lf 1089973376418857106) (lf 1004406083345154104) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 138003542139083) (lf 9002893894868871446548) (lf 138003542139083) (lf 138003542139083)) (node (lf 1056887) (lf 990910679370924114) (lf 1056887) (lf 1056887))) (node (node (lf 5704491029) (lf 119853210615852) (lf 5704491029) (lf 5704491029)) (node (lf 7010609527555859234970) (lf 134155384815696) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 7315726437) (lf 7305793452179133595690) (lf 7315726437) (lf 7315726437)) (lf 3211559)) (node (node (lf 121508719730829) (lf 1117012562409160794) (lf 121508719730829) (lf 121508719730829)) (node (lf 58829979639883) (lf 8707745983091911983112) (lf 58829979639883) (lf 58829979639883)) (node (lf 16040943791) (lf 129756868476976) (lf 16040943791) (lf 16040943791)) (lf 3424633)) (node (node (lf 7046832169) (lf 1099000914557960212) (lf 7046832169) (lf 7046832169)) (node (lf 8929206034056095482002) (lf 990868890010124300) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577781975) (lf 891816085681651772) (lf 16577781975) (lf 16577781975)) (lf 85764859985944))) (node (node (node (lf 7453250302387237781643) (lf 9298239962830412316700) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 958525) (lf 1004411581171810364) (lf 958525) (lf 958525)) (node (lf 53332555767837) (lf 118757188763668) (lf 53332555767837) (lf 53332555767837)) (lf 2023615)) (node (node (lf 12282159251) (lf 138550143057966) (lf 12282159251) (lf 12282159251)) (node (lf 139100906021021) (lf 1099008064269221996) (lf 139100906021021) (lf 139100906021021)) (node (lf 7047274535) (lf 1098997067743658026) (lf 7047274535) (lf 7047274535)) (lf 3260741)) (node (node (lf 1319055) (lf 1004423672310235144) (lf 1319055) (lf 1319055)) (node (lf 15906611397) (lf 972858892767887372) (lf 15906611397) (lf 15906611397)) (node (lf 140753663541484) (lf 9002857882564526833714) (lf 140753663541484) (lf 140753663541484)) (lf 1597464)) (node (node (lf 1053944579064422562) (lf 1099000915765919782) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 134704738771155) (lf 9002776801278559600660) (lf 134704738771155) (lf 134704738771155)) (node (lf 1153058410315284664) (lf 9003002003250161090620) (lf 1153058410315284664) (lf 1153058410315284664)) (lf 136347495268376))))) (node (node (node (node (node (lf 548869) (lf 13825064984) (lf 548869) (lf 548869)) (node (lf 33538393350187) (lf 1004410480452206634) (lf 33538393350187) (lf 33538393350187)) (node (lf 117112149942421) (lf 891794094777827348) (lf 117112149942421) (lf 117112149942421)) (node (lf 2056315) (lf 972886384317087812) (lf 2056315) (lf 2056315))) (node (node (lf 9887652997285959254020) (lf 963862685005742120) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 65424633258023) (lf 1098983325056270396) (lf 65424633258023) (lf 65424633258023)) (node (lf 14832853205) (lf 1062930883168501780) (lf 14832853205) (lf 14832853205)) (lf 2105473)) (node (node (lf 963870385950048390) (lf 131953610063926) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 138551150198940) (lf 6567707497755597504520) (lf 138551150198940) (lf 138551150198940)) (node (lf 16577781927) (lf 118759201587248) (lf 16577781927) (lf 16577781927)) (lf 3162443)) (node (node (lf 1564827) (lf 860268902083624972) (lf 1564827) (lf 1564827)) (node (lf 120959836651660) (lf 8707610877302113878028) (lf 120959836651660) (lf 120959836651660)) (node (lf 7852679251) (lf 945853783786258482) (lf 7852679251) (lf 7852679251)) (lf 13087506460))) (node (node (node (lf 1597587) (lf 1080980466318344216) (lf 1597587) (lf 1597587)) (node (lf 26941189349415) (lf 14965932080) (lf 26941189349415) (lf 26941189349415)) (node (lf 9003002017000365523092) (lf 8707664924895688933396) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 68727329366077) (lf 1062957271447568452) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 11745222791) (lf 927833888658145320) (lf 11745222791) (lf 11745222791)) (node (lf 3825655849) (lf 108864469598278) (lf 3825655849) (lf 3825655849)) (node (lf 1827031) (lf 882796793409601574) (lf 1827031) (lf 1827031)) (lf 3285391)) (node (node (lf 14698111123) (lf 14227865684) (lf 14698111123) (lf 14698111123)) (node (lf 1613893) (lf 765686710423339016) (lf 1613893) (lf 1613893)) (node (lf 16040943787) (lf 103359462211632) (lf 16040943787) (lf 16040943787)) (lf 3375457)) (node (node (lf 368681) (lf 122604942589964) (lf 368681) (lf 368681)) (node (lf 8781650092016033906830) (lf 909804095509233676) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8389566549) (lf 972885284000137272) (lf 8389566549) (lf 8389566549)) (lf 117660831105068))) (node (node (node (lf 2617319431) (lf 954848888547016732) (lf 2617319431) (lf 2617319431)) (node (lf 1369121227842879528) (lf 1004411580500721714) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 14564376788) (lf 846758099175309332) (lf 14564376788) (lf 14564376788)) (node (lf 141304224653501) (lf 118761349333072) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 14161191059) (lf 14362001452) (lf 14161191059) (lf 14161191059)) (node (lf 94905178124558541550665754) (lf 115461539381328) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1876131) (lf 7453286339975785627690) (lf 1876131) (lf 1876131)) (lf 3408159)) (node (node (lf 85837127663781805736230924) (lf 138555109113976) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 4765294601) (lf 7305757404690416893960) (lf 4765294601) (lf 4765294601)) (node (lf 16980484325) (lf 990900775847247920) (lf 16980484325) (lf 16980484325)) (lf 3309933)) (node (node (lf 8486322021408760414342) (lf 105013293219860) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 118211795902611) (lf 846753702739410956) (lf 118211795902611) (lf 118211795902611)) (node (lf 8121147507) (lf 9003002001051137835064) (lf 8121147507) (lf 8121147507)) (lf 1335392))) (node (node (node (lf 1138699) (lf 927827291588378652) (lf 1138699) (lf 1138699)) (node (lf 499763) (lf 1004413779926663224) (lf 499763) (lf 499763)) (node (lf 9224371956933029675162) (lf 9002902902068126203924) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2105595) (lf 134154915053672) (lf 2105595) (lf 2105595))) (node (node (lf 954848892909928580) (lf 1117024657037197356) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1548349) (lf 14967046248) (lf 1548349) (lf 1548349)) (node (lf 7315693637) (lf 891806190077001770) (lf 7315693637) (lf 7315693637)) (lf 3178801)) (node (node (lf 8117414155484147122316) (lf 1004379691844468744) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 15772278987) (lf 118756383260680) (lf 15772278987) (lf 15772278987)) (node (lf 1974385) (lf 129749620686896) (lf 1974385) (lf 1974385)) (lf 3391869)) (node (node (lf 12349415590) (lf 1004403883113906214) (lf 12349415590) (lf 12349415590)) (node (lf 64327135158341) (lf 118756651892748) (lf 64327135158341) (lf 64327135158341)) (node (lf 13872496543863466164280) (lf 8117477222917199183932) (lf 13872496543863466164280) (lf 13872496543863466164280)) (lf 85768349646872)))) (node (node (node (node (lf 1106053) (lf 786456) (lf 1106053) (lf 1106053)) (node (lf 3020251149) (lf 1062954526829281322) (lf 3020251149) (lf 3020251149)) (node (lf 121510599237781) (lf 118757188304916) (lf 121510599237781) (lf 121510599237781)) (node (lf 16980599027) (lf 9002902928456405270596) (lf 16980599027) (lf 16980599027))) (node (node (lf 10537246853) (lf 1134999473395957800) (lf 10537246853) (lf 10537246853)) (node (lf 101717107957927) (lf 107764957970500) (lf 101717107957927) (lf 101717107957927)) (node (lf 139103053766813) (lf 828753594659766310) (lf 139103053766813) (lf 139103053766813)) (lf 8658034801)) (node (node (lf 10330428896601853558792) (lf 9150666024534118629430) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 516143) (lf 666607517010395144) (lf 516143) (lf 516143)) (node (lf 7584161833) (lf 882806686598234160) (lf 7584161833) (lf 7584161833)) (lf 3440975)) (node (node (lf 1826967) (lf 105012756086796) (lf 1826967) (lf 1826967)) (node (lf 129757137633420) (lf 7231889365801174908940) (lf 129757137633420) (lf 129757137633420)) (node (lf 16443662547) (lf 1062947375842721842) (lf 16443662547) (lf 16443662547)) (lf 11275624488))) (node (node (node (lf 1409392645) (lf 1080981565829988376) (lf 1409392645) (lf 1409392645)) (node (lf 96218744414351) (lf 12818645040) (lf 96218744414351) (lf 96218744414351)) (node (lf 12618104422856248672278) (lf 7305739396888977145876) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 114852675792889672658288700) (lf 990900775847329862) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10805682313) (lf 8855392010868080934952) (lf 10805682313) (lf 10805682313)) (node (lf 66524279136281) (lf 1004423676470984774) (lf 66524279136281) (lf 66524279136281)) (node (lf 12987084341976450695200) (lf 91266445082662) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3244301)) (node (node (lf 1286173) (lf 14362083414) (lf 1286173) (lf 1286173)) (node (lf 1630279) (lf 882780298319101960) (lf 1630279) (lf 1630279)) (node (lf 1941613) (lf 1062952873400696880) (lf 1941613) (lf 1941613)) (lf 3490145)) (node (node (lf 10847144907794660253702) (lf 860278798225293332) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 7584096337) (lf 76972793659404) (lf 7584096337) (lf 7584096337)) (node (lf 139104664576213) (lf 972886383511781432) (lf 139104664576213) (lf 139104664576213)) (lf 13087653934))) (node (node (node (lf 11208302727) (lf 1134992876326191132) (lf 11208302727) (lf 11208302727)) (node (lf 102816619585683) (lf 122610043469874) (lf 102816619585683) (lf 102816619585683)) (node (lf 16644776148) (lf 8707709960891962720276) (lf 16644776148) (lf 16644776148)) (node (lf 139104127525053) (lf 14496366672) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 14161240211) (lf 16643981356) (lf 14161240211) (lf 14161240211)) (node (lf 138001394393267) (lf 120959097602128) (lf 138001394393267) (lf 138001394393267)) (node (lf 1990891) (lf 7231970447087142141994) (lf 1990891) (lf 1990891)) (lf 3178789)) (node (node (lf 103914386186381) (lf 981901273442500692) (lf 103914386186381) (lf 103914386186381)) (node (lf 7047094341) (lf 846751503716155400) (lf 7047094341) (lf 7047094341)) (node (lf 7584210991) (lf 14496170032) (lf 7584210991) (lf 7584210991)) (lf 3457393)) (node (node (lf 3825541159) (lf 118760074805268) (lf 3825541159) (lf 3825541159)) (node (lf 133605361377491) (lf 972885281047347212) (lf 133605361377491) (lf 133605361377491)) (node (lf 7986667575) (lf 7305793462074738245692) (lf 7986667575) (lf 7986667575)) (lf 16107724912))) (node (node (node (lf 9597722763) (lf 9298113862040845713436) (lf 9597722763) (lf 9597722763)) (node (lf 7852154901) (lf 105015709335608) (lf 7852154901) (lf 7852154901)) (node (lf 53332555817045) (lf 81370840432660) (lf 53332555817045) (lf 53332555817045)) (lf 2105535)) (node (node (lf 116558702747780) (lf 113261375242286) (lf 116558702747780) (lf 116558702747780)) (node (lf 33539064438813) (lf 122610311299164) (lf 33539064438813) (lf 33539064438813)) (node (lf 827461) (lf 972888581595545642) (lf 827461) (lf 827461)) (lf 3424567)) (node (node (lf 270351) (lf 105012487651336) (lf 270351) (lf 270351)) (node (lf 8634058124478159274122) (lf 118756383457288) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 62129722499121) (lf 972878686527619122) (lf 62129722499121) (lf 62129722499121)) (lf 3359103)) (node (node (lf 1400875) (lf 1004411579695415334) (lf 1400875) (lf 1400875)) (node (lf 51132995510293) (lf 9002758786880050085908) (lf 51132995510293) (lf 51132995510293)) (node (lf 136905775554745) (lf 1062952873400860732) (lf 136905775554745) (lf 136905775554745)) (lf 954855485616750616)))) (node (node (node (node (lf 1597573) (lf 963883575726948376) (lf 1597573) (lf 1597573)) (node (lf 3288702989) (lf 105015306240048) (lf 3288702989) (lf 3288702989)) (node (lf 134705007206597) (lf 1098959680723877908) (lf 134705007206597) (lf 134705007206597)) (node (lf 16846315739) (lf 107759119499332) (lf 16846315739) (lf 16846315739))) (node (node (lf 5301723147) (lf 113260972589096) (lf 5301723147) (lf 5301723147)) (node (lf 135802102669463) (lf 990899676335603775) (lf 135802102669463) (lf 135802102669463)) (node (lf 16980353181) (lf 91266444820518) (lf 16980353181) (lf 16980353181)) (lf 17249050865)) (node (node (lf 3959660571) (lf 138550948364346) (lf 3959660571) (lf 3959660571)) (node (lf 565315) (lf 747672311913824264) (lf 565315) (lf 565315)) (node (lf 7315742795) (lf 945857082320945200) (lf 7315742795) (lf 7315742795)) (lf 3162451)) (node (node (lf 1318945) (lf 1004403881369075724) (lf 1318945) (lf 1318945)) (node (lf 100949364644900102929465414) (lf 972870987395973132) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16846315731) (lf 9003074055346641010738) (lf 16846315731) (lf 16846315731)) (lf 100066497314860))) (node (node (node (lf 4630683653) (lf 138546787385368) (lf 4630683653) (lf 4630683653)) (node (lf 855780147877691534) (lf 134153237332016) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 119311441649815) (lf 972878684514353172) (lf 119311441649815) (lf 119311441649815)) (node (lf 139105067245789) (lf 990910678565617734) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 10738581644) (lf 9150666016837537234984) (lf 10738581644) (lf 10738581644)) (node (lf 66524279021593) (lf 1062972120894373958) (lf 66524279021593) (lf 66524279021593)) (node (lf 876645) (lf 846770192460939306) (lf 876645) (lf 876645)) (lf 3375385)) (node (node (lf 51129237020685) (lf 14630518874) (lf 51129237020685) (lf 51129237020685)) (node (lf 127008023109831) (lf 74773770403848) (lf 127008023109831) (lf 127008023109831)) (node (lf 13429788193594314407980) (lf 945863679390810160) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3228003)) (node (node (lf 127005338443943) (lf 1004400583371014164) (lf 127005338443943) (lf 127005338443943)) (node (lf 63228026216531) (lf 6936804511016068513804) (lf 63228026216531) (lf 63228026216531)) (node (lf 139104664461525) (lf 101162049732664) (lf 139104664461525) (lf 139104664461525)) (lf 13087752250))) (node (node (node (lf 11208417415) (lf 116558702215196) (lf 11208417415) (lf 11208417415)) (node (lf 837769598262853778) (lf 1062954527366152242) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 104576584825608357357961242) (lf 972885281584218132) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 9445872513899808129212) (lf 129749620686928) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1946361877) (lf 1080980466318344236) (lf 1946361877) (lf 1946361877)) (node (lf 138001260109995) (lf 129755190755408) (lf 138001260109995) (lf 138001260109995)) (node (lf 1990819) (lf 8117414162626811232298) (lf 1990819) (lf 1990819)) (lf 3309861)) (node (node (lf 103914386137229) (lf 1135023662652194900) (lf 103914386137229) (lf 103914386137229)) (node (lf 1477237857751449608) (lf 882780299124572168) (lf 1477237857751449608) (lf 1477237857751449608)) (node (lf 16175194319) (lf 134148203872304) (lf 16175194319) (lf 16175194319)) (lf 3309941)) (node (node (lf 57727112241161) (lf 122605479460884) (lf 57727112241161) (lf 57727112241161)) (node (lf 8043744303020015894674) (lf 8707754992490189996044) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16712130743) (lf 882808888037507132) (lf 16712130743) (lf 16712130743)) (lf 16913031292))) (node (node (node (lf 11476787339) (lf 9298140883638609985564) (lf 11476787339) (lf 11476787339)) (node (lf 958521) (lf 1099000916973879352) (lf 958521) (lf 958521)) (node (lf 51133398294557) (lf 8117513229723985657876) (lf 51133398294557) (lf 51133398294557)) (lf 2056383)) (node (node (lf 3691192343) (lf 11677728814) (lf 3691192343) (lf 3691192343)) (node (lf 8389107757) (lf 129757338239080) (lf 8389107757) (lf 8389107757)) (node (lf 134156258156740) (lf 93465468338218) (lf 134156258156740) (lf 134156258156740)) (lf 3350935)) (node (node (lf 86441664369572614215221262) (lf 1004411577682149384) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 15906611403) (lf 6936642381429482881036) (lf 15906611403) (lf 15906611403)) (node (lf 111225898279995991998988336) (lf 972880885550907442) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 10939105304)) (node (node (lf 102816082649227) (lf 105014501376038) (lf 102816082649227) (lf 102816082649227)) (node (lf 12544308438262509764628) (lf 765693305882492948) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 136905641107641) (lf 118759873118268) (lf 136905641107641) (lf 136905641107641)) (lf 119852807585816)))) (node (node (node (node (lf 1597575) (lf 1117005965339246616) (lf 1597575) (lf 1597575)) (node (lf 4094009357) (lf 107764957872176) (lf 4094009357) (lf 4094009357)) (node (lf 9003002018649834406084) (lf 7305712375291212873748) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 9298289549712696230074) (lf 8117513256112264724548) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1433743) (lf 11275075624) (lf 1433743) (lf 1433743)) (node (lf 9076653869361651925142) (lf 1098986074036666436) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 778331) (lf 828753597881057318) (lf 778331) (lf 778331)) (lf 3187075)) (node (node (lf 10537361547) (lf 136353267253326) (lf 10537361547) (lf 10537361547)) (node (lf 1614019) (lf 7231889363602151653384) (lf 1614019) (lf 1614019)) (node (lf 16846266603) (lf 1062950674377408560) (lf 16846266603) (lf 16846266603)) (lf 3424599)) (node (node (lf 1319069) (lf 1004411577950584844) (lf 1319069) (lf 1319069)) (node (lf 1071978770998051014) (lf 828739301008605196) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 2007157) (lf 9002857885863061717048) (lf 2007157) (lf 2007157)) (lf 1597484))) (node (node (node (lf 13221568645) (lf 92369446043676) (lf 13221568645) (lf 13221568645)) (node (lf 26941189365801) (lf 860290894866645042) (lf 26941189365801) (lf 26941189365801)) (node (lf 9076798002144061472918) (lf 9002839851673342902292) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 141304224719085) (lf 118760812445770) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 5570207763) (lf 12214255660) (lf 5570207763) (lf 5570207763)) (node (lf 136351858475176) (lf 118760813355082) (lf 136351858475176) (lf 136351858475176)) (node (lf 1892581) (lf 118758664699946) (lf 1892581) (lf 1892581)) (lf 3391773)) (node (node (lf 85837127537679366701088780) (lf 16643981408) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1035945575395639430) (lf 972878683709046792) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16980484331) (lf 1062957271447273520) (lf 16980484331) (lf 16980484331)) (lf 3211625)) (node (node (lf 127005875364007) (lf 1004406080929234964) (lf 127005875364007) (lf 127005875364007)) (node (lf 102158438020455122562727954) (lf 7231970430594467725324) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 1117027414004498644) (lf 990910677626093624) (lf 1117027414004498644) (lf 1117027414004498644)) (lf 14228676692))) (node (node (node (lf 2751668233) (lf 136349911810076) (lf 2751668233) (lf 2751668233)) (node (lf 8929061901273685835922) (lf 882810542673657912) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 138003407855819) (lf 891794095449096212) (lf 138003407855819) (lf 138003407855819)) (node (lf 1007735) (lf 1098993765584797778) (lf 1007735) (lf 1007735))) (node (node (lf 83418980732527781374738436) (lf 1080983764853276716) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 9224227824150620029098) (lf 122610043732050) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 7852597349) (lf 7453367404769078444074) (lf 7852597349) (lf 7852597349)) (lf 3162411)) (node (node (lf 6936696433977169445004) (lf 1135026961187078234) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 50033081278475) (lf 891787498379329544) (lf 50033081278475) (lf 50033081278475)) (node (lf 16040911055) (lf 134154915053616) (lf 16040911055) (lf 16040911055)) (lf 3449251)) (node (node (lf 3825541129) (lf 860280998456541222) (lf 3825541129) (lf 3825541129)) (node (lf 1744981) (lf 76972793921548) (lf 1744981) (lf 1744981)) (node (lf 16577781943) (lf 972886383780216892) (lf 16577781943) (lf 16577781943)) (lf 10469212184))) (node (node (node (lf 1155085) (lf 837761893560320040) (lf 1155085) (lf 1155085)) (node (lf 7852236821) (lf 118760075132988) (lf 7852236821) (lf 7852236821)) (node (lf 68725987057693) (lf 1062968269248233492) (lf 68725987057693) (lf 68725987057693)) (lf 1958111)) (node (node (lf 14429642899) (lf 113261912113206) (lf 14429642899) (lf 14429642899)) (node (lf 12685099164) (lf 1099008066416705644) (lf 12685099164) (lf 12685099164)) (node (lf 6912794663) (lf 1062942977796407338) (lf 6912794663) (lf 6912794663)) (lf 3293509)) (node (node (lf 1564833) (lf 105012488110088) (lf 1564833) (lf 1564833)) (node (lf 14832672909) (lf 8117234002149041668108) (lf 14832672909) (lf 14832672909)) (node (lf 16175186156) (lf 9002893911361545863218) (lf 16175186156) (lf 16175186156)) (lf 138546787147800)) (node (node (lf 1053937981793255562) (lf 105014769352746) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 119311307530389) (lf 801722100888240148) (lf 119311307530389) (lf 119311307530389)) (node (lf 9445854497302812229816) (lf 1062952873401057340) (lf 9445854497302812229816) (lf 9445854497302812229816)) (lf 138546786959384))))) (node (node (node (node (node (lf 90119) (lf 14227767320) (lf 90119) (lf 90119)) (node (lf 26941055131661) (lf 118760074985514) (lf 26941055131661) (lf 26941055131661)) (node (lf 134704470319253) (lf 909808493555744788) (lf 134704470319253) (lf 134704470319253)) (node (lf 8389615707) (lf 8117459212916736180292) (lf 8389615707) (lf 8389615707))) (node (node (lf 1206988891270258692) (lf 92365419544616) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 93694038668630720082395158) (lf 1099000917242314812) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 121510733455517) (lf 1098959680724336660) (lf 121510733455517) (lf 121510733455517)) (lf 8658067577)) (node (node (lf 31337759285257) (lf 136351656640566) (lf 31337759285257) (lf 31337759285257)) (node (lf 16912982172) (lf 6789068426640514777096) (lf 16912982172) (lf 16912982172)) (node (lf 15503777959) (lf 1062947375842476080) (lf 15503777959) (lf 15503777959)) (lf 3244363)) (node (node (lf 1826971) (lf 860278797688422412) (lf 1826971) (lf 1826971)) (node (lf 129755929673868) (lf 765688905688498188) (lf 129755929673868) (lf 129755929673868)) (node (lf 7718199347) (lf 118759201833010) (lf 7718199347) (lf 7718199347)) (lf 927848736091652124))) (node (node (node (lf 7158066364012550996100) (lf 1117009263874179096) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26941189316623) (lf 14497079344) (lf 26941189316623) (lf 26941189316623)) (node (lf 9003002018649834291348) (lf 9002812830075578630164) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 68727329235005) (lf 1098986069003403332) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 13892706439) (lf 8855364989270316662824) (lf 13892706439) (lf 13892706439)) (node (lf 3825655833) (lf 122608834707526) (lf 3825655833) (lf 3825655833)) (node (lf 1827023) (lf 891803991053746214) (lf 1827023) (lf 1827023)) (lf 3293443)) (node (node (lf 12550627467) (lf 131955623329876) (lf 12550627467) (lf 12550627467)) (node (lf 11953940565910645915652) (lf 8707628889501600137224) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16846250155) (lf 118759872757808) (lf 16846250155) (lf 16846250155)) (lf 3408225)) (node (node (lf 1315106069726691332) (lf 1062954524816015372) (lf 1315106069726691332) (lf 1315106069726691332)) (node (lf 6510223439) (lf 76971183046668) (lf 6510223439) (lf 6510223439)) (node (lf 112434676557187077582389332) (lf 882806689014251576) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (lf 138549404860460))) (node (node (node (lf 4765048839) (lf 981870486713892892) (lf 4765048839) (lf 4765048839)) (node (lf 11216124826914795126824) (lf 105015306485810) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 136354006221012) (lf 972880883537641492) (lf 136354006221012) (lf 136354006221012)) (node (lf 139104664527069) (lf 990907372917112912) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 12013723795) (lf 14630469676) (lf 12013723795) (lf 12013723795)) (node (lf 94905178124557991190806554) (lf 122609640030288) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1925351) (lf 9002812842170206535722) (lf 1925351) (lf 1925351)) (lf 3440927)) (node (node (lf 86322065875085) (lf 981897974907617358) (lf 86322065875085) (lf 86322065875085)) (node (lf 7047094343) (lf 846751502105542664) (lf 7047094343) (lf 7047094343)) (node (lf 1135039063399416036) (lf 108858631045168) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3342701)) (node (node (lf 8486322024707295297670) (lf 122605479264276) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 133605361361107) (lf 8707709956493916209164) (lf 133605361361107) (lf 133605361361107)) (node (lf 8121147495) (lf 1062950674377801784) (lf 8121147495) (lf 8121147495)) (lf 1597536))) (node (node (node (lf 2885787659) (lf 8855364982673246896156) (lf 2885787659) (lf 2885787659)) (node (lf 4094058517) (lf 1004418177973239864) (lf 4094058517) (lf 4094058517)) (node (lf 9224371956933029609626) (lf 9002920916466635718676) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2105591) (lf 1062970465587101788) (lf 2105591) (lf 2105591))) (node (node (lf 116558702747794) (lf 1135039055815114796) (lf 116558702747794) (lf 116558702747794)) (node (lf 4094124077) (lf 129756869156972) (lf 4094124077) (lf 4094124077)) (node (lf 893029) (lf 891806191687614506) (lf 893029) (lf 893029)) (lf 3211569)) (node (node (lf 8117414157133615890572) (lf 860268901815189512) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 13893197963) (lf 74773770665992) (lf 13893197963) (lf 13893197963)) (node (lf 62129856913457) (lf 134148204068912) (lf 62129856913457) (lf 62129856913457)) (lf 3416479)) (node (node (lf 11342758024) (lf 860290894061338662) (lf 11342758024) (lf 11342758024)) (node (lf 46734814781461) (lf 1062968268711362572) (lf 46734814781461) (lf 46734814781461)) (node (lf 13872528070710259417144) (lf 118759872921660) (lf 13872528070710259417144) (lf 13872528070710259417144)) (lf 1134992876326060056)))) (node (node (node (node (lf 1138821) (lf 16107044888) (lf 1138821) (lf 1138821)) (node (lf 7315234859) (lf 1062972119015325738) (lf 7315234859) (lf 7315234859)) (node (lf 134704738771141) (lf 990873288056373268) (lf 134704738771141) (lf 134704738771141)) (node (lf 16980599019) (lf 8117477227315245695044) (lf 16980599019) (lf 16980599019))) (node (node (lf 1155205) (lf 95668786282536) (lf 1155205) (lf 1155205)) (node (lf 101717107957911) (lf 122608700489796) (lf 101717107957911) (lf 101717107957911)) (node (lf 16980353237) (lf 846767993437683750) (lf 16980353237) (lf 16980353237)) (lf 8658034785)) (node (node (lf 10330428900450345598984) (lf 113262180548666) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1564859) (lf 666607518621007880) (lf 1564859) (lf 1564859)) (node (lf 8121032745) (lf 891813885987192880) (lf 8121032745) (lf 8121032745)) (lf 3457359)) (node (node (lf 1564815) (lf 122604942131212) (lf 1564815) (lf 1564815)) (node (lf 1695823) (lf 7305676342096147333132) (lf 1695823) (lf 1695823)) (node (lf 16443662515) (lf 1098976173398556722) (lf 16443662515) (lf 16443662515)) (lf 13087604776))) (node (node (node (lf 106501) (lf 119853210615832) (lf 106501) (lf 106501)) (node (lf 131403384971431) (lf 14966128688) (lf 131403384971431) (lf 131403384971431)) (node (lf 12618104422856248573974) (lf 7453313349478921994260) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 114852675792889672121417788) (lf 108858631127110) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 87970460827784) (lf 9298113868637915480104) (lf 87970460827784) (lf 87970460827784)) (node (lf 3825541145) (lf 108864469794886) (lf 3825541145) (lf 3825541145)) (node (lf 106390194929471084095471648) (lf 1062940778772955174) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 3293453)) (node (node (lf 51129237069845) (lf 131955757547606) (lf 51129237069845) (lf 51129237069845)) (node (lf 5839118407) (lf 891787497708060680) (lf 5839118407) (lf 5839118407)) (node (lf 68727060930605) (lf 1098981670956531760) (lf 68727060930605) (lf 68727060930605)) (lf 3514795)) (node (node (lf 10847144912192706764806) (lf 860280997248581652) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 1513271053890756686) (lf 1062926485121531916) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 139104933028069) (lf 891813888269008952) (lf 139104933028069) (lf 139104933028069)) (lf 12215148598))) (node (node (node (lf 13355786375) (lf 95667980976156) (lf 13355786375) (lf 13355786375)) (node (lf 133603213631667) (lf 990896933328093234) (lf 133603213631667) (lf 133603213631667)) (node (lf 1794139) (lf 9002857866071852417044) (lf 1794139) (lf 1794139)) (node (lf 9445872513900345131228) (lf 129756868477008) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 14161436819) (lf 16912449580) (lf 14161436819) (lf 14161436819)) (node (lf 103916399583387) (lf 122610311200848) (lf 103916399583387) (lf 103916399583387)) (node (lf 1925315) (lf 7453331375972059414570) (lf 1925315) (lf 1925315)) (lf 3195173)) (node (node (lf 103914654638229) (lf 8855419056655101018196) (lf 103914654638229) (lf 103914654638229)) (node (lf 5436383241) (lf 8707709954294892953608) (lf 5436383241) (lf 5436383241)) (node (lf 7449731119) (lf 120952453726256) (lf 7449731119) (lf 7449731119)) (lf 3482023)) (node (node (lf 2751782921) (lf 122610043224084) (lf 2751782921) (lf 2751782921)) (node (lf 120410953375891) (lf 8707745985290935238668) (lf 120410953375891) (lf 120410953375891)) (node (lf 16712130803) (lf 882808886426894396) (lf 16712130803) (lf 16712130803)) (lf 16644333688))) (node (node (node (lf 10403029131) (lf 8043744272225569259548) (lf 10403029131) (lf 10403029131)) (node (lf 499769) (lf 122607895380024) (lf 499769) (lf 499769)) (node (lf 68725987057755) (lf 1062930883168305172) (lf 68725987057755) (lf 68725987057755)) (lf 2056439)) (node (node (lf 1237015) (lf 116559910174766) (lf 1237015) (lf 1237015)) (node (lf 68723570860077) (lf 1062970471157170268) (lf 68723570860077) (lf 68723570860077)) (node (lf 16443613413) (lf 909820590197129258) (lf 16443613413) (lf 16443613413)) (lf 3506487)) (node (node (lf 221207) (lf 1004403881100640264) (lf 221207) (lf 221207)) (node (lf 14832722117) (lf 1062924286098735112) (lf 14832722117) (lf 14832722117)) (node (lf 70926084153393) (lf 9002839868166017318962) (lf 70926084153393) (lf 70926084153393)) (lf 3383707)) (node (node (lf 32438747504683) (lf 909832139229970470) (lf 32438747504683) (lf 32438747504683)) (node (lf 64327672045589) (lf 765693303735009300) (lf 64327672045589) (lf 64327672045589)) (node (lf 136905775325369) (lf 1098981670956695612) (lf 136905775325369) (lf 136905775325369)) (lf 1080956277062172696)))) (node (node (node (node (lf 1138823) (lf 981897974504865816) (lf 1138823) (lf 1138823)) (node (lf 7315267629) (lf 122607492284464) (lf 7315267629) (lf 7315267629)) (node (lf 121510330671253) (lf 6789203541226405904404) (lf 121510330671253) (lf 121510330671253)) (node (lf 16846315707) (lf 1062957271447371844) (lf 16846315707) (lf 16846315707))) (node (node (lf 5301985295) (lf 116559507521576) (lf 5301985295) (lf 5301985295)) (node (lf 100617327796375) (lf 1004423676336767044) (lf 100617327796375) (lf 100617327796375)) (node (lf 1135028616763703452) (lf 1098969576328527910) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 17249018097)) (node (node (lf 6107144219) (lf 116562057658446) (lf 6107144219) (lf 6107144219)) (node (lf 581699) (lf 8707610875103090622472) (lf 581699) (lf 581699)) (node (lf 7315742763) (lf 118759604289584) (lf 7315742763) (lf 7315742763)) (lf 3277139)) (node (node (lf 2214830105) (lf 1004406080392364044) (lf 2214830105) (lf 2214830105)) (node (lf 100949364644900102929465358) (lf 765688909446594572) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16846315699) (lf 846777890384609336) (lf 16846315699) (lf 16846315699)) (lf 107214597963820))) (node (node (node (lf 565253) (lf 1117024657037197336) (lf 565253) (lf 565253)) (node (lf 1071961176664260774) (lf 134155384815664) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 9076798002144061571270) (lf 8117396136133673811988) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 139105067245757) (lf 118760544206918) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 10738581640) (lf 9298239969427482083368) (lf 10738581640) (lf 10738581640)) (node (lf 136901614297257) (lf 1098987173548294214) (lf 136901614297257) (lf 136901614297257)) (node (lf 876647) (lf 882798990016774186) (lf 876647) (lf 876647)) (lf 3408153)) (node (node (lf 51131384569877) (lf 131956025983066) (lf 51131384569877) (lf 51131384569877)) (node (lf 1035945575865442498) (lf 1062924286098276360) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 13429788191944845590572) (lf 118760409694256) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3260771)) (node (node (lf 100616656707719) (lf 860288693830090772) (lf 100616656707719) (lf 100616656707719)) (node (lf 50033618214931) (lf 972878683977482252) (lf 50033618214931) (lf 50033618214931)) (node (lf 9298276040563618513108) (lf 1062950674377605176) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 102265520914490))) (node (node (node (lf 13355901063) (lf 119857237147676) (lf 13355901063) (lf 13355901063)) (node (lf 1089973376620322978) (lf 1098983324385181746) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 121510733439179) (lf 8117450179329202356244) (lf 121510733439179) (lf 121510733439179)) (node (lf 9335178535360133824700) (lf 134148204068944) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 46731190542357) (lf 1117009263874179116) (lf 46731190542357) (lf 46731190542357)) (node (lf 138001260109979) (lf 129757338239056) (lf 138001260109979) (lf 138001260109979)) (node (lf 8929278100447367282850) (lf 846770195413827626) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3326245)) (node (node (lf 121506572181645) (lf 9150666041026793046100) (lf 121506572181645) (lf 121506572181645)) (node (lf 1477237857751433224) (lf 972885280778911752) (lf 1477237857751433224) (lf 1477237857751433224)) (node (lf 16175194287) (lf 1098993765584617520) (lf 16175194287) (lf 16175194287)) (lf 3252619)) (node (node (lf 3825606697) (lf 1062954525352886292) (lf 3825606697) (lf 3825606697)) (node (lf 8929188018558074372242) (lf 9002920912068589207564) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577880279) (lf 8707746011679214305340) (lf 16577880279) (lf 16577880279)) (lf 119859854442586))) (node (node (node (lf 11476885643) (lf 1080949679992864796) (lf 11476885643) (lf 11476885643)) (node (lf 7852204053) (lf 882810542942093372) (lf 7852204053) (lf 7852204053)) (node (lf 68725718605853) (lf 9002956945263654748180) (lf 68725718605853) (lf 68725718605853)) (lf 2023663)) (node (node (lf 5838675991) (lf 131953073193006) (lf 5838675991) (lf 5838675991)) (node (lf 8389107741) (lf 134153237332072) (lf 8389107741) (lf 8389107741)) (node (lf 1892455) (lf 1062942977796210730) (lf 1892455) (lf 1892455)) (lf 3547567)) (node (node (lf 1319067) (lf 122604673957896) (lf 1319067) (lf 1319067)) (node (lf 14832722061) (lf 7453151215494289850380) (lf 14832722061) (lf 14832722061)) (node (lf 111225898279995991730552880) (lf 8117414167024857743410) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 13086588952)) (node (node (lf 129205167055019) (lf 1062954526560845862) (lf 129205167055019) (lf 129205167055019)) (node (lf 121510599237843) (lf 8117333085738890510356) (lf 121510599237843) (lf 121510599237843)) (node (lf 141303956054201) (lf 1062968271932588092) (lf 141303956054201) (lf 141303956054201)) (lf 6442811416)))) (node (node (node (node (lf 1204363) (lf 1135020364117164056) (lf 1204363) (lf 1204363)) (node (lf 7315365933) (lf 108864469516336) (lf 7315365933) (lf 7315365933)) (node (lf 8117540287063797563540) (lf 801722102901522452) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 2072701) (lf 945863680867319876) (lf 2072701) (lf 2072701))) (node (node (lf 1695887) (lf 131952670539816) (lf 1695887) (lf 1695887)) (node (lf 9076653869361651826838) (lf 1099000917779185732) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 778327) (lf 846767994779959334) (lf 778327) (lf 778327)) (lf 3219847)) (node (node (lf 12550643867) (lf 138552290541646) (lf 12550643867) (lf 12550643867)) (node (lf 1630403) (lf 7305676339897124077576) (lf 1630403) (lf 1630403)) (node (lf 15906726091) (lf 1098979471933243440) (lf 15906726091) (lf 15906726091)) (lf 3391835)) (node (node (lf 1368227) (lf 118760074739724) (lf 1368227) (lf 1368227)) (node (lf 999912930287337614) (lf 846753699786522636) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 68727597867093) (lf 7305793459875714990136) (lf 68727597867093) (lf 68727597867093)) (lf 113260637044780))) (node (node (node (lf 10000375941) (lf 8043537106642709839900) (lf 10000375941) (lf 10000375941)) (node (lf 62125695688749) (lf 1004406082942500914) (lf 62125695688749) (lf 62125695688749)) (node (lf 9076798001593970114710) (lf 7231970434992514236436) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141304224719069) (lf 111057654382666) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 10134659219) (lf 12482723884) (lf 10134659219) (lf 10134659219)) (node (lf 136351858475176) (lf 1004423676739420234) (lf 136351858475176) (lf 136351858475176)) (node (lf 1925349) (lf 990885382684278826) (lf 1925349) (lf 1925349)) (lf 3490077)) (node (node (lf 85837127663781805736280084) (lf 16912449632) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 8486466157489704943750) (lf 828737105206640648) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 139104396091621) (lf 1098986069003108400) (lf 139104396091621) (lf 139104396091621)) (lf 3342697)) (node (node (lf 6715398561535624495238) (lf 882810540257738772) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 102158438020456222074355730) (lf 7305757406889440149516) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 1135041812513980628) (lf 118759604682808) (lf 1135041812513980628) (lf 1135041812513980628)) (lf 14362894422))) (node (node (node (lf 11342520455) (lf 138548935098396) (lf 11342520455) (lf 11342520455)) (node (lf 4094107699) (lf 1004410481391730744) (lf 4094107699) (lf 4094107699)) (node (lf 138003407855771) (lf 972886381095862292) (lf 138003407855771) (lf 138003407855771)) (node (lf 1007727) (lf 120960775422044) (lf 1007727) (lf 1007727))) (node (node (lf 117108525670547) (lf 1135026961187029036) (lf 117108525670547) (lf 117108525670547)) (node (lf 9224227824150620029082) (lf 990907379560972370) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7047258181) (lf 882798990822244394) (lf 7047258181) (lf 7047258181)) (lf 3195179)) (node (node (lf 8117288054694580748428) (lf 9298239996915272777818) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12175328513094792527882) (lf 972886380290555912) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16040911023) (lf 120953259130928) (lf 16040911023) (lf 16040911023)) (lf 3506553)) (node (node (lf 7046897705) (lf 860285396503117862) (lf 7046897705) (lf 7046897705)) (node (lf 51132995625029) (lf 1062926485121794060) (lf 51132995625029) (lf 51132995625029)) (node (lf 16577650871) (lf 8117459208518689669180) (lf 16577650871) (lf 16577650871)) (lf 927827290380009496))) (node (node (node (lf 1206980094170578948) (lf 11274649640) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 958485) (lf 122610043551804) (lf 958485) (lf 958485)) (node (lf 68725718556701) (lf 1098997066267262996) (lf 68725718556701) (lf 68725718556701)) (lf 1958079)) (node (node (lf 12282159239) (lf 116560447045686) (lf 12282159239) (lf 12282159239)) (node (lf 16912982202) (lf 6272523563778688778248) (lf 16912982202) (lf 16912982202)) (node (lf 16040911047) (lf 9003074050948594499626) (lf 16040911047) (lf 16040911047)) (lf 3342661)) (node (node (lf 1826977) (lf 122604674154504) (lf 1826977) (lf 1826977)) (node (lf 15906414733) (lf 666609717644263436) (lf 15906414733) (lf 15906414733)) (node (lf 17181843694) (lf 8707755013380910923826) (lf 17181843694) (lf 17181843694)) (lf 89620667007004)) (node (node (lf 1053944578863022218) (lf 860285396771553322) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 134705007206611) (lf 828743699055116308) (lf 134705007206611) (lf 134705007206611)) (node (lf 1121531563521802424) (lf 1098981670956892220) (lf 1121531563521802424) (lf 1121531563521802424)) (lf 11677319192))))) (node (node (node (node (node (lf 155659) (lf 14362001432) (lf 155659) (lf 155659)) (node (lf 59926672416811) (lf 1004423674591936554) (lf 59926672416811) (lf 59926672416811)) (node (lf 121510599237829) (lf 81369229557780) (lf 121510599237829) (lf 121510599237829)) (node (lf 8389615675) (lf 891820485338775620) (lf 8389615675) (lf 8389615675))) (node (node (lf 10537246859) (lf 1080956277062205480) (lf 10537246859) (lf 10537246859)) (node (lf 93696104730989123407855638) (lf 891820491177246788) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16980353243) (lf 9003074038853966594068) (lf 16980353243) (lf 16980353243)) (lf 8658067569)) (node (node (lf 10330320810210796666888) (lf 138550679928886) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 516155) (lf 6936642379230459625480) (lf 516155) (lf 516155)) (node (lf 1108016365720617126) (lf 1098976173398310960) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3293515)) (node (node (lf 1237135) (lf 1004393985764278284) (lf 1237135) (lf 1237135)) (node (lf 129757137682572) (lf 6789167508031340363788) (lf 129757137682572) (lf 129757137682572)) (node (lf 16577896691) (lf 990889780731052082) (lf 16577896691) (lf 16577896691)) (lf 107212853477404))) (node (node (node (lf 1089541) (lf 1135023662652096536) (lf 1089541) (lf 1089541)) (node (lf 61026049810471) (lf 14967046192) (lf 61026049810471) (lf 61026049810471)) (node (lf 1761367) (lf 6936804515414115024916) (lf 1761367) (lf 1761367)) (node (lf 114852675792889672658419804) (lf 8117477228414757322822) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 13892968591) (lf 8043735271623384268840) (lf 13892968591) (lf 13892968591)) (node (lf 8120639543) (lf 1004418178912763974) (lf 8120639543) (lf 8120639543)) (node (lf 12987084341976450695248) (lf 891803992664358950) (lf 12987084341976450695248) (lf 12987084341976450695248)) (lf 3318163)) (node (node (lf 14698111115) (lf 136353669906516) (lf 14698111115) (lf 14698111115)) (node (lf 15369674949) (lf 828737101985349640) (lf 15369674949) (lf 15369674949)) (node (lf 15772246187) (lf 990895278289027120) (lf 15772246187) (lf 15772246187)) (lf 3440993)) (node (node (lf 1368103) (lf 1098983321835044876) (lf 1368103) (lf 1368103)) (node (lf 7583965263) (lf 118756651433996) (lf 7583965263) (lf 7583965263)) (node (lf 139104933028083) (lf 9002893914660080746552) (lf 139104933028083) (lf 139104933028083)) (lf 138551552344108))) (node (node (node (lf 9597689991) (lf 85768349777948) (lf 9597689991) (lf 9597689991)) (node (lf 1466419) (lf 945860937054306354) (lf 1466419) (lf 1466419)) (node (lf 136354006221012) (lf 8117414150532183326740) (lf 136354006221012) (lf 136354006221012)) (node (lf 139104664527037) (lf 1098993765584617552) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 14161207443) (lf 786476) (lf 14161207443) (lf 14161207443)) (node (lf 103916399648939) (lf 14497079376) (lf 103916399648939) (lf 103916399648939)) (node (lf 1990887) (lf 972878685990748202) (lf 1990887) (lf 1990887)) (lf 3490079)) (node (node (lf 103914386186389) (lf 9150666037728258162766) (lf 103914386186389) (lf 103914386186389)) (node (lf 5436399625) (lf 7748479262460251439112) (lf 5436399625) (lf 5436399625)) (node (lf 1957999) (lf 111056043720752) (lf 1957999) (lf 1957999)) (lf 3285391)) (node (node (lf 1384489) (lf 945860935041040404) (lf 1384489) (lf 1384489)) (node (lf 120410819158163) (lf 9002857861673805905932) (lf 120410819158163) (lf 120410819158163)) (node (lf 8121147479) (lf 1098979471933636664) (lf 8121147479) (lf 8121147479)) (lf 16107462768))) (node (node (node (lf 5033271307) (lf 954848889352650780) (lf 5033271307) (lf 5033271307)) (node (lf 417813) (lf 118760075100216) (lf 417813) (lf 417813)) (node (lf 9224371956382669815962) (lf 118757188567060) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2105583) (lf 1099008059235991656) (lf 2105583) (lf 2105583))) (node (node (lf 116558232961156) (lf 100067235512366) (lf 116558232961156) (lf 116558232961156)) (node (lf 4094124061) (lf 134154915668084) (lf 4094124061) (lf 4094124061)) (node (lf 7852564549) (lf 8707755008982864412714) (lf 7852564549) (lf 7852564549)) (lf 3424565)) (node (node (lf 270363) (lf 1004384089891045384) (lf 270363) (lf 270363)) (node (lf 14698504331) (lf 1062924286098538504) (lf 14698504331) (lf 14698504331)) (node (lf 62129722695761) (lf 6936804531906789441586) (lf 62129722695761) (lf 62129722695761)) (lf 3506557)) (node (node (lf 101166412513416) (lf 1004406082137194534) (lf 101166412513416) (lf 101166412513416)) (node (lf 64327135158293) (lf 1062926485121990668) (lf 64327135158293) (lf 64327135158293)) (node (lf 13872528070710125199416) (lf 990895278289190972) (lf 13872528070710125199416) (lf 13872528070710125199416)) (lf 92361929850904)))) (node (node (node (node (lf 1204357) (lf 16643981336) (lf 1204357) (lf 1204357)) (node (lf 59926403964941) (lf 1098983323848310826) (lf 59926403964941) (lf 59926403964941)) (node (lf 119311307415701) (lf 81370840170516) (lf 119311307415701) (lf 119311307415701)) (node (lf 16980599003) (lf 118760409792580) (lf 16980599003) (lf 16980599003))) (node (node (lf 1286285) (lf 100066832859176) (lf 1286285) (lf 1286285)) (node (lf 135802102669491) (lf 1004418178778546244) (lf 135802102669491) (lf 135802102669491)) (node (lf 14832803997) (lf 91264834207782) (lf 14832803997) (lf 14832803997)) (lf 8657969249)) (node (node (lf 10330428900450345582600) (lf 12483035194) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 1564855) (lf 9002677715489687502856) (lf 1564855) (lf 1564855)) (node (lf 108807751488355205487820840) (lf 909828284765110320) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3490127)) (node (node (lf 1826959) (lf 860285394758287372) (lf 1826959) (lf 1826959)) (node (lf 44535523139655) (lf 7453250294686092181516) (lf 44535523139655) (lf 44535523139655)) (node (lf 16577880275) (lf 1098997068280528946) (lf 16577880275) (lf 16577880275)) (lf 95668450738220))) (node (node (node (lf 4630618117) (lf 1117012562409111576) (lf 4630618117) (lf 4630618117)) (node (lf 131403384971407) (lf 129755190755376) (lf 131403384971407) (lf 131403384971407)) (node (lf 119311441748167) (lf 828743700665794580) (lf 119311441748167) (lf 119311441748167)) (node (lf 114852675792886373586534460) (lf 1062958370958999622) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 87970460827784) (lf 8855419032465845207080) (lf 87970460827784) (lf 87970460827784)) (node (lf 8120639529) (lf 122608834904134) (lf 8120639529) (lf 8120639529)) (node (lf 12987084341976450596896) (lf 118758396723238) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 3326221)) (node (node (lf 51129505521685) (lf 136353804124246) (lf 51129505521685) (lf 51129505521685)) (node (lf 56630687948871) (lf 74772159791112) (lf 56630687948871) (lf 56630687948871)) (node (lf 110016824881924623630630956) (lf 891820483057057840) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3539297)) (node (node (lf 100617059377319) (lf 105013292957716) (lf 100617059377319) (lf 100617059377319)) (node (lf 1728595) (lf 801717704855011340) (lf 1728595) (lf 1728595)) (node (lf 139104933028053) (lf 972888582535069752) (lf 139104933028053) (lf 139104933028053)) (lf 13087719478))) (node (node (node (lf 11208351879) (lf 102265050841116) (lf 11208351879) (lf 11208351879)) (node (lf 133602945163411) (lf 105015306682418) (lf 133602945163411) (lf 133602945163411)) (node (lf 51133398278219) (lf 882786896194338836) (lf 51133398278219) (lf 51133398278219)) (node (lf 9445872513900345131196) (lf 134154915053648) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 7748434236364146507923) (lf 113256140750892) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 138001394393259) (lf 12818645072) (lf 138001394393259) (lf 138001394393259)) (node (lf 1925283) (lf 846770193803214890) (lf 1925283) (lf 1925283)) (lf 3227941)) (node (node (lf 121506840682645) (lf 9298140914424935563348) (lf 121506840682645) (lf 121506840682645)) (node (lf 7046995977) (lf 9002857859474782650376) (lf 7046995977) (lf 7046995977)) (node (lf 16175194347) (lf 6979977264) (lf 16175194347) (lf 16175194347)) (lf 3506545)) (node (node (lf 7046766631) (lf 990896931314827284) (lf 7046766631) (lf 7046766631)) (node (lf 133605092909203) (lf 891789697402585100) (lf 133605092909203) (lf 133605092909203)) (node (lf 16712130791) (lf 7748515319844572790844) (lf 16712130791) (lf 16712130791)) (lf 16644595832))) (node (node (node (lf 11476770955) (lf 981870487116922908) (lf 11476770955) (lf 11476770955)) (node (lf 7852236857) (lf 1062972119954849848) (lf 7852236857) (lf 7852236857)) (node (lf 53332555816989) (lf 1098959680724140052) (lf 53332555816989) (lf 53332555816989)) (lf 2056431)) (node (node (lf 1677910035) (lf 117659421818926) (lf 1677910035) (lf 1677910035)) (node (lf 68723570860061) (lf 1062972122370768988) (lf 68723570860061) (lf 68723570860061)) (node (lf 15906676933) (lf 9002920928561263624234) (lf 15906676933) (lf 15906676933)) (lf 3522871)) (node (node (lf 221199) (lf 882810539452432392) (lf 221199) (lf 221199)) (node (lf 15906463941) (lf 666609713886167052) (lf 15906463941) (lf 15906463941)) (node (lf 62129454063665) (lf 7231970451485188653106) (lf 62129454063665) (lf 62129454063665)) (lf 3506559)) (node (node (lf 10994736874783114616842) (lf 1004418176765280294) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 64327135043605) (lf 6789167512429386874900) (lf 64327135043605) (lf 64327135043605)) (node (lf 141303956283609) (lf 945859282820808764) (lf 141303956283609) (lf 141303956283609)) (lf 360472)))) (node (node (node (node (lf 1204359) (lf 113256140750872) (lf 1204359) (lf 1204359)) (node (lf 33538393350157) (lf 105015708942384) (lf 33538393350157) (lf 33538393350157)) (node (lf 134705007206549) (lf 6936777493816350752788) (lf 134705007206549) (lf 134705007206549)) (node (lf 16846250171) (lf 1098986069003206724) (lf 16846250171) (lf 16846250171))) (node (node (lf 1171595) (lf 117659019165736) (lf 1171595) (lf 1171595)) (node (lf 135801968418983) (lf 122608700686404) (lf 135801968418983) (lf 135801968418983)) (node (lf 1826911) (lf 9002812839971183280166) (lf 1826911) (lf 1826911)) (lf 141304157634800)) (node (node (lf 6107389979) (lf 13825212494) (lf 6107389979) (lf 6107389979)) (node (lf 614467) (lf 765686706665242632) (lf 614467) (lf 614467)) (node (lf 7181262891) (lf 990893079265738800) (lf 7181262891) (lf 7181262891)) (lf 3424597)) (node (node (lf 6509830173) (lf 882810539720867852) (lf 6509830173) (lf 6509830173)) (node (lf 100949364644900102929432590) (lf 8707628891700623392780) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16309182643) (lf 972880885953560632) (lf 16309182643) (lf 16309182643)) (lf 102265520603180))) (node (node (node (lf 9463472261) (lf 756690502258327580) (lf 9463472261) (lf 9463472261)) (node (lf 1071961176664260750) (lf 860288695843356722) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 8191327264458147414166) (lf 828743702276407316) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 139105067180253) (lf 1062958370959196230) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 10738565256) (lf 11677319212) (lf 10738565256) (lf 10738565256)) (node (lf 12416630952) (lf 1099000917913403462) (lf 12416630952) (lf 12416630952)) (node (lf 942187) (lf 909820588183650346) (lf 942187) (lf 942187)) (lf 3424537)) (node (node (lf 51131384569869) (lf 138553095848026) (lf 51131384569869) (lf 51131384569869)) (node (lf 963883583311200390) (lf 6936777487219280986120) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 13429788193594314358828) (lf 990899676335603760) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3309923)) (node (node (lf 127005875314855) (lf 1004403881905946644) (lf 127005875314855) (lf 127005875314855)) (node (lf 102158438020456222141603906) (lf 8707691942095406694412) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 1135043461982863588) (lf 1098979471933440056) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 1080966176089964602))) (node (node (node (lf 13356032135) (lf 10469769244) (lf 13356032135) (lf 13356032135)) (node (lf 1089971177395601554) (lf 1099000916571226162) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 138003542139091) (lf 882786897804951572) (lf 138003542139091) (lf 138003542139091)) (node (lf 9445872510601273245884) (lf 1099008059235991632) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 5704458261) (lf 1135023662652096556) (lf 5704458261) (lf 5704458261)) (node (lf 138001260044443) (lf 134153237332048) (lf 138001260044443) (lf 138001260044443)) (node (lf 1876069) (lf 8707709972986590625834) (lf 1876069) (lf 1876069)) (lf 3162407)) (node (node (lf 121508719730837) (lf 1080983764853325914) (lf 121508719730837) (lf 121508719730837)) (node (lf 1663051) (lf 882780300735184904) (lf 1663051) (lf 1663051)) (node (lf 16040943823) (lf 14496366640) (lf 16040943823) (lf 16040943823)) (lf 3375481)) (node (node (lf 3288670217) (lf 1098983322371915796) (lf 3288670217) (lf 3288670217)) (node (lf 8929206032956583854226) (lf 118756651696140) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16577880247) (lf 9002893916859104002108) (lf 16577880247) (lf 16577880247)) (lf 138551552344160))) (node (node (node (lf 13624500363) (lf 1134992876326617116) (lf 13624500363) (lf 13624500363)) (node (lf 499733) (lf 891817742196850748) (lf 499733) (lf 499733)) (node (lf 68725987057749) (lf 990910675210174484) (lf 68725987057749) (lf 68725987057749)) (lf 2023647)) (node (node (lf 5838921751) (lf 136351119769646) (lf 5838921751) (lf 5838921751)) (node (lf 68723570745373) (lf 134155384815720) (lf 68723570745373) (lf 68723570745373)) (node (lf 7047274567) (lf 1062968270724628522) (lf 7047274567) (lf 7047274567)) (lf 3178821)) (node (node (lf 1319063) (lf 122610043125768) (lf 1319063) (lf 1319063)) (node (lf 15906463885) (lf 666609716033650700) (lf 15906463885) (lf 15906463885)) (node (lf 140753663541484) (lf 846774593460338738) (lf 140753663541484) (lf 140753663541484)) (lf 1335320)) (node (node (lf 837765199679471754) (lf 1098983323579875366) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 119311307530437) (lf 8707628896098669903892) (lf 119311307530437) (lf 119311307530437)) (node (lf 1153058410315284696) (lf 1098997068951617596) (lf 1153058410315284696) (lf 1153058410315284696)) (lf 131948911886360)))) (node (node (node (node (lf 1335435) (lf 981901273039798296) (lf 1335435) (lf 1335435)) (node (lf 7315234829) (lf 122608834625584) (lf 7315234829) (lf 7315234829)) (node (lf 9003002018649834406036) (lf 972875385979420692) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 70926889558109) (lf 990910678431400004) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 11745222795) (lf 136350717116456) (lf 11745222795) (lf 11745222795)) (node (lf 9076653868811560468630) (lf 909835989198389318) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 778319) (lf 8117414160427787976742) (lf 778319) (lf 778319)) (lf 3227907)) (node (node (lf 14698127515) (lf 117661971955796) (lf 14698127515) (lf 14698127515)) (node (lf 1663171) (lf 7453250292487068925960) (lf 1663171) (lf 1663171)) (node (lf 15906726059) (lf 882808885621522480) (lf 15906726059) (lf 15906726059)) (lf 3277149)) (node (node (lf 1400995) (lf 122610043158540) (lf 1400995) (lf 1400995)) (node (lf 1071978770998050958) (lf 882782497342357516) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 8389599349) (lf 882806687403638840) (lf 8389599349) (lf 8389599349)) (lf 113262784528428))) (node (node (node (lf 13221601413) (lf 8855193845887406506012) (lf 13221601413) (lf 13221601413)) (node (lf 62125695688745) (lf 882810542271004722) (lf 62125695688745) (lf 62125695688745)) (node (lf 136903762043093) (lf 7305757411287486660628) (lf 136903762043093) (lf 136903762043093)) (node (lf 141304224719037) (lf 1098989367538090058) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 10403094675) (lf 13825065004) (lf 10403094675) (lf 10403094675)) (node (lf 16644513960) (lf 122609103339594) (lf 16644513960) (lf 16644513960)) (node (lf 1990885) (lf 93465468076074) (lf 1990885) (lf 1990885)) (lf 3522845)) (node (node (lf 85837127663781805736280076) (lf 136355548954736) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 5436399685) (lf 9002839845076273135624) (lf 5436399685) (lf 5436399685)) (node (lf 16175177957) (lf 108857020432432) (lf 16175177957) (lf 16175177957)) (lf 3178861)) (node (node (lf 8486322024707362447522) (lf 1004410478975811604) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 120410953392339) (lf 846753701128798220) (lf 120410953392339) (lf 120410953392339)) (node (lf 1135043461982748884) (lf 1062968271664152632) (lf 1135043461982748884) (lf 1135043461982748884)) (lf 14631067738))) (node (node (node (lf 11342520453) (lf 7822347314543632957468) (lf 11342520453) (lf 11342520453)) (node (lf 466995) (lf 891817741928415288) (lf 466995) (lf 466995)) (node (lf 9224371956933029675210) (lf 8117459186528457113620) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 974959) (lf 1098999269853921372) (lf 974959) (lf 974959))) (node (node (lf 117108525670533) (lf 131948912312364) (lf 117108525670533) (lf 117108525670533)) (node (lf 9224227824150619963546) (lf 122609640210514) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 860261) (lf 882798992432857130) (lf 860261) (lf 860261)) (lf 3309867)) (node (node (lf 8117414157133615939732) (lf 1135039055815114848) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12175328519691862294538) (lf 891787499989942280) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16040714415) (lf 1062970465587003440) (lf 16040714415) (lf 16040714415)) (lf 3187075)) (node (node (lf 7046766601) (lf 1004400584578973734) (lf 7046766601) (lf 7046766601)) (node (lf 64327672045651) (lf 1098955282677628940) (lf 64327672045651) (lf 64327672045651)) (node (lf 2039929) (lf 891816087292264508) (lf 2039929) (lf 2039929)) (lf 954848888546885656))) (node (node (node (lf 1206988890263601156) (lf 927833887449907240) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 11363716799950966112276) (lf 105015977771068) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 12839366271999406669852) (lf 990873288862040084) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 1827007)) (node (node (lf 14429642887) (lf 117659958689846) (lf 14429642887) (lf 14429642887)) (node (lf 138551150198940) (lf 972854494452875272) (lf 138551150198940) (lf 138551150198940)) (node (lf 16040911015) (lf 846774590507466800) (lf 16040911015) (lf 16040911015)) (lf 3424585)) (node (node (lf 1269911) (lf 1098983321566609416) (lf 1269911) (lf 1269911)) (node (lf 15906611341) (lf 8707529812508821061644) (lf 15906611341) (lf 15906611341)) (node (lf 17181843692) (lf 9002902918560800620594) (lf 17181843692) (lf 17181843692)) (lf 837759151358033948)) (node (node (lf 8633913991695749628042) (lf 860288695306485802) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 121510330785941) (lf 846758097833033748) (lf 121510330785941) (lf 121510330785941)) (node (lf 1153058410315055288) (lf 9003074060844199149628) (lf 1153058410315055288) (lf 1153058410315055288)) (lf 12214255640))))))
set_option maxRecDepth 524288 in
private def p26531 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x68473f439d894a0e721cdc4a507350e8625283a085330c3c14c429d861e0a7214fc30f053d0b8618682e085b70c3416d42d9861a0b620e1c19d038506fe0ce81be838b06740e241fd833e07f2129c1a104a5095e0d0825687b30c841ec43d386420f4a0dec19d03790cee18e833a887b128c21e443b894610ea21cc4a308710a6e187829a84b7068412d42558342095212cc1a104b107fe0cf81fe867b0c7419e4339863a0ce219ac31d06690cde18e833687af0c841eb4435894610d221bc4a3086d3c162a98e8088cf128423344638942118a230c4a108c1119625084649df30c7477c43d186420f42768c19f1da13a862518ea082cb06840b24eab861e3aaa781c5550af93c060848eff8e4e1ade3ad86b6846f06f40e184ff046d3bf606180e88d871b0c0b946eb8eb61baa77dc5030bf108c6340823103213be602b850506793866051809f0049349e6068d2702622ea2638cc7107ce0f8c6294c7198e20fbc70c4ef78622026c5804e1d87de0f9c70e4ef58d1a11e47738ef3832e1cbc09e86bf8dea1afa778c61105b512be24c84ae865300ec1944eef9c4231e41f58e5c9ddb15442a784d49dd704640124ee98e4e1d663ad87589dcf12640cb847909553b96332866d0c99355669e8c1307ca3552771c31f0a4e135216ec30d05b93b8676d8edc9dbf128c2224edd8096070a1e8c4a109460f4276dc50309fe1a0276cc61105b90f5619083d49daf00e40304ed383360be42498ed285bf0c3416f4ed5861a184416f4ed3823a0582768c52700ee07f2767c6850b3e18aa11cc31104713b3611a8ecb8aba156426a4ec99d9238841a48e0289c7083c2714ec9869e0d0c71a4ec78cda198c2ff4ea58d0e18aa0f8c30d0b121634170406980d207c2271c4e30a2a0c4c032802f03e23a9419246fb8e421bea762c4ed0c8e16da761c649081216e2358c6f30d61186e26284c70c35184e28286129d83036409e4ebf8c1a1a443404ebd863a1294251833c816f01a40f740b1816e05e40584eb9813a02ba758c0cd07b10a1e18482869d5f0a2c3094ea3804a3a1c127829a9d07128c744802502320642370c76d0dc136be0bd818d015d365e3928bb58eca1aea306c60d0c1613523a0c5210ac107060ce81c08c270674741439f894a029c1cf43c58c260f14231472b8e5a1caa350c03d1cee0092304c609022e0b0a300c30d0c2e153c340452f89420c3430c868082cb165c066825682c7058c0ba816486bb36f41ae8b3b03be00a45da8daf09ae18042778dbf0a263ac40d286cf0d421d046cb8ea30a5d365e1ae8b3b03be00a426b860109de36fc75881a50d9e1a843558bb51b5e365c6e086211b763ae46d5c06700fd326601e815301c118061ae8c99167517f630086650bf92ed61ae8b3b1b2e370426b8dab1b4613bc6df81df06da0dc46dd8bb51b62188410f8567034a14cc753ceb30d9d36ae1ae834f1675331e38c876d0d6532661a78da28dbb077c0d246db8c4214d21aec35d1b7e13bc757469b83b208040d2435d8a5636ac6cb84f30d36144c1ae469b8a56365c2798dab1d4e37046d78071176a00b436e86db0d361b2c64c82691ad51b766d58daf00ee331c28a852b1b2e13cc753806303e20b0436e4ebb8ad214c275cc37b17693ade2b385130a6136ae6cb8dc11b5600e413e8c329b5736ac6cb8dc109861304012827d04d230cc0608d6a9d6b0b340c84eb38eaa1d026d5c04d1b560d146d84ea59d4a1b6a758c2151a29365e2788d971b453abe7548da29b2f0d2c6d84c999b7a135c26184c1097e12ec5338a6904fa069461981c703be073c13c804101822cec64c825904ae365c025829503820b24012809f032205340704ead84d23702755c5dd02020a6a754cdb1069636f2752c75f0ded1b7625f801f003a13c46e0826904b235aa1aec4ef1b7e3a9c6de84d70976018c18b8db10ace3a9429886dd06b93a9e106821f198e01bc5da4ea5804200541c6838f067236aa751c5691a293a862ee810108713a7e0cb817309561b043b687229d3b04cc0424e9b81ea171c0868e998bca3a5e35c872d0eb93a5620880e49603155411c4757861203cc2e482890bca1ba43b6875681d7183c23140e581d6003c0724537842a084c58045338a6e12cc299457f9cee03822bdc57b0cce15fa749c5130a6939de05f80bd03210e7e2af839e8caf0c4411b46558caa198c32b4707834239da001c00300021c1a748c4a5073d1c0e3af87029d1f1d7c36d473b80021c5628a81ee8d471a8c38a469d8d3a1cea383c51306b91b7e35386de8dbb1c0c3af873e84670c4411946a78d4e1c1a36cc6d90ec21b72746c40f1d151b5e3af86d69d170c6c1944e8981f603fc0124e8781fa03e40124e858c1e047c2314e8380ae070a740c4a106c20e7a73fc0c104ad16fe02e805f004916e62df84bf0b7139f673e89050546227a73ec2a7055e223a73dce7b05620a9c3ff4e7b920a0a944074e79972e2e1410f8cc0972f08541098201172d37162b7856b1b8939de060858d04ad39d60bc818102c139ce1a0834f16b939c614582b89adb0674263824d0389359e6b68d6704e6097c6bc4d6d84da35b2736c26d1cd939be1348cfe9acf359c6b6c27904c635b2736c2791a39359e6b382691b3539ae735856b0ace34a2735cd2b0ade37ea027c04f00a60642734c03d01d1) (q (ReplayFast.packedGroup 6 0xca27f5c03908223cea7b1c4f11ec527d64fa821f13093fa60208e8a9fcf13c41944fe58c8e0bf27f1c30f056d3f7e7ee89dd061e097c7ef4fe18b5e0bfa7efc2b713c13f76186830f04aa3e0c2c689ab04fa27da7edc30f062206f602581bc860f0c1c30386c8879f131c19c83ce9fb3067c0ce8234879f0f3c21e45958d2a15e22c8c5950b213f5e303862c9fab30bc13e8db69fa716ac2d98eca9e8702547a14fd1811e066c0b04fcf825218642314fcd812e02640124fcb8bb60a7a144c5cb01ee0a227e4c47b027d3f1e07a85c708552cf66a283431a712c9e59381df03ae3462593cb2703b22cf2377c4af1f861bbc39746a180de067c35049478756251a432c3ab074a21927e2c3ab12b93b860cb811508de3b8478340cb8556032a7e1c2ab01e617241444fc1843e08545d54bb7843e08545cd4b7984262eda46ecd6304262f9a425c135026e2de2422c84511ba11bc425484588da11ec4224fbf9f7e087c10a8ba69f7f35641098be49f7b14b43174fbb820210f23f2c46d0fc93ee60cc810c9f6f171c2f040cb81e63eba063c0cb018e06427dac50b06a53ece01d80609f63003400a80609f5f1a3479ac1991e693a9630284711d493eb6186811d03213eae08e82de8037005c00c801b002a066c04785bf013202ba7d4c6630af93cce2478f331f0a00927b2c1fb0aae3d927d3c08f0161251e1d289469f4b157c05383a09e33028478c4fa3973a082c6594f7781ee3dda0a6c14d1ced3e860378f9f8a3e07ea7cec5410af53e6e0fd807300de02ca7a7c2f91e9d3e6649d83a512353e5e08e8ed89f2b16342dd4f93814606e411c4f8b9f16048c1294f9189da16da7bcc55f1ef13e2e0b28f8b04a93e3e29281fc9f1b181431646ed8d721bb27c5c59508c53e2611981f31d0d3e1e1258e188e1b1c343944f85823203740ae4f7f88ee06647bf4f838182094a7c0c10108753dfe7838f7d8ec618aa3b2c6890ec93dee190831f08c13de605382389eef172c1434f75873e3b443b54f7386ce049c2324f71802e038279cc5a301b2320274fce9f02711c2e79c870a9edf048c0c8449b88f6126a161c3070de21a7c16180ed048e0a6a7b6c50500ae0cea3b5c0a70ed53ae60478eb89ed700e43af80249ed31d8c7834f67830202d27b2c5271d213c763078f1c9e97065c06a8f4b1dcd3d8e20c8e8a9ec30304073471d8e3a1c927afcd2304362e927aec1b9049600927adc119023616fa7acc0871eaf022c7414f558232046c0124f53824206427a8c1a705393d3e08e8ed482bf046406e815e9e9b12bc7a5ceff021d3d26332866d0ca53d1e35787449e8b17543404f438a9a0e522c8c5910d013d0629281fe9e7f11ec34484ac9e7b147c0fc4f3b89e23a2a5c8c21317211c0638087289e731c6c2164e9d9d3a15ca3b3c7671e6f1cac2534f35895e3bfc0864f338122037c0ae4f31846608e42ac81fc9e5f02541cb4f2d8c32119a795c32d0b963ca607b842c9e4f06bc73d4f25972208045d24f238c2a048412882e08d872ed436147698d7e1da2790c09d01693c7e02581c08ecb1d942564f1d86c2119278dc08f03363c3a78cc36500f13c5e1b0839e9e2b0274789c08f01653c46094861908c93c3e04e80b29e1b026c32b4f0b8a8616cc3264f098266303a770cd97027d1db604d876c9d9b044c09f4ea38a920cb41cb4e9f976a1ad274ec74f095d1dc6196835288a7045430283b108a51dbe256874f8e561d3a3b6c5550cad1dae2af86568ecb18b43b1c7350e491d8620580e48ebf011c024819080130024360475b8aa60e823abc3e318011d5606687518b2e09623a6c07b016108c618882308e970c3c751474789323a7a11bc19d046d1cb61888ecc8e43067477044ab8d1a12aa387c02b1d391b6e27086da8deb0aac3ab40b78a2e02da34dc4df0d3512b624c84ac85130c24144428586120a12114c30b04510c96189832487730c641dc43b786320eda1dec31907790e5624f83948d771bd435d46ef8dea1bba0b9c72d02e51af639686bc8de71cb438746b98e5a1ae236ac6f30da91abe37986ae80131c8400447118e421c42356c7210d591cde3a6874a8e1b1d3438647018e9a1c0238bc75b0e2d1b9e3ad86e68e371d6c38d46ff8eb61bfa39ac7650ec51c763b2871c8d931db4364469f8eda1a7a38cc76d0e311c263b687088de31db437846e98eda1ba2399c7470ea11c7e3a3871e8e0b1d5438246ab8eaa1aaa372c7610dc91b163af86c4893b1d7c24e47138ebe1c4a330c7710cc11cc63b786608d931dac33044b98e6a12e2363c73309711b1639884b88d831cdc25c41738d8e05ca35dc6c902e51a9636281728d3f1b040b940098d4a002234cc69f0011127634c80088937065c24c84ad0e4a1d9435d8113027a1d8c303862b0e461db4378826b05850b1618382c485870c1c16144538936114a215c49d085510b624e842c8727127c1c94397893e0e5a1afc31706bd0eee18c83ba9e0f126425544a78932129a254c49909513bc61868ef086530c6c19440eb894203aa76ec19d1db93b8e0cf8ee29db30c3476c4ed3811e3b4a757c5051d5d01a628b80689d63165c7584609860e18221e2c4a107892c061888b009d0b122c7424235862208d21d1c4a5074507de0cf81f683f7067c0fd41f9833e07e222fc4a108bd0dae18f836a9cff) (ReplayFast.packedGroup 6 0x2084338866915721942558c00b066d2086540827713a5207e5588af704e629b23f0c7e1103e20b423d8830903f11bc23a88328fbf207c410846f0fbd2b0e2248ae2956329b457584a115622b0c136827104be2a044e98a5102a6163406089a304b20b1c504820b0fea1fcc23687fa95872b0c5364ab194da2ac4561c27113a62ae674a8ae2956329b4558826d15012ac65368aeb0942191c5798ab91562054c4d1821f0fea1fcc23587f095730be4536818b0cee16bc2d58e7b15620a6c06e8258956309c44e94aad8bf21122551c4a308862b8a3a7c5410af11aae2f38ee9094d15d63a785748d331aac34c48298cf619a42be48138cf619a42be84a50946204c414882b07522b4254fcae312ee0d44564496392c6268a545c04b00c129c625184a114e12a1e2c583d094e3030c1e94a5b86423ac24cdc5df0891261e4cd8ef9130d294e026833692c7128c252834113360d3c19b804d12c52936344862e8fcb186409482de8fc706740f144ab893211dc2ce84ab1dd217823f0c7e10fca1f8a522c40106510f5606383f907a9290602281aa946f09a413e8b028e8712dc1dd46db8db61d0c356870e93fb19bc22f49f58bea1a024ebc44b0ba2110a4e7c4f9008606aa4e3c2c704b126f614581c293730a2c12b49b58bba3eea4d6c1c90349269e01a84eb0649263e1868fe4930725c44c18a3f04ce26f24c1c9a712e226b44c78267130526c62f98ec2935b26b44da89b107d60fbc52689b914a926d64d68267136a273c13489b913ad26d61f489d713963ff412f89b4935b27b44e389ad13da099c4fe49c793ea271c4d8827d14a927d64e3826904ce275a4e3c4eb006a0c344e383250dfa1b544fa820d05fa191c4ea49c7938e099c1868fe514a527d62758035004e06940e789d0938f083413384eb006a009c19286fd0daa06940e78a4e93730c340ac864905fd269e4b889a71476099c4dc49af89da16f24d3c97104c609dc4d845358a2a14d24c2cfdd0ea525fe36b81aa92e3091c4b884eb09d240424b8c97f131225c44c289a712e226244bf898504fa260a4c2c98504fa282c57a4985861a0c3c12a89f5138e282c4eb83e3135e132c4c289ad006a009c0e4820112f5283e18682fc934f282c4d3497b92f60692505c30d061e27724c4c30d061e3e0a4c2c30d062240324bfc30d061e3e0c4b8897f0696270a4bfc971006a27d4186830f062209f41298255003a132c2c681ff141e2b841f2897b0d3628ca4bdcfdd0da525c6123830d061e3e0c808896584fa26f22c2c21f03490c56033844f06bd009e013898520120c5480a8a408a533a9c298431592f60d144c28027202a2912013c97b09be009c4b2852912de00fc1b8837b12e20c5427b897f034a1b2c3678eb313120d1455c8acb0a263a4c36286210b0a2b5c56184f108023a2a4c4c97b12e225944b7837d155925c64b2896f06e20df4294802712f6137c4c2900915622a8c54f85670a2614c43a286d5034a071c0ef8fdb12e125fe4bd8985038e07640ef898892df06340bd80b28a532594191898512fe14a44b7497f930a4014109820b13f525964bd8985201225fc4b28a8693133f6c4b5497f92f62614804834b06822a8a4b7c985200a26241068a0a8a530df41b88529141525961a28a8a804f00a401a802704be09a451b896512de3d8c4bf4a37930a19ac18786790622012c80c81c514b628dc53884bb098e3fac20c85ff0b752ab61a28ad292f726144bd901914d6097c80e497b955a25ea567c9f303492ab64c29009155a0d1c5674a0b930a40145058a1b145e27ec1be90218416262a505c985200a084c100902313120df45054a37a02a40844da8267146d4086138902092cb00c40148964a04b132c0ff502384024014500502184be40544d8501f855622ea576caf907d22bb280ed015149d4016186830f062207e480281f6a0371a742874fb781ea3edc807ce9702112ad620885fe94ff132c2db4a77861a405453b8a3f202e098c54d8fe514e929de186901b201e098c55a8a7f05fa402453b4a7fa012191c53bca7f068229da80cc1e11fb52ad68048ab506822bd2807d01520124064807501ba02a40241348a4120330d04527501784d228fa80ac30d061e0c4412a8253098e404e00b81c4a0230c341878a9b13ba28fa807c30d061e29044ee8ab4a01b01bc0ff407f80ca01fa294c673061a19f41878311201a131429481c5002a07da806c30d0622085410681f913f5402e293807703fd40261878311200f141402b81c4a00b131400a81c49d77019c75d5003885e4006026833a9fbf019c0414fdd8df60c9275dc6d30d5a020a4fbc8e705561ff24fac30d061e03342cb825a93e73f8403f49ed861a0c447fa49e5861a0c4479e49e189b23aea4eec58d04a9276e03280829357007407349859fbe071c7ee89dd04ce098c13489ab13ca27dc4fa89e113e6137c4f68153130a00b40d289db1fc31aac36749ed861a3f8407249db861a0c440958153130a020c031806500ce276c4f6852703fd27867ee89dd04be3fe44f049f59fba277413489f704c6279413389ab061a0bec17e81530c8e27d27ffc0411ec53ff61878ffb8be60ae27fcc30f05713fde0aa8e689feb01bc0fb4ff18d9a1a743678eb309be08542b48ff09fe7177c15c4ff18a6212d42874fef8186039a7f6c4f1081a))) (q (q (ReplayFast.packedGroup 6 0x1c41b5484986822a42419c15701c91b1628986c4904f209c43c483192be0e944a448099012280a35fc8091519198635f8660905f18842d2482d803a03a2410c8211091209e4ae846f12bd20962a083049043128446f846f11b5207e06080e0903700b426f821303b2069240bc07b03a7063c0be80b2808713e402181d303551b7626f86dc902b137c0d243b182ae128420b83b09027147c0fe4809869e0d041a58aa50d3225d23fdc067138a0d144e0869906a2259a1e8c4a309420fdc1e847eb80ce1f8654f869915521dee1a28ac88d83103c19846a7862e0c5435386c08e3f128c25284f909ee1be64f48ef915111b6e25184a513e23be455446af807218960f08a8a8c47128c25289f91df22ada30fc4a3089115de34c8aaa89cf0104240c4ef1d150ede1ee833115210cbe28f8544825f1a3c74e412d89e23fa2057c58d01820962049c28b0e0d02461098a26810716344e3406781062a5c55180670126128c571841113a611242f98a6d020a25f4057804d012102be2518083152e129419b8091955e0cfc56840839546019c2068ae280cf2bdc33d86710cd212840338a9701062b8c1bd8aeb15460fdc56f8ad106e20df455f8af30c9a15dc22786211f8a256a041c067152e2bdc0418ae30d322abc4d184a302fa061425084a50886101c1fb840f15d62b7c4e9815d0266024455f844f10c20cb443640918946110c20789d3080e2bac1da836f14122bcc10785150db5020e0c7817d015d019e57b806707b60cba033c03515ee09f4033407d9dd21792033c12f13a62bdc09685830122139c19286f90e661bf435785a501062bac0338af30c462a040ab807c80cf274c5758067025601f63b08ae280cf0dfc1b989a3157e019c03e40838942129422784750c422afc57983b506ee14741b58a091346018c1058082825b2bdc25184a10259024657b84a309420244096cadf06423ac45288ae3025a0fec538409195ee139c19286f90e661bdc3898583076e0eec05d89d301222bac31284810b4a177c30f46258cd219dc15085f90c3f2b8c2c0c40b1dbd120657589d315ee024c3348677094211fc4a5840b0b3e17dc4ac447f81ea0664344841b9e023c1a048caf709ce0c9437b87130b060eec05d89d30172001c37c87330dfa1abc250841b12962b8c76f85df0b4a11ec07280e70122160220dcaf709ce0c9437c83af0b061bdc38983bb017611a44e980b9000e1c7c37e86af0646106c23f803901c204ac24086251502054c2c0447f92fa139c19286f70e26160c1dd80bb0172024c1db80f50df21c7c139877b0c3e11fa2c0c07d134511fe4e98093094612943f0847f02560d0c2c080e08fc3066408486b70e4e0d34257477b8e66139c251899b0b490f4e0268ebc865f0fbc1f1832f13a50f461e983d1001e12fc74546b18be63b7a34cc4a3094a294a2c0cab1155d125e1fb832888531284435894f08de254a1dac4a1094a0ece03b852706d50ec6324849481b7163412c409381262b8c551840b13a6102406d43318946110a197ca7115bd04b613589d2812705f40c284a115d6024c3f0812d02e7023c0ae412d82e6024c5758833094220c4235882715a604b20b9caeb0942202c2368808825b2bac25080930fc2036c4e9812d02a6268c5168aeb02e612843f9846d0fe905ce06d89d315d6128404987e1025a054c4d18af70256204c25288310ef62074419846b104e0374134802d14a21f7456f83b5089e2afc0b98259098e132c1b58063002a01dc75e8a09155e082c4ed83310d3105ce575809315ee09a452880db13a612843f0812d02a6268c16387fb04162822096caf704f22a02049c12f15d616044e9812d04ce29443ee8adf07c2208404982f90b1a095440f81730fd60ad4412417395d616044e9812d04ce29443ee8adf07c21634410809305f2096405c864715e61394018881f1026128425285af102e206c4178aaf089e0ecc1978abe825f128c2ef8ac2825b160406d89d2812716044e9809301b709f457b40938b02274c0188821103e0a84575881312c2125c25084a50b36191c579826709ca29443ee8adf063202ec1f087df0b5e205c557842915c6103454b83250dee1bf435880db025e04b41d8882d102a20bc198868d0bce12743ae809302e50ec62c089d304ce29443ee8adf15d60ec456547df89421f7a40bc4a5094616bc2248337009a2a7a3eec4a30942296a1d8caeb0fba16044e9826714a220843238af309ca00c440f88130946128418f8eb115be02ec1d883b3065e2abc25184a1094a0cd419b84c5002a0daa197c319094612842528331065e2b8c2f98445081a2a5c19286f70d8a1274288806306d51f7625287dd08de205a2c0c581157225ea565c44f157d25ee2c08af712f6268c01e80e1018209a4528497b8b022bac4bd8acb08de28b43fa4acb894228b43f9497b945a1f623a9c03512f51d4614f82b88b031604528882102a6268c57584a104d22bdc323875115e6087c3fa846b0fe51d460a989a30c8e2bcc10f8ad30fe11606410815313460be430e8aeb0cd219dc06082590ea216042c68adf15ee0f7c274802d1596177c2fb85a50ea61bec1928a971607010420780e68fd71fac0d187f09597128c5614a2d842628b2410c6710cd205f40c28a810ca220845658161007a098c52880c101ce2b4e2088ae29597) (ReplayFast.packedGroup 6 0x23d2818c33913d109ae25787270d6e1bac3ac8287021209ac2f0502f8ad23852636cc8318d940b672585691c99287e62b8a1f1909320e2b7856b190531b6636856918d538260cd808f1c1140ae3469029833212ba813c0b106e20e727eecfdd1195408e3f782b11195407615288baa0330b1c4cd46d981e63cd20d5c6d9035540561ed80e4a02317cc15f500d917e0cb44614883910621fa380c701095d3b0e3458ec2a0130b3403a8f3091070cb4441500580b621f27f8c68d1ec53fae159887c9fbb0a9c45d4fdb80de08ca7e4c0d31f8b3c042574fc1865a10b27ddc87d047e22da79fc50d110d382679f88d7830e02b2118c349069e38220a8c22d0cde19ec333867505fa0c1408e81511f7608c246ac8d70b3e23527dec48d0c993eee74282e09eff023c1824f6f8b4623027b1c07d095d3d7615887ee9087035c4214f4d8d5a36aa79fc4bd097619f474980ad13a6026c2b04f398be63c76204844a810b17cc22540818b921792000c08500020202785c34d1bd13b7e15987ee9d8717242b885e50eb21d2239bc09b04651ca639487370ae13af649f82b110193ae64a0859f127d3ade11e88f69d6322f417488cc9d47066c05a4e9d9996266c5dd4e9382ea06040564e85818a095a0adc19b02b539a607a8f349c73013419c4e318ade2322716c55f1459239631088e49c0312f425d8e009c0f066c0564e01845a070400a81fa999f01d40fd4ca5845a07e263fc569119119fe1b889e887ab19fc1ea4c1b83323d325afc66f1f512d6e0d08f5c8e9713443a5482f89c220ba255c68509552d5e0ec8ff091bb3f0446e4b538d0e3ef25a8c1971f912bde3448f7e93d711f479c449b85d2126a390cfdb0e41279e4f589e692c311bc4b04585805a1612579c4d91d6d2bae2468f0a95c70e9c751445388e6114a38ac20f0e29289e07e8a26938f17744e346dd80521b72522c4f114892b7e0cb8f3e95b7121c78e475b813a1d6a569c4a11d092b46108820119a92b2e0ba8181016513de27b84f919492b0e1088201199d2afe3c5823b0f312ae60d0819f15630bf4557c305154f04741704aa583aa2c9a38ac0650e292a8e79881f6954300e40734a8d8bba3e02242c48515190a1e2e48286952f01bc0358656951b0efc53c4a898af62a061be80b094f3047c2314a6d8cea19bc2cc8eec94a3015419b43cf802e03ec1e745218a420daa521c48f09120f5a516c4fd0671289e0da829c8133066c04c8190943f0fa41f78c7e93d3287c51389eb069227a2513ca1f13ce2d4c1a28b56943f289c4f58a1f13d1289e4f38b50943f27ac1a88e0093d327a470949eb869a27aa504ca0906820cfc72a4a099c720d2c7184a0389f206aa4fcc9f904ce09f46c649f998de09a460e49f193e209a41338c6293e3306c13e8d7e93df27bc6c8827d184127be1348267190927ae1a783431c5927a61a883471c0d279e4f38b6506822d6a4f3c34b067e2d7a4f1c027039a07244b549df8b2209624e9c4a5013a06424e3cfbb02020fe421d49c5938a03640698804938b1f6c06b88529347155c26a499b80de07f24bec6670cde19324bdc6910bed182608982e70d1a065c2378f070e4e1c8c39287590de22ed42f3860904d604f24b9c4a11edd25a60cd8eb892c3045409f477b832e04f209fc197027d187e30f877b0125257e2c583d88b6f16342db461f8c3e1d0c5468345012521ae7f487fa8e871034198471f858e0a6a37cc68d1dc11b6e22787430629187e1a08092846f0f8456d409390d608dc311809312d20d3c36d86f9081e09f43fd42378c3e205c3fd895f0db610444a5823712c1187e13889610db617cc30f46f98946129437c4237807a09b412f82370e3e054c4a4c0c101d121ae19886da8d830cdc0058e8a8cff0fe45434237894612944be40938d322a9434c823714f227ac360809307a709dc3fd409384c609b438f809312c108de34c8a1f0ade19a433d857d13d61b041e984c50942076411b88170ff6257c4a483b110d625cc5558aa1089e22bc0db81e10e0e258412f871e846f1a644f5804b07a6131c33f818f04ce09c438f89610516078412a82c7046d1b0634c862304fa27ac1e984c70ff609a4139871f12c20a2c73f43d38d821c7c4d1896107a627ac4bd827304da205c3fd862314f2257c0608153138a39a2360c6c104be2582360c3d304ce1b024a9c8b1074a2292360c9eb0d5e1fea27ac4f509f213dc360896907a627ac4cd87fb12a61c7c12f86af12c1254e27a84f909ee1b044b483d313361fec4d1896104e6254c31189c588221b6a4cdc4f909ee1b044b484f513d625ee13382710e3e266c4b0471f894612944bd46c189ee13e436d86c1069e1c7a360c4f709f2128c360896104e6188c206844292a713dc27c88170ff6257c12f826d1486254c53c46c18d8213d44b184f709f209f4311840d0be613c42dd858d04ce290a360c6c10ff5189601d862493471a644f5899b83c2012c4de49878b5e0c124beca791df2279a4bdca431df2277a4b9c4a3094a27bc77c8aa692d3128c25289731df225a24b1c4a3094a0cd24b0c4a3094a298477c89e292bf128c252898692bb078476e495980de07ea4a9c0c102a639a24a5c5f31295253e4a7825f04da28f24a7ca5904c628e24a5c4111dbd25262028a7090f3258c4cc486d85160952435c4a1094a)) (q (ReplayFast.packedGroup 6 0x85452050559cee040a829c95919e923fe49d8ec312011bae1d3891685930234743428585a206420b3c151054200a42618053097619d434782c9056a0eac142855f02ce079402c8e390cff306c79a80ed01e603d447f80d7087610fc47e428583321a3c11e88e701e612bc813872700b21adc37581e50212069c13382848593054426180290592014a0b3c55f040208540d381e1036208b433f8a2d02cd413e28487288593066434782a1042a12ec33a83ab0ec612bc82687270abe1adc16481e50e6e016471c8fb901e603d451b80b716a714244824a378a1224ba3b1c1990a8e0eac3944151805208f4261821100a612fc3338675146e17e40f1859b0b6216b40a888f3047a23e4343819907562d4c3b184ae82a3080410a8211045a06bc5cb815119ad2d4e47688f908ee2d4a51bc0290986080410a8053209e078c51b823d11e541462e482ab0bc9413e10082150a8e06641d5872903c641341168cf4a09b08f428488f68e531a3c39484ae805300a4464504b8152017c02e84c3098212f425d867d0cf619d42b081c51dc216fc743829b209303240c84ee1813a3b8274cc56f1d310d9e1d383ab119d02de0f084c3098226d4080829f019a1d540f985be805300a4261805306ce0a8402c80b7056a1fbc45d80f3204e231a823c67d0cf61a8463650278d1e0eac79a40b780520d9c02c87ef1196231c284868b05420eac0cc84af18361c9c3ac80b686cf0d9c6e24fe18fde230446688c701ae1a1c60d43679fc2130c02986750cce17e42d685b10b3617fc014866f0886130c26087ef118e2304466868f07560664257826d04e20a9423b872715ee22ec38b86070c0a3aac1f888bd118a092c1d781290b7e0d9c2334fe1a0463712770c06d00e2274c02a839c9ca70ea406540298052232271ec44b077e1122014c4c300a602c4700802903d138061d588c68c1310f4094812107ad02de13e85e6805312f425d80b7044215844ac809d03ca0a840e384d7097619bc05a81750336231c4208e010ad233cc5b28e4b005206943658e8f1c5a015c7b6842f073207142338e3d056a23140348609119538b604e902713d138060f28e5312a6142402b88cb056a071205bc8b703ca135c2af81b1145a254c2b480b697a72f4c1a28bdc9b6b040414e4afd95fa2e341a48b94995b2f9c2b78bdc994b102c4194c9d8d161bd24bfc97f0d952d4667d8ce10682339a58ac35119f519fe592822d162902de2af8221038e07945b2822d036200a46798a2d034a1b2c74780b70cfe38f2520c1e5146f08b467a856f19f525865b68e23068638da4a9cb671ca60d2471748998cde199c17c86528e771454298873f0e8a3a3c36a873b034910ae27d8a40859306bc15c410f81920b22029c05308560724652842b00a623240eb81d903aa3eec2af88bf0136231c1d4868f097e1fbc33e867b0a8e19d40cc8f35095e05c407680f50e4e1c8c46186ff0e12043c1a98355072a2104195832306ae066c21e8389018e290a215c8990856085443e4899911a3eec443442b80a6157c43e82130856254c5ee442b8426157c21588928d570ea4442442b874e2f72140c02d037201fa000c02d000206e67f081a482cf339c1a48cfa80a7014c0d18053111a023c0b3889d0abe080410a82110482411444d883b0d1e06e40cb809b00f6130433e866f0cf602240468281034e3e247988f870322223c0768e89112e172c77084af11321c9c38d842b075e119c1ba8fce850333d47008cac837312f433a817719ea38044cd82c7195a0a7c6c5888f05020adc6da4167911a157c10082150422335c7008ca10392059c4a98dea82cf41146f5414b946e2c3c1338b3880a721f446481d703aa3eec46381671efe258404d84c1097619f433d819b010e022c0a582f9032206e402941679f76157c45f83a9039207640ea86ab119a023c0b3884092c32104347866f0cce2bac4608f4b0fdd1aae7dd855f117e0ea4347866f0cce193c329859b0b5a11a435588ca82cf0bd456f8725176a01ec5a889610226231445e87e51c023272029c0531e6105060a08167028500c601881a48cc312643308b5099fb15bc6f541b98cfa19ec7438fad03223cc408c81b90049329610a8b97042638045c141698d1a306a087c0d31835042e08781690215308e0b6813c93d727ac13e826719fa40646c949eb990e2fdc134899b058e308a24dc689093522d645a883f13d622aa485c339014608ca41ad00900ae38b238fc4bd097619d4025822d194a1c7c0e243f5889611241fa843c900304842df42a7906a0ac41538800906b242c15288349d6f3af411e8eb705621ff26e2cdc51b6a15a46d9504591260ea444d50439272216437c8934a0832274159c2b31019014e02981c2a07f227c120893ea07b090429688a08d8724e424c82e30cde199c2f9843f060a1934234880d120623d449a8859124a0c240798225022a1b0c760503b8b5a3dfa81cc9b106f613ca81bc327089540ce49f8903127217247f8488da06608f4120888ca06b04a41705033a0662272804c05703813f6e48c83a51271027e04f8fda921303d407989089ce72dac7398b549f130604804823288671c647e0405580aa10cc19d42c9859209627c3cf87030e3e227c3c67d0cf619d40c88f87053d0566326815905f509ae0cc85c901e61a3413550338476) (ReplayFast.packedGroup 6 0x26d4546870908960e541df893506b20d6c004410d8e160e5a05bc6c3101a1b0c49c819900a6016401484ed0cfa199c33a805d016e17e415a85f70542240c079810d0d661c64112855f013624645208f2b1259089601484ed0cea199c2fc82a10332014c02c86c3120603cc08686b30dd21adc18485f7093212f425d867d0cde158447a809d148224b419d82891eee089412382490d4a244408882e103f601dc1ce4a41887e2494520862f8d12150c4a040b78d8624e40cc805300b212ec33a893f0d1a18bc2af8e3912320e9425780cb0e4e240c38d80b7085a24b2317c6c3127224fc346805300ba06645a98059005213bc25d8c53170618bc496833b01ea3a6c79a834b068a380a520cf4b14822162629c6c31272014c5a98029089218be25e84bb0ac2027402e867d1482216449f868d033214ac2a1894108f60bdc78387250e6a3ae43174bd38336274a5c1ceb716a71b0c46448ff81ea10b43b8ccc702191b0e36183030abe014c014877111fd29060cd8a4101651dc6120889309da1fa41d3824100b2199c33a8771207e17e42fb889b05421a3c79a8c1b01ea225c21f80d711291dc6120852b0a8e142444d83a90ee123fe29588bf10fa151c3f7850b074e231c3b8c1990e511c7e6298c5d068231e2361c71f047a1b0c1d588f3074e157c48b46c38052014c38f86c3101613b433a8667047a23cc3b885f9056a24040f087370542157c48b809b00ba016426184c10cfa19ec108821311fe2e0c42b48ff81e619bc2a3819501a62f4c086816f0222045435986b512661c245da839502820d5c23484648ee3157c48b84bb1c72202c02c852b0a8e19d449d868b0a1215c43a486ff0ee224ac05b876392020aac47f46c380a61c7c014876309da19d433385f9056a17dc02c82a10d1e12ec361855f1c7219fc3ff880303c21cdc04d805d0986130433e867b0422084c5a987db1707066c059808717061a842df8191018a27e25a9c12b032e318439387250e362ed47958807087e20144e2847902851b0e347823d0d861b6447347638d1e016429584bb0a8e19d4670855f1c7238243b18803101e14242b887490dfe1d643b885e5100e172405b87fe8ec712ec2af8e390d1e016429586750ec63cd407980f5146e2d4c05bc1af016e078a704c52b19c20a8479381e29c030804671cce306823372670c1510d85233e06b8c1a8e3f014c014852b09da016438f48b9875622e42af83a7119d2f965048e16816f02dc39b471f8cce151c33a88c70fde1a3c1d581990e52142446585f9056a0a8436c88ba885b03d4216405397ca1c7c44e80530abe246449c83a5195b07646704c9d82fe0a7a143c0f3050d2f9665682410e3e226c029855f208a224c01484ed0976199c2a38675193a38242fc85f710760a840cb8be518c20cac19a87270e4610fc35b8709112a1fa41cb80d502e20422656c0290e3e014c2af852b0a8e38246564d7d832e0bac7664ce183ae2d925f2cbe50051327638f80530abe00a429585471c1232b4120903f208a226c41d8509193932b643e88bf118e210428583a7193b065c3944bd381e6034c5e9442d865a171c2164c618d1e12ba5f2c4ef13d12f4e0ca8e9f02112e0e03684c30982022c7754b1583ca06bc568c2b903d1290626184c11eb11bbe46387ef03321fbc46388bb117e232c34783a90ddd1c7e014871f00a520ae7648e729033142464e471f89de07940d8855f145a27a2029c053060722347dd88c882a308f4826876311e5014e0588053097a12ec2b080290cde25641098201042207940f4809d09de12f425d8e2d016a015c0ba819b038a0a2c17082fb1d3a2b441a78b1880a712f401481e503d212ec2b088c90a5602742a38e011c5a02d402b8193038a0ad4465904f118d00a602980290426085425d8303162a157c71c8a4080a712ec18184c300a62c542af8e390136017c02e81510052080410a84c1097a19f433d80ab0e3e01bc4cd86a10b7e04840c880c51d1208545c1881910560cb46be826718c12e0e4018807074e0cb47174b1582a200a44f5c80d0d8708f43fe43038986014c0148b1506060792192cf8903210c0e10a82010605059e01a832482a312ec0a8855f0986014c01482150402084c0b386c31c7227ac520cbd317cd27ae0f0873700be017404d84c3098212f433e866f0cf602ac037899b0d4216fc09081911f0e031416e82b9207627aa361c1e5060708b4520415182ce054401484c300a6084410a8201097a12ec2b08b1506062e5c0fd807704262f140fc82c7024a2f9c0f08b8300ba0274337867501662f741ce819302ee066c1a5833b053e2f345f2842f08ce1b0c81b430380be017404e84c3098212f425d867d0cde199c055895920a6335c67d834b068a338467b8ce709e240e4770833b00aa19342df8e8313a604841814b158052080410a84bd148225640584a41964a2c5467a4167898600a4100821500a612ec0b3855f03d238e40f1822d0e3f33ec673834519e9059e33384c30052084c10082150422014c25d867503d201740f181c502ce2f145cb8be50e3e040422484430b6217e20b3c4bd0156412c4ac8cf682a300a4109821502a2059c65684c300a600a411e88f31482078439b805d0136157c10a84c1097a19f433d80ab013e266c82385bf122e048413383a7032203146c54a418402)))) (q (q (q (ReplayFast.packedGroup 6 0x5b47b488bd1d620b0a12ec0b71182035c46388cd08ee06642b1830302de0eac34784af0e4e1c5c2d183f1075e066c780867508363f8423f80f300b2230c45d89b5056a289c7908a2c82df231c12e80b710821a3c2b183031e02199c33a816f0b5e0eac32d88bb0ddf0ad42fc416f816e210406981990d1e151c33a88cd060a11ec17a8f0718461c9c391872505420a9435b86e1176a22dc45d877b02de045408988c5117a1f9462981eb02ee3d44114425d9082231c0cc868f1182035423c8ee70e4e1c9435b8bb5149a039412e877b028205b403d810700b202c212ec0b7033211e43478ee70e4a2ed406a8f4b05423b0445e82a511761e6c3cc88b70e461c2439387171e020024337825d04de0fc41d78f690dde22fc2ad855709aa169c1268c248ddf0c2c34783a9012a3d0c3a38357022204543774f69816e158c1818675144e002433e866f0cf6199c07680f505360a74461824d1db626d47b484d498a70664337877b028205b4088807b020e0b7c02c852318a53b0608982e71d812936463884111820354466868f1dce1c9439a847905ea168c18280e5149a15a46244f4b8d1e3b9c3928bb508f203540cc8f4b1dd601640b6874d0275106e0cc80d708ee106a77fceff1e0d3e1e0bf82e09eb319bc33384910b561932029c19901e61a2c13580d30ade014c0844f27807a0382789c5190a893c06463819911963d647808f5d1e2612440cc8f271f0e25f2789c8cb119a167c7894f5991963c047ac88c6853306740d082989e4f151c7934fbb8a4625627acc841032a3d747ac8f878b363c4e34583ab1e253ba677485e29eb31a2c42081951eba3cfc46680d30a8e3ddc1718f589eef19bc333848d0ca13cfe17a8f3e9ed3155c5164f59984611a4793897c9847065478387270e4a1adc5da8c2302113cfe23d859f1ce739cc7834f278a56032a53cc8c5091229e2780c8c7119623041d581990d1e12bc39387591eba16847804f13895e1c9c3ac8f018a12178a4d1c55b13453bce2258ea09d9b016475142c58cea0b1205bc0b70aaa2322729c47901aa12a44e7ceff020d22e616286e309a91bc617a8840886b035c2d08ade86ab06bc0808ea10b2e0a7a05bc8c7016e1fba162c43f086902de00482211172026c05b8355058a03cc37888411d46016415290268de31a3c32dc0f303320a947e442c583323184657855f0cea1e6c76587230e121bc4393871b117e22ec0d782b50f3e1cdc14e8299118607ac0768247049a2b8c7e088bd02de196c16240b78fde0024465855f117e157411088b906aa071c2ac8675033223fc393871b0eb210b446188cf048602da467c1af0eea040471c829f0ee626d23cfc1af056a36d23cec1af053e1cdc126899a8eeb06bc0f246ef88ce231221ac3c101ff10e421a80ff06711b8e190831d0869090e80f88ca816f1a3c12188bb0dde1b8c05b80810dae273a3b9c1a10642165c26a46f38ee61dd426a45e58f3a1e7c26a416b8b8e1a3c7b185e502d61d743798ae286ab15541aa88c88a1700dc03043558fde157c1108675117221f4285805b118e06643478c610e4e1bfc3ac835306aa0cac8068e5311960ab479a80ed087610fc460868f119d394e2af88bf195e00247f585e31ca605a445d83ef1d9a2302775c19901aa3c047734ee1845a0a7a766c9b506420f047654ec98a123cfa761c597084132be0cf819d0e6d1fc625687f101b21f6232cc1d9039232ba2f3c58b0b75178e2f386590bc53ae67e9848d12f933de67b88f89d3f23b411d88949d3b0e9445f4e9b8a7e15ea232c48708c923562d088d49ce71c9c39287590e6a178432d8ece827f04fc2544e2f80e607ea716c44b1c113806700820119e5382e46688f904762282704ccab12b23efa6d4ce4b1c1e0d047144cf5842a33d2086c09501ef03dc0864d978c0a0454315c62b0ed204f267bc8f70b3a23b267ac20119e93376479823b1135331e3f4823b0ff9043619685cb02192df62248b7d089532ae100821519ed19fe344867e98bb2564629c1fb00e602b2589c1d903922c4a5c3cdb31b520d046cf4b8387ee10f25a9ca091c4a0d1470546b983b22d4a004c6b90af600225bec3bf13692d4e0e48caa89570664255859d0cb62bda56fd00f0bc1290616381f88587181c16148ff8d1a12ba421cf0109511f26679834f19b91c2e080829e82d30e940b446c381a60bd456f847b0e4e1c9435b8bb5020e05b43bd46b98a7e0022352c1950d0a11ec7b48a4c8c5f076472a414b93de27c41a4814a85130eac14445c5813e3cc22e1c0d301ae21a226bc4d70ade084c5be44d784262dda256c0d3108510ce77984ac872b06bc0f1435b93f215bc4f7413f9b2e04fa1accc8506963162184c21304022e1a144c5091d850896026839c81970eac82740b781e61a2c0658fb90ade014e35c875d010100ce079902680130024361880c8053066c7894009805213b433a866709ae13bc02986c3016e0c0c25d855f1c72232448c80090bf20a8402c8939074a00cc49680f51f723cd43598659086500ce36180b70606157c48c802909da19d433384d709de014c25d8e39119200242fb85f90542016421f8925123224e41d280d70c5e306a004c89d0a8e40fc28690410f92016449c8199074a1a347b188ff1f5e12bc60d90331c26170c2e2892d02e203bc07887230066) (ReplayFast.packedGroup 6 0x19d449d88570f8a226c49e868b05ee3b2c2968857032a24f449d83050562034c2cf8c4b1f6e36646ff892b05723a541aa410d8d0a043208dc21504262dfa086c19501aa16740f5408189060f1203ec07d101e01f42aa880d00fa002405b824107561fa43bc87771d9602043ff82b91cf61724284868d0a8e0a247b18dbd0a5614b40cb844b10223d643ed40818a12157c40185590aba19d41ca88cf054205ac403407d8aaa01f449f807d00121a3c040810d120a0a942aa855f128e0664347810d120a03cc04d8f351f8a016475180d310b504362aa855f128e15642ae8675072a1dd446782a100b239a44974081816e155481f407d8aaa157c03e808104d6155408d82ab1205020603e85550abe09ac04080090aaa0e54150807d0ab215742af8675021a097446780591f5e03d4496410d8aaa01f40048caf021909ae1d28918823709ac481410d8f963b2a040c07d0aaa02dc0d1889c80fb0ac400480b7195e046c0cc83ab11fe1c9c3ac85590aba157c33a807d0102142415c8db281030974467805908923ebc72580f5146d01f6346855f1d96142403e8081021a1eba08dc199075623fc393871b048215742af85470cea046c449850901963b2c216852b207a225c3c8897d091a112c72547918b1616ac22580fe8f1f2edc5bc46f38cde199c327837f0ca11b8610a820117ed1796775816d02dd097604d80b5016205dc3ce416f81aa3bd203ec68d0f721de43de83a9033223fc2e3807c823709043c6410d8cea040408689b5063a3b2c0ce81a1053d04362ac855d0cea0c843b98ecb033a0a7a05bc8c70012046c0b7825d0aa2154c2a780b70cce151c33a810d0bfe17e421f85a90b5e1e4437985e50f1e1b840cc86890e1904362a380b702de15442a987a10236097400482b50f260b1408647938aa2154c2a785470cea17943c7879301ee1e4421f8799117109764638009023605bc3d087ef0a9e154c2a888430cea199c2ff8443144e23043d1901d04b91e8e3d182a50f25289e33a8a271d56040451687730879210e3f782a1056a23043d1825d91760974079841b0b4e233212ec1990aa622fc45d80f301ae0e9420d884304ba23323d1c5510a9e1bcc3c980f308363e7437047a1918e05bc2a98e9d02de154405b887d0d723c7c65647918f461e84776478f8f221e3c7764ccf891a110a386c3a5065a1c34257416f82de2322086c8bf074a0432386c70d1e5d317600c833881ef02541d280f697cb03047fb410d916e22fc461810d11752d4e5a98be48ed30df42bd425d8cde199c234825c8487131c2658560827b04f43b48ece83d703cc2e48ade82371fbc465816f048607ac7ce88de8233023c2498fd1023604642df8e928bc712440cd808f0a821e9c1c58acb083205720f5c24303d63d742f148d58b1a3b622f1c16f001223243cc879b1dda333c34681990b42035c7db88c311aa23142358f070e4e1adc38b875902160fcc1a785e291ab0f2c56941eb848605bc0048f5d11aa1a3446487990f3621047768c5d03d523567ae868d048605bc05b800911a93b062a0838091ab19bc46487990f3621042a78eed01a623546118479199f317446048d585c60b9c46a88bc8487231c7ae8242895b066c5714243848612b40cd87990f362b8a256c8cd033212b246ac24d0c570b6c66782dc895b1a3479f8840848712b412182b90b7223543154dc1824a07ea256c16f119202dc00484ac8c57112c6e044ad8cde153c256819b11aa16e47ae85510c560b8c17e811d1d821b841268f9b05c13b0625588c08c5718ac758844b1bed12b646a85b901ca12b42258c7c98bb16ac3d3c66f0cce1e9a20dc6890835314e34480d308f6308a3cac18701691e4e3ca87931dd92b8e047848f016202cc5658f8502ba00e47e64a79811e29360c380b28f4f15047de47a58cde19d41268f87053d0efe33783bf136a117c27e83610e811b863d287a709a907ae46081eb117518ae2a7866f023a3eac16e819f03f60934315467f878210e2315c0211dd90b0e076843c84bb1504326422988fa18aa0f5c0f31dd505c6342817082df05bc3f74171832e3cfa0b7c0b7118e158c181816f0756066c0cc868f1e02199c33a84af0e4e1c6c0b881eb0b5e3c542fc85f7056a10fc45d88c31e5622fa0f5c0b70ac60c0c0b881eb0542231c0cc816f07561a3c25787230e12066c33a82a51176289c78a80b7116e3c0433a88bf145a025457188c3087e3e020f5c8cd02de066c78a80b7116e05c4463819902de0eac34784af0e461c2478085470cea22fc04a8f2f15c60cac461843f08762a340c38ecd0cfd05c605b88c1118e06642b1830307561a3c25787270d6e035c12e82c305420a9445b88bb02e2041c02c81e882e30a8405b8563060619d451388c7033205bc1d5868f095e1c8c370819b0a8e05c407680f505360a7446181a7045207ac7a78755136a3c5451642c384ba02dc46080d7118e06642b1830302de0eac34784af0e4e1adc780867d0cde19ec33386751836042402c80ed01e603d445d88c3056a289c14d829d1db63b4c4b48755067226d212ec0b71182035c463819902de0eac34784af0e4a1cd439387170d6e1c8c0cd866f119a11dc2d183f10f321e6c1d7825d05420a9445d82c3020e016452682e31d623eac2918c5c949b3a9453c42c3919a066424c867502e2)) (q (ReplayFast.packedGroup 6 0x224164428184160a023a4cef11b823b623a3c40b08950f0e22583c308911c6e27685b68e331d544da47018ade15ac73346e984ee31ba2f0c5e100491af60608f268d6703341eb46a589060f6421045e5891a16ea2f1c31f06360e122f0c67d0cf6031482445b9824a20022d0c29b03c20a7a2cec44b06b90d4e38083528ae315ac732456184c63632256cd7104d237b2255c4fd067910d66f585691bd110b6216856f0ad22d9a216cb650ad62db21e5c58d04ad0f1604e839c877f0f0c21c4287850e0efc1a8834516b90efe5b583471c690d56816856f0ad63982192c19703321f6a144ce7b06b907fe29181fe850f2d8c72583491c5109ae5b18e0f069e392a120ce7103c9085e0cc880c83d713f419a417182ee235a09dc4bb027505be4a0885905de24420b6cdf31bb60d245a4415182ee1e520a1c80b032a215a09dc4bd0ac104e6337867509a216641e4802480fb19f4337867b0cce01f2036c06d00d6064208cc67d0cf608b41178324821b19f433d82171c5e3ad2028c0510671042629181fa820f080410a8cfb19ce0d2459240eb80ea064203ecedb0389014e1d287b8803702dc029807d13d602dc029807d198e02dc03e854f0036150471685e301d6382200dc66f020e0424247801a821302dc03e8053020e002404780b10a9e066c7cd81430892202c4078553021a0a242cf83a51039041e029807d10160024407854f0aa2154c2a38107054239ec51387fd0d1a200c3ed8807032e1c32083c81102e21f6a040c1751ecd014e083807d0606041c029810901021f2c3e384ac8103041c029815102121f2c3e3811900a6041c0a88109016e020449f807d124a168475b89390d1a066406b81eb1206090449682f9042e24440f6844b1d4233e4655858b1d8904260a88107016e014c03e813b127e3adc42c8939032a034c178868d0272308c481846908de24d41df892d01ea3edc084859b0d663ddc38c82fb1f8e0ebc7e7413b820e02dc029807d127e3adc42c8925027624e20a8c107016e0204029807d0cde151c4a0893f1d6e1a141798151033605b449c819904d611b478a893512321214386892c82db2504179893f124a12ac49c4151928224fc42c81711271041e7ce810702a2066c3e787cd15c6041c05b894305e616e449385a301ae24ec22584771bee31f44198e5e82a33e74083854f0aa602dc03e885b060a0bc47cc8ac312b2084c5df41079f3a041a0a1c54f0aa2154c33a805d1c72050c0f18a270389050e15c81e1136a04043b9829e81d7154c33786670a821e9c24683f9081a0e2c1c086530112148417d812901d504f61a78afe821b084c1008bd712b233c2083c107027a04343e987d1095a2172086c13d001202dc040823b020e04340a18151033608ec55f878d15c5054609e866f0037066c047801b159602cc7e8809715723ccc18f831b0705050e09e8009016e020411d8107091e0436337883b0f021e0c776885703321e0c3c082f3056209ac234846d021a215209ec107010204f442e819b0aa624742a38675127a112c34681990e1a0e9449888ff0e461c24797832b14f210ea09ec0b705e604f40cd854f00fa3e6c2cf8288827b0c142dc89c501ca167c6264107801202dc03e82f1032a19bc0838143127a1f0c3e28cdd1dda034c09e8933090604320a1c009016e01f4178866f0d1a0ac462987d30fa2382c77680d3184611a42378937021b0f147b98286820f06540048107127a1f0c3e289230d0a11f42ce8eed01aa365c49982b1021a3edc480892b07963bca083c10712520ac40b841078d1a065406a8ee708f205bc393872502da1adc5da810702a2050a143c1750302048c2df80b482a301643a6408180a601f447a8f9d00fa020447b414182ee2932040c07d0282020447c414180fa23ca040c08100fa05043d487ab095a21320a0c08100fa02dc004854f0cde1ea43d58cf711da2134776819b011e3e6c56580b30162025c0a088e91f563c8c17082e30b7e093473e84aa8283181c1768af6810301f4479807d11f21a340ca812b016e002417b847b1e0e1c945da873502a223c43d487ab1dda050404084830602085c4748cd31afa083c7eb4141832a1a3423d8f070e4a2ed417b8cf711da1a9406a8219028104e60cc868d01e61724069813902121acc3748269050d04f63028475022a04f209cc0d3032a178456f875d02da1af41098138851302dc2dc844b040233e2135c59f0d1a39ca040c129010105ae23781150e8d054623d868d0df208647c6413b8d1a04ea029c0b700fa158c75b807d016e08f4029884d02d602dc0478ed3042e41340a88219040e2e52029c07d016e08f413588e7047a23dc02988f284d702dc11e807d11ee23cc11e868b027623b40cc856305e2034c611846908de23c41df88ef0b8e03d40848e991f89085e29181f882d701f405b823d11f214b4670413b833211e42f280d51dce3bac10b872502da2ed409d407d82d601f4405425d802a028c798424181ea171c158843482d705ac03e8555127105ae657816b00fa1f141208eb9016e01f4120821504b9090600480b700fa24ec345855f122e090444d85590aba151c33a852b0a120e9c2b887490e3610b449588cf0ec505ae05b807d001205ac2aa8f131276023c28488dc84bb24ec22585091cc105ae05b824100fa002465785551e26) (ReplayFast.packedGroup 6 0x2b9a524c26514f60c3409582fa93971064072471584461c52132caff15de272c1328a0b14912bfe57789cb04f62b9a577c30d061e3e0c1318a48959b0c34187827d04d2272c7c18a48957b10544164aab8c3e161a54dc4a31e891d3e349874e9533026c0144a958b22096a53ac1010bba3aac14f81af057d28fe73b80e69453175c50dc2bf05391d3e2aa874e922f06fc2be40eb83ee01cc07543e787ce245a37ac1a90de9281e35989b49403374c6e683451b95268682a8190932f0e0c5a0838a931f200c1d3880c92f330646bd826718b1259634a82b50bfd03e618780f9209214a62e9829a849313942948584843300b47a686d28407286c1018a9912ca27b44cb8219061e22ec18688bd062207e426581f7003a096c124496584062a6450d8a0112f2081c4b24249849228fa4b2c311116d080e50d831112ca27945008979040622da4bfc01d001a03824b2ca75131e2a6c4b2830d061e3e0c80b4979804e088c500449d95fe2dbc09a8b9c80cb019424e46dd8846110a2bbcacd00ce25fc2bb8a95140e2aac34c89790dba1b3c75989a106e22af45798aee940f019c1a28acc8aef15dc50389788aef019c1a085769343205c4d04a07869e019a4bfc97f140e08045144aef86fa2bba4bfc67b031e128c252897f1452084c4d08fa104720df477c8a95159a0cfc555497f95de085451444b38b5e25ea258c583077506ae032897f096612c40d581ee92ff06944bf86cb096a3a3c0f7497f92fe06923f6c7ed01a620fa66fcabf014e253266cc5b10b521352668c3110aba1a02093ceed0af9048e093812280e300dc0384cc78d2a1a4c2da43a18ab60ccc1d04c73863e13b4639412382460092660c1291e5932fe243845e9937154c7484c93813a0e82416c00d1059324604e8e90991b00fc7454c738a3a135235ec1530d7901c6038802480db02ac036406b80d601c4748435f8a260d7a4d6c4eb135931762d385ad1345316e18785d30d01315e2aa8b10929b015c4a64c238ba217e2027c04f0389306613e826918312c6e66c8cdf06922c6a5fbcbcb17a20d045f1494d8a0a0ce232cc65912992f761678f8e970f164412a45898b26163c34045878b12161c3404b838c220b82534c68908ee168c3038f7d094d299e5348a6703212dfe2e785cd09a92de62e8843f0bed2d9e348864c96cb066c0ad864b02b92d8e2d3897a96bb3ab46b54b4782ba01ec4c1443b8ba210ea598cb311aae0d3c69a49cf939e072e0ee81ca968314741b54b3d8a021a0259ac4bd06d52cce7b682390abe07aa50fcfd9004a3864025823891f323e470e8a1e965b07240ea8c9a92bf10944af841c9657373c6f7834f168d229e4538c6a91f323e471248ef91de34d2264c4c918b91dbe758876e964b131c0284931926234dc6b083ef18192c8625d84c50a89273e4e78d188deb143437a4b178a361512345c48d0ca915d634583ab0ae92c4e7358d228c3f187c0334b118d2a15f24f0c513042a278257fc133026e2ffa456cf091755229e627834118b5224641d88a105de224235cc6b9115a11b445349418d1e1a244a0485790ae24f441ec47512651ae623c883c847f08fc44d4325970e0c946d2833f1b5919fe5cb86b887ff05541ff45d58baa19fa3cfc5d30f3d2bde2a68f2e879f17541e7458589ca161256fc5dd1b692afe2829008906b0be47cb41cb8396324a27fc4ff106929e621e8448939f073c645491d8332273a43fc00f002e018235cc87f1cf2082c5d640198d722472008c01100320182526cdf30696374251bc04d145925366ab81cf192121a6434895108de2532513c92310a611bc49049479da20e0a4a1c33f0696377a49bcd5d068a350a443c4fd073238e20e0c04b03811aae355888691f3396c1f28c848eaf23e43ab8d548edf1dbc69449319262304c1f48c0092630fb41f58d3c923b353c0e78c8e8edf073c64641bf89fe06fa2b9c68f0ede15ca0e6c91d039921fe1068e788d571aac43f492f9b622cec1a88dbc92572f041058cd0907b11ac41e491d83ae2c4a48bcc2918760f8c618490f86f61932482c4df09ca13ac71141c189fe07021f3c3e707de0f946dc43e79b4e0f9c6d048ff997608346ac48ef9ab60fbc60543ff807a0ffc77e41cd839a23bc59941cd83be073464948fb83ba2cca47ccd5507ce0fbc69948ef83be073c58848e9966a083458b48d79aa2083465c48cf9a822cc41a48d56847f24e411f88f2917332fc1048d2890ab215444bcb2f1a9e216e1a78d3090ab21541a5835116552156599834d1a71210e0a88081016a274c028481d903a2ccc59683411655207659e8349069e34ba3e4cc57069a2c323a6c74d16362c8c1a58b208e9b1f241a8874c900f201c5a58b4106962d12403c80706a20d3c6e648079e16374a400c22d021117860d085e08d67165c359479d8f3a215a3fec21504262f723d1c21f17491e863d187a08fb732fc1068d628f9b083465a47598f4e1d6469c833f1a891e9e6988d3f0682353a3d1c21d041233023d0ccb3041a34aa3cec90f05d6231a3cac2ab11f51e4e225879197061122192cb8706960d146ce4143864a050a2bacc610a1215d23c6cc7307c631523bdcd411aae0d0469a4777822a11bc3bd46eb9fb60eac3754763974e355c65d875d89be0a023abc75718111d661a2834b1a5d1d361a68cde8593))) (q (q (ReplayFast.packedGroup 6 0xa6a1adc6831c721dac7bc8613032605bc6bc8fd91f620ff471c876b0a3e3ec41ad81fc87fb147c0fe831d1d5609346a1435b9c723de4757804d0a162b2c5af82dc85af36dc1368dec83273db47bc8a5282df1a0c02688811eda184c341816f1d5e29d40b781930be63abc0268061007600e4159c9f913de0d2c4bc419382de25343418f751eda184c0808dcf08723abc4a6804d063a1a640ce8cdf09fe142c43f85050ed607d41888acb01663a440cd82bf15760c1416e866308b629242c4416f929a01343418f6d0c261dac6e78061007604040b78eab032610e43aa82c710fa08445268de4832713fc66f894d1eda184c080868306220b5c4e98e910336064c755804d063a1a643b58dcf0a16018401d803910fe14140b78059085e0acc7ba8311049a0b4c77186810d2e10fc2f784f306e622d426b87e7110a20dc44583ab0d850ace755819d0566112c1ad824d05a63b8c6cb868086b7036c246842285af01342858aca850b3de4516823882df1a0c1888699063a28a40ce8cdf129a3db428284ff0c261dac6e78101050a10e40b78abb14ea0afc748859718e23b8a0b7c16f14523db430981011b9e0a1421c894d009a142c030803b10fe1a0c3b584ff0a0a337c059819b1d223c5c1c583fd092a13cc2ea8ee282df28a44a684ff19be0f9c31b82d7063a1a0c514819d19be14147b686130202373c142843906b601342858061007600e443f869900b20cac212816f11f234cc411895112aa1a3466348f98d321a0c51486131b9e0134285887f00c200e401d828505ae18dc0b7831d033a337c2828f6d020210e41ad85fd1d5e27e20b7c94d1e360c740ce8cdf0a0a3db4309810108720d6c21284ff06222b2c74886ff0cc61a5c2fe8eaf060a0b740b78a4c8dff1a0422d85888c6f0b5c18e86831452067466f85051eda184c0808dcf050a10e41ad804d00c200ec01c84ff06221a644bd852f084a075469989550a1a36f475789ee85af28a466f894d09fe0f9c16b452f8c8218dc34043e786e63a4216bc31d0d0628a40ce8cdf0a0a3db430981011b9e0a1421c835b009a018401d803900b210941958d3305ad0d6e2c5852e850b28a4309868319be0a141f3835b057e14147b6819d063a3aac2c68ce70a5f13b414a435b94522534026828507ce112c7b6842f00c200ec01c84ff19be108c1ad852f1d210d6e0268061007228a41ad828487cf3db4217894d009a018401d803909fe141466f819d0d060c4434c8059065610fc16b8e9107ce23e4297835b9d5e0d6a297c37319cd0f9e2f985ef0b0e31cc67342d7900a248c0cc86fe85671a445128c22850b1a0c514894d09fe337c34c86131b9e3db4080804d00c200e401d842f056610fc7ba876b06220f9c0c8828505ae27d429443e783360f9c29485f30bea1a042978611092a249447cc1d911f10f9e14582d30d0217bc0ea83e712490ace5148f6d085e25340268061007600e43098dcf0d061dac27f8505033a0c4434c831d08960acc0fa8a75049a0b4c26a86810d2e365e2d984230c8213ca159ca291eda184c34182b314e9331e0cc8da4856724fc514861305160134030803910fe0acc2868c3704fa036c6e34c7183aa0d72514c683009a22067bc8a2d159916262c483d68deb373c14e46b987562272341cd97157e35ac2bd8dd31f623e7c55f8d971ad6370400d8dcb009a018401d8039002221fc285831d013a2b1c787851d028215f40cd86830d721bd45148dd08deb39f415e83090de91ae634984bb098e0e842248f0506e60f644af8cc70d7222046388e5e9ba73ec47cf8abf1b2e3704026850b14a60afc56f8e7d061221f26e8ce9b09a9373e28085dd2001372e44d8dc19b2e2afc15f8afe9b6b1a3c28483529b5b383c72783ef18cd369e1d288c69b4b14341a946f590fa232c3f788b70dea22ea6d0c6910bf217fc2d784429b3b14042e890009b3301347d948819d3e22026cbc3031afb1a542be8d798aa628da447c2a5111d146e28c851b0d0135ae6a283029aab03cc1558fb89a8b006c5664d438a7e135260fcc7d04d2307a32bc22b1ea6204a14acecb09aa147c32b4285852a0a1269ccf550336064405980871d0d135e4e284d69a6707647774d2f86e6109267cc5190a3e3c3267bc495070529fe1098bc08ee312f453f45cb8b9603d43b88f28901b240c152880c99cf07546e243bf8ba20efa501c6750cce17fa1b4c0a106d110d62d385ad09a9081e103856f205d081e709856b1c4507be7358434800b081c1118515140600140f74ce18ba60a7a651c5d10871326e34a8126960308e45808c1980123c4a572c51f15c9305e0ec81c919452cb6349857c8d4b1a942124aff83b22cb2577c66515cf19d42be4ae5902607e4039823886d30da47484acd813608e2563c09d19352aee512897a94f7147c4cd46ff87561bfc6304a2598ba16b475f46ff8e4e1bfc5124a4999b22de2512c3ab1f692816108821d04362eb2385c5dd0e1527b6683826718250ff61fe858b08aa0f5a4cec26904f209f460b473b8e76099c13b8d788e7731341318c248e3306bc11c47158e323aaa132c26515ca1c544ce89ed140a009c5638a25041a13940e482230ad61cea38aca2504ca2b9410f802d1492009c18683110392161436586d31d1e1ab438a8a0520163f7c55d426584ca29ec1868fe5159a) (ReplayFast.packedGroup 6 0x134c09c431b832a394a086c52302190b1626382c486170bd462942838b160f520f6c5d70e9504463cc8111094e07b2113c209170904460d0819f02223bc43d882e50f3107b63cc8283044e06840cf81111de212740f687b50342067c0888ef1093a07b424f819f0f4206840888ef10a821edc1d58d228507089c1008798844f1e640d0819f02223bc43d8819f0f020bac088849d044e08f410a87c70a82335a113c19f0f020bac6594111844e04443e8878108f61f0a113c47f094e1e62088c1110f6211fc3cc849d033e07b466982270506335a113c19f0f320854113428386fe114a113c52b0f4104460cf847f0f3206742688111095211fc3cc819f044e335c10a87a0844f12743cc819f04461e82088c1a1033e0b6408e807b0f021f4418d87bf08ea13043d6811105b6180c23f849d061606741bf8d7519a6327c3e18283044e1a2433044d188fe114c3cc447f8fa21e640d0819f05ee11fc07a8780899b324c4cb44c1834206740cf82db05b219b464e44a99912083465044a7811e114a24fc49f0f2e0bc43bf449f85ca0b9c3be449d995e1ea224dcb8305f5126604782fa890f06840cf8aa688ff1e643e882ed0f6111f6295867e88a7067c229845b8402084c5c44453833e3e8a228c6870a5a18a218dc129063510ce12582e0884b0b7416c852512b10e8e2f485ef0d010e5e33a86670bed0e462e78506871f39bc696435b88e611f423c895a86431274693431f8aa62c4218ecbbf1bce04cc621431b8342067c30c82e083571a3c0d540f78a9a03da184c66f0ca10c1e1a78ce485ff174c14e42ef8cda1942137c0d30eed08a60e281e4835706647e2416b861205aa0cbccb1041a346a0b5ccb104162e6a09fc09b0e31047e2a6870c822f32ac47f4115822a2e4c1098cba822b08041058ba68227061434040f5823a0b62071cda9067e0d2c71a40d989d61d4a04ac02d0355014e2e98964804713ac0d2402195fe273a009c7c5063a0c7c1e287b9074a04fc3d580950a9a126400987d306160c8426b802300421f043c1846f032e12a439187090d3e0e5c19680f50f79008626b80210636124c04789968047004c3e984d70f82044408a81170f061ecc24982f91fa1004e00980230a56178a009c013011e1e0a011c7c50d12004c3c180e300a6044c08f87c108da008c3b38626804703643dd813f0f560c2c07187c50046014c08980130f06047c3e0846d02d608a43e785a30f7a0c6c190859b084603443bc819908fe09bc3b2416b8d12126479b873081b30f6c3e280130f06044c08f87c108da014c06c87cb0d12038c25387250e6a18b4171835a82271f1434480130f06038c234848f0f76175423480530f8a1a243b3405381b21f2c3e28053063a0c7c21240d986360c7c00987830f8a044c047848f063a0f143dc80d9027e1eac2a58689064205043bc81990e1a36a430287bc8227158c30e80130f061304266831b063e023c2a2838881b30c7418f83a901b1004e00987c481eb26d43d780f30ef1038e18f83210c0e1342009c02300261f3c3428229027e1eac185831f064212640cb847b1e0e1c8c3958731060e1342011c13f0f560c7418f85470a9a0e6c3dc401381c61f14344801300461f042d187bd027e1eac185816b01ea1de2071c13f0f560c7418f809501b30f143dc402380261f1418e831f06423304241845f1ef619bc0c083a30f721ecc177847b0256187418e831f05fe126c6ee838f1bc5004e3e281970d120c7c19087bb002633043d9811305de181c06c40138f761f1423d819702561874011831b00260c7419087c1092a0e443de89b50f5e1de407180f301aa317c62a833f0686394a1c8c47b032e1a24229871d1e0d04fe22d87b90f8a0e9454c813f0f060c8418f839119821f0408a87d30f8a1a2417a819708ea10cc069877887232a6409f87b30fa61e0c22d87b9004213343e2849b07521f2c0fe876c858725e44f8834113dd04fe2da87c5027e116c3dc831b063a0c8416183a506fe12340a086371b510b0e54c87830f8a04fc22d87b9022a11bc0cb852b093e0c6c18e8321074a12a4391872f090e15043e585490d1e1ca43418e1b152638142288391065a1b2435d87bd0b820b0a341c3a508de0c741a08e2a890f11bc18d831d063e383471383411c8104fe18d831f027e1eec2468380827f178c03d87c506360c7c1c08a990f06121c3e0811508f21e6c0cb845b0f720e94178813e8c6f110c302c9d7087917264ce873a8b4710fc2d145c78a9204ba2d1c5d10dc508a618e83210b92171c3d789b50f79036606c85a3045117562d186268b6b1f0426bc31f0642183c65f445b8abe116a268c7b30c0a33043e0445b863a0c7c05383a286b71eec1ad845b09a20c6c18e84431c66387c1a08e5c89a3135c18e832109a2174421e817f1fa1134622d84d109820c6c19085b50896396470f83e31cbd135e2a086930ca619bc2bc445b823e0c6c18f845b0faa11c476087d688b7047c23587c086b70d6c3dd44258aa60e6a1adc78706360c7c1ad84771d821e221adc787063a008c00980e30eb61e141d2831b1c220c8463483e51c89047e08f8f7a82df05bc2bd868302de35e4188869906b6367434a8b5f0d010d6e341816f06b6141477b43fd809a142a1adc6831c723de43098dcf0ed6147c0c98fb103fa04041ad82c7057e)) (q (ReplayFast.packedGroup 6 0x4b4048857702aa102420b83d314f90556096809301d202442bb8155102e1fec4a58a4b17ca267a0aac12d012609dc3588a7c825b04b4542827715d203a452b89d9018202442bb840b1fee0eda096c27901d228f413e89bb018202442bb8817132a055479340938126062c539806709b613d425084a301d228e452d8a650b060c640488577102e0cc44c98a5d025a0f8c1ba8a6f02ce063c5314331812215dc40b837b132508de00e81fc831f1b1437b418b812603a451c80910aee062c2518677094a1634033861f034e0a743838257002e0ed4324818f097613c419e8a5d068229820c7c58d012215dc33486770b6e16f420485fe81d3098c13380e882fb25dc1a78a9081d3091c04980910aee03a40be89b70eca26c44e6418580163dc20bec0910aee055c1d882690ec22ba2096c09106fe15da074c12d1376024c52c894b14f9024e0c2817d031e0304049827304da188c54283ed012215dc0ab840b154203a44c0804106862a720c7c25f04e6295a0c2c61f0127024c20e417d84e20f82049c2a10cee062c0d3829d0cd2024c2fc80910aee160415086770316069c14e80930cd217ec15086770316069c14e8e7a81270a8404885770e0e0ec44a74091831619dc0488093030a0cc40c283eb094611240be4185883a024c0c78a5d00ce0d3c4b683410309063e04980910cd2128c33b818f046d107613887fa831f103455641858d3229820bec093031e062c0be818514ce0fb61398ae88663187c20881a7053a0cc21f5c093012219a433b8ab50bf10f8613989d887a31c0c38986da876b0ed44db826d13750ed6138827714b10cc6049818f031605f40c28a670e0e097c5254237812606140c7818b02fa299a0e9c03901c104b61988a8504c6295a049c12d012211a40e980930c4a1abc11b8422812704b40d3806701260d2409681a701260d144ba41d3834e187a096c06703a60244096840d0fc104b609681d309460ed42f98448876b03440488469083a1f743b3412d83a602443fd841108322124548834f025a25da1afc51f0c8e1512198c26904f228f2003c35f000e12c211bc7dd0ec9074e03384df0cf6063c11c823703a60ed419883d1102e26621e8c06701220f6c0b386fd0daa206c43c43b5831e19ec11c823710520ed4134827904fa285450c86bd0ff50ed6033818f0cf608e411b81d3076a3e8435f856f011e20841008808876b11a41c083b50d7e15bc0478821042a080450641d380ce11a433886691052074c1be864d07a20f8456a82150ad223921f0c37d0cd219c4234864d07a2063c0be856f016a023c34c8821042a0d1455943d1894a288c51885670c4220c2198c817131908de03384df146a08dc54e882906620ede40b89a886630df456c8afb0e0208540478820846f076404883db02ce00d437e86d510361a6c01189a9142208547d08afa81230cc454f8067012205ce424812d8d322aa2048c12d0ff60cc41db823707a2024433d8b2d02e62b221dbc23701221f7a0b9c4a501a6170c43383a910bd04b60968172846f05cc1db84f1046e0f8443543b7876e08de0b98a87012208dc54783eb01ca272211bc173150e13c411b8fe9139108de0b98a870e8608da0b9c6690ce211a41e881730c990f4604883d10eee10a21e8c4a106b60f44235847110ed0f46250835b10e611dc4374173812212840b983d10ef20fb4239877d06b611e42a089568efb12841d2886e88e711ac238847310ee150443a43ed87da11cc25084a510c211e44a2477982e60f4425084a50ef211cc23c83a712891de60b983d101220e9c1f6c4a1094a218c235886087a31de45628a7115b20fb41e8477987be2b620b9c0910942289a048c469030a05f404881728eef248c250846d12410f464e689d907be0fa44e483d1137d02463bb877902a60cc4048899e8ef3231c46084a108d623123bbc469030a3f423b3c26714951d963b289d904d226ca3b2c27d04ce295a3a9c48d0b5e3b923a5c5390a7e135239dc53b0a861982398c03700da0092094c1290c321f9416e852702ca3302397c27d18291cb638582b88e570684394cd0104d2354a38ec54b025d1c66609826917f5060e0c1817b168d1c360cd808f091e1b8e341815c8a4f01dc29381fa814b0294012415b811e056a364cabf073e2532361c6750cce17e235dc0410186100c07346a189fa2cf2009c01319350a5600982948d3f004c69c4435802610d234bc01319b101c600980708247004c09141278026049a343c013143d1a160098f568d07004c7aa466180262dfa31bc01318b9178600985e08593004c16445b9802616e2316c0131eb518a600989a28c4f004c571460d802629b2303c0131fa518160098fcc8c07004c79945ef80261a822f1c0131d9517560098b5a8b9f004c7b545cd80263bb22e0c0130e5916fe0098ebe8b6b004c74145a3802618322c9c0131d0d15360098e888a93004c2df40258026009226ac01309a9151e1008b9088af2b2c03c43d98b26115c1ec44d78c4214ca269c213042a2f32268c1c7033a00440e642bd857a39f40b541138306044a260c1a1033a33821f3c09d07cd12a60138aaa894f00d44d641198232043224fcab9022107b626981ec886704842194023806a008a1dfc43f077d11fe2aa871888cb183c23244538b9a2d8a1eac06f17b90da62ab83688273) (ReplayFast.packedGroup 6 0x9a45d747c38c960c123e0c221093a0c4428f822d0f2d1ef6110849d062207f42a687bc8f7f0b3403a88128f7b0b340c847bb8c72190c18c47b98bda17d418c42ab8556202a3dbc17b031a02d23dac17f0b7203aa3d9c407070d01e62a4860500f11ec642c82eb12211ebe50089431bd20d046ec47ad822216e416f47ab99c633ca118c96104622d641a08b60860f2c6c3d5830716391eae1a083431645116e1be83771922116a1e1c3c314f10d261a48b4b0f562d121a4c3491bbe0d1c6f4434986921eae1a2835116851ea633085f886930d246ec413d97c604f45e547a39d22116a3cdc06f084a07da115c55d045515e634985790012006c2e685a70d851e5e3bf85448f1b0ac43b24789834e009c0c88593009d1e1e348864e8f0b005c343475394ea2b440e147398cda198c2fc458186ee0e7c22dc94d13d110ae2aa8a97006e1a1c1888a7b0b0204840628fa905b908ae33a86670012006c28c8f13086a17e2108c04d129a0a12049c66f022200dc055805d0b72178416e4043842a08440498753044237ec0ec84df04563de465084f9013608e400d85df00861b5c39c8cfd0a1d010e021842b169a28dc6f0422b8422024c10a8dfb0402335c1098bc50ea608ac116845b1baa37ac1a28de1129a1e061b88e9088b70d2c6f540938ea6024c22d8ef68b87366c13e8c2688b7024c3a985550afa198c22d85c304220df4403806f14f60c4408880370096009409082dd018a02ac2c045c38b861d4c77b80928b87024c10882131786116c28f8bbf06960d145dd8bbd06de170c4a640938ea6026c3c3809302221e02049c78708b601bc53d87530a3e08440888093036606c43c4878d01021e123c6c06f14f60c4408880ab0b7215242c080c51db11e263a9821108b61e1c049837d100e01bc08881b1011a009419784ed01360c4405583eb0b0203142e4409386fa024c40347878ea6026c109821102222f0c3c38b010472199c33780090036178c2d3865106f22efc1a58bba8f0f08441098bc30ea61e1c0d78bc3177e02c42b781e1101a2eca3c3c45b0ea608b40ec821304222efc058816f0c4d1e1676c808d0a86009412884d48d431a846f6478383b2075c5a54781960208e42a1801b0bc6169c379477f8cc20ec23bcc63b08e5116e10882010ef2116a3bec47309a908ee11d889284532c8411447538ea60854108877d0a4e3e847dd89591bd637ec64884c506a20d145a68e391bc11df63a982150402084466b877986fa2b0c66a834b19951d4e108821317862efc05882150422084c5e2834b17761d4c27783291fda103c5e3827d16e51dde14590068ebf00dc025895900de13143af81f68ecf0edc0e2476591ee08f449f475f822200940e28121049610923a9c21114fd1d0e0608024844b14fc0094047808e0892398c4df09ca2f9a390c7fd0f463542382c54d08791c0606281028dff0fdc2248141087909ee692827b1ab51bf613e89ec8d8f1e3c5db8d1a8373084c0dc45118b0a135e75384d6889b12dc28883bb089a0daa0dcc02d03721b1a37bc27318dd1b6e2b584d68d8f00b46d546c581120092360c0c1031e038235fcd5b04e6345227dc27318250c5e6868c8b1a3613ec68e83171a2d08ee11d88ea8d630cb46a0407f84d23612032c07f00ca1aa2351ccf511ad151e792807b0a8e082c65c46a184fa310a34fc41d04ad144e1d3886288bb117408944e18ea60ec225ccc0b04ce340a18bcd0f1a26001e2708513062e113c2c186c709721c1435180068d3709dc13c8c128d33307c13e82671b1d1a0609080248cf71d6451b88548cef210c40e467186ee2b1a334caaf05b5195e0cd83ec8c4f189c1d583a71926228a313c8b1074a324c45246239dc6147c1c2461f858e1d522cbc0cd0b2e26e2300ca8304d228ea2fdc03906bd17be2f785fb18ea0fa462845fb87ba0f7c62c45ef8f1a32022e7cabf200e0ad475545c38aa63a441cf8e2e8b7f1a348288e971aa916de03a81908b2308b40ff4145815602a40a281908b1f19d42808c910671019e03387308b13019c35043a380ce0e8a2c3c067170d160603386568a37019c28d457f80ce1bfa2bbc0670b1114be033852e89eb019c34f44b180ce2682252c067147d03ae03380ea8947019c54a44a180ce3342036c06700d903e603380f888f3019c4ef447380ce161a027c067009d10a60338c5a8133019c04c441d80ce16420a6c06702990fb60338fac87d7019c2f740c780ce031a1f0c0670b9d0f4e033875e876f019c76d43b580ce1c821d8c0670b7d0dd6033860086bf019c2bf433180ce39da18cc0670d010646033819083b70a840ed8aa511f5063e0cd8626828b019c0a2857e83170e7c7b2417d80ce0674318863b0a763b6c26a4167898e163c14f85a11e3d04b62938f10812700dc5454091805a27ca033c12d012215dc3f58ca50fd602442bb84a300ce101c221406782ce019c1a087eb01261a64033817d03160d3c0b3418b812215dc25184a512c6101c25d86c08127024c4e0827d156d05f6049898104fa259a0b3c093153a09f44df40e9882a20ca049c12d012602442bb89b100ce059c0be812d012215dc3248093136203a420984f10b7a16345254167825a024c04885771362059c0488577152205ce2098fe682cf019c0968093012215dc4d8832302e50556276835e825b))))) (q (q (q (ReplayFast.packedGroup 6 0x410c3b240fd834e009c14882b500360c6204fc09f04ba05bc07e8221093a010c78687370cce19bc004801b0aba156402583b50bc6046c18084350d5e26f431282c284bb03f404f8f0d0e6e13fc12e87d706fa084c3c2425d81fa1f3a0b8c193063104f633682cb0535046e17e824d0cd1002e00a800a81fb046c07e857a8237046c04f809b01fa010c09e82f9011e124c7688e0707123ecc025825c827b010c17d8043058e07d41678171027a027c08d80fd02820b242e98ee109550b26110849d057e29d414d8fbf0cca064c5758444827b05c4021811b059e0b340fa82c7013603f4110849d06220b240c880ab027a19d4770413d813e026c110849d04723e4c0dd84ab057e1d4c14d8aa50cca064c57580e5088a0d543f6813c89571a442144171813e010c08d82cf013603f415b8301047205c405883b50f1e1a4473e4171813e023408d809b056e0c0411c8a8b02e10c062ae85d682e3027c08d8043056e2a9444d807b059e03f418882e30c2627a41bd83711e2205c434883b70fa105c615b8e7b02e1046e04f809b01fa010c08d8ed10602023c703816f1f6221fc0fe8aa30b221a1c26284cb00763b742c08389091e290c4da844283870104746411b80860b34163809f013603f418881c3011e066c70383d302de01847d980390b020b0c08d901104e21b1a0e1c305008505c66e288af107e1be445940fd8faa010c04f809b01fa0be404788131f62381a07ec04305f607cc16387d5013e150c32386390c86147c110849d0622070c33085f7063217e4116855f0bc60adc14f870b0b3203f4164859302e212ac24b80390585070e2a085430086191c31c864304421274188801b1ad60c641db819309aa070c54d818508921a623f3c4490b01070e1db81c28f0b080457e45ef81ae17ba04fc09f0e9e1f52005c00b0f091f9654d85d909a91f8626581fc8fbf00a418247dd88963efa3cbc44b1846110a386c6650d2a168415c461788e224ca155c901055624ea2ebc221093a006c2ac84350d8514de30b84d488ab11541d942c5891a0e22102cb7b040a2fd20d8c5890671064e2ed85d709a904f610a8c7a813f04f40d8809f03260b140f181af0a6d169e48e90288a6f1e3c46e87fd0ade2032162c05d00be026c110849d0622010c0f08f791f122b34004801b0bc63a2c15a8797058a066c258870c832704f40d8809f0086064c2d3853703c606cc04787d187aa088424e830505f61a440fa837b086a193229bc08f0f2d064e0d8805f013e006c56681b3035e2574047801b152e3c34055809b00860bec0fa87bd08920d5415382151b7d04f60d8809f0086064c2d38537027a1f440f980770712124c17e47d18a6e04f40cd81b104421274316809f00ba017c04d83110b6a3efc3018442827b027c29b81b10326169c3e881e3045a06cc0218fbf027a07cc17d413d844212741888bdd074613cc182813d05f51f4604f85370362064c2d3805d0136088424e83110086078415a8f89159a19d433780090aba15642f18797033606443e8801d03e6040c17e8253086a25ec21885988fa3088424e81e1159a00242f1866f0cea026c02e805f062215242f080c70b3217cc7df4797844212740f08acd0012178c2ac855d0cea3de42d38043060a0bec21a87d112f514de0d881930a6e169e110849d00861cdc78681b3035e257433780090bc61b0c2c685a7156114de0d88193013e2a6418880ab00860f540378221093a14dc0f181b3045a0c1417d81f5086a1e5a29bc3110136088424e8549018e017402f804303c22b341828675001215742ac85e30bc210d42cc41938362027c00d8acd036606bc4ae81931cf61e3a0c9c01b159a06bc0d881b312ba3c3402e809b0442127418880ab00de14dc34281931cf60c9229bc1b100362b340d781b312ba3c3402f80431cf60bec0fa87de8363079404f87cf045a07a404d8311008606c458a85371c0e0c1417d8fbf0c221ee229bc08f07aa14dc18247cf8ed6253408345378d220c44116822b121d06c60f281b103d2026c04f8221093a0c4402187d70fba08c47b68537152e0f5458a87b9045617444bd830503361a1229bc8dd0a6e0d3c2694231842a08c23cbc4f30efd08ae2f585f1063104f60fa877e813f088424e809f04561f540f181b3062204f467c85430f2d04f604f81e30366088424e822b008633e409e84ef06fa15141b786390c860e7c3e7894d04262f8c5e8834517ad04f60218221093a027c11581e3036604f40d787d50c72190c73d83110136088424e832503262a6c2a182948fbf3c3404d80ab152e0c943de819286832f3c5e4834117b51f560a680428b03084c5fb409f827a027c09e81e11a8904f60f281b103d22c54540831100861f742c087d50fae010c09e82fc8faf1dac4a687d6827b1f741888043059e1ee4109813c8fab18e432187d48fbb08b42af8a2d0faf080418347d58f720c642e88f6d10551f4e2a187c0846b2b9411a414d95320c1204fc05d00be026c110849d0622010c0f082b51ef23e245668b010e6e19d433380090bc6192c323897b013e1f4417d819b02ba05340738b7909611f4602e805f044212740f982c70a9204e41e78442813f2b34337867500ba017c04d8221093a0c4404f80ab0a92178406385988f9f026c110849d0622150c14a8a9b08911f2e00e81028f8b) (q (ReplayFast.packedGroup 6 0x1efc4f280970321010e00480fd02de027c7d88f9f00cd00ce33085f68013010c01980530012006c07f40538066002400d8b2d006615ec0218305013e066c05980971f3e0454004801b0066010c02980ff8afa1a4c7bf40538012006c0198b2d006615ec02183050012014c0cd8f0f0cca198c0a0844b089202cc24280971682063c264804e80a700cc004801b0af9013e225879107ea0e0a004c03300861a5402780090af615f40c183968013013c019805308a615045cb8595033e00242e64053813e00cc07e805d009e010c029830503363c3c0838b970b2a067c33a80090aa20e5c08681090b9a00742c580ff0205041e0198043013e03f4182819b1afa019c080cf9f012e02ca027c0330af600cc2a0804f0bda17cc15a80330d2a03f402e809f00860bf4182819b020e023c080410786ea0c340cf81f903f60b1c7178319003a0fb40048430820300cc07e8d7d00cf138410083450a8d013e019869501fa017404f80430fc6078c109804f0c8e15e2027c0330fc6027c07e805d0d2a078c10985e900860bf418285b906ea066c0478067034e009c0fc8e2f009e0edc1f681010d2e110a033cb9703e20892019c13d0066027c03380fd00be017408380430282078c5cb88dd02b21ff41a584d31d1612ec25e81c5148214a209ec067006603f402f805d020e078c04f8043040a2c840e281a7004e08540a08529060a0bf427a813d058e10cc30242058c86191c1094033813e019c07e804300be041c0198b970a4e07e47df896f02b20e143dc80091d1500ce03382b5020e0814150804312de050401985f10bd603de32384ed0a361512019c09f13d600cc07e8043072e03dc2e8843b12f62c8418282179e3638e210ac49d047a1f1a102c067056a0a8404f89eb040a00cc3e3420580ce0ad407e805f020e027c4f582a1006617d42f685f301fa016402182e312de2b2c28d8205087e03dc4848c191272063c7dc829310b21ad456d8bb504de24d2102cacb013e1204102819b016638bc270854706960b3a102c09f13d60a84019804301ca0c144e282b30c9618e40b28a4108c617bc434820484273bec2fc85d30389060e3238f7e820f041c04f806701fa010c0c1821281ef027c4f580fd00b224e447a8903125a085c2e580f70656324c48c4213820e1f8c04f806701fa02a4055805d03c60cb467a80890a9203e403e900719261baa0c1c05d1efe190c32386390d8617e421486790b01041e0c1809f00ce03f405480ab00ba041c021826519560f547dd83eb1fea0b1c1158698820f060c04f8067056a03f402182a113d617cc2fa80330f8e041c1808499015202ac10a8611121d041e03385f3030603f405480ab00ba00dc021843f0462041c252825d04260bea12ec04301fa017405580a90462060c01b82c905f201bc4e286e084630c145078213810e1a120c1c04300ce3dfc323837d01fa060c4bd83971b3a324c3758da883070df404f8067056a03f402182a113d602a4055805d006e17cc2f685f500661f1c109821505fa0bec3258639010e054c0c183190bc20aca10ac05d061a16e40c884b10e020aca109c0a90156017401b821305fa0bec325808702a6060c2da4213815202ac01b830d01120b22019c0fd00b2027c11e88f30066239a033c21300ce05643ee41f98a4a07e20acc09f172e149c1c28387080e3efa033c06704260852033cff9042608c410980fd00ba027c1c4815901fa02a4055803700f6027c15c84f5020209744b98066871302a405580370f6a01bc0c885930571085604f80fd0fc6078c1968eb704290cb60d38027015202ac01b87b512b201bc1c442c98b7215340c84231833e08c43e342c38c3240d2149c903125a216448c832d032a172a109c01b01fa027c021805d0526084c3f182c30c8618e416484ef12de14ec18c81930b031d9c0f142c98426010c16186430c720a4c07e805d03c6069c013801b063203f404f81e3076e071414b8eab1b9e1f9a109c043058618e4321829300360ae418783190bba1574224819f02290806100821317190b0e2678b2101fa0a4c02f8043060a0b0c277818f1d150b0e07e8f1b1c7216040c7844a84bb0b2412e429386fa027c07e805d0036010c4f582931efe190c31c81e314ee1e3418c83b7064a373c0e2429386fa03f402f801b00860c0432186470c720ae418783191b9e0a4c14781450585085610a82011991164627687710a8915762a1853b0325133e26784c30a8910c608184310c1913fe00a87ca859f08041098b8a83f30b3c0fc44e18402084c5ca444586ca3a4207ec0b1011e03f42bd8043104a03f2183c8250af50b36125860484631a8c2b5856f040233ea0acc449022d03f607e80b08297066c0ae41078cd60c34339815881fb0c0404f888d046202040f281e9060e0b3414581b7034e009c02180fd020e2e0c421819b05f503f601f81e9056a006c0f2828b013e010c29383d512b2324407e84bd129a18fc745814b081e0a1a118c09f111a0c040f281e9060e0ad400d8231129a027404f806b1eca08043a642cd859a010a183c1a7004e067404f9007046200fc1be810712b23eec26284bd1d16138415c4231813e08c41008fa1060d0e26262878886033dfc02142c980860b8c11e82c90eca23cc37c88f0859b18e432180fc809f0edc02742c9847a213212ec04305c6) (ReplayFast.packedGroup 6 0x89615a81fd80a6004c43e411b8ce215ea07ec0fd0571046674e88c681fb15ec77b811b00be0174009831f162202dc08c85510a9e2d7c56580b3012e38bc74d80fd16be15ec2a0849f004a08941e782fd002602dc34a80530ec617cc2218139031e3e0c1f683211081046e15d8695002615ec08d857d07aa0df40d4c0b70cf5046e5af801312de2b2c78783d305761a542be8061036202dc01d875881fb03f40d082e080a73e74029408b839e2fa2029c053002606a40fe4053823607f42aa81c71f620044029867503820bdc1fe4087810e022c01242f7806e0bda0fec1fd0af602c41be89e9038e07f421580b10af60ddc364442b83fa0732165c2cb08f107f60e38aef03fa0ff401b850b1516013428343fd838e014c08d8aef03fa3ec4262814108562a2c282803b0eb6038c0278b7d06d50c06466830b108107f6009811b0402071c2bd8b5f00a63ec4180842b1e3e2a2c3b68cf9007600e401b81fd15960b74145871b07fa05bc192442b838e046c15f80208603071c08d84d115de014c18080370282286c78f809b04750ff67368d0904e22ffa08dc57b0a82046a11dc3050cae0bf208dc11b0d2a15f400981a9816e15ec11d80b082371a542be8013016e014c2bd8f0316be071c7d8801103823e7c11287a502361dba029c1a90026071c3f788bb1196231c029850d0b7d0fae1be84ef0dfe0ca20d4c695038e0fac2be8553002602dc77b88b7117622fc0d48da7191d0fd613e8bfc87db004c2bd857d016e0de433d43eb8d2a3c0c48b43d59e1e1d6c1fe8f20876f19bc32941678d66059c1eb4389969237cc1a88de4857b126c18242b3889217743c942af9b7a077c59d42019dbe232a093c027076d014e80287ee802715ec2a082af0af60df410082af00a604442bd8009006e2d7c159837d0026023c04481270eb20b7c026868085670abc05580530af63e841598ef6855f02c47ce80130af6014c113851f055e0a4a03ec2dd03e61752009c0530012348c694807d0012014c6948d2300260d2c6cc8d1e855f2a647178028855304440b0816300721a0a091c12308c1082640382090e99048616f81210d3e0b6a118c30f0b2600940c880c9053d07c6495821b04122e4a08ac8a10552241a029c0530af6150415740538af614fc29c8541022a1a540098053046200447d887a9060a0bf4047819b023a0c341e981f10c0626ba118c6951e0615ec29c85411c5e1f7a029c57b0a823dfc08a86951e0615ec2a0801316be15f40a081c1060a0bf424f82b700a61e9411241158462045405841db83b62c9a157cf7f0161060e1b28ac681c736a40718e03068a38820a6c2ad055e203a09ec5d90a0d0456118857b0a82045478d8304822b004c15e82bf002605045778a1b00963ec45658b5f0af605340dd813d03062d041b981151c7a118a0a6c57b0a82004c0a68f1e857b004c0a0857b0a820af4029830486eb0c340c840538af6066c54c8052868f11ac43943318bf23fb42ff420d841a087458c430195160c02196c953065a38dc1a88b60865b0d141a38b6c860f1ecc74543019f620bde2c98a1a8427002410942ed80823a2c20a8386824f049c42782ed10b90b3e004898b043e28ba109c2131a750b2600488e8840b34a40ef8b28824f0bdc1758912802715ec0098205024d08ee1be8854824f02c4009c009024e004c2bd831f162204661be867a8027049c08c800903ea089c28f801303c23bdc7178b11047a02cc6bc819b02b2150414941599a5201f61a28d20802704640fa812700ba04440f18b1118ae0504361807d0a5213b42c68012824f046400481270af60df416481e11dee3e8445c823b059e056211dc23b1a450b3e1a5820919690b26093857b06fa00240f18377158e25343ac42b388561d7a11dc34b1a3d056600482091971049e02f805d0232044400481f512de2b2c113851f04762d7c0ac81e11dee3e7c79e8e2f003a0b7427a80e1049a049c7c8826f05270bc4179885c82b304640fa822704760504088815903c606bc0db8f3d049a1d2a11ec0091ebd08ee15c823a844f08f410d8009044d09be696827d17fd09766ab834b1a6908ee08c8e7b047508564f28214847b00247d1423b8012342410d8b9a83eb00245028b9d043e34aa08cc231016204642bd81f500be2d7c58885510a323a6c2a082fd060a127c07e8028823315ec0fa8141162204640cd882483eb07d4118c08f060d084e00487cc832f00240cb41f583ea08c45af82130a820c140c7848705f908c62258114824f1a4c29e8126842b002481089fa842707d433f41f9801232c468d820f173507d62bd81f51f423bdc0fc820586fa0806004885483f33e840d9809b00de147c004805f01560df43de90010eb107d6058857b03ea147c0f08ef71482050415c870d15ce0a7a0fac0b103ea026c3a780b303360c120fac05d0af6078c0c1c51f0a4e2b1c520814102b204f40e2415995de0a6a09ec94d0012140c027810d9aae35041a28d4a813f02ac04f410984e21bda083c9850b49040e16382550996266a07fc1f5058e064c14f40fd89aa3c8c302409f81520cc42a4406785c2185429b4043904e11ec23688708013002404f80430af62232021c009013e223407e800902de1d6c00480fd00860df404f8fa102de08ec66e83a51c01010e004809f111a010c2bd40539f3e))) (q (q (ReplayFast.packedGroup 6 0x274c0cd809d0eb20dbc1b6832712fa18a411d824d1122056208cc2bf0be617d443f82b7061e004c6cc83d9110e046445583ab1151046615b830f057e1ee42fa887f087e3db48008fcb08f20b2c169822710f9019608682b702822b2c15f85d300223ec443f8219003201846cc806507c223bc44a40658032221c6cc8539057e0adc1878fb106c20d8c04e85d3002221fc565814104320f6c259806504561a5c30d83a10a0a0b044af8fcb06e60b4c1704061802601841da80130dd605bc6498fa503820462045c0b71e1a0c0a030c2bf056e174c0088fb110fe2b2c0a0821900c2366404585f30219022e01d8a8b011613d2030c019057e0adc1878fb10ba6004443f8acb028208640098061063e274c0cd8361078a0f846498fa50c6e070424a829f071616344d743e18be217cc2e9830f110e08ac239857f1d423db4800829f0976036c30885bc878b0d8c04e85f30b6216a434b86290742324c7b68658863f17c42f985d3061e263c18f8759009a28b4529857f19450c7e0c7846b01a6302a0b3cfa502ce10f2030c2bf056e174c0088fb110fe2b2c0a0821900c10bde069810a84330c3c1f04065872e05042108d2f0432324c1b184f302d21dcc199806484330c7c14d843b098a38e208dc27109f5018617b834b09e9006600c816f0432004c08d82a1029a0f1401d8fed151621fc3618aff00c10f164b78acb0282169408d801902de0f14232c271114d0f1600c811b02de07541e2801300121aaa08dc0130032046c1dac03b0931002e05b800b0605046e00c816f064a0864009801902de25bc56581410b4a046c15f85f316a6072e13e88a682370f1437541098216066477f4099816e14ba00cc21900260064150814d10fe119c6cc803b1fda2a2c36181cb00c3189c5818108803321fc4b78acb028216641da8141159625bc43f82190026119c6cc803b060e3fb41e28061151612fc04c83f5057e0adc00c8443136a0f5c232830503ea046c0ac4019880e10fc2a88d3f0e4200644414467870a0ed610c83b5007600446cc83c509de0ca40c7840f15160de47f6801308ce154649b846b09ea0d145d081331805119e5d28c0700323534099883a87eb0fd468e43b58aa2119c348858105421554361873909560ed429d854303961e2c3d4458182822b2c4b785810b4b21fc2ccced70132074a2c0c55108ce08642c0859585ee13d41a5850c8b0317cc3238bfd04ee34222bec271180d0f8635783e1053d119e10c855102822b2c4b780130eb201342bc842f087e15f464889d30cde066c2338cf68afb1d6459083388af3294c80085778ab632422aac6450705154615f84a7029b05343f482b1113d153e25582b68a6f144c29b85418076004c24c43b187621eec08843e180720f8440f453fa08a203229ec5ad07610866289816f078a086429cc0130dd508660048e4b17ae38ec10c881a8a6f144c294c16f01c5144e12e8d990219097612e8d4a8117073c0458c948a1b301c283c27d1aa5140e2928523045513d6607827d1ac9138e322859082d305a438c44e1989209f46fe44d38d221ea2268c6910ca105c618781708263379c5ec813118d112c65f0813118ed096e168902504b50c0626284bd0601129e6858d110696346224fcd111a320d1468640659d861a92017c02f00c9126605b84988937388463c83ef1cc51266181800b00c105660ac8d2287b324c41ec8756890f19b433185f6890b19d433785990c51120e293867e88ab0e1422a838a88ff13bc19443e183360f821ecd0030b1210bc1ec446b90ca144c43a4457897e1512219c5e3047110c65d5821b1a510a5614a827704c6308214acd7704ce31220bec54302f9082e6578294812b082c04a442b80121f6a149c29302350ff600487a087db32bc2e04245801209121f5c009094d0efe07d83be824f069c09343d5875636d2124c21f04910ba61748a68816f002405b408b84fa022c607436b84ee09e461d433f84a20b72100c20110f90c7e14d84cb0d490c06265862285ef34f413e8c0085c3356469a8cbb09c62e9a15dc1091fa90a6e1c2836b09060e2a14cc29b0532164a112c0250c0a115a0fec1d91b6507b60168ace83930ac449341bf819206420dec1110c09060e68c834b1a15045608a8810823300640ec81c9182e0cfc65340fd84a60f3c12a40798a9a10e2029c0c70aed004e029801300f23bdc07e81af10f903f60098079044a3bdc0d385550af61fbc1708059118e232c45d8fc30dda355203cc0fd03fa07a42bd82bb033a04640fe81b70e9614e474d81b515de089407e805f03da00740c180890672050456585a10ee635b421e8f3d089201e41b780e282330aec07e81bd03d20aec1129007002603f47ee8aef0af604646d883eb064904663ad8013023106f62bd81bd037e0b8622d80b0857703f40f181fc844b1a5407e801315de15f405b85530cf61a541988a8883531f9418c40fd8af615040fe80fd18ae026c23f82b881fb03f40fe857b03c202c41be8b5f0102004c7d081a91ce20b845588eb1100d06a607e857b03c202c41be801316220c7c0d4416981a21bf207ec0fd03ca07f208dc6f1119903f607e819b0af615041508013118e0c043f740fd8af6150407e82250542046c00988c70026232c3f78b5f093e016445f88cd02d20c2c06b8841031e230208dc11b1e1d) (ReplayFast.packedGroup 6 0xc3c0294561830e033c0504555874226ba2a8c0091195089e1b582268a47098c5fd4479835e3de2010c02108f1146e08d8bfe8943002446042d38a360b4a172c14701c107f62ed84a083bb0bc4172883883ab07740ea81fc83bb353c0ee8d1088cb10d433084a0838b049c0e242779a4609dc60340e781ce3fbc23244fb89f63792219c795123500160e8800484b701d412d42cf995e10ca165c663059504d609a8eb0827b156c09e4215842a0b3a117c523045d15060d087428a7f1edc33b407d80fa0b7a07fc19f01fd001e1ef8006812702a40494145807a051229bc30f06bd0b2e33782ca8a5b238446c8475108d14a6788860f1ee6204a09dc13b0a270c24789421b9a3e086c5cf450b85ce21ea0b0c68302c10bce17882e5109d04d617282f31225037606f80dd004904c609a813088cb02f421e436b8a3e1d2479e4237846e0c62064c25704aa032476a422f845e38ba136c26d06d6170a16bc66508c90806100827305ad080610082d684db09c41368273189913f63b381e489f709dc63344f7831a19f474844d7988e09f46fc44cb861e0a3c28d42439d220e742ad833a814b090c42980a5125112ce26f81b8895b02843148e90863b39c42e44135826a0c72255cc3d04fa375a021c3ab0085128e06c8dcc888b00940508444872313f4800433787220ec2038c0a100e20e7209bc1e5057d029e803876b026d028e59980a3014e0cda24fcd91069635ea119cc4f18d60d3c58541378466253425d890a826b04d409b8b76849b064c1268c9d1db10ace159827704c6307223dc19f036608b43bf43ed9eda3a84803429185220ae2119c76b129a0fb4592823288d70d3c5974347969e37f41a78dd685ab069c0134243868e090a0efccad1a9e077c5974113851a0a3c16a81130321029623d883c8143028405243098cce0c22177c66505dd04f6199813c829f11ac2564149829e05240c84499801a26aa23ccd6f04d2375a16ac19105aa0e9217fc593053d090e30b893c8243048412a82430b0d048616f81210302090c17f446b84f21582233c46704f2098c6c744679bee09a46b944658cda19d433c81a88383070412b42d38b12135208ac1150d4108de29282d3046e128a0aec49302b9117645b8af7117d115e2d1864e80e701cc2db433587160cd41c244518012408a21dc0091fb906c622181b108791086199844287eb1fd43fc87d90df21fca1f0cf7907650f6640582b112750ed62d585b309a90d3659f827d1609060e27284d70349006600c8182866b0d8424a429d929a0a7217fc0c504ad05360a68d6885db0234362429d95be0cd45288501053909ae13582ed16d60d2c5aa42ed86a20d3471042af85da0e1210ccf930049080613c8d94830708643f4414d84d236da097c12f029a080415783e0829b04bc0a683b4825f24bc0ed83d903061fa47638a030b36226c17f812f05e6228217fc4ab043104be009819900120bfc44e88a118c214b4392812f0e6a197422843d98bfa0f6415783b507c322240098ec91b790f662fe814c878b026c71743b5801234521d2c0c504b1060e0c1887c86b718a41cd42db85b60b740f98680868f0d6c23b83468743132c22b4317891a0e2a17fc6b9113508c64c780d308d5014e0298230856735c41338c42822b09e437440db8752171a029c01d01b60642010c27904c635ea008c63b0c6205c2005c0130042002c008402180420044285804d144228741a28a2a80430ed4010404991be0e94468402180220acc1d0850b009a0df40248013006e2a2c02982ff0042144c7f686c30e72189c688837b1aa2354c5b38d4d0c420452029c2b3002202ac28583d30742144c2f685f51fda0dec026837d009202a4009803715160dc41ce805308860f6c1fb83171a92353c6a98d511a8e353427b8006862f004428583a1002602a40268371073a1baa029c43f087a0ca402984bf02760c5c2e243b58022004c005c00b0a150c5e21f86088567004c008850b001614dc1d083711fda00441bd837d0a16012402680371516112c15982bf07b60fdc73e831687430044285804d0026002c3ac437580260c0c05b8acc863f159c6af42e18ace30420dfc32f0f763b62062c0c5037d0a8e3d888c8847f140c34b4219855a223a092c4ed0a3618c42a240db853e049406d405388ba014a0e5c3cb0b1a070606480c506ea095208dc2770235060e15687ee8237099c67f4019855a0a8c3ff401180321504008406584e2319a008c065003200444b78acb0282046a0b3c6910bf1046e0b785a508c9019600c816f064a0afc15b80650be62b2c0a0830f02de00445a985a5039501962948019802200640a08acb144216942be40198022050468882bf159600640088a210be6354c2d2806184fa301a00ccd4b00230194030803b1b3200440098a8b15fe0062032c0611b32004408d8065192605340acc6750cce0cc2032c11b02820184008803b00262a2c032411b80c23664008849e8233046c1fa4061802601840b785391f4a0c0a030c96f02822b2c08c85a504e20182032c06502990466008818280cb008417f853e80c330041a58c0e8023004c030801102de00663758fa50d7208fa008c5390032004c03082bf056e3ec41b081411596174c008887f043201942f981190c4e3e942ad8f1f02b2059c22141598ba6050414f830f1596)) (q (ReplayFast.packedGroup 6 0x15431682a913a60db427b4217881e00e44eb82ea81cf103c19484bb13ae039c221410780262322073c039042e039a01ac03509d6041a172c39b045e0e7205fc0bf05c9079e0f3812e85ff019c0f44113883a044a122c4f1081a32320a2c5670a6502f60a280bd19da336c1a58ce8828b2c7c1228ce8817b02f46778fed19d502f665b80bd028906b607881ac848b0d44676414584f2333205ec0bd04fa2fc205ec0bd028a00240a98b8f09d2002c0e38000828b04ac05ec03b04fa09a45f8881f1985029e020840f1ec100162768b171e2608ac2c840039b2236341228d911b1a12d46bd800300760d4459c40038006325c6c881cf09be363452a83511672363c6838009093e364c00280310b0a30945d88b03017a0512002cd8d1b220d4459c8d990006078c24f8d931a0e15bc0048c9709f2073c26f86cb0d9e1b3474786d71d661a740028af30a1e33146c085df033e01dc15c8dcf05fd000e2598b39001636446c680031b02029c122c3451afd029e2598b3903c2364468384e11b2615a402581d909be00240ce8a550a0a0cec7559007014e088403b82450dca1b3440d80311762027c612400389c2364c6838d9103b2002457983450e7e1d146bf87030daa253440a838d000513866838d9103b2137c25a8d7b06fa2ec41b781b91b0112d66c8834b1b1912ce6c883511b19127e24f837d17620dbc6c08d911a0e002c0e384b2893f127c6c644ab83c2002a251c58504921b3425a901a893710fc2bc40fd8eaa26d407e426f8d3609ba24cc0b7001602c41bb837d01163e8404d87a3159907260e4880483ff178c0ff448f9dd240aa235c1e30015119e14e89b4827700b475d813a83b7071c00581da88b717cc7ca445393b63d1c29a41f183e210c216ac2d503c9070633586730ca1044e08981c08863058c2588840881705947e78f8a867b069c013819d0a79086e0728c0a8213002402c82a100261fbc22b89410b82042207ac37f02820de40f0805d00be0ae410d840b01ca12642a0883315323c6c2498f9f01ea0cf409a87ae8817004c27183790026112c20588ef1b5a126c0048e308817128412e421b8026138c1bf8379091e12343e182930816114c004823d08620d2c10d445387b6071c25184ab0696138220bc1fb0579102e2058417091e116c01c845288b736bc0334453903e119a212c00b01610f7600580b4876f149418c41ab835623221d0ca4102d10bce1368d67103e3d842478fd0827304e422140438086215a143c4430ba21c12114c4a1037a035417941a581b2080a0abc667076d051e1ee89a6827700b40d2410388d634c2061c1810ac1019e7d3810301860ad41438067028e004c07281570a86123428980b106ee324409d81e482af06140098228828f2a6405881e5030a0ddc1be81b3073e40c2033cfa70206030c14382b500ce14ec2a181470c8618e40c284fc828f2a64058808103ca0bec35e847b1705019e00983a1060a0bf473f808f12d2055c0a38a991d46019c1c180971682149c1614287850e02c2175c0e708850a1e0618103007a023c07080e5077e15fc345829303ca3db41a4413981362b3409c82ce84831a342db40db85461e7406d82ea82db0eac3ce40c38162030c047824103ca02041be82b90eea0a2c7d0842502760274285816c82770dfc009813b08b509061208304818702c408182b903ca1dd404780e5007a207c04080c3050e1a2c3cd842502d90a1e18282bd091a114a061c03d011e038406180e5081e0fb414345258a4a07ea2e1c28b0579170617980d3037912c62e0884b096117066228bc1026637c22dbc68f11c5115e00488c688a7149c1c0431d8cbe3fc2118c11112f6121c39d87868207040c0584209802608c20b6c80704123ac2081c08f02da0c7415a810303ca1bcc11b8453200e27a2229c691002606cc78687d308ad0c76081831c846f0df41bd8654820705b411b82fb0c221a4415a81e5024e16dc08185c108a60e5c12b8f0d2025170611b82b50b6e040c0f2816d05f6184434887b9016e1704053881c8b830df448745b7846e05b417d86110d2207940ce8081170601bc40087b906321cec326859786f609aa267c06f1ec908de0b68237048302040f282fb057239c45c181af1f4108de0f2801305720a2c0b485b7037905b618284cf046e0a4c0f281510b2e39c4651839704d60dc46488ef902d908de12085ed0bea0ad41498305099e0794403808102ca0a4c1be837106f6118411b8777069108de1498237045a0ff426bc52d09ad090612084ce863f15bc18f44cf860a172211bc2371e19019e59084ef099e0cbc03345bf9cae087c5ef45bd851607020d5c1ab118d164e1468593032111d646c847511c10c7618e81e485d722fc42882eb121915c62b7857085e7002442042e785e60b9a2dbc0091082002406985b598da232216ec2dd0cda121c3a841bd80121fba0a4c157037a05222d8c6670cde193a0f7c1ef162516ae27885f10a061df2279c58906750cf63858fcb0679115e08884f308ad16a605b81688117004c04545a5940e3aaa285c3770de63a4202bc19d00ae00920eec1dd0a1620da2ccc2bd05b1164e03a82d10fc20e9221ec2d70879161e2d7868a8b030dac19742e7917a0b9c42041258cda198c092457f860a0bec246861116cd096e0c880c504b514b6422852c80a7) (ReplayFast.packedGroup 6 0x5411c81bb035e1f0415f812e818f067c2ae854313ca00447d08a7b00de023437981bf0496086203ec015065e13bc135404f801607840db8acd016e352a021c5fd06ba408c004825c802b013c02180150622004417f8498809f010c05b801500fa013c008832f09de031c06d8fa4818f0c4404d80c70016084408040c7833e29ec03780c6820304a40cf81a9070607cc5a085491f9e0f341e3844281b701f400a800b013608e4255805f009e00440cf82111eea16e418282f280fb010c00a809b0022147c0cf80b7047212ac03e84ef06de0df42698155073e0504108879280fb010c00a80110a3e067c03e800b013602dc11c84ab035e06cc02e805f00120c440cf852f0f76059c2258fdd064a0844801839f1eea108c03b86110a820b6a03ec54302a9010e0218543002a010c00880db033e0c4404d8a7b00de0df4063815101020dfc1bb808d073e01f433d8acc80fb067c28f815514f6184400a8311002208b44a687bb037e134403e844902ca10f207dc31100220bfa063c00b015616e42a4809f06fe064407d80c70db9036e00a804f0a56050c08081f31eea14e406d82fb1a45040600a80430022150c212819f01621524409805d00be0504565809b0622147c0aa80b904220f0c23d82cf04a20f3c09c40b98c220c442af80b90f760cfc1054043802a0cbc27780430136074c1bf837301620e7c08041d39a9a35741a58d36836f14e42558f7880870cbc2778469008606a653d894680870cbc2778015009e0044234809b00863c5c78883770162040629c82110f4d010e04d88550eb2002c02e82850956010c6a982731a2100567d08015065e149c2778101070504260048841042e0422094c7c305261eba080c015065e13bc2938f3d1f42013c0588425020203d415a87c3052604a424a849b0f5d040602780110ec21f0c13640158a3e27940fd8f3d002a18440d481010892074c0db864314823aac1b341b783a606a42a1851f03f63ec479e801d002a067c1b5846b1ada13540db825683a704040d485430892147c0fd8fb10022013c0f0830300190456098823d1081003628f81fb1f62078400e800d0a4e3cf40cf81d305720934256853902290c0e520872c8203150c28f81fb1e7a0404008861109a2007402781a903a629044f2819f09a616a43dc41a98022040428f81fb009e25fc0d4830313ca0bfa181c303023106a60088f3d0c22279428f806706060afc1d084d082ab0b5c33084488203333c24689e50a3e07ec325804f002220b4080852f016e09ba080c6410a3e067c33a85d90351013e54c8fa103360402008c4ed065e0554276851f033e18ec00884d50b1a013c0d384a9045a1602027c3bd09da067c28f8011076a0ca426a858d086a002c02e815513ca0dac3bc809b050a02dc225877a802313b4263863b0c62049c1678fa1077a055428f819f13ca0ee42c4858103f63cf4293801d1da611ac1e5855d00220a344bf804f0c5214e427d43bd89da0cbc0aa819f077a02c47d08a7b010223542f143bd89da0cbc4f2877902fa067c28f801102aa2b342c083bb83f6007412b42cf81360b3a1dcc6450b5e067c27686910a3e18c423284351f4219844f2858103f6149c2c485290d6600741e589b51b420ad421243ad89de0dbc3148c9086cf1d9c23541a98a86168c0d4404986ce0122109c213069610aa1c6c94d08d50ce621c84370a020ce21accb0d06962c22124cc3d069631220ecc4df09d6384a05ccf790a0a3e92012cc6f06b231f464283ff161e00945c0837d190e31bc2b380b9071a0dec6408c650076092419484bb09860d14631900318ea048c22781d8871b31bc026834518c509261fb8c6f017231940128b8106f6320463a844f07fe2c3c01d8c85068a318c026824908c2048c22f8181099219bc740424998de32140128b8106fa321c2b381d988ea304c00488da817300941b88b80804b0ffc587803b190a00940e381cf15162faa012c02518ca321426f81b9182500961b78c87004a0db46404025990a07646428c6f0ace0ffc587821f007616141a282490d961b4c3678c63096e145438987111d6601345fc8533033e01dc63e802501720e3419484bb2002400c2138c75077a11c41dc438d896e0f6c1fb8c75089a0eec1c6846d07590ffe1ff8c8488eb127c2598475170231646098c8509be15ec0dc836f18c912ce23a876918b111d623a8c6e893f07646424475869632120ecc1d9182510760e3800a87ff0d4463743e984be000a1f1ca5303c90e6e4e1827d15ad0cee0b1884085ab104404242638a9a10f210bc84508e9069680a80d8828f09940a38ca5028e0ffc0d28217040601ec16a800912e20e6c19d83e30006098c54143e387c6036219dc21700f625c41cd8ae104d2291a0d2c39b146601ec10b84b2828f01ec10b89710736051c24f8a32828f0e6c0a38af1042e002416a8203007a06941ed83e30675051e10b820305aa0e6c01383eb0da61bec004803d034a051c1ed83e91fde2b8216ac1c70016278a10bc41d042e0994207844a842f0e6c33586790bee103c0728153042e0b5225ac30d026a1802259c971093f09a4509439b873610767f1830f0032009c0d38375142d0e6e01381a704ca3ff40f1433b9fde2b72175c0091752087c6af42a9881e039210bc40f011e066c19484c30976085c6cc804d1c72)))) (q (q (q (ReplayFast.packedGroup 6 0x5040ca84931cea052c17c86bb01d62b4c2a381c90f3203720e4c4e71d162cd41c341ab815207920d1c0b3013a14e20cacf1b0a7104662f98118815b02dc0dc403d839e00e401e80ac80b71274476805b1182249c0e48013124a20140048923033206aa02dc013124a201446081a310a603944e282f102de0c1417d861112461a3c34881950756318432d872711fa1adc2e9842903fa016c2ac8895086a1bba0d1c923118208bc0d18894845f004c49283ab100a1a3c004809b045e3b3473486d9123e1e7c47e422f900a0a8415288fd0f3e11e414e891f08861ac448a405b80b60ab417b422d83ea10c2115c7f11815036e06d802504ce000a06dc2690e5d01a65f78c3518622dc40348c2c8047008c06d422780462f4a039c02300e5019e01180668447008c279421d8046164a089c0230225052601181488433008c2d54217804608fa10ac02305a50846011825a8243008c0904071804601c2105c0230749031601180c4824b008c09242038046140a04cc0230131080601183b081ef008c07b41ff80461eea0fdc023045507de01187b883e7008c2fd41d3804616220e8c0230745073e01184a481d7008c07541cd804611ca0e0c02313a506fe01183d28377008c1af41b980460c620c8c0230321056e341815a836f103479d41b184e600920bec02302f906be2f18f0c835b027c00541ab8aea14241d5831c835310fc2d2419f8a12123a0c6c1f506420cea0c4c023085e0a0a0bfc1c7001607320bdcfa50a4e0b920b8cf6d077e015a0b7cc4302ab2ffc124801302aa312c004856b18920d4426c8b07188a002c7f681c702de2dcc0b8836d037231020b8c02502aa312c623865511c905be012815518960dec11b88e5188d05566248c4502aa05c45ff817b02de071c1b78c4106fa2dcc7f6802509b606e20bdcb0706a2310a0b8cc3f068a310a0aac2491885051e020881e802b008c00a40058046001204ac04f06c227f2028c095078a12f4262809b012e07dc0cf8009015202740c38179030214fc6468051007e233c1968605081e0fdc10e80cf058e0d2209dc4e509be358a04ac0a90d460b241a8842a808b07a40f28777057900d6011822f076d009e219880280470994011818d02f602cc0a3867d004e1e0429c4027804e008c206839a804f06340bd83dd0046009c0d381e5065212fc01d84811fce0624339830d031a19ac18780350c9a095411d84b4806b008c1bd896e8047009c01181a708d60112011c2a1006a05c4101830f02aa0854011856306960ae413285f3146622ec3f7827d01e606aa011c02702e213e410184dd061e073c01186cd0d3a3fcc2874045806a05c4101834f12d500d60aa817f06220c34022900b02e2009c0e8800904061374187800d0572177c13285f3012a2694560813b01b200d4095876115d902560b8802703a213e410184dd0ad2143c39e86d507d5011601381a7008a07941ba4045808a0c3c15c802702e213e410183eb0d9a1a741a586cb0dae016404a81d109ba177c287856d037a115c81386d90359011604a8171004e07440d381e31b5e27fc4c8816f0446011204ac2a102fd011604a804514bd05fe01381a708d636ba0aac07b02a905c60b88989149e05fc13282d504be29aa0bfcaf502e226241348a4e82e327440b88af51416099c527417184fa27420b0c42f088105560a38982806b2be413e89d4804312343488651056a182c308825505de0c240e0865516f2071c1ed81110a8600d40f08337046a0f8c64883ad06ee089c06c8020806b0ad43488651090e182c30882550bbe18741ed85c9081e0fec1a380211656160c01a414587c2402a09cc2d700f104be20085e680d3145c03486df062904a6204845a823708cc3e4823306a20d6208cc3f9089504066e7829e81ff0ca42038c0d092e30247f68025023218946078be9083a13e407f8b6f06e20df46028007182103fe5f484f909d2160c07f8c1106de30143538517001a2fb207fc6210b0a087c3678eb3028a301a07dc4970976400a07ac49109161aca06dc17f02ee061c062828d1daa094a04fc147013d031e0cf81fe80db051c03640b9856a002a049c67305950036009800c80e3275c0d84037806e01c203ec11102c101d6171811a809f0d8464840438b5e2d9a00ac07303f500467538030801b01f4021832f009e0054008800d00ea17f404980b70d7d024e03b86430c72147c0cf8171192214e46a5843b1b6101d600585fd1f3e204c1ca82c71cf62d72027c07d00160034008807d0a3e0f1402f804f06e6024c0c5807505e5013e021801100fa0034197805f00ba144c177804f012714e4100404f8a3e0f140cf850b19221114565852701723b42019c00908610036021832f00fa005400880330462002c0f080f50a262b345728ed3001900ce005851f033e190c019804f1f4229040a082b903261682021c51f078a010c01485430609010e00a84ef097e01f400880430016078406d80f5018e06a47d0806f01262b3206dc51f056a0e5c2438acd15ca0eec31540c79596002c0a081e109de067c07a82b903520e0c16e807704961522021c4ef008501f6063807d0a3e0f1405a81770476150c0cd82fb01f6036c11680fe80fb031c28f83c500fa03ee4f280150022040407d812e8203019c15b40c79f4202c203ec07d016a05d406380b081b7) (ReplayFast.packedGroup 6 0x3361b285391749024604885848193002c0e38bad027607b2063c31f1ab902e67b0814e816b30e413e8dc8815f066c37140ad8a9e0afa015c27307d100063178bdf005a16fc72a88151cae2d5c2ef80010716393c3a380ac800318bc5ef802d0b7e395440a8e570d9e3acc4f08e3f0da61ab41b68e51000200ac38780248057393c015804581ce0392000ce571caa18bc5ef802d0b7e20543678eb313c238fc1b68e4f1ca21b4c3568001008a04ac15480248003395c27285bf17be2da40eb80008057354c72b8bdf0b0a393c36986ad081e101c01540ad97be395c2c28d530012009470b80d907b60f947278e471caa2d5c50485df02c100ae01280090e1e3942011c02b0266008a028cc3717fa0144614834b185d01460568b05083a02b45828c3700161f8c0288c3906fa00345b8875d17dd0146005805d002600ec617856f00120d146198c2b01f630c4028837b06e230d40918c2d089e236a028cc331fda009426c856f16e2014419484a30bbe1672028cc33080e30d402887450daa1612056cc3706a230ba045c0090026232400488c7001221f41d5800b1959021e246844a810b0eac6304083846209ba03ec017069901ee0cd815f0222021c0b180df00f901ce4fb88f680d3003478640538ade15ac5f3405180121b6a022c0090e1d00fe2be8d10807b03940cd803c806b09f46f6402387a21aa47ef401784e206c200ac00f034202cc00a84bb0b5a16cc27682b91ce20afc0728019051e0a3402e805f002e014c055808503ea10c43f8863d0c6602b4605401780be039400981a1013a06ac3028e3903ea092c07e87f1088e05bc6058c6d05450056007801700461634308886d059e096400e8f4107fa095405781a10b4618cc00a80b300d221040098019015600fc098813d0091008e00780350d220afc31e8017002a02cc009802300be02ac40f81f5031a010e2e085b48047008c01ac017001e194c01a8129002e005400780b30b1a002c02f80ab103e07d42f280b30b5e01ec0fd40358252165c05840238d2200667388136802f00540bb8175001e16340d0863b0c62003406482df051e0a2c26580af0eaa085421e800d0c8a00fc0558042802b003c009858d034200d400a86450c7618c400680190242008c147828b0996085400b819105be02bc3aa843d007e02a4021c1e520220df4135403f816202e422481f0802f00340c0820b007e02d200ac58d001e00540e5820b051a18440c882d1002e00fe3d6800a802f02d400ac181007e005c059800f0b1a00540648ed5051602bc02180450b5e0ad43f8817f03ba05ba022c58d062e16ea021c58d0302003c00a8ed5015e0324145803f00d206ac15f4015830e005c2c680350a4e005410182b9008a02342c68042807f005c2c68035001e0ff4293803f00a20f141018043858a16ea01fc21d0395005e2c68035001e005c1fe81f5007e014402281ca806b0b3c04d85bc802f163400b80431d0a0ae410880730d2217ac01a4043802e010c01f8045851a068407582cd0439010e00b828d00e60a3c05981471082087401a86910085005e2c6800f019202cc0a38013008a0dec1b88157192201a42dd840d002d01a605985af0be60ad43f8808b18150116059800f10821634064828b028e010c15a817f10f9010e007858d0b76104c20684b080330684314809d0225005e02484fa801f18d4323863f0c92006402280430b5a003c2148069022e02cc00b407b816e08aa034c58d058e020c00e80c6802f02dc3f8821a801f01142d680b30c9218d432380430032163431f87071d0a277412b816519460b1c007801704463a2c08b87f10e3d011600c858d008a01a42dd82b9051101a62c6804504ae005c4ee82c7003218fc31a81a10b660ae40e781af0389011600c804503720a3c14b81ce808b011400c80b70219011602286490b1a191c0d081eb0c520e642788380808b17740dc8019151a3a843aa86490b1a033402283d71e22221c2dd84f1016e2cc2022c0191d42163431f8635151a074c2ee81b90342191c07a861f021e16cc30386291c720a7402282be803318d431f801900d218fc32480130032191c31a858d034208e431485e300f6010c2f98443053a1c5456f81a9024e1d04788407b8892112c4e381d31c720a744a6813680d310a40fe4019803219243238069081a0e2a034c44b13ba3fec2c682570032191c163807b03f2007417c82c10c92102c0b287070c6a010c0e887f1046a01a203dc63f0c92163412b801702ca3a143238635034239ec02185ad03a218a403840198b1a277416382f90c92102c383863f0c8e18d417181a100f63fec11d8e7b003216b40d7823284773fec0cb823b008607443f880b717f908ee0cb884100260fd40698c2f17fa30e42b588c8847316cc2d6844a846f02cc17d42358b1a06841c5852109e218a2119c1e303d2012c0e2423193ba01d2117cd0504ce30420fec4490bba06e631f86350371079e0f481e503f60a4207ac0f511321d520e7c46b03cd01d628d80750a4507262a08298837f15a400488c882bb379413c8e4e8297002413740dd80121e62059c19b011e2b2c0ae84930336023c0598097084a02c402f8acb037e150441a814b013602740a0819501d603747f78ad3132d037606e85470f31052e0cd808f0166025c04d809d084a02c402f8acb037e)) (q (ReplayFast.packedGroup 6 0xe1402f80e3060201dc22a829b050e01a2061c1d90f560a041a04069864a11443ac401b802627a400d8c93037a01a40de82a100b200240598049118e0904050c5c118350006000800e8007036c1398002813f09e473740878c76021a04dc9870afd025e10784528123103c23f40858892112c2118e3d085e1332041c05104fa371a001c0250006098406d407b846e0bf2036c33d02cd01ae0f381b8807301ac0458039008207a40f2803d00ce0b5420283ed105501a6004806880d70394059806280d3007c4664063806e007c0de402b80560532030c571018d016e14983050039011e6498538806b0eac007401f80260024464801f0562167c0048035118d007e2a880470012115c0cc8689002600f446488b7010a1c9c38b801f05420a9445d805b09423dbc06b847707e20ebc78d88bf08ce047c461401f808e03740c780470c3a007c09a811d08ae066400480131192021439187090e4e1c5c35b83ab007a12847b780d708ee106c1f9810b01da0d0c113845c803f011c22b81990012004c46480850e4a1cd439386e7075600f403084a11ede035c1748ea504fe22f44628247003d0186023805b81ba063a023c0091082034c17a808b0c3a115c182830b02de0a84152818512fe22ec2e981c9007207a201ec03d037a02dc0238acd034e004c00488c91032232a01ec1bd007a022c05b8acd03663c34657805b00c2085c033406180b607a4045405b808e02dc56680690956002408382a51b8900f604d803d0442016c0458047016e2b340d98f0d013632bc00480611d46210406a811b00c608640334063854a0142030c22100b6011c07980b7013601a4004805900c200a442040618012035408388c719060c6a023c0b7011604fc00488ba807716e42a68190806f002446640358756067a019c1a100c5007603080330826106400e8fed01890076030803308320074088800b00c614e4159403380c200d420a8403081e007401d800b00ba01ec019833902ee061c0dd403380c200d420a800b00ba01ec01d8111006601b405480ab013e14dc27f403380c200d42078013006607d46f98df518fe349201ac01d02de14e401a401d80c2044400e806b0122025c193803b06e20dec3148047006e107c1e483c10142090a01bc371008e19d401d8403090a020c0608391006d025e048806b003a018408883f7064e12140058063815602240314091803a0dc4648406b803a00cc030803b02223fb47ff8a4509e2104c1b88047012e15dc80080830cea01aa041c08900f101ae088806b088a01e409c83bf1e921dc200ec061064e007401d80c306da0184064840f02c600cc7f6865507ee0d841b183650222098c199809109ad007603080c91fda0fdc20780c306da0074019836106ca04440668629090a15241278251016e020a066cc9302c619547b681e30212063200ec0610192103c061836d00660072064c00b018603247ff836d01890326061836d038e00cc0fa81ef1bea2f046f885111bed0316019822c818700ec0198061060e0abc1c3816f0826324405b827a80670de41be80610066103c06180130dd60262061c0331fda0de427780c30aa6144a061c36f192100ce1bc836f06fa13bc00980c300663ffc2898c908187004c3758de48133058c08a40338066349204bc35b073a162c2c680c2812338e404e81f507fa0dc4044818a80c301847f3814b00c200ec240801302de044400581ef00ba234c3fb80d502b62102030c0e5011e002c0a0803b00c20444316819b1fce05240e080c10a72053a030c1110c5a3f4202ac1c70016077a007c00f1a9500fe278812e801f015404b80611aa6104420683db007e17cc0ef800e80c3025c048840f00c1025e04b850d1a9e0154597885b012e029c3944097812e301c7ff8090812f01546a7810309e203442be82671a22116c6804091912e01560488055083a025c04c850d0be6003e6988c0704ee099c680858d001e3b143b880d90e4240643514099812e34c402a8091180e0f6c1f78d530be6111c0488c07012e34c41f28d49085e1d6204bc091180e3fb4283405580aa3fb46a98091180e09d46884091812e00e4048872b0d821ca204bc03901223d84394409185aa06dc02acd3109d60c8c0ea803f0122002c23587e30eb214144a6805500da2e945658281044e32e40068721034901b6036809e81230c8c42a4087839a05f2039c16d0545009e3208645004e12343cb40278c8a17f429d8543010e02cc325811100e619d40c98069004d01ce1bc809904b9009e0a1801308d214ac1538fdd055601cc004854b07ce15cc1d48026810f0134043864b0222191439d816680c7152405480c4809b004c6d88d15016e3aa46d1804d06e2013e6488538809b10946d88dbd1a2a15bc004804d167600ec1ae87e31d16063c29c809d016e237c4208e91009e0db446d846f1b7501366de83511b61007e244812d05850076045818c8023013401d801d003e018c066809100c6002c066809703c201341428bad002211f40fa8029174a0e1c29c8abd06d22dbc52082671731018e00f801d009a00ec031836f0123003411240638016018c0e380df0122032206fc097001600a40f0804d050a19fc390848303ea14e41c38369157a290410f822e8023018c064800b038e1cc45d580cd1746025c1c38029174a2af4579801116dd) (ReplayFast.packedGroup 6 0xd942a082bd1cd60b6403940278016017c05580a9011e06ea012c0010b29001e0018005070a0004007800b03c2149c7bc8538800700040078539013a001c005800300261f8c01480250cea199c36186370aae156c1988697004d009629c8047004a11ac64883650006367404e80290016001c02f80130a0a01b40b88fe7004f155419a40258a7232441b28003008e367404e8e810052001c005805f038e0004009816708d605c40528495175235746b084db050232f4006806105d62322003c0030016017c00080ab0152022400787e30a9214e407c8007004a401c23540078002003c29c80070005009604e8f750076028a001c02500060004253400380060096000801307b200d475e40038002004c001837d0152346c0078d1908d6159c4648345032e3434037837103162532001c0011a320024009804d1fda000c225840f016a159c464816b001a1b1a011c02b0525007e1a88017800234a2004c001001d000e00581c700b2000a000c03d0001001e64981590035000e7f680168003000c058803300020a840de80090026232402c801f006e02cc0114001800600cc0de800900262324058805908ae1a3c0cc800100360cac1a981bf000e00e400180330162109405b80130002006c01280270132017406e805f015e012c22b802f037a00246ce802d045207fc21f8b212001009e009802716420f9c71c402d801a0c4c00988c90d1e02c402c8b770b4e00b45f940398026002446484570d1e000c0588059006606f40cc800100360cac1ea814101a2169c079855100721bd445d40258012004c46484570d1e000c0588059006606f40cc802f0002006c19583530aca12bc3918709159605041c5838506ae0e4c01282270ec2002400980428003000c019802f01620c8c7f68001057500ce004801311920eac22b402f805e0194026402f837a002400988c9016e000c058805901a20004189832300360e3404e8e9108ae149c34785a719e22f5c016c0ef01e200ba001c003016e022c01681e5129a027474883770006023c016808b03ca253404e80b71d220dc413584cf0012004c464842d040e0d3c0f4808b03ca0204033877705aa0af414a402d800606f40048013119202dc0458c930036279c012837d074e10b40008c6d020a37141aa824500cd000e0de80a901ba002400988c9016e022c00f8033011200a401b81ad0b8231b400281e3010e000a015c2e300a61e1a010c09b0b0d001e46388b70a961c7406585508003000402580411ffe001c20780b8800f3ffc0ae4001809601540038fff0002393c01080688003010420780211ffe00040a9894900550006010840f1ffe01042408001008a003c2bd81e9113a09cc6e240218d5e008420780e502a602c2010c0051c9a392c028800e800f012c0038021001e078c045402180423ffc7274021881e0394047800505aa0002003c04b00aa018c0038075194a103c072808f000a00841348d8a80431aec01082691b05008601082691b0d00862cd802107be160c0168585043e1b440c182690e663624284882e80eb01fc003c6bb000a010406080a70126392c6548e431c9a136c27c80bf01d2038464c84631c9204ac5eb8621000e00b471d809719e20b1c0a240638096018c053806984e60132031c59b0055012e00780091c26012c00988c90a121542025c075001e022c0318e15000a07a4034801b007300e4025819d016e14147b68e39088a030401e85ce80eb018c70a80051b3e09c46274071811e14b2034c00f0116018c70a800503c5018e295800f1c2601462bd81be8093159c5d64025801222fa011c06308ad005e002804901220144024827d012201a40388091004a13bc24b8005002e09c46dc4017812200941bc8005002e09c46e1401781220094277832907b600140118009002e3472038c37d000a01c400b8bb880e3001413e8051802e0142034c09106de0df40348bd504fa2dd2034c09106de003405e80050eba005c0414049800a01f427781c2804702ec011400580260012010c7c517bd0016024806900ce00841be800d011e020400286471daa0b9c403406980420ddc0348539192202dc3338675011e02ac054804903e600cc0b480f700e901a6010808f00b20a8400780091192115c0de80638d1e0282010c00d0162016456582a10042151c00788c908ae06f43478c1b01a2007c2e08b65006d0086565800d016214e478c81950092017c02e80210a8613b4182829300c609bc2a0838e8043012405881e11596003429c8f19032a1cdc0a08021016e3c4c28c8069057201c420b85990222027c03986371a5901c605b805f0342005440f85490c5209bc128807a80d319d414f81a10a92093c31440219596003405885391e32065402481e100be050402383e719220dbc28e854500420ae40808dcf002a207c0ff808503e10086024869100d236742fb8071040207fc010842080e30b8c029865080d304940fd405385ce18441494049884a0df4045800b10a9006e3ac800913d2004c00d80a90156023c05b8841192607cc0de80d30092229a00dc9e90016071c00d800d018614e43ac80b71925006e029817b070a01dc3ac8301071605044f4800b00ba038c1d9845500d20a6c22c80710036199c0fb4053920a27a400581c70eb2002400980c31192014c2b5828116a101a64f4800b0fc6))) (q (q (ReplayFast.packedGroup 4 0x3e00481db00261ae2006c013002e003c0068b4d037e2ca2007c807001e2a045a6400f96322d141068515001e004400b84df0ace14c43a286d500623ffc0b7400f969e003c1c440118f062ca2007c01d04fa09a40b780a7166d002e0008fa6800f08240044003816200060008003000a003c00380110a72009c0058acb0282089c182818d02e63ce4012400b8002003c29c809d0022001c005805d00be00a40db8a4506e20224047839d0486163c182811100f100a60008003001e14e400581e11ef2027426780ab0022001c00280130036097410981890be63c74464809500e20182013c00700060b547ff802580020972008c0110006001c00080250be60972012c0030022001c00a800b03c2000415c870b08920972008c003000e0054000800b00be3ffc0db84b8800f0004001800f000a001c008837b06e200944be804e804b001c008808f00b50046000800f0346001c0008003001e002c0e380050026066c008867f1192210401283270ec6103c20380ff00c204cc02488ac804b004c0018005002219fc464819b0002003c07287f105c213d2008c00300160784000800f0a723de40bc80071eca00440bd4007804a0004001800f000a009c1c28007005205e40d140298026000c002867f11922b2c000800f0016017402f80290a72) (ReplayFast.packedGroup 3 0x79404081510222019c01f82b9019e06d41764011801e000c000800703ca02040a88089011a019c00d802500ae17cc0088019019d00460078001000e019c08c802480130a4c0298652800f003c15f80010116004c00b800705260812003c01d002e000404080090022039400f800702a9007e007800505ce008c00a8ed8803b005c0008151001e0adc2608005003e0a4c0298023003a07ea00fc08b00260004102401d8c6e16c200bc00f05f60c1430880ad056e00040408003002602240bf88010b85004e009889d00120eac44d400d8012000400f800c8023003c0028021057d003e007800103d1003e00781db1135)) (q (ReplayFast.packedGroup 1 0x1aa002c005001e0004003806705aa272c01240058006003c000800700ce0014008837b002617c4004800c8027003c00080190022003c0018001000e) (ReplayFast.packedGroup 0 0x580050002003c003806700060c1431a8015011202040f282bd1002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26531 : (runProg 6 (evenMask 217) (s26531,get4 s26531 0) p26531).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4119 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 45] [30] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h26 h32 h36 h44 h72 h76 h82 h86 h88 h90 h96 h100 h102 h104 h112 h116
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u15 := Z724
  have u79 := Z725
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s26531 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4988 u76 76),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u18 Z1077 18),Z6310,(R u18 Z1077 18),(R u18 Z1077 18)⟩,⟨Z2170,(R Z7085 u88 88),Z2170,Z2170⟩,⟨(R Z3123 u116 116),(R Z7734 u104 104),(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),(R Z5201 u86 86),(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨Z1343,(R Z6524 u116 116),Z1343,Z1343⟩,⟨(R Z2373 u38 38),Z7169,(R Z2373 u38 38),(R Z2373 u38 38)⟩,(R u127 Z3263 127)⟩,⟨⟨(R u79 Z557 79),(R (R (R Z5604 u32 32) u96 96) u112 112),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R (R Z1550 u86 86) u96 96),Z6729,(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R u113 Z2634 113),(R (R Z7494 u88 88) u104 104),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3656⟩,⟨⟨(R u79 Z748 79),Z6028,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R u102 Z1971 102) u104 104),Z6900,(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨Z2912,Z7611,Z2912,Z2912⟩,(R (R Z4146 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z5038 u76 76) u112 112),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1129,(R (R Z6374 u88 88) u104 104),Z1129,Z1129⟩,⟨Z2186,(R Z7104 u116 116),Z2186,Z2186⟩,⟨Z3194,(R (R Z7760 u44 44) u116 116),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z5267 u32 32) u96 96),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1394,Z6572,Z1394,Z1394⟩,⟨(R u127 (R u79 Z2443 79) 127),Z7351,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3322⟩,⟨⟨(R u79 Z656 79),(R (R Z5733 u32 32) u96 96),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6786 u104 104),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2738 113),(R Z7513 u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3756⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z6088,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z2028 u104 104),(R Z6950 u88 88),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u26 Z2981 26),Z7646,(R u26 Z2981 26),(R u26 Z2981 26)⟩,(R Z4290 u86 86)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z5077 u32 32) u86 86) u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1195,Z6414,Z1195,Z1195⟩,⟨(R (R Z2289 u100 100) u112 112),Z7120,(R (R Z2289 u100 100) u112 112),(R (R Z2289 u100 100) u112 112)⟩,⟨Z3217,(R Z7812 u116 116),Z3217,Z3217⟩⟩,⟨⟨(R u65 Z440 65),(R (R (R Z5366 u32 32) u86 86) u96 96),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1447,Z6622,Z1447,Z1447⟩,⟨(R u113 Z2528 113),(R Z7409 u88 88),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3460⟩,⟨⟨Z696,(R (R Z5751 u32 32) u96 96),Z696,Z696⟩,⟨(R u36 Z1821 36),Z6829,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u102 Z2793 102),(R (R Z7534 u44 44) u88 88),(R u102 Z2793 102),(R u102 Z2793 102)⟩,Z3813⟩,⟨⟨Z966,Z6136,Z966,Z966⟩,⟨Z2112,(R Z6987 u44 44),Z2112,Z2112⟩,⟨Z3018,(R Z7681 u44 44),Z3018,Z3018⟩,(R (R Z4536 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z5167,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R u26 Z1291 26),Z6460,(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2343,Z7143,Z2343,Z2343⟩,⟨(R u63 Z3247 63),(R (R Z7846 u44 44) u116 116),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R Z5414 u86 86) u112 112),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1499,Z6670,Z1499,Z1499⟩,⟨(R u49 Z2546 49),Z7451,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3536⟩,⟨⟨Z721,(R Z5942 u116 116),Z721,Z721⟩,⟨(R u102 Z1899 102),Z6854,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2855,(R Z7563 u88 88),Z2855,Z2855⟩,Z3868⟩,⟨⟨Z1004,Z6246,Z1004,Z1004⟩,⟨Z2143,(R Z7027 u44 44),Z2143,Z2143⟩,⟨(R Z3094 u44 44),Z7703,(R Z3094 u44 44),(R Z3094 u44 44)⟩,(R Z4916 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),(R (R (R Z5007 u32 32) u76 76) u96 96),(R (R u1 Z18 1) u17 17),(R (R u1 Z18 1) u17 17)⟩,⟨(R u18 Z1081 18),(R Z6340 u116 116),(R u18 Z1081 18),(R u18 Z1081 18)⟩,⟨Z2174,(R Z7089 u88 88),Z2174,Z2174⟩,⟨(R u63 Z3140 63),Z7739,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u102 (R u72 Z277 72) 102),(R Z5206 u86 86),(R u102 (R u72 Z277 72) 102),(R u102 (R u72 Z277 72) 102)⟩,⟨Z1366,Z6536,Z1366,Z1366⟩,⟨(R u102 Z2383 102),Z7296,(R u102 Z2383 102),(R u102 Z2383 102)⟩,(R u63 Z3267 63)⟩,⟨⟨(R Z588 u44 44),Z5640,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6738,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u36 Z2664 36),(R Z7501 u88 88),(R u36 Z2664 36),(R u36 Z2664 36)⟩,Z3680⟩,⟨⟨(R u79 Z752 79),Z6042,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u102 Z1975 102),Z6935,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u113 Z2943 113),(R (R Z7615 u104 104) u116 116),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z4188⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),(R (R Z5043 u76 76) u112 112),(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨Z1155,(R Z6388 u88 88),Z1155,Z1155⟩,⟨Z2204,Z7108,Z2204,Z2204⟩,⟨Z3199,(R (R Z7777 u44 44) u104 104),Z3199,Z3199⟩⟩,⟨⟨(R u72 Z380 72),(R Z5294 u112 112),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1402,(R Z6584 u44 44),Z1402,Z1402⟩,⟨(R Z2476 u44 44),(R (R Z7378 u44 44) u104 104),(R Z2476 u44 44),(R Z2476 u44 44)⟩,Z3372⟩,⟨⟨(R u79 Z660 79),(R (R Z5737 u32 32) u96 96),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1762 u100 100),(R Z6795 u88 88),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2750,(R (R Z7519 u88 88) u116 116),Z2750,Z2750⟩,Z3761⟩,⟨⟨Z922,Z6100,Z922,Z922⟩,⟨Z2038,(R Z6955 u88 88),Z2038,Z2038⟩,⟨Z2994,(R Z7653 u104 104),Z2994,Z2994⟩,(R (R Z4326 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5085 u86 86),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u26 Z1236 26),(R Z6430 u44 44),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R (R (R Z2293 u76 76) u100 100) u112 112),(R Z7125 u116 116),(R (R (R Z2293 u76 76) u100 100) u112 112),(R (R (R Z2293 u76 76) u100 100) u112 112)⟩,⟨Z3222,(R (R Z7823 u44 44) u104 104),Z3222,Z3222⟩⟩,⟨⟨(R u65 Z449 65),(R (R (R Z5370 u32 32) u86 86) u96 96),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1479,(R (R Z6636 u44 44) u104 104),Z1479,Z1479⟩,⟨(R u113 Z2533 113),Z7432,(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3467⟩,⟨⟨Z704,Z5836,Z704,Z704⟩,⟨(R u36 Z1828 36),(R Z6834 u44 44),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u63 Z2814 63),(R (R Z7546 u88 88) u104 104),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3828⟩,⟨⟨(R u18 Z971 18),Z6148,(R u18 Z971 18),(R u18 Z971 18)⟩,⟨Z2119,(R Z6994 u104 104),Z2119,Z2119⟩,⟨(R u63 Z3025 63),Z7687,(R u63 Z3025 63),(R u63 Z3025 63)⟩,(R (R Z4543 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z5175,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u26 (R u18 Z1297 18) 26),(R Z6476 u44 44),(R u26 (R u18 Z1297 18) 26),(R u26 (R u18 Z1297 18) 26)⟩,⟨Z2348,(R Z7154 u104 104),Z2348,Z2348⟩,(R u127 Z3251 127)⟩,⟨⟨(R Z510 u90 90),(R (R Z5443 u32 32) u96 96),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R u26 Z1507 26),(R Z6688 u44 44),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u49 (R u18 Z2550 18) 49),(R Z7461 u104 104),(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,Z3572⟩,⟨⟨(R u15 Z727 15),Z5968,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1913,(R Z6868 u104 104),Z1913,Z1913⟩,⟨Z2872,(R Z7571 u104 104),Z2872,Z2872⟩,Z3879⟩,⟨⟨(R (R (R Z1022 u82 82) u88 88) u116 116),Z6256,(R (R (R Z1022 u82 82) u88 88) u116 116),(R (R (R Z1022 u82 82) u88 88) u116 116)⟩,⟨Z2153,(R Z7054 u88 88),Z2153,Z2153⟩,⟨Z3100,(R (R Z7715 u104 104) u116 116),Z3100,Z3100⟩,(R (R (R Z4926 u32 32) u76 76) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z5011 u32 32) u76 76) u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u18 Z1087 18),Z6348,(R u18 Z1087 18),(R u18 Z1087 18)⟩,⟨Z2178,(R Z7093 u88 88),Z2178,Z2178⟩,⟨(R u127 Z3154 127),(R Z7750 u104 104),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u102 Z291 102),(R (R Z5247 u32 32) u96 96),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1376,(R Z6552 u44 44),Z1376,Z1376⟩,⟨Z2393,(R (R Z7315 u44 44) u88 88),Z2393,Z2393⟩,(R u127 Z3291 127)⟩,⟨⟨Z618,(R (R Z5660 u32 32) u96 96),Z618,Z618⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6765 u88 88),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2700,(R (R Z7505 u88 88) u104 104),Z2700,Z2700⟩,Z3694⟩,⟨⟨(R u79 Z757 79),Z6054,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1990,(R Z6939 u104 104),Z1990,Z1990⟩,⟨(R u113 Z2953 113),(R Z7631 u116 116),(R u113 Z2953 113),(R u113 Z2953 113)⟩,(R Z4256 u86 86)⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),(R Z5050 u76 76),(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,⟨Z1174,(R Z6396 u88 88),Z1174,Z1174⟩,⟨Z2219,Z7112,Z2219,Z2219⟩,⟨Z3208,(R Z7781 u104 104),Z3208,Z3208⟩⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),(R Z5307 u112 112),(R (R (R u72 Z402 72) u88 88) u104 104),(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨(R u26 Z1410 26),Z6594,(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R u49 Z2509 49),(R Z7399 u88 88),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3420⟩,⟨⟨Z688,(R (R Z5742 u32 32) u96 96),Z688,Z688⟩,⟨Z1783,(R (R Z6801 u44 44) u88 88),Z1783,Z1783⟩,⟨(R Z2776 u38 38),(R (R Z7524 u88 88) u104 104),(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3765⟩,⟨⟨Z949,Z6118,Z949,Z949⟩,⟨Z2084,Z6970,Z2084,Z2084⟩,⟨Z3005,(R (R Z7668 u44 44) u104 104),Z3005,Z3005⟩,(R (R Z4470 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5140 u32 32) u96 96),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1280,(R Z6440 u116 116),Z1280,Z1280⟩,⟨Z2312,Z7131,Z2312,Z2312⟩,⟨Z3226,(R Z7829 u104 104),Z3226,Z3226⟩⟩,⟨⟨Z459,(R Z5394 u86 86),Z459,Z459⟩,⟨Z1490,(R (R Z6644 u104 104) u116 116),Z1490,Z1490⟩,⟨(R u113 Z2537 113),(R Z7439 u44 44),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3493⟩,⟨⟨Z711,(R Z5847 u112 112),Z711,Z711⟩,⟨(R u36 Z1837 36),Z6839,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u127 Z2837 127),(R (R Z7550 u88 88) u104 104),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3847⟩,⟨⟨Z977,(R Z6158 u116 116),Z977,Z977⟩,⟨Z2130,(R Z7004 u44 44),Z2130,Z2130⟩,⟨(R u127 Z3050 127),(R Z7692 u44 44),(R u127 Z3050 127),(R u127 Z3050 127)⟩,(R (R Z4550 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z5184,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u26 (R u18 Z1302 18) 26),Z6490,(R u26 (R u18 Z1302 18) 26),(R u26 (R u18 Z1302 18) 26)⟩,⟨Z2354,(R Z7158 u44 44),Z2354,Z2354⟩,(R u127 Z3255 127)⟩,⟨⟨(R u15 Z517 15),(R (R Z5459 u32 32) u96 96),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u26 Z1517 26),Z6698,(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨(R u113 Z2575 113),(R (R Z7469 u44 44) u104 104),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3589⟩,⟨⟨(R u15 Z735 15),Z5994,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u102 Z1957 102),Z6889,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2880,(R Z7581 u104 104),Z2880,Z2880⟩,Z3886⟩,⟨⟨(R Z1048 u17 17),(R Z6276 u44 44),(R Z1048 u17 17),(R Z1048 u17 17)⟩,⟨(R Z2159 u44 44),Z7074,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z3110,(R Z7723 u44 44),Z3110,Z3110⟩,(R (R Z4945 u76 76) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5033 u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1092,(R Z6360 u88 88),Z1092,Z1092⟩,⟨Z2182,Z7097,Z2182,Z2182⟩,⟨(R u127 Z3166 127),(R Z7754 u44 44),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 (R u72 Z331 72) 79),(R (R Z5263 u32 32) u96 96),(R u79 (R u72 Z331 72) 79),(R u79 (R u72 Z331 72) 79)⟩,⟨Z1389,Z6562,Z1389,Z1389⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z7338 u44 44),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3317⟩,⟨⟨(R u79 Z645 79),(R (R Z5729 u32 32) u96 96),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6782,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2727 113),(R (R Z7509 u88 88) u116 116),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3716⟩,⟨⟨(R u15 Z765 15),Z6064,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2015,(R Z6946 u88 88),Z2015,Z2015⟩,⟨Z2961,Z7641,Z2961,Z2961⟩,(R (R (R Z4270 u32 32) u86 86) u96 96)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5061,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1180 u88 88),Z6404,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2238,Z7116,Z2238,Z2238⟩,⟨Z3212,(R Z7795 u116 116),Z3212,Z3212⟩⟩,⟨⟨Z406,(R (R Z5323 u86 86) u112 112),Z406,Z406⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),(R Z6602 u104 104),(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨(R u49 (R Z2524 u17 17) 49),(R (R Z7404 u88 88) u104 104),(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,Z3437⟩,⟨⟨Z692,(R (R (R Z5747 u32 32) u96 96) u112 112),Z692,Z692⟩,⟨(R Z1814 u100 100),Z6817,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u102 Z2782 102),(R (R Z7528 u88 88) u116 116),(R u102 Z2782 102),(R u102 Z2782 102)⟩,Z3793⟩,⟨⟨Z960,Z6126,Z960,Z960⟩,⟨Z2107,Z6981,Z2107,Z2107⟩,⟨(R Z3014 u90 90),Z7677,(R Z3014 u90 90),(R Z3014 u90 90)⟩,(R (R Z4524 u32 32) u96 96)⟩⟩,⟨⟨⟨Z141,(R (R Z5145 u32 32) u96 96),Z141,Z141⟩,⟨(R Z1286 u90 90),Z6452,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2329,Z7136,Z2329,Z2329⟩,⟨(R u63 Z3233 63),(R Z7833 u44 44),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u26 Z478 26),(R (R Z5408 u86 86) u112 112),(R u26 Z478 26),(R u26 Z478 26)⟩,⟨Z1494,(R Z6652 u104 104),Z1494,Z1494⟩,⟨(R u49 Z2542 49),Z7444,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3500⟩,⟨⟨Z717,(R Z5864 u112 112),Z717,Z717⟩,⟨Z1885,Z6846,Z1885,Z1885⟩,⟨(R u127 Z2847 127),(R (R Z7559 u44 44) u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3860⟩,⟨⟨(R u18 Z983 18),Z6168,(R u18 Z983 18),(R u18 Z983 18)⟩,⟨Z2135,(R Z7018 u104 104),Z2135,Z2135⟩,⟨(R u127 Z3061 127),(R Z7698 u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩,(R (R Z4905 u76 76) u86 86)⟩⟩,⟨⟨⟨Z244,Z5191,Z244,Z244⟩,⟨(R u26 (R u18 Z1306 18) 26),Z6500,(R u26 (R u18 Z1306 18) 26),(R u26 (R u18 Z1306 18) 26)⟩,⟨Z2361,(R (R Z7164 u44 44) u116 116),Z2361,Z2361⟩,(R u127 Z3259 127)⟩,⟨⟨(R u79 Z550 79),(R (R Z5463 u32 32) u96 96),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1536,Z6710,Z1536,Z1536⟩,⟨(R u49 Z2598 49),(R Z7482 u44 44),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3637⟩,⟨⟨(R u79 Z744 79),Z6016,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u102 Z1967 102),(R Z6896 u44 44),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R (R Z2907 u88 88) u116 116),Z7587,(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩,(R (R (R Z4080 u32 32) u76 76) u96 96)⟩,⟨⟨(R Z1071 u86 86),Z6292,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2165,Z7081,Z2165,Z2165⟩,⟨(R Z3119 u116 116),Z7729,(R Z3119 u116 116),(R Z3119 u116 116)⟩,(R (R Z4950 u76 76) u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z5004 u32 32) u76 76) u96 96),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1078,Z6312,Z1078,Z1078⟩,⟨Z2171,(R Z7086 u88 88),Z2171,Z2171⟩,⟨Z3124,(R Z7736 u44 44),Z3124,Z3124⟩⟩,⟨⟨(R Z272 u38 38),(R Z5202 u86 86),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1356,Z6530,Z1356,Z1356⟩,⟨(R u102 Z2379 102),(R Z7170 u116 116),(R u102 Z2379 102),(R u102 Z2379 102)⟩,Z3264⟩,⟨⟨(R Z562 u76 76),(R (R Z5605 u32 32) u96 96),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R (R Z1551 u86 86) u90 90),Z6735,(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u113 Z2635 113),(R (R Z7496 u44 44) u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3661⟩,⟨⟨(R u79 Z749 79),Z6030,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R u102 Z1972 102) u104 104),Z6930,(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R u49 Z2920 49),(R Z7612 u104 104),(R u49 Z2920 49),(R u49 Z2920 49)⟩,(R (R Z4148 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5039 u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1130,(R (R Z6376 u88 88) u104 104),Z1130,Z1130⟩,⟨Z2187,Z7105,Z2187,Z2187⟩,⟨Z3195,(R Z7766 u116 116),Z3195,Z3195⟩⟩,⟨⟨(R u79 Z343 79),(R Z5288 u112 112),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u26 Z1396 26),(R Z6574 u104 104),(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z7359 u116 116),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3324⟩,⟨⟨(R u79 Z657 79),(R (R (R Z5734 u32 32) u96 96) u112 112),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1712,(R Z6790 u116 116),Z1712,Z1712⟩,⟨(R u113 Z2739 113),(R (R Z7515 u88 88) u104 104),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3758⟩,⟨⟨(R u26 (R u18 Z875 18) 26),(R Z6092 u116 116),(R u26 (R u18 Z875 18) 26),(R u26 (R u18 Z875 18) 26)⟩,⟨Z2029,(R Z6951 u88 88),Z2029,Z2029⟩,⟨(R u26 Z2984 26),(R Z7647 u44 44),(R u26 Z2984 26),(R u26 Z2984 26)⟩,(R Z4292 u86 86)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5081 u86 86),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z1203 u8 8) u32 32),Z6416,(R (R Z1203 u8 8) u32 32),(R (R Z1203 u8 8) u32 32)⟩,⟨(R (R (R Z2290 u76 76) u100 100) u112 112),(R Z7121 u104 104),(R (R (R Z2290 u76 76) u100 100) u112 112),(R (R (R Z2290 u76 76) u100 100) u112 112)⟩,⟨Z3218,(R (R Z7818 u44 44) u104 104),Z3218,Z3218⟩⟩,⟨⟨(R u65 Z441 65),(R (R (R Z5367 u32 32) u86 86) u96 96),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1470,(R Z6630 u104 104),Z1470,Z1470⟩,⟨(R u113 Z2529 113),Z7415,(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3462⟩,⟨⟨Z697,(R (R Z5752 u32 32) u96 96),Z697,Z697⟩,⟨(R u36 Z1822 36),Z6830,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u102 Z2796 102),(R Z7535 u88 88),(R u102 Z2796 102),(R u102 Z2796 102)⟩,Z3816⟩,⟨⟨Z967,(R Z6142 u104 104),Z967,Z967⟩,⟨Z2113,(R Z6989 u116 116),Z2113,Z2113⟩,⟨(R u63 Z3019 63),Z7684,(R u63 Z3019 63),(R u63 Z3019 63)⟩,(R (R (R Z4538 u32 32) u96 96) u112 112)⟩⟩,⟨⟨⟨Z194,(R Z5168 u112 112),Z194,Z194⟩,⟨(R u26 (R u18 Z1293 18) 26),Z6464,(R u26 (R u18 Z1293 18) 26),(R u26 (R u18 Z1293 18) 26)⟩,⟨Z2344,Z7144,Z2344,Z2344⟩,⟨(R u127 Z3248 127),(R (R Z7847 u44 44) u116 116),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R Z507 u76 76),(R Z5415 u86 86),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1500,(R (R Z6680 u44 44) u116 116),Z1500,Z1500⟩,⟨(R u49 Z2547 49),(R Z7454 u104 104),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3545⟩,⟨⟨Z722,Z5956,Z722,Z722⟩,⟨(R u102 Z1900 102),(R (R Z6864 u44 44) u104 104),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2859,(R (R Z7564 u88 88) u116 116),Z2859,Z2859⟩,Z3874⟩,⟨⟨(R (R (R Z1018 u82 82) u88 88) u116 116),Z6248,(R (R (R Z1018 u82 82) u88 88) u116 116),(R (R (R Z1018 u82 82) u88 88) u116 116)⟩,⟨Z2144,(R (R Z7028 u44 44) u116 116),Z2144,Z2144⟩,⟨(R Z3095 u44 44),Z7708,(R Z3095 u44 44),(R Z3095 u44 44)⟩,(R (R Z4917 u76 76) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R (R Z5008 u32 32) u76 76) u96 96) u112 112),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u18 Z1082 18),Z6342,(R u18 Z1082 18),(R u18 Z1082 18)⟩,⟨Z2175,(R (R Z7090 u44 44) u88 88),Z2175,Z2175⟩,⟨(R u127 Z3151 127),Z7740,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u72 Z284 72),(R Z5207 u86 86),(R u72 Z284 72),(R u72 Z284 72)⟩,⟨Z1369,(R Z6542 u104 104),Z1369,Z1369⟩,⟨Z2384,(R Z7308 u88 88),Z2384,Z2384⟩,(R u63 Z3269 63)⟩,⟨⟨(R Z589 u44 44),Z5650,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6741 u104 104),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u36 Z2666 36),(R Z7502 u88 88),(R u36 Z2666 36),(R u36 Z2666 36)⟩,Z3683⟩,⟨⟨(R u79 Z753 79),(R Z6046 u88 88),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R (R u102 Z1976 102) u104 104),Z6936,(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨(R u113 Z2946 113),(R Z7616 u104 104),(R u113 Z2946 113),(R u113 Z2946 113)⟩,(R (R Z4210 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5044 u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1167,(R (R Z6390 u88 88) u116 116),Z1167,Z1167⟩,⟨(R Z2212 u44 44),Z7109,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3200,(R Z7778 u104 104),Z3200,Z3200⟩⟩,⟨⟨(R u72 Z390 72),Z5295,(R u72 Z390 72),(R u72 Z390 72)⟩,⟨Z1404,Z6588,Z1404,Z1404⟩,⟨(R Z2477 u44 44),(R (R Z7380 u104 104) u116 116),(R Z2477 u44 44),(R Z2477 u44 44)⟩,Z3375⟩,⟨⟨Z671,(R (R (R Z5739 u32 32) u96 96) u112 112),Z671,Z671⟩,⟨Z1765,(R Z6796 u88 88),Z1765,Z1765⟩,⟨Z2753,(R Z7520 u88 88),Z2753,Z2753⟩,Z3762⟩,⟨⟨(R Z940 u17 17),Z6106,(R Z940 u17 17),(R Z940 u17 17)⟩,⟨(R u36 Z2047 36),(R (R Z6956 u88 88) u116 116),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨Z2997,(R Z7655 u44 44),Z2997,Z2997⟩,(R (R Z4328 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5087 u86 86),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1273,(R Z6432 u44 44),Z1273,Z1273⟩,⟨(R (R (R Z2294 u76 76) u100 100) u112 112),Z7126,(R (R (R Z2294 u76 76) u100 100) u112 112),(R (R (R Z2294 u76 76) u100 100) u112 112)⟩,⟨Z3223,(R (R (R Z7824 u44 44) u104 104) u116 116),Z3223,Z3223⟩⟩,⟨⟨(R u65 Z450 65),(R (R (R Z5371 u32 32) u86 86) u96 96),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1480,(R Z6638 u104 104),Z1480,Z1480⟩,⟨(R u113 Z2534 113),Z7434,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3488⟩,⟨⟨Z705,(R Z5843 u112 112),Z705,Z705⟩,⟨(R u36 Z1830 36),(R Z6836 u116 116),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u63 Z2815 63),(R (R (R Z7547 u44 44) u88 88) u104 104),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3829⟩,⟨⟨(R u18 Z972 18),(R Z6150 u44 44),(R u18 Z972 18),(R u18 Z972 18)⟩,⟨Z2121,(R Z6996 u44 44),Z2121,Z2121⟩,⟨(R u63 Z3037 63),Z7688,(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R (R Z4544 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5177,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u26 Z1298 26),(R Z6482 u116 116),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2349,(R (R Z7155 u104 104) u116 116),Z2349,Z2349⟩,(R u127 Z3252 127)⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R (R Z5456 u32 32) u96 96),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1508,(R Z6692 u116 116),Z1508,Z1508⟩,⟨(R u49 (R u18 Z2551 18) 49),(R Z7463 u44 44),(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,Z3575⟩,⟨⟨(R u15 Z728 15),(R Z5974 u88 88),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1923,(R (R Z6875 u44 44) u116 116),Z1923,Z1923⟩,⟨Z2875,(R Z7573 u44 44),Z2875,Z2875⟩,Z3880⟩,⟨⟨Z1023,Z6260,Z1023,Z1023⟩,⟨Z2154,Z7067,Z2154,Z2154⟩,⟨Z3101,(R Z7716 u104 104),Z3101,Z3101⟩,(R Z4930 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5030 u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u18 Z1088 18),(R Z6350 u88 88),(R u18 Z1088 18),(R u18 Z1088 18)⟩,⟨Z2179,(R Z7094 u88 88),Z2179,Z2179⟩,⟨(R u127 Z3162 127),(R (R Z7751 u104 104) u116 116),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z315 15),(R (R Z5260 u32 32) u96 96),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1377,Z6553,Z1377,Z1377⟩,⟨(R u102 Z2394 102),(R (R Z7317 u88 88) u116 116),(R u102 Z2394 102),(R u102 Z2394 102)⟩,(R u127 Z3292 127)⟩,⟨⟨(R u15 Z621 15),(R (R Z5662 u32 32) u96 96),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6776 u116 116),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2706 49),(R Z7506 u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3697⟩,⟨⟨Z758,Z6056,Z758,Z758⟩,⟨Z1998,(R Z6941 u44 44),Z1998,Z1998⟩,⟨(R u113 Z2955 113),Z7632,(R u113 Z2955 113),(R u113 Z2955 113)⟩,(R Z4262 u86 86)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5053 u76 76) u112 112),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1176 u88 88),(R Z6398 u88 88),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2224,(R Z7113 u44 44),Z2224,Z2224⟩,⟨Z3209,(R Z7787 u44 44),Z3209,Z3209⟩⟩,⟨⟨(R (R (R u72 Z403 72) u88 88) u104 104),Z5310,(R (R (R u72 Z403 72) u88 88) u104 104),(R (R (R u72 Z403 72) u88 88) u104 104)⟩,⟨Z1414,Z6596,Z1414,Z1414⟩,⟨(R u49 Z2510 49),(R Z7400 u88 88),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3432⟩,⟨⟨Z689,(R (R (R Z5743 u32 32) u96 96) u112 112),Z689,Z689⟩,⟨Z1808,(R (R Z6803 u88 88) u116 116),Z1808,Z1808⟩,⟨(R Z2777 u38 38),(R Z7525 u88 88),(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3769⟩,⟨⟨Z950,Z6120,Z950,Z950⟩,⟨Z2095,Z6971,Z2095,Z2095⟩,⟨Z3008,(R (R Z7670 u104 104) u116 116),Z3008,Z3008⟩,(R (R Z4472 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5141 u32 32) u96 96),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1282 u90 90),Z6442,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2318,(R Z7132 u44 44),Z2318,Z2318⟩,⟨Z3227,(R (R Z7830 u104 104) u116 116),Z3227,Z3227⟩⟩,⟨⟨(R u26 Z471 26),(R Z5400 u86 86),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨Z1491,(R Z6646 u104 104),Z1491,Z1491⟩,⟨(R u113 Z2538 113),Z7440,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3495⟩,⟨⟨Z714,(R Z5849 u112 112),Z714,Z714⟩,⟨(R (R u36 Z1843 36) u44 44),(R Z6841 u104 104),(R (R u36 Z1843 36) u44 44),(R (R u36 Z1843 36) u44 44)⟩,⟨(R u127 Z2840 127),(R (R Z7551 u88 88) u104 104),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3848⟩,⟨⟨Z980,(R Z6160 u116 116),Z980,Z980⟩,⟨Z2131,Z7007,Z2131,Z2131⟩,⟨(R u127 Z3051 127),(R Z7694 u116 116),(R u127 Z3051 127),(R u127 Z3051 127)⟩,(R (R Z4552 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z5186,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u26 (R u18 Z1303 18) 26),Z6492,(R u26 (R u18 Z1303 18) 26),(R u26 (R u18 Z1303 18) 26)⟩,⟨Z2355,Z7159,Z2355,Z2355⟩,(R u127 Z3256 127)⟩,⟨⟨(R u15 Z518 15),(R (R (R Z5460 u32 32) u96 96) u112 112),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u26 Z1518 26),(R Z6704 u116 116),(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨(R (R Z2593 u82 82) u116 116),(R (R Z7471 u104 104) u116 116),(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,Z3613⟩,⟨⟨(R u15 Z741 15),Z5996,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u102 Z1958 102),Z6890,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨Z2883,(R Z7583 u44 44),Z2883,Z2883⟩,(R (R Z4058 u76 76) u86 86)⟩,⟨⟨Z1063,(R Z6282 u116 116),Z1063,Z1063⟩,⟨(R Z2162 u44 44),(R Z7075 u104 104),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z3113,(R (R Z7724 u44 44) u116 116),Z3113,Z3113⟩,(R (R Z4947 u76 76) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5034 u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u18 Z1093 18),(R Z6362 u88 88),(R u18 Z1093 18),(R u18 Z1093 18)⟩,⟨Z2183,Z7098,Z2183,Z2183⟩,⟨Z3175,Z7755,Z3175,Z3175⟩⟩,⟨⟨(R u79 (R u72 Z334 72) 79),(R (R (R Z5264 u32 32) u96 96) u112 112),(R u79 (R u72 Z334 72) 79),(R u79 (R u72 Z334 72) 79)⟩,⟨Z1390,Z6566,Z1390,Z1390⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z7340 u116 116),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3318⟩,⟨⟨(R u79 Z646 79),(R (R Z5730 u32 32) u96 96),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6783,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2731 113),(R Z7510 u88 88),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3719⟩,⟨⟨(R u79 (R u72 Z786 72) 79),Z6068,(R u79 (R u72 Z786 72) 79),(R u79 (R u72 Z786 72) 79)⟩,⟨(R Z2024 u104 104),(R Z6947 u88 88),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2965,Z7642,Z2965,Z2965⟩,(R (R (R Z4272 u32 32) u86 86) u96 96)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5062 u32 32) u96 96),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1183,Z6406,Z1183,Z1183⟩,⟨Z2240,Z7117,Z2240,Z2240⟩,⟨Z3214,(R (R Z7798 u44 44) u104 104),Z3214,Z3214⟩⟩,⟨⟨(R u1 Z415 1),(R (R (R Z5341 u32 32) u86 86) u96 96),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R (R Z1444 u76 76) u90 90),(R Z6610 u44 44),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u113 Z2525 113),(R (R Z7406 u44 44) u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3452⟩,⟨⟨Z693,(R (R (R Z5748 u32 32) u96 96) u112 112),Z693,Z693⟩,⟨(R Z1815 u100 100),(R Z6824 u44 44),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u102 Z2787 102),(R Z7529 u88 88),(R u102 Z2787 102),(R u102 Z2787 102)⟩,Z3794⟩,⟨⟨Z961,Z6128,Z961,Z961⟩,⟨Z2108,Z6982,Z2108,Z2108⟩,⟨(R Z3015 u90 90),(R Z7678 u44 44),(R Z3015 u90 90),(R Z3015 u90 90)⟩,(R (R Z4528 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u36 Z161 36),(R (R Z5146 u32 32) u96 96),(R u36 Z161 36),(R u36 Z161 36)⟩,⟨Z1287,Z6454,Z1287,Z1287⟩,⟨Z2338,(R Z7138 u104 104),Z2338,Z2338⟩,⟨(R u63 Z3237 63),(R Z7841 u116 116),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z481,(R Z5409 u86 86),Z481,Z481⟩,⟨Z1495,(R Z6656 u44 44),Z1495,Z1495⟩,⟨(R u49 Z2543 49),Z7445,(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3517⟩,⟨⟨Z718,(R Z5865 u112 112),Z718,Z718⟩,⟨Z1886,(R Z6849 u104 104),Z1886,Z1886⟩,⟨(R u127 Z2849 127),(R (R Z7560 u44 44) u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3861⟩,⟨⟨(R u18 Z984 18),Z6234,(R u18 Z984 18),(R u18 Z984 18)⟩,⟨Z2136,(R (R Z7019 u104 104) u116 116),Z2136,Z2136⟩,⟨(R u127 Z3062 127),(R Z7700 u44 44),(R u127 Z3062 127),(R u127 Z3062 127)⟩,(R (R (R Z4910 u32 32) u76 76) u96 96)⟩⟩,⟨⟨⟨Z247,(R Z5196 u86 86),Z247,Z247⟩,⟨(R u26 Z1307 26),(R Z6514 u44 44),(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨Z2364,(R Z7165 u44 44),Z2364,Z2364⟩,(R u127 Z3260 127)⟩,⟨⟨(R u79 Z551 79),(R (R Z5600 u32 32) u96 96),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R (R (R Z1547 u86 86) u90 90) u96 96),Z6712,(R (R (R Z1547 u86 86) u90 90) u96 96),(R (R (R Z1547 u86 86) u90 90) u96 96)⟩,⟨(R u49 Z2610 49),(R Z7486 u116 116),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3639⟩,⟨⟨(R u79 Z745 79),(R Z6018 u116 116),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u102 Z1968 102),Z6897,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R (R (R Z2908 u88 88) u104 104) u116 116),Z7596,(R (R (R Z2908 u88 88) u104 104) u116 116),(R (R (R Z2908 u88 88) u104 104) u116 116)⟩,(R Z4119 u76 76)⟩,⟨⟨(R Z1072 u86 86),(R Z6294 u88 88),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2166,(R Z7082 u88 88),Z2166,Z2166⟩,⟨Z3120,(R Z7730 u116 116),Z3120,Z3120⟩,(R (R Z4951 u76 76) u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R (R Z5005 u32 32) u76 76) u96 96),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1079,(R Z6330 u44 44),Z1079,Z1079⟩,⟨Z2172,(R Z7087 u88 88),Z2172,Z2172⟩,⟨(R u63 Z3127 63),Z7737,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R (R Z273 u8 8) u38 38),(R (R Z5204 u86 86) u112 112),(R (R Z273 u8 8) u38 38),(R (R Z273 u8 8) u38 38)⟩,⟨Z1362,Z6532,Z1362,Z1362⟩,⟨Z2381,(R Z7171 u116 116),Z2381,Z2381⟩,(R u63 Z3265 63)⟩,⟨⟨Z579,(R (R Z5606 u32 32) u96 96),Z579,Z579⟩,⟨(R (R (R Z1552 u86 86) u90 90) u96 96),Z6736,(R (R (R Z1552 u86 86) u90 90) u96 96),(R (R (R Z1552 u86 86) u90 90) u96 96)⟩,⟨(R u113 Z2636 113),(R Z7499 u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3665⟩,⟨⟨(R u79 Z750 79),Z6038,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R (R u102 Z1973 102) u104 104),(R Z6932 u88 88),(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨(R u49 Z2932 49),(R (R Z7613 u44 44) u104 104),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z4160⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5040 u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1135,(R (R Z6382 u44 44) u88 88),Z1135,Z1135⟩,⟨Z2188,Z7106,Z2188,Z2188⟩,⟨Z3196,(R Z7767 u116 116),Z3196,Z3196⟩⟩,⟨⟨(R u79 Z344 79),Z5289,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u26 Z1397 26),(R Z6576 u104 104),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z7363 u104 104),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3325⟩,⟨⟨(R u79 Z658 79),(R (R Z5735 u32 32) u96 96),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1737 u38 38),Z6791,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2744 113),(R (R Z7517 u44 44) u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3759⟩,⟨⟨(R u18 (R Z887 u17 17) 18),Z6094,(R u18 (R Z887 u17 17) 18),(R u18 (R Z887 u17 17) 18)⟩,⟨(R u36 Z2035 36),(R (R Z6952 u88 88) u104 104),(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨Z2986,(R Z7649 u116 116),Z2986,Z2986⟩,(R Z4310 u86 86)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5083 u86 86),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1205 u8 8),(R Z6422 u104 104),(R Z1205 u8 8),(R Z1205 u8 8)⟩,⟨(R (R Z2291 u76 76) u112 112),(R Z7123 u44 44),(R (R Z2291 u76 76) u112 112),(R (R Z2291 u76 76) u112 112)⟩,⟨Z3220,(R Z7819 u104 104),Z3220,Z3220⟩⟩,⟨⟨(R u65 Z446 65),(R (R (R Z5368 u32 32) u86 86) u96 96),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1473,(R Z6632 u104 104),Z1473,Z1473⟩,⟨(R u113 Z2530 113),Z7422,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3463⟩,⟨⟨Z702,(R Z5828 u112 112),Z702,Z702⟩,⟨(R u36 Z1824 36),(R Z6832 u104 104),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R Z2801 u86 86),(R (R Z7536 u88 88) u116 116),(R Z2801 u86 86),(R Z2801 u86 86)⟩,Z3817⟩,⟨⟨Z969,(R Z6144 u104 104),Z969,Z969⟩,⟨Z2115,Z6990,Z2115,Z2115⟩,⟨(R u63 Z3023 63),(R Z7685 u116 116),(R u63 Z3023 63),(R u63 Z3023 63)⟩,(R (R (R Z4540 u32 32) u96 96) u112 112)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z5169,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u26 Z1294 26),Z6472,(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2345,Z7151,Z2345,Z2345⟩,⟨(R u127 Z3249 127),(R Z7849 u116 116),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R Z5416 u86 86),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨(R u26 Z1505 26),(R Z6682 u44 44),(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨(R u49 (R u18 Z2548 18) 49),(R Z7458 u116 116),(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,Z3546⟩,⟨⟨Z723,Z5958,Z723,Z723⟩,⟨(R u102 Z1901 102),(R (R Z6866 u104 104) u116 116),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨Z2866,(R (R Z7565 u88 88) u116 116),Z2866,Z2866⟩,Z3875⟩,⟨⟨(R (R (R Z1019 u82 82) u88 88) u116 116),Z6250,(R (R (R Z1019 u82 82) u88 88) u116 116),(R (R (R Z1019 u82 82) u88 88) u116 116)⟩,⟨Z2145,(R Z7029 u44 44),Z2145,Z2145⟩,⟨(R Z3096 u44 44),(R (R Z7713 u44 44) u104 104),(R Z3096 u44 44),(R Z3096 u44 44)⟩,(R Z4920 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z5009 u32 32) u76 76) u96 96),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u18 Z1083 18),Z6344,(R u18 Z1083 18),(R u18 Z1083 18)⟩,⟨Z2176,(R Z7091 u88 88),Z2176,Z2176⟩,⟨(R u127 Z3152 127),Z7744,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u102 (R u72 Z286 72) 102),(R (R Z5211 u32 32) u96 96),(R u102 (R u72 Z286 72) 102),(R u102 (R u72 Z286 72) 102)⟩,⟨Z1370,(R Z6544 u104 104),Z1370,Z1370⟩,⟨(R u102 Z2391 102),(R Z7309 u88 88),(R u102 Z2391 102),(R u102 Z2391 102)⟩,(R u63 Z3270 63)⟩,⟨⟨(R Z590 u44 44),(R (R Z5655 u32 32) u96 96),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6745 u116 116),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u36 Z2667 36),(R Z7503 u88 88),(R u36 Z2667 36),(R u36 Z2667 36)⟩,Z3684⟩,⟨⟨(R u79 Z754 79),(R Z6048 u88 88),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1977,Z6937,Z1977,Z1977⟩,⟨(R u113 Z2947 113),(R Z7617 u104 104),(R u113 Z2947 113),(R u113 Z2947 113)⟩,(R (R Z4212 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),(R (R Z5047 u76 76) u112 112),(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨Z1168,(R (R Z6392 u88 88) u116 116),Z1168,Z1168⟩,⟨(R Z2214 u44 44),Z7110,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3201,(R (R Z7779 u104 104) u116 116),Z3201,Z3201⟩⟩,⟨⟨(R (R u72 Z400 72) u88 88),Z5297,(R (R u72 Z400 72) u88 88),(R (R u72 Z400 72) u88 88)⟩,⟨(R u26 Z1408 26),(R Z6590 u116 116),(R u26 Z1408 26),(R u26 Z1408 26)⟩,⟨Z2478,(R Z7381 u104 104),Z2478,Z2478⟩,Z3378⟩,⟨⟨Z678,(R (R Z5740 u32 32) u96 96),Z678,Z678⟩,⟨(R u36 Z1770 36),(R Z6797 u88 88),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨Z2768,(R Z7521 u88 88),Z2768,Z2768⟩,Z3763⟩,⟨⟨(R Z941 u17 17),Z6110,(R Z941 u17 17),(R Z941 u17 17)⟩,⟨(R (R Z2054 u8 8) u38 38),(R Z6957 u88 88),(R (R Z2054 u8 8) u38 38),(R (R Z2054 u8 8) u38 38)⟩,⟨Z3002,(R Z7657 u116 116),Z3002,Z3002⟩,(R (R Z4426 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5091 u32 32) u96 96),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1274,Z6434,Z1274,Z1274⟩,⟨Z2295,Z7127,Z2295,Z2295⟩,⟨Z3224,(R (R Z7825 u44 44) u104 104),Z3224,Z3224⟩⟩,⟨⟨(R u65 Z452 65),(R (R (R Z5372 u32 32) u86 86) u96 96),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1481,(R Z6640 u104 104),Z1481,Z1481⟩,⟨(R u113 Z2535 113),Z7436,(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3489⟩,⟨⟨Z709,Z5844,Z709,Z709⟩,⟨(R u36 Z1831 36),Z6837,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u63 Z2826 63),(R (R Z7548 u88 88) u104 104),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3830⟩,⟨⟨(R u18 Z973 18),(R Z6152 u44 44),(R u18 Z973 18),(R u18 Z973 18)⟩,⟨Z2122,Z6999,Z2122,Z2122⟩,⟨(R u127 Z3045 127),(R Z7690 u104 104),(R u127 Z3045 127),(R u127 Z3045 127)⟩,(R (R Z4546 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z5178,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u26 (R u18 Z1299 18) 26),(R Z6484 u116 116),(R u26 (R u18 Z1299 18) 26),(R u26 (R u18 Z1299 18) 26)⟩,⟨Z2351,(R Z7156 u104 104),Z2351,Z2351⟩,(R u127 Z3253 127)⟩,⟨⟨Z512,(R (R Z5457 u32 32) u96 96),Z512,Z512⟩,⟨Z1509,Z6694,Z1509,Z1509⟩,⟨(R u113 Z2572 113),(R Z7465 u116 116),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3578⟩,⟨⟨(R u15 Z731 15),Z5984,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u102 Z1955 102),(R Z6881 u116 116),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨Z2877,Z7577,Z2877,Z2877⟩,Z3881⟩,⟨⟨Z1025,Z6262,Z1025,Z1025⟩,⟨Z2155,(R Z7068 u88 88),Z2155,Z2155⟩,⟨Z3107,(R Z7717 u104 104),Z3107,Z3107⟩,(R Z4934 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5031 u76 76),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u18 Z1089 18),(R Z6352 u88 88),(R u18 Z1089 18),(R u18 Z1089 18)⟩,⟨Z2180,Z7095,Z2180,Z2180⟩,⟨(R u127 Z3163 127),(R Z7752 u104 104),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z5261 u32 32) u96 96),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1381,Z6556,Z1381,Z1381⟩,⟨(R Z2397 u112 112),(R Z7319 u88 88),(R Z2397 u112 112),(R Z2397 u112 112)⟩,(R u127 Z3295 127)⟩,⟨⟨(R u15 Z622 15),(R (R Z5725 u32 32) u96 96),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6777,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2707 49),(R (R Z7507 u44 44) u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3703⟩,⟨⟨(R u15 Z759 15),Z6060,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2001,(R Z6943 u116 116),Z2001,Z2001⟩,⟨(R u113 Z2956 113),(R Z7636 u104 104),(R u113 Z2956 113),(R u113 Z2956 113)⟩,(R Z4264 u86 86)⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),(R Z5054 u76 76),(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨(R Z1177 u88 88),(R Z6400 u88 88),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2236,Z7114,Z2236,Z2236⟩,⟨Z3210,(R (R Z7788 u44 44) u116 116),Z3210,Z3210⟩⟩,⟨⟨(R (R (R u72 Z404 72) u88 88) u104 104),Z5311,(R (R (R u72 Z404 72) u88 88) u104 104),(R (R (R u72 Z404 72) u88 88) u104 104)⟩,⟨Z1429,Z6598,Z1429,Z1429⟩,⟨(R u49 Z2514 49),(R Z7401 u88 88),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3433⟩,⟨⟨Z690,(R (R Z5744 u32 32) u96 96),Z690,Z690⟩,⟨(R Z1812 u100 100),(R Z6804 u88 88),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R Z2778 u38 38),(R (R Z7526 u44 44) u88 88),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3771⟩,⟨⟨Z951,Z6122,Z951,Z951⟩,⟨Z2096,(R Z6977 u44 44),Z2096,Z2096⟩,⟨Z3012,(R Z7671 u104 104),Z3012,Z3012⟩,(R Z4498 u112 112)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5143 u32 32) u96 96),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1283 u90 90),Z6446,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2326,Z7133,Z2326,Z2326⟩,⟨Z3228,(R (R Z7831 u104 104) u116 116),Z3228,Z3228⟩⟩,⟨⟨Z472,(R Z5401 u86 86),Z472,Z472⟩,⟨Z1492,(R Z6648 u104 104),Z1492,Z1492⟩,⟨(R u113 Z2540 113),(R Z7441 u116 116),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3496⟩,⟨⟨Z715,Z5850,Z715,Z715⟩,⟨(R (R u36 Z1844 36) u44 44),(R Z6843 u44 44),(R (R u36 Z1844 36) u44 44),(R (R u36 Z1844 36) u44 44)⟩,⟨(R u127 Z2841 127),(R Z7556 u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3854⟩,⟨⟨(R u18 Z981 18),Z6162,(R u18 Z981 18),(R u18 Z981 18)⟩,⟨Z2133,Z7015,Z2133,Z2133⟩,⟨(R u127 Z3056 127),Z7695,(R u127 Z3056 127),(R u127 Z3056 127)⟩,(R Z4696 u112 112)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z5187 u112 112),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u26 Z1304 26),Z6494,(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨Z2358,Z7162,Z2358,Z2358⟩,(R u127 Z3257 127)⟩,⟨⟨(R u15 Z519 15),(R (R Z5461 u32 32) u96 96),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u26 Z1519 26),(R Z6706 u116 116),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨Z2594,(R Z7472 u104 104),Z2594,Z2594⟩,Z3620⟩,⟨⟨(R u79 Z742 79),(R Z6004 u104 104),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u102 Z1959 102),Z6893,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨Z2884,Z7584,Z2884,Z2884⟩,(R (R Z4060 u76 76) u86 86)⟩,⟨⟨Z1064,Z6286,Z1064,Z1064⟩,⟨Z2163,Z7078,Z2163,Z2163⟩,⟨Z3116,(R Z7725 u44 44),Z3116,Z3116⟩,(R (R (R Z4948 u76 76) u86 86) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5035 u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u18 Z1094 18),(R Z6366 u88 88),(R u18 Z1094 18),(R u18 Z1094 18)⟩,⟨Z2184,(R Z7100 u104 104),Z2184,Z2184⟩,⟨Z3177,(R Z7756 u116 116),Z3177,Z3177⟩⟩,⟨⟨(R u79 (R u72 Z335 72) 79),(R (R Z5265 u32 32) u96 96),(R u79 (R u72 Z335 72) 79),(R u79 (R u72 Z335 72) 79)⟩,⟨Z1392,Z6568,Z1392,Z1392⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7346 u104 104),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3320⟩,⟨⟨(R u79 Z647 79),(R (R Z5731 u32 32) u96 96),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6784,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2732 113),(R Z7511 u88 88),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3735⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z6082 u44 44),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z2025 u104 104),(R Z6948 u88 88),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2977,Z7643,Z2977,Z2977⟩,(R Z4282 u86 86)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5068,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1186,Z6408,Z1186,Z1186⟩,⟨Z2241,Z7118,Z2241,Z2241⟩,⟨Z3215,(R (R Z7800 u104 104) u116 116),Z3215,Z3215⟩⟩,⟨⟨(R u65 Z434 65),(R (R (R Z5352 u32 32) u86 86) u96 96),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1445 u76 76) u96 96),Z6616,(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩,⟨(R u113 Z2526 113),(R Z7407 u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3456⟩,⟨⟨Z694,(R (R (R Z5749 u32 32) u96 96) u112 112),Z694,Z694⟩,⟨Z1817,(R Z6826 u116 116),Z1817,Z1817⟩,⟨Z2790,(R Z7530 u88 88),Z2790,Z2790⟩,Z3800⟩,⟨⟨Z964,Z6130,Z964,Z964⟩,⟨Z2109,Z6983,Z2109,Z2109⟩,⟨(R Z3016 u90 90),(R (R Z7679 u44 44) u116 116),(R Z3016 u90 90),(R Z3016 u90 90)⟩,(R (R Z4532 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u72 Z173 72),(R (R Z5147 u32 32) u96 96),(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R u26 Z1289 26),Z6456,(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2340,(R Z7140 u44 44),Z2340,Z2340⟩,⟨(R u63 Z3238 63),(R (R Z7843 u44 44) u116 116),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z492,(R Z5411 u86 86),Z492,Z492⟩,⟨Z1496,Z6658,Z1496,Z1496⟩,⟨(R u49 Z2544 49),(R Z7446 u104 104),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3519⟩,⟨⟨Z719,Z5867,Z719,Z719⟩,⟨(R Z1894 u38 38),(R Z6851 u44 44),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u127 Z2850 127),(R (R Z7561 u88 88) u116 116),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3863⟩,⟨⟨(R u18 Z985 18),Z6242,(R u18 Z985 18),(R u18 Z985 18)⟩,⟨Z2141,(R Z7020 u104 104),Z2141,Z2141⟩,⟨(R u127 Z3063 127),Z7701,(R u127 Z3063 127),(R u127 Z3063 127)⟩,(R Z4913 u76 76)⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),(R (R (R Z5197 u32 32) u86 86) u96 96),(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u26 (R u18 Z1308 18) 26),(R Z6516 u44 44),(R u26 (R u18 Z1308 18) 26),(R u26 (R u18 Z1308 18) 26)⟩,⟨Z2367,(R Z7166 u44 44),Z2367,Z2367⟩,(R u127 Z3261 127)⟩,⟨⟨(R u79 Z555 79),(R (R Z5601 u32 32) u96 96),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R (R (R Z1548 u86 86) u90 90) u96 96),Z6716,(R (R (R Z1548 u86 86) u90 90) u96 96),(R (R (R Z1548 u86 86) u90 90) u96 96)⟩,⟨(R u113 Z2632 113),Z7488,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3641⟩,⟨⟨(R u79 Z746 79),(R Z6020 u116 116),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u102 Z1969 102),(R Z6898 u116 116),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R (R (R Z2910 u88 88) u104 104) u116 116),Z7603,(R (R (R Z2910 u88 88) u104 104) u116 116),(R (R (R Z2910 u88 88) u104 104) u116 116)⟩,(R Z4126 u86 86)⟩,⟨⟨(R Z1074 u86 86),Z6298,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2168,(R Z7083 u88 88),Z2168,Z2168⟩,⟨(R Z3121 u116 116),(R Z7731 u116 116),(R Z3121 u116 116),(R Z3121 u116 116)⟩,(R (R (R Z4955 u32 32) u76 76) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z5006 u32 32) u76 76) u96 96),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1080,Z6336,Z1080,Z1080⟩,⟨Z2173,(R (R Z7088 u88 88) u104 104),Z2173,Z2173⟩,⟨(R u63 Z3128 63),(R Z7738 u116 116),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u72 Z275 72),(R Z5205 u86 86),(R u72 Z275 72),(R u72 Z275 72)⟩,⟨Z1364,Z6534,Z1364,Z1364⟩,⟨(R u102 Z2382 102),Z7172,(R u102 Z2382 102),(R u102 Z2382 102)⟩,(R u63 Z3266 63)⟩,⟨⟨(R Z587 u44 44),(R (R Z5607 u32 32) u96 96),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6737,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2645 u116 116),(R Z7500 u88 88),(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3668⟩,⟨⟨(R u79 Z751 79),Z6040,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R u102 Z1974 102) u104 104),Z6934,(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨(R u113 Z2940 113),(R Z7614 u104 104),(R u113 Z2940 113),(R u113 Z2940 113)⟩,(R Z4176 u112 112)⟩⟩,⟨⟨⟨Z35,(R Z5041 u76 76),Z35,Z35⟩,⟨Z1142,(R (R Z6384 u44 44) u88 88),Z1142,Z1142⟩,⟨Z2189,Z7107,Z2189,Z2189⟩,⟨Z3198,Z7772,Z3198,Z3198⟩⟩,⟨⟨(R u79 Z346 79),Z5293,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u26 Z1398 26),Z6580,(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R Z2475 u44 44),(R Z7367 u116 116),(R Z2475 u44 44),(R Z2475 u44 44)⟩,Z3326⟩,⟨⟨(R u79 Z659 79),(R (R Z5736 u32 32) u96 96),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u102 Z1755 102),(R Z6794 u88 88),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u113 Z2745 113),(R Z7518 u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3760⟩,⟨⟨Z917,Z6098,Z917,Z917⟩,⟨(R u36 Z2036 36),(R (R Z6954 u44 44) u88 88),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨Z2992,Z7651,Z2992,Z2992⟩,(R Z4312 u86 86)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5084 u86 86) u112 112),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1235,Z6426,Z1235,Z1235⟩,⟨(R (R Z2292 u76 76) u100 100),Z7124,(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨Z3221,(R Z7822 u104 104),Z3221,Z3221⟩⟩,⟨⟨(R u65 Z447 65),(R (R (R (R Z5369 u32 32) u86 86) u96 96) u112 112),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1478,(R (R Z6634 u44 44) u104 104),Z1478,Z1478⟩,⟨(R u113 Z2531 113),(R Z7429 u44 44),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3465⟩,⟨⟨Z703,Z5835,Z703,Z703⟩,⟨(R u36 Z1825 36),Z6833,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2806,(R (R Z7539 u88 88) u104 104),Z2806,Z2806⟩,Z3823⟩,⟨⟨Z970,Z6146,Z970,Z970⟩,⟨Z2116,Z6991,Z2116,Z2116⟩,⟨(R u63 Z3024 63),(R Z7686 u116 116),(R u63 Z3024 63),(R u63 Z3024 63)⟩,(R (R Z4542 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z5174 u112 112),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u26 (R u18 Z1296 18) 26),(R Z6474 u44 44),(R u26 (R u18 Z1296 18) 26),(R u26 (R u18 Z1296 18) 26)⟩,⟨Z2347,(R (R Z7153 u44 44) u104 104),Z2347,Z2347⟩,⟨(R u127 Z3250 127),(R Z7852 u116 116),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R Z5432 u32 32) u96 96),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨(R u26 Z1506 26),(R Z6686 u44 44),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u49 Z2549 49),Z7459,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3566⟩,⟨⟨(R u15 Z726 15),Z5960,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u102 Z1906 102),(R Z6867 u104 104),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨Z2871,Z7567,Z2871,Z2871⟩,Z3878⟩,⟨⟨(R (R Z1020 u82 82) u116 116),Z6252,(R (R Z1020 u82 82) u116 116),(R (R Z1020 u82 82) u116 116)⟩,⟨Z2146,(R Z7034 u116 116),Z2146,Z2146⟩,⟨(R Z3097 u44 44),(R Z7714 u104 104),(R Z3097 u44 44),(R Z3097 u44 44)⟩,(R (R Z4921 u76 76) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z5010 u32 32) u76 76) u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1086,Z6346,Z1086,Z1086⟩,⟨Z2177,(R (R Z7092 u88 88) u116 116),Z2177,Z2177⟩,⟨(R u127 Z3153 127),(R (R Z7749 u44 44) u104 104),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u102 (R u72 Z288 72) 102),(R (R Z5236 u32 32) u96 96),(R u102 (R u72 Z288 72) 102),(R u102 (R u72 Z288 72) 102)⟩,⟨Z1371,Z6548,Z1371,Z1371⟩,⟨(R u102 Z2392 102),(R (R Z7313 u88 88) u104 104),(R u102 Z2392 102),(R u102 Z2392 102)⟩,(R u63 Z3272 63)⟩,⟨⟨(R Z591 u44 44),(R (R (R Z5659 u32 32) u96 96) u112 112),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6747,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2669,(R Z7504 u88 88),Z2669,Z2669⟩,Z3686⟩,⟨⟨(R u79 Z755 79),Z6050,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1978,Z6938,Z1978,Z1978⟩,⟨(R u113 Z2952 113),(R Z7626 u44 44),(R u113 Z2952 113),(R u113 Z2952 113)⟩,(R Z4254 u86 86)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5049 u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1171,(R Z6394 u88 88),Z1171,Z1171⟩,⟨Z2217,(R Z7111 u104 104),Z2217,Z2217⟩,⟨Z3203,(R Z7780 u104 104),Z3203,Z3203⟩⟩,⟨⟨(R (R u72 Z401 72) u104 104),Z5304,(R (R u72 Z401 72) u104 104),(R (R u72 Z401 72) u104 104)⟩,⟨(R u26 Z1409 26),(R Z6592 u116 116),(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨(R Z2479 u44 44),(R (R Z7389 u44 44) u116 116),(R Z2479 u44 44),(R Z2479 u44 44)⟩,Z3380⟩,⟨⟨Z684,(R (R Z5741 u32 32) u96 96),Z684,Z684⟩,⟨Z1782,(R (R Z6799 u88 88) u104 104),Z1782,Z1782⟩,⟨Z2775,(R Z7522 u88 88),Z2775,Z2775⟩,Z3764⟩,⟨⟨Z948,(R Z6114 u88 88),Z948,Z948⟩,⟨Z2083,(R Z6964 u104 104),Z2083,Z2083⟩,⟨Z3003,(R Z7662 u44 44),Z3003,Z3003⟩,(R (R Z4428 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5127 u32 32) u96 96),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1277,(R Z6438 u116 116),Z1277,Z1277⟩,⟨Z2300,(R Z7130 u104 104),Z2300,Z2300⟩,⟨Z3225,(R (R Z7826 u44 44) u104 104),Z3225,Z3225⟩⟩,⟨⟨Z455,(R (R Z5393 u86 86) u112 112),Z455,Z455⟩,⟨Z1482,(R (R Z6642 u104 104) u116 116),Z1482,Z1482⟩,⟨(R u113 Z2536 113),(R Z7437 u104 104),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3491⟩,⟨⟨Z710,Z5846,Z710,Z710⟩,⟨(R u36 Z1834 36),Z6838,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u127 Z2834 127),(R (R (R Z7549 u88 88) u104 104) u116 116),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3831⟩,⟨⟨(R u18 Z974 18),Z6154,(R u18 Z974 18),(R u18 Z974 18)⟩,⟨Z2125,(R Z7002 u104 104),Z2125,Z2125⟩,⟨(R u127 Z3049 127),Z7691,(R u127 Z3049 127),(R u127 Z3049 127)⟩,(R (R Z4548 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z5183 u112 112),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u26 Z1301 26),Z6488,(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨Z2352,(R Z7157 u104 104),Z2352,Z2352⟩,(R u127 Z3254 127)⟩,⟨⟨(R u15 Z513 15),(R (R Z5458 u32 32) u96 96),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1510,Z6696,Z1510,Z1510⟩,⟨(R u113 Z2573 113),Z7467,(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3579⟩,⟨⟨(R u15 Z732 15),Z5990,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u102 Z1956 102),(R Z6887 u88 88),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2878,Z7578,Z2878,Z2878⟩,Z3885⟩,⟨⟨(R Z1046 u17 17),Z6272,(R Z1046 u17 17),(R Z1046 u17 17)⟩,⟨Z2156,Z7070,Z2156,Z2156⟩,⟨Z3109,(R Z7720 u116 116),Z3109,Z3109⟩,(R (R (R (R Z4941 u32 32) u76 76) u86 86) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5032 u76 76) u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1090,(R Z6354 u88 88),Z1090,Z1090⟩,⟨Z2181,Z7096,Z2181,Z2181⟩,⟨(R u127 Z3165 127),(R Z7753 u104 104),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 (R u72 Z328 72) 79),(R (R Z5262 u32 32) u96 96),(R u79 (R u72 Z328 72) 79),(R u79 (R u72 Z328 72) 79)⟩,⟨Z1382,(R Z6560 u116 116),Z1382,Z1382⟩,⟨Z2401,Z7331,Z2401,Z2401⟩,(R (R Z3316 u96 96) u112 112)⟩,⟨⟨(R u15 Z634 15),(R (R (R Z5728 u32 32) u96 96) u112 112),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6779 u88 88),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2719 49),(R Z7508 u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3710⟩,⟨⟨(R u15 Z762 15),Z6062,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2002,Z6944,Z2002,Z2002⟩,⟨(R u113 Z2958 113),(R Z7638 u44 44),(R u113 Z2958 113),(R u113 Z2958 113)⟩,(R Z4266 u86 86)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5057 u86 86),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1179 u88 88),Z6402,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2237,(R Z7115 u116 116),Z2237,Z2237⟩,⟨Z3211,(R Z7794 u116 116),Z3211,Z3211⟩⟩,⟨⟨(R (R (R u72 Z405 72) u88 88) u104 104),(R (R (R Z5316 u32 32) u86 86) u96 96),(R (R (R u72 Z405 72) u88 88) u104 104),(R (R (R u72 Z405 72) u88 88) u104 104)⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),Z6600,(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,⟨(R u49 Z2518 49),(R Z7403 u88 88),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3434⟩,⟨⟨Z691,(R (R Z5746 u32 32) u96 96),Z691,Z691⟩,⟨(R Z1813 u100 100),Z6807,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R Z2779 u38 38),(R Z7527 u88 88),(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3773⟩,⟨⟨Z952,Z6124,Z952,Z952⟩,⟨Z2104,Z6980,Z2104,Z2104⟩,⟨(R Z3013 u90 90),(R Z7672 u104 104),(R Z3013 u90 90),(R Z3013 u90 90)⟩,Z4502⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z5144 u32 32) u96 96) u112 112),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1285 u90 90),Z6448,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2327,(R Z7134 u116 116),Z2327,Z2327⟩,⟨Z3229,(R Z7832 u104 104),Z3229,Z3229⟩⟩,⟨⟨(R u26 Z475 26),(R Z5402 u86 86),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1493,(R Z6650 u104 104),Z1493,Z1493⟩,⟨Z2541,Z7442,Z2541,Z2541⟩,Z3498⟩,⟨⟨Z716,(R Z5863 u112 112),Z716,Z716⟩,⟨Z1871,(R Z6845 u116 116),Z1871,Z1871⟩,⟨(R u127 Z2846 127),(R (R (R Z7558 u44 44) u88 88) u116 116),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3858⟩,⟨⟨(R u18 Z982 18),Z6166,(R u18 Z982 18),(R u18 Z982 18)⟩,⟨Z2134,(R (R Z7017 u44 44) u104 104),Z2134,Z2134⟩,⟨(R u127 Z3057 127),Z7696,(R u127 Z3057 127),(R u127 Z3057 127)⟩,(R Z4720 u112 112)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z5189 u112 112),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u26 (R u18 Z1305 18) 26),Z6498,(R u26 (R u18 Z1305 18) 26),(R u26 (R u18 Z1305 18) 26)⟩,⟨Z2360,(R Z7163 u44 44),Z2360,Z2360⟩,(R u127 Z3258 127)⟩,⟨⟨(R u15 Z531 15),(R (R Z5462 u32 32) u96 96),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1520,(R Z6708 u116 116),Z1520,Z1520⟩,⟨(R u49 Z2597 49),(R Z7481 u44 44),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3632⟩,⟨⟨(R u79 Z743 79),(R Z6012 u44 44),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u102 Z1960 102),(R Z6894 u104 104),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R (R Z2906 u104 104) u116 116),(R Z7585 u116 116),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩,(R (R (R Z4078 u32 32) u76 76) u96 96)⟩,⟨⟨(R Z1070 u86 86),Z6290,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2164,Z7080,Z2164,Z2164⟩,⟨(R Z3118 u116 116),(R Z7726 u44 44),(R Z3118 u116 116),(R Z3118 u116 116)⟩,(R (R Z4949 u76 76) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5037 u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u18 Z1095 18),(R Z6368 u88 88),(R u18 Z1095 18),(R u18 Z1095 18)⟩,⟨Z2185,(R Z7102 u44 44),Z2185,Z2185⟩,⟨Z3189,(R Z7759 u44 44),Z3189,Z3189⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z5266 u32 32) u96 96),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1393,Z6570,Z1393,Z1393⟩,⟨(R u63 (R u15 Z2421 15) 63),Z7349,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3321⟩,⟨⟨(R u79 Z648 79),(R (R Z5732 u32 32) u96 96),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6785,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2733 113),(R Z7512 u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3746⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z6084 u44 44),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z2027 u104 104),(R Z6949 u88 88),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u26 Z2978 26),(R Z7645 u104 104),(R u26 Z2978 26),(R u26 Z2978 26)⟩,(R Z4284 u86 86)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5070,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1189,Z6410,Z1189,Z1189⟩,⟨Z2271,Z7119,Z2271,Z2271⟩,⟨Z3216,(R Z7802 u104 104),Z3216,Z3216⟩⟩,⟨⟨(R u65 Z437 65),(R (R (R Z5365 u32 32) u86 86) u96 96),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),(R Z6620 u116 116),(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,⟨(R u113 Z2527 113),(R (R Z7408 u88 88) u116 116),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3458⟩,⟨⟨Z695,(R (R Z5750 u32 32) u96 96),Z695,Z695⟩,⟨(R u36 Z1819 36),Z6828,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u102 Z2791 102),(R (R Z7532 u88 88) u104 104),(R u102 Z2791 102),(R u102 Z2791 102)⟩,Z3810⟩,⟨⟨Z965,Z6132,Z965,Z965⟩,⟨Z2110,(R Z6985 u104 104),Z2110,Z2110⟩,⟨(R Z3017 u90 90),(R Z7680 u44 44),(R Z3017 u90 90),(R Z3017 u90 90)⟩,(R (R Z4534 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u72 Z179 72),Z5165,(R u72 Z179 72),(R u72 Z179 72)⟩,⟨(R u26 (R u18 Z1290 18) 26),Z6458,(R u26 (R u18 Z1290 18) 26),(R u26 (R u18 Z1290 18) 26)⟩,⟨Z2342,Z7141,Z2342,Z2342⟩,⟨(R u63 Z3241 63),(R Z7845 u44 44),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z503,(R (R Z5412 u86 86) u112 112),Z503,Z503⟩,⟨Z1497,(R Z6664 u116 116),Z1497,Z1497⟩,⟨(R u49 (R u18 Z2545 18) 49),(R Z7450 u116 116),(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,Z3524⟩,⟨⟨Z720,(R Z5870 u112 112),Z720,Z720⟩,⟨(R Z1896 u38 38),(R Z6853 u116 116),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u127 Z2852 127),(R Z7562 u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3866⟩,⟨⟨(R u18 Z986 18),Z6244,(R u18 Z986 18),(R u18 Z986 18)⟩,⟨Z2142,(R Z7021 u104 104),Z2142,Z2142⟩,⟨Z3071,(R Z7702 u116 116),Z3071,Z3071⟩,(R Z4914 u76 76)⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),(R Z5200 u86 86),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u26 Z1311 26),(R Z6522 u116 116),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R Z2370 u38 38),(R Z7167 u116 116),(R Z2370 u38 38),(R Z2370 u38 38)⟩,(R u127 Z3262 127)⟩,⟨⟨(R u79 Z556 79),(R (R Z5602 u32 32) u96 96),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R (R Z1549 u90 90) u96 96),(R Z6726 u44 44),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u113 Z2633 113),(R Z7490 u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3654⟩,⟨⟨(R u79 Z747 79),Z6026,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u102 Z1970 102),Z6899,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R (R (R Z2911 u88 88) u104 104) u116 116),Z7604,(R (R (R Z2911 u88 88) u104 104) u116 116),(R (R (R Z2911 u88 88) u104 104) u116 116)⟩,Z4142⟩,⟨⟨Z1075,Z6302,Z1075,Z1075⟩,⟨Z2169,(R Z7084 u88 88),Z2169,Z2169⟩,⟨(R Z3122 u116 116),Z7732,(R Z3122 u116 116),(R Z3122 u116 116)⟩,(R (R (R Z4980 u32 32) u76 76) u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26531 ok26531)
