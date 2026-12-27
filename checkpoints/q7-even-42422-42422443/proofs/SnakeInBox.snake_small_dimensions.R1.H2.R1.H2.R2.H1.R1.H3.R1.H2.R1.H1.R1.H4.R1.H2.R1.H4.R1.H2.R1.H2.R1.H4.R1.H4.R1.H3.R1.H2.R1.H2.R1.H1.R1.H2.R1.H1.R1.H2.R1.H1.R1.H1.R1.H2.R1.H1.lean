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
private def s27826 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3506545) (lf 909830484191166524) (lf 90117)) (node (lf 8486322024707295297670) (lf 117659421818926) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7583965263) (lf 122610043469874) (lf 7583965263) (lf 7583965263)) (node (lf 16846332147) (lf 8707691942095406694412) (lf 16846332147) (lf 16846332147))) (node (node (lf 5033517067) (lf 1080977171206242382) (lf 5033517067) (lf 5033517067)) (node (lf 1071961176664227982) (lf 14966128703) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8117540287063797563540) (lf 1004418178912763974) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 8389615675) (lf 846758099175309332) (lf 8389615675) (lf 8389615675))) (node (node (lf 5704491029) (lf 954848888546885656) (lf 5704491029) (lf 5704491029)) (node (lf 8120639513) (lf 1004423672578670604) (lf 8120639513) (lf 8120639513)) (node (lf 16980353181) (lf 129757339123820) (lf 16980353181) (lf 16980353181)) (node (lf 1958079) (lf 8117414162626811232298) (lf 1958079) (lf 1958079))) (node (node (lf 121508719763613) (lf 8855364982673246896156) (lf 121508719763613) (lf 121508719763613)) (node (lf 118211393151111) (lf 1098983323579875366) (lf 118211393151111) (lf 118211393151111)) (node (lf 7315742795) (lf 846751503716155400) (lf 7315742795) (lf 7315742795)) (node (lf 3506487) (lf 990907372917112880) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1597579) (lf 3383707) (lf 118760409792580) (lf 1597579)) (node (lf 101166412513416) (lf 131953878499386) (lf 101166412513416) (lf 101166412513416)) (node (lf 102158438020455122562727954) (lf 118760075100216) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 139104933028083) (lf 891789697402585100) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 9887652997285959254020) (lf 138546786795536) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 133602945163411) (lf 1004410478170505224) (lf 133602945163411) (lf 133602945163411)) (node (lf 8191327264458147414166) (lf 945866978798223434) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 68727329235005) (lf 909808495569223700) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 12282159251) (lf 6442811416) (lf 12282159251) (lf 12282159251)) (node (lf 9224227824150620029098) (lf 860290892853379092) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 876645) (lf 1099008059235991647) (lf 876645) (lf 876645)) (node (lf 3227907) (lf 882803388063301680) (lf 3227907) (lf 3227907))) (node (node (lf 778267) (lf 1080956277062205480) (lf 778267) (lf 778267)) (node (lf 7046995977) (lf 93465468461098) (lf 7046995977) (lf 7046995977)) (node (lf 110016824881924623630630956) (lf 1062924286098538504) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3260747) (lf 9002839868166017318962) (lf 3260747) (lf 3260747)))) (node (node (node (lf 10000375941) (lf 548888) (lf 118760544010310) (lf 10000375941)) (node (lf 1053937981793255562) (lf 131956025983066) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 64327672045651) (lf 122608163815484) (lf 64327672045651) (lf 64327672045651)) (node (lf 7986896951) (lf 765693303735009300) (lf 7986896951) (lf 7986896951))) (node (node (lf 44531361898509) (lf 131948911886352) (lf 44531361898509) (lf 44531361898509)) (node (lf 7852236857) (lf 105012488110088) (lf 7852236857) (lf 7852236857)) (node (lf 121510733439179) (lf 14497079376) (lf 121510733439179) (lf 121510733439179)) (node (lf 139104664527069) (lf 9003001981259928535060) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 10537361555) (lf 113256140750872) (lf 10537361555) (lf 10537361555)) (node (lf 12685099164) (lf 118757188689940) (lf 12685099164) (lf 12685099164)) (node (lf 1990819) (lf 6789149491433807593480) (lf 1990819) (lf 1990819)) (node (lf 3375385) (lf 1098979471933243440) (lf 3375385) (lf 3375385))) (node (node (lf 1826967) (lf 1080956277062631464) (lf 1826967) (lf 1826967)) (node (lf 129207314800843) (lf 111063492804656) (lf 129207314800843) (lf 129207314800843)) (node (lf 7449731119) (lf 9002677717688710758412) (lf 7449731119) (lf 7449731119)) (node (lf 3359063) (lf 882806687403638840) (lf 3359063) (lf 3359063)))) (node (node (node (lf 13356032135) (lf 117658683621420) (lf 134148204068944) (lf 13356032135)) (node (lf 7315365933) (lf 1117005965339394126) (lf 7315365933) (lf 7315365933)) (node (lf 134705007206611) (lf 1004423676336767044) (lf 134705007206611) (lf 134705007206611)) (node (lf 13872528070710125199416) (lf 7231925398996240449556) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 10134659219) (lf 1135020364117164048) (lf 10134659219) (lf 10134659219)) (node (lf 135802102669479) (lf 1004406080392364044) (lf 135802102669479) (lf 135802102669479)) (node (lf 68725987057693) (lf 118761349439570) (lf 68725987057693) (lf 68725987057693)) (node (lf 974943) (lf 118758396723238) (lf 974943) (lf 974943))) (node (node (lf 51131384569869) (lf 7822176177757792567324) (lf 51131384569869) (lf 51131384569869)) (node (lf 1630403) (lf 860285396503117862) (lf 1630403) (lf 1630403)) (node (lf 134156258156740) (lf 118756382998536) (lf 134156258156740) (lf 134156258156740)) (node (lf 3309861) (lf 107759119401008) (lf 3309861) (lf 3309861))) (node (node (lf 1368103) (lf 981901273039798316) (lf 1368103) (lf 1368103)) (node (lf 1062970471896088716) (lf 134148203995184) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 70926084153393) (lf 846753699786522636) (lf 70926084153393) (lf 70926084153393)) (node (lf 3514795) (lf 990910677626093624) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 9518817189505810874372) (lf 3252619) (lf 1062952873400860732) (lf 9518817189505810874372)) (node (lf 2751782921) (lf 136351119769646) (lf 2751782921) (lf 2751782921)) (node (lf 62127843434513) (lf 97863514972210) (lf 62127843434513) (lf 62127843434513)) (node (lf 16577880243) (lf 7453331359479384997900) (lf 16577880243) (lf 16577880243))) (node (node (lf 13624254603) (lf 117658683703382) (lf 13624254603) (lf 13624254603)) (node (lf 62125695688749) (lf 1004384089891045384) (lf 62125695688749) (lf 62125695688749)) (node (lf 1761367) (lf 1004423676470984774) (lf 1761367) (lf 1761367)) (node (lf 16980599003) (lf 7305793440084505690132) (lf 16980599003) (lf 16980599003))) (node (node (lf 85771907383428) (lf 819747494782369816) (lf 85771907383428) (lf 85771907383428)) (node (lf 16644513974) (lf 1098983321835044876) (lf 16644513974) (lf 16644513974)) (node (lf 778331) (lf 120953259155548) (lf 778331) (lf 778331)) (node (lf 8658067569) (lf 882798990822244394) (lf 8658067569) (lf 8658067569))) (node (node (lf 121508719730829) (lf 8043744272225569259548) (lf 121508719730829) (lf 121508719730829)) (node (lf 963883583311200390) (lf 860285396771553322) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16846266603) (lf 7748515291257270468616) (lf 16846266603) (lf 16846266603)) (node (lf 3350935) (lf 129756868476976) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1089541) (lf 107214597963792) (lf 1098986069003206724) (lf 1089541)) (node (lf 101166412513416) (lf 13825212494) (lf 101166412513416) (lf 101166412513416)) (node (lf 118211795902611) (lf 1062972119954849848) (lf 118211795902611) (lf 118211795902611)) (node (lf 139104933028053) (lf 118756651696140) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 85771370446980) (lf 981870486713761808) (lf 85771370446980) (lf 85771370446980)) (node (lf 1089971177395601554) (lf 909832137216704520) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 136903762043093) (lf 122610043666506) (lf 136903762043093) (lf 136903762043093)) (node (lf 114852675792889672121417788) (lf 81370840432660) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 14429905047) (lf 1080963973643681816) (lf 14429905047) (lf 14429905047)) (node (lf 1548349) (lf 1004410478975811604) (lf 1548349) (lf 1548349)) (node (lf 13060808272824844976194) (lf 6789032397843495747592) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 3293443) (lf 97863514603568) (lf 3293443) (lf 3293443))) (node (node (lf 86441664369572614215221262) (lf 102265856147496) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1477237857751433224) (lf 1098983323848310826) (lf 1477237857751433224) (lf 1477237857751433224)) (node (lf 13429788193594314358828) (lf 118756383457288) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3457359) (lf 8117414167024857743410) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1105927) (lf 10940022812) (lf 1062968272603676742) (lf 1105927)) (node (lf 33538393350187) (lf 16912449632) (lf 33538393350187) (lf 33538393350187)) (node (lf 64327135158293) (lf 891820484734795844) (lf 64327135158293) (lf 64327135158293)) (node (lf 16712130775) (lf 846758097833033748) (lf 16712130775) (lf 16712130775))) (node (node (lf 44533509398541) (lf 13825064976) (lf 44533509398541) (lf 44533509398541)) (node (lf 499733) (lf 1098983321566609416) (lf 499733) (lf 499733)) (node (lf 9224371956933029675162) (lf 120952655151184) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 9445872513900345131228) (lf 6936741474914936373286) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 12550627475) (lf 116554675683352) (lf 12550627475) (lf 12550627475)) (node (lf 16912982172) (lf 1004423673115541524) (lf 16912982172) (lf 16912982172)) (node (lf 7852597349) (lf 7231889363602151653384) (lf 7852597349) (lf 7852597349)) (node (lf 3391773) (lf 103359462211632) (lf 3391773) (lf 3391773))) (node (node (lf 2214830105) (lf 12482723884) (lf 2214830105) (lf 2214830105)) (node (lf 13624713357) (lf 14965932080) (lf 13624713357) (lf 13624713357)) (node (lf 16175194287) (lf 6789167508031340363788) (lf 16175194287) (lf 16175194287)) (node (lf 3178845) (lf 9002893914660080746552) (lf 3178845) (lf 3178845)))) (node (node (node (lf 2751668233) (lf 11678277678) (lf 9003002015344788996178) (lf 2751668233)) (node (lf 26941189349415) (lf 981901273442500692) (lf 26941189349415) (lf 26941189349415)) (node (lf 134704470319253) (lf 1062957271447494724) (lf 134704470319253) (lf 134704470319253)) (node (lf 141303956283609) (lf 801722104512135188) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 12013723795) (lf 1135023662652096528) (lf 12013723795) (lf 12013723795)) (node (lf 135801968320663) (lf 891789698409218060) (lf 135801968320663) (lf 135801968320663)) (node (lf 12839492374438441861148) (lf 1004423677276291154) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 2105591) (lf 846770192460939306) (lf 2105591) (lf 2105591))) (node (node (lf 85837127663781805736280076) (lf 95667980976156) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 11953940565910645915652) (lf 860290894061338662) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16040911047) (lf 1098953083654111240) (lf 16040911047) (lf 16040911047)) (node (lf 3227943) (lf 118760543928368) (lf 3227943) (lf 3227943))) (node (node (lf 100617059377319) (lf 117654187327532) (lf 100617059377319) (lf 100617059377319)) (node (lf 100949364644900102929465358) (lf 1004406082942500914) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 111225898279995991730552880) (lf 118756651433996) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (node (lf 3342691) (lf 990893080071340088) (lf 3342691) (lf 3342691))))) (node (node (node (node (lf 1335429) (lf 3473785) (lf 1062968271932588092) (lf 1335429)) (node (lf 3825606697) (lf 12214599734) (lf 3825606697) (lf 3825606697)) (node (lf 62128917192721) (lf 1099000916571226162) (lf 62128917192721) (lf 62128917192721)) (node (lf 9224480056519836713138) (lf 8117414146134136815628) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 13624369291) (lf 131952334995552) (lf 13624369291) (lf 13624369291)) (node (lf 26941055115281) (lf 105012487651336) (lf 26941055115281) (lf 26941055115281)) (node (lf 12618104422856248573974) (lf 1062958376529264710) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16846250203) (lf 8117450179329202356244) (lf 16846250203) (lf 16846250203))) (node (node (lf 954848892909928580) (lf 963862685005709336) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 94905178124558541550600218) (lf 860280997248581652) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1827031) (lf 1098999268176199772) (lf 1827031) (lf 1827031)) (node (lf 8657969249) (lf 8707755008982864412714) (lf 8657969249) (lf 8657969249))) (node (node (lf 8117414157133615939724) (lf 1080949679992864796) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 5436399685) (lf 891817740988891178) (lf 5436399685) (lf 5436399685)) (node (lf 16040943787) (lf 8707745983091911983112) (lf 16040943787) (lf 16040943787)) (node (lf 3260741) (lf 1098999263142838320) (lf 3260741) (lf 3260741)))) (node (node (node (lf 106501) (lf 113262784528400) (lf 990910678431400004) (lf 106501)) (node (lf 10994520702001000833034) (lf 119860995244116) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 133605361377491) (lf 1004411581171810364) (lf 133605361377491) (lf 133605361377491)) (node (lf 1135043461982863588) (lf 1098955282677628940) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 5301985295) (lf 11274616848) (lf 5301985295) (lf 5301985295)) (node (lf 466995) (lf 74773166686216) (lf 466995) (lf 466995)) (node (lf 136354006221012) (lf 122609103339594) (lf 136354006221012) (lf 136354006221012)) (node (lf 139105067245757) (lf 8117513229723985657876) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 10330428900450345598996) (lf 14362001432) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 33539064438813) (lf 1004413777510744084) (lf 33539064438813) (lf 33539064438813)) (node (lf 1876163) (lf 972854494452875272) (lf 1876163) (lf 1876163)) (node (lf 3293453) (lf 882806686598234160) (lf 3293453) (lf 3293453))) (node (node (lf 1564833) (lf 119858042454056) (lf 1564833) (lf 1564833)) (node (lf 12175328513094792527882) (lf 105015708942384) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 139104396091621) (lf 1098953083654569992) (lf 139104396091621) (lf 139104396091621)) (node (lf 3260753) (lf 8707773027779420438578) (lf 3260753) (lf 3260753)))) (node (node (node (lf 9597689991) (lf 107214061027372) (lf 9003074068540780544074) (lf 9597689991)) (node (lf 7315234859) (lf 954876377143345230) (lf 7315234859) (lf 7315234859)) (node (lf 64327135043605) (lf 107764957970500) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577781975) (lf 945837291111579668) (lf 16577781975) (lf 16577781975))) (node (node (lf 82209907429036952849072140) (lf 786448) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 1499191) (lf 666609717040283660) (lf 1499191) (lf 1499191)) (node (lf 53332555817045) (lf 14966128720) (lf 53332555817045) (lf 53332555817045)) (node (lf 9335178535360133824700) (lf 972878685722312742) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 14698373275) (lf 1080981565829988376) (lf 14698373275) (lf 14698373275)) (node (lf 1564859) (lf 1062954525352886292) (lf 1564859) (lf 1564859)) (node (lf 7315693637) (lf 8707628889501600137224) (lf 7315693637) (lf 7315693637)) (node (lf 3440927) (lf 103361072824368) (lf 3440927) (lf 3440927))) (node (node (lf 6509830169) (lf 14630469676) (lf 6509830169) (lf 6509830169)) (node (lf 15906611397) (lf 14967046192) (lf 15906611397) (lf 15906611397)) (node (lf 16040911023) (lf 765688907835981836) (lf 16040911023) (lf 16040911023)) (node (lf 3293533) (lf 972888582535069752) (lf 3293533) (lf 3293533)))) (node (node (node (lf 92368171745412) (lf 12483584058) (lf 1098999263142936668) (lf 92368171745412)) (node (lf 91277957943850287122137102) (lf 1135023662652194900) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 134704738771141) (lf 1099000917779185732) (lf 134704738771141) (lf 134704738771141)) (node (lf 1153058410315284696) (lf 7305739396888977145876) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 14161436819) (lf 1135026961187029008) (lf 14161436819) (lf 14161436819)) (node (lf 9076653868811560468630) (lf 105012756348940) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 139103053766869) (lf 1098993770618060882) (lf 139103053766869) (lf 139103053766869)) (node (lf 2056439) (lf 118758664699946) (lf 2056439) (lf 2056439))) (node (node (lf 103914386186389) (lf 116558702215196) (lf 103914386186389) (lf 103914386186389)) (node (lf 1026937276495052932) (lf 909832139229970470) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15503777959) (lf 972878683709046792) (lf 15503777959) (lf 15503777959)) (node (lf 3309867) (lf 111056043720752) (lf 3309867) (lf 3309867))) (node (node (lf 127005875314855) (lf 1135026961187029036) (lf 127005875314855) (lf 127005875314855)) (node (lf 131405532717199) (lf 891817741525762098) (lf 131405532717199) (lf 131405532717199)) (node (lf 140753663541484) (lf 1098955282677366796) (lf 140753663541484) (lf 140753663541484)) (node (lf 3260781) (lf 882808886426894396) (lf 3260781) (lf 3260781))))) (node (node (node (node (lf 1335431) (lf 3391869) (lf 972886384317087812) (lf 1335431)) (node (lf 7046897705) (lf 9150666024534118629430) (lf 7046897705) (lf 7046897705)) (node (lf 63228026216531) (lf 1004411580903374904) (lf 63228026216531) (lf 63228026216531)) (node (lf 8389599349) (lf 882782498147827724) (lf 8389599349) (lf 8389599349))) (node (node (lf 24740957921293) (lf 92361661284368) (lf 24740957921293) (lf 24740957921293)) (node (lf 1466419) (lf 846751503112175624) (lf 1466419) (lf 1466419)) (node (lf 119311441649815) (lf 1099000917913403462) (lf 119311441649815) (lf 119311441649815)) (node (lf 70926889558109) (lf 891794095449096212) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 5838675991) (lf 1134999473395925016) (lf 5838675991) (lf 5838675991)) (node (lf 103916399583387) (lf 860285395295158292) (lf 103916399583387) (lf 103916399583387)) (node (lf 12987084341976450695200) (lf 129757338239080) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 141304157634800) (lf 1062968270724628522) (lf 141304157634800) (lf 141304157634800))) (node (node (lf 270359) (lf 837761893560320040) (lf 270359) (lf 270359)) (node (lf 5436399625) (lf 118760074985514) (lf 5436399625) (lf 5436399625)) (node (lf 9224444023324234301610) (lf 891787499989942280) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3457353) (lf 6936804531906789441586) (lf 3457353) (lf 3457353)))) (node (node (node (lf 565253) (lf 136352529055760) (lf 990899677141106756) (lf 565253)) (node (lf 129205167055019) (lf 138552693194836) (lf 129205167055019) (lf 129205167055019)) (node (lf 8929206032956583854226) (lf 1004418178241675324) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 1135043461982748884) (lf 1062926485121990668) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 13892706439) (lf 360464) (lf 13892706439) (lf 13892706439)) (node (lf 417813) (lf 118756383383560) (lf 417813) (lf 417813)) (node (lf 51133398278219) (lf 1099000918181838922) (lf 51133398278219) (lf 51133398278219)) (node (lf 141304224719069) (lf 118757188763668) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1269787) (lf 16643981336) (lf 1269787) (lf 1269787)) (node (lf 8389107757) (lf 945860935041040404) (lf 8389107757) (lf 8389107757)) (node (lf 1892547) (lf 6789068426640514777096) (lf 1892547) (lf 1892547)) (node (lf 3490065) (lf 118759604289584) (lf 3490065) (lf 3490065))) (node (node (lf 1564827) (lf 138549740404776) (lf 1564827) (lf 1564827)) (node (lf 15772278987) (lf 107758515421232) (lf 15772278987) (lf 15772278987)) (node (lf 1135039063399416036) (lf 666609716033650700) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3277139) (lf 846777890384609336) (lf 3277139) (lf 3277139)))) (node (node (node (lf 11208351879) (lf 548908) (lf 14496366672) (lf 11208351879)) (node (lf 7315267629) (lf 981897974907617358) (lf 7315267629) (lf 7315267629)) (node (lf 119311307530437) (lf 1004418178778546244) (lf 119311307530437) (lf 119311307530437)) (node (lf 66528306077753) (lf 1062930883168043028) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 3422724115) (lf 954876376337989648) (lf 3422724115) (lf 3422724115)) (node (lf 101717107957927) (lf 765688908842614796) (lf 101717107957927) (lf 101717107957927)) (node (lf 51133398294557) (lf 134148203872319) (lf 51133398294557) (lf 51133398294557)) (node (lf 1007735) (lf 8707709970787567370278) (lf 1007735) (lf 1007735))) (node (node (lf 51129505521685) (lf 138546787385368) (lf 51129505521685) (lf 51129505521685)) (node (lf 581699) (lf 1098959680724262932) (lf 581699) (lf 581699)) (node (lf 827461) (lf 882780298319101960) (lf 827461) (lf 827461)) (node (lf 3178789) (lf 107757508788272) (lf 3178789) (lf 3178789))) (node (node (lf 1400995) (lf 16912449580) (lf 1400995) (lf 1400995)) (node (lf 129757137682628) (lf 129755190755376) (lf 129757137682628) (lf 129757137682628)) (node (lf 62129722695761) (lf 8707628891700623392780) (lf 62129722695761) (lf 62129722695761)) (node (lf 3408225) (lf 101162049732664) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1138699) (lf 16107462768) (lf 1138699) (lf 1138699)) (node (lf 131403384938639) (lf 1117012562409160794) (lf 131403384938639) (lf 131403384938639)) (node (lf 121510330671253) (lf 108864469598278) (lf 121510330671253) (lf 121510330671253)) (node (lf 1153058410315055288) (lf 828743702276407316) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 1946361877) (lf 85764859985944) (lf 1946361877) (lf 1946361877)) (node (lf 8120639543) (lf 118760074739724) (lf 8120639543) (lf 8120639543)) (node (lf 139103053766813) (lf 14496366687) (lf 139103053766813) (lf 139103053766813)) (node (lf 2023663) (lf 972878685990748202) (lf 2023663) (lf 2023663))) (node (node (lf 88521223348365) (lf 138548935098396) (lf 88521223348365) (lf 88521223348365)) (node (lf 5302181895) (lf 122610043371558) (lf 5302181895) (lf 5302181895)) (node (lf 108807751488355205487820840) (lf 7231970428395444469768) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3457327) (lf 120952453726256) (lf 3457327) (lf 3457327))) (node (node (lf 6715398561535624495238) (lf 100067235512366) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1071978770998050958) (lf 97862910869554) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 7852679251) (lf 7305739392490930634764) (lf 7852679251) (lf 7852679251)) (node (lf 3375473) (lf 891816085681651772) (lf 3375473) (lf 3375473)))))) (node (node (node (node (node (lf 90119) (lf 3539313) (lf 118759872921660) (lf 90119)) (node (lf 1384489) (lf 119858445107246) (lf 1384489) (lf 1384489)) (node (lf 5436465169) (lf 990896933328093234) (lf 5436465169) (lf 5436465169)) (node (lf 16443662547) (lf 9002839847275296391180) (lf 16443662547) (lf 16443662547))) (node (node (lf 9597722763) (lf 1080977173353726030) (lf 9597722763) (lf 9597722763)) (node (lf 8781505959233624260750) (lf 630578720997998600) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 9003002018649834406036) (lf 118760544133190) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 8255135803) (lf 972880883537641492) (lf 8255135803) (lf 8255135803))) (node (node (lf 83418980732527781374738436) (lf 85768349646872) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 66524279021593) (lf 76972794044428) (lf 66524279021593) (lf 66524279021593)) (node (lf 1135028616763703452) (lf 134154915668084) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 1827007) (lf 846770195413827626) (lf 1827007) (lf 1827007))) (node (node (lf 103914386137229) (lf 954848889352650780) (lf 103914386137229) (lf 103914386137229)) (node (lf 127007486173319) (lf 1099000915765919782) (lf 127007486173319) (lf 127007486173319)) (node (lf 7315742763) (lf 8707709954294892953608) (lf 7315742763) (lf 7315742763)) (node (lf 3359035) (lf 1098993765584617520) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1335443) (lf 3506559) (lf 990899676335702084) (lf 1335443)) (node (lf 12349415590) (lf 138550948364346) (lf 12349415590) (lf 12349415590)) (node (lf 102158438020456222074355730) (lf 122610043519032) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 136905641320661) (lf 972886380558991372) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 9887652997286160605188) (lf 10469212176) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 133603213598867) (lf 891817738707189768) (lf 133603213598867) (lf 133603213598867)) (node (lf 9076798002144061571222) (lf 1004418179181199434) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 68726792364093) (lf 9002920916466635718676) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 14429642899) (lf 138546786959384) (lf 14429642899) (lf 14429642899)) (node (lf 9224227824150620029082) (lf 1004406080929234964) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 876647) (lf 1099008066416705644) (lf 876647) (lf 876647)) (node (lf 3252619) (lf 97861903990832) (lf 3252619) (lf 3252619))) (node (node (lf 188431) (lf 1116985074618040360) (lf 188431) (lf 188431)) (node (lf 7047094281) (lf 122606955855914) (lf 7047094281) (lf 7047094281)) (node (lf 13429734148749317144620) (lf 1098953083654373384) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3342667) (lf 7231970451485188653106) (lf 3342667) (lf 3342667)))) (node (node (node (lf 13221601413) (lf 1597464) (lf 108858631127110) (lf 13221601413)) (node (lf 1053944578863022218) (lf 138553095848026) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 51132995624981) (lf 1098983325056270396) (lf 51132995624981) (lf 51132995624981)) (node (lf 7986667575) (lf 9002776801278559600660) (lf 7986667575) (lf 7986667575))) (node (node (lf 26939175837705) (lf 11677319184) (lf 26939175837705) (lf 26939175837705)) (node (lf 466965) (lf 74773770788872) (lf 466965) (lf 466965)) (node (lf 138003542139091) (lf 14496292944) (lf 138003542139091) (lf 138003542139091)) (node (lf 139104664527037) (lf 1062930883168501780) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 10537361547) (lf 1117005965339246616) (lf 10537361547) (lf 10537361547)) (node (lf 16912982202) (lf 122610043224084) (lf 16912982202) (lf 16912982202)) (node (lf 8929278100447367282850) (lf 747672311913824264) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3408153) (lf 882808885621522480) (lf 3408153) (lf 3408153))) (node (node (lf 1564815) (lf 11677319212) (lf 1564815) (lf 1564815)) (node (lf 8634058124478159274122) (lf 122609103093808) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175194347) (lf 747674507178983436) (lf 16175194347) (lf 16175194347)) (node (lf 3424599) (lf 7748515317645549535288) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1122313) (lf 117660831105068) (lf 1099008059235991632) (lf 1122313)) (node (lf 7315234829) (lf 1135020364117311566) (lf 7315234829) (lf 7315234829)) (node (lf 121510330785941) (lf 107759119622212) (lf 121510330785941) (lf 121510330785941)) (node (lf 136905775554777) (lf 7305712375291212873748) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 10403094675) (lf 981901273039798288) (lf 10403094675) (lf 10403094675)) (node (lf 135802102669463) (lf 882810539720867852) (lf 135802102669463) (lf 135802102669463)) (node (lf 68725718556701) (lf 122610043732050) (lf 68725718556701) (lf 68725718556701)) (node (lf 909407) (lf 1062940778773151782) (lf 909407) (lf 909407))) (node (node (lf 85835946946058649289785356) (lf 10469343260) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1663171) (lf 1004400584578973734) (lf 1663171) (lf 1663171)) (node (lf 1892455) (lf 990866690986606600) (lf 1892455) (lf 1892455)) (node (lf 3326245) (lf 1062957271447273520) (lf 3326245) (lf 3326245))) (node (node (lf 10846928735012546469894) (lf 116554675683372) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 129757137633420) (lf 860288695843356722) (lf 129757137633420) (lf 129757137633420)) (node (lf 62129454063665) (lf 882782497342357516) (lf 62129454063665) (lf 62129454063665)) (node (lf 3539297) (lf 118759604682808) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 1106053) (lf 3375481) (lf 1098981670956695612) (lf 1106053)) (node (lf 7046766631) (lf 138550143057966) (lf 7046766631) (lf 7046766631)) (node (lf 7584096337) (lf 122607492726834) (lf 7584096337) (lf 7584096337)) (node (lf 16846315731) (lf 846753701128798220) (lf 16846315731) (lf 16846315731))) (node (node (lf 11476787339) (lf 117660831187030) (lf 11476787339) (lf 11476787339)) (node (lf 26941189333009) (lf 1004393985495842824) (lf 26941189333009) (lf 26941189333009)) (node (lf 47834326425623) (lf 108864469794886) (lf 47834326425623) (lf 47834326425623)) (node (lf 16980598971) (lf 882786896194338836) (lf 16980598971) (lf 16980598971))) (node (node (lf 954848892909928580) (lf 11274616856) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 136351858475176) (lf 1098955282677751820) (lf 136351858475176) (lf 136351858475176)) (node (lf 778327) (lf 122610311299164) (lf 778327) (lf 778327)) (node (lf 8658067553) (lf 882798992432857130) (lf 8658067553) (lf 8658067553))) (node (node (lf 6936696433977169445004) (lf 981870487116922908) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1035941177349128326) (lf 882810541734133802) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15906726091) (lf 972885280778911752) (lf 15906726091) (lf 15906726091)) (node (lf 3547567) (lf 134154915053616) (lf 3547567) (lf 3547567)))) (node (node (node (lf 872488965) (lf 1335312) (lf 8117513256112264724548) (lf 872488965)) (node (lf 12349415560) (lf 131955220676686) (lf 12349415560) (lf 12349415560)) (node (lf 133605361361107) (lf 1098983324787834936) (lf 133605361361107) (lf 133605361361107)) (node (lf 136905641205973) (lf 990868890010124300) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 3154255887) (lf 85768349646864) (lf 3154255887) (lf 3154255887)) (node (lf 1089973376418857106) (lf 909801897895477256) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 136354006221012) (lf 990902975072010314) (lf 136354006221012) (lf 136354006221012)) (node (lf 114852675792886373586534460) (lf 1062930883168305172) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 963870385950048390) (lf 12482723864) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4094124077) (lf 891794096455729172) (lf 4094124077) (lf 4094124077)) (node (lf 1892581) (lf 6936606350433440595976) (lf 1892581) (lf 1892581)) (node (lf 3293449) (lf 1062947375842476080) (lf 3293449) (lf 3293449))) (node (node (lf 1319067) (lf 113260972589096) (lf 1319067) (lf 1319067)) (node (lf 1663051) (lf 1099000916034355242) (lf 1663051) (lf 1663051)) (node (lf 139104396091627) (lf 990866691792273416) (lf 139104396091627) (lf 139104396091627)) (node (lf 3490127) (lf 9002857882564526833714) (lf 3490127) (lf 3490127)))) (node (node (node (lf 2617319431) (lf 89620667432988) (lf 1062958370959196230) (lf 2617319431)) (node (lf 59926672416811) (lf 136355548954736) (lf 59926672416811) (lf 59926672416811)) (node (lf 64327672045637) (lf 1004411581708681284) (lf 64327672045637) (lf 64327672045637)) (node (lf 16712130743) (lf 882786895388868628) (lf 16712130743) (lf 16712130743))) (node (node (lf 44533509398537) (lf 14227767312) (lf 44533509398537) (lf 44533509398537)) (node (lf 958525) (lf 1098953083654496264) (lf 958525) (lf 958525)) (node (lf 9224371956933029609626) (lf 122610311200848) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 9445872513900345131196) (lf 91264834207782) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 14698111123) (lf 1080980466318344216) (lf 14698111123) (lf 14698111123)) (node (lf 516155) (lf 105013293416468) (lf 516155) (lf 516155)) (node (lf 7047258181) (lf 7305676339897124077576) (lf 7047258181) (lf 7047258181)) (node (lf 3522845) (lf 945859281344233520) (lf 3522845) (lf 3522845))) (node (node (lf 2214830097) (lf 13825065004) (lf 2214830097) (lf 2214830097)) (node (lf 15906611403) (lf 122609640030256) (lf 15906611403) (lf 15906611403)) (node (lf 16040943823) (lf 6936741460621285212172) (lf 16040943823) (lf 16040943823)) (node (lf 3195229) (lf 891813886658396216) (lf 3195229) (lf 3195229)))) (node (node (node (lf 79790579942186610048679940) (lf 13087653934) (lf 1098993765584797778) (lf 79790579942186610048679940)) (node (lf 61026049810471) (lf 8855419056655101018196) (lf 61026049810471) (lf 61026049810471)) (node (lf 121510599237829) (lf 1062972120760156228) (lf 121510599237829) (lf 121510599237829)) (node (lf 141303956283577) (lf 9002812830075578630164) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 14161207443) (lf 1080981565829988368) (lf 14161207443) (lf 14161207443)) (node (lf 9076653869361651925158) (lf 1004411577950584844) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12839492372788973043740) (lf 115455701016658) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 2105583) (lf 882798990016774186) (lf 2105583) (lf 2105583))) (node (node (lf 85837127663780156267462668) (lf 100066027552796) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 15369674949) (lf 1004406082137194534) (lf 15369674949) (lf 15369674949)) (node (lf 16040911015) (lf 9002812823478508863496) (lf 16040911015) (lf 16040911015)) (node (lf 3162411) (lf 108858631045168) (lf 3162411) (lf 3162411))) (node (node (lf 96218610196615) (lf 1080981565829988396) (lf 96218610196615) (lf 96218610196615)) (node (lf 100949364644900102929432590) (lf 882810542271004722) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 140753663541484) (lf 990868890009862156) (lf 140753663541484) (lf 140753663541484)) (node (lf 3211625) (lf 9003002001051137835064) (lf 3211625) (lf 3211625))))) (node (node (node (node (lf 1597573) (lf 3506553) (lf 1098997068951617596) (lf 1597573)) (node (lf 3288670217) (lf 131953610063926) (lf 3288670217) (lf 3288670217)) (node (lf 12396716473473078771728) (lf 1004406083345154104) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 2007157) (lf 846753702739410956) (lf 2007157) (lf 2007157))) (node (node (lf 13624500363) (lf 138549404860512) (lf 13624500363) (lf 13624500363)) (node (lf 62125695672361) (lf 801715506838388744) (lf 62125695672361) (lf 62125695672361)) (node (lf 119311441748167) (lf 1062958370959122502) (lf 119311441748167) (lf 119311441748167)) (node (lf 16846250171) (lf 882786897804951572) (lf 16846250171) (lf 16846250171))) (node (node (lf 116558702747780) (lf 981877083783626776) (lf 116558702747780) (lf 116558702747780)) (node (lf 103916399648939) (lf 1004396185324437524) (lf 103916399648939) (lf 103916399648939)) (node (lf 1827023) (lf 1098999263142862940) (lf 1827023) (lf 1827023)) (node (lf 17249050873) (lf 93465468338218) (lf 17249050873) (lf 17249050873))) (node (node (lf 8117414155484147122316) (lf 1134992876326617116) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 7047012421) (lf 1004413778987139114) (lf 7047012421) (lf 7047012421)) (node (lf 16846250187) (lf 9002893888271801679880) (lf 16846250187) (lf 16846250187)) (node (lf 3293509) (lf 129749620686896) (lf 3293509) (lf 3293509)))) (node (node (node (lf 4630618117) (lf 10939531280) (lf 118760409989188) (lf 4630618117)) (node (lf 10994736874783114616842) (lf 14227865684) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 8929206034056162730178) (lf 1004413780195098684) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 1135043461982863572) (lf 990910674673303564) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 11745222795) (lf 927833887449874448) (lf 11745222795) (lf 11745222795)) (node (lf 3825623061) (lf 122604673957896) (lf 3825623061) (lf 3825623061)) (node (lf 16644776150) (lf 1062960569982378058) (lf 16644776150) (lf 16644776150)) (node (lf 139105067180253) (lf 945837292588253204) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 10330428896601853558792) (lf 14630469656) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 68723570860077) (lf 105013293219860) (lf 68723570860077) (lf 68723570860077)) (node (lf 1876131) (lf 630578721601978376) (lf 1876131) (lf 1876131)) (node (lf 3326221) (lf 909828284765110320) (lf 3326221) (lf 3326221))) (node (node (lf 1826977) (lf 11275075624) (lf 1826977) (lf 1826977)) (node (lf 12175328519691862294538) (lf 122607894986800) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16175177957) (lf 6272559594774731063308) (lf 16175177957) (lf 16175177957)) (node (lf 3293521) (lf 1098976173398556722) (lf 3293521) (lf 3293521)))) (node (node (node (lf 10134560903) (lf 100066497314860) (lf 990907372917112912) (lf 10134560903)) (node (lf 59926403964941) (lf 8855392031758801862734) (lf 59926403964941) (lf 59926403964941)) (node (lf 12544308438262509879316) (lf 107758515519556) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16577781943) (lf 118757188304916) (lf 16577781943) (lf 16577781943))) (node (node (lf 82209907429036952849072136) (lf 16107044880) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 65424633258023) (lf 860278797688422412) (lf 65424633258023) (lf 65424633258023)) (node (lf 68725987057755) (lf 129755190755408) (lf 68725987057755) (lf 68725987057755)) (node (lf 9445872510601273245884) (lf 828753597881057318) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 1286173) (lf 119853210615832) (lf 1286173) (lf 1286173)) (node (lf 1564855) (lf 1062930883168428052) (lf 1564855) (lf 1564855)) (node (lf 893029) (lf 801715503818473480) (lf 893029) (lf 893029)) (node (lf 3473695) (lf 1062952873400696880) (lf 3473695) (lf 3473695))) (node (node (lf 6509830161) (lf 786476) (lf 6509830161) (lf 6509830161)) (node (lf 14832672909) (lf 120959097602096) (lf 14832672909) (lf 14832672909)) (node (lf 16040714415) (lf 972870987395973132) (lf 16040714415) (lf 16040714415)) (node (lf 3342685) (lf 9002920936257845018680) (lf 3342685) (lf 3342685)))) (node (node (node (lf 92368171745412) (lf 102265520914490) (lf 92368171745412) (lf 92368171745412)) (node (lf 96218744414351) (lf 981902372954128470) (lf 96218744414351) (lf 96218744414351)) (node (lf 119311307415701) (lf 909835989198389318) (lf 119311307415701) (lf 119311307415701)) (node (lf 1153058410315284664) (lf 828743700665794580) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 7748434236364146507923) (lf 131948912312336) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1515577) (lf 76972189941772) (lf 1515577) (lf 1515577)) (node (lf 121510733455517) (lf 1098993765584724050) (lf 121510733455517) (lf 121510733455517)) (node (lf 2056431) (lf 93465468076074) (lf 2056431) (lf 2056431))) (node (node (lf 121506572230805) (lf 10469769244) (lf 121506572230805) (lf 121506572230805)) (node (lf 1630279) (lf 1004413778718703654) (lf 1630279) (lf 1630279)) (node (lf 1108016365720617126) (lf 8117396129536604045320) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3326251) (lf 118760812396592) (lf 3326251) (lf 3326251))) (node (node (lf 127004935774343) (lf 131948912312364) (lf 127004935774343) (lf 127004935774343)) (node (lf 131405532684431) (lf 1004411580500721714) (lf 131405532684431) (lf 131405532684431)) (node (lf 17181843694) (lf 8707664920497642422284) (lf 17181843694) (lf 17181843694)) (node (lf 3309933) (lf 972885284268572732) (lf 3309933) (lf 3309933))))) (node (node (node (node (lf 1597575) (lf 3416479) (lf 891820485338775620) (lf 1597575)) (node (lf 7046766601) (lf 116560715481146) (lf 7046766601) (lf 7046766601)) (node (lf 102158438020456222141603906) (lf 1004413779926663224) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 8121131093) (lf 972885281047347212) (lf 8121131093) (lf 8121131093))) (node (node (lf 9887580933094851559428) (lf 2952986640) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 3959873587) (lf 1004406080123928584) (lf 3959873587) (lf 3959873587)) (node (lf 135804250415255) (lf 111063492853834) (lf 135804250415255) (lf 135804250415255)) (node (lf 70926889492573) (lf 891794097059708948) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 3691175955) (lf 360472) (lf 3691175955) (lf 3691175955)) (node (lf 138001394393259) (lf 1004400583371014164) (lf 138001394393259) (lf 138001394393259)) (node (lf 106390194929471084095471648) (lf 134153237332072) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3162371) (lf 1062942977796407338) (lf 3162371) (lf 3162371))) (node (node (lf 270351) (lf 11274649640) (lf 270351) (lf 270351)) (node (lf 7047012361) (lf 118758665084970) (lf 7047012361) (lf 7047012361)) (node (lf 1941613) (lf 8707754990291166740488) (lf 1941613) (lf 1941613)) (node (lf 3490121) (lf 828760193340211250) (lf 3490121) (lf 3490121)))) (node (node (node (lf 9463472261) (lf 10939105304) (lf 9003002007648207601732) (lf 9463472261)) (node (lf 129204361715851) (lf 14362083414) (lf 129204361715851) (lf 129204361715851)) (node (lf 8929206034056095482002) (lf 118760075132988) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 2023543) (lf 9003074034455920082956) (lf 2023543) (lf 2023543))) (node (node (lf 13892968591) (lf 113254932512784) (lf 13892968591) (lf 13892968591)) (node (lf 958515) (lf 122610043125768) (lf 958515) (lf 958515)) (node (lf 51133398278171) (lf 115461539381328) (lf 51133398278171) (lf 51133398278171)) (node (lf 141304224719037) (lf 1062968269248233492) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 3959660571) (lf 16912449560) (lf 3959660571) (lf 3959660571)) (node (lf 8389107741) (lf 945837291984273428) (lf 8389107741) (lf 8389107741)) (node (lf 1892515) (lf 6936642379230459625480) (lf 1892515) (lf 1892515)) (node (lf 3522833) (lf 990893079265738800) (lf 3522833) (lf 3522833))) (node (node (lf 1826971) (lf 927833888658145320) (lf 1826971) (lf 1826971)) (node (lf 13893197963) (lf 122608700391472) (lf 13893197963) (lf 13893197963)) (node (lf 1957999) (lf 972858892767887372) (lf 1957999) (lf 1957999)) (node (lf 3293523) (lf 972880885953560632) (lf 3293523) (lf 3293523)))) (node (node (node (lf 13355835527) (lf 1597484) (lf 129756868477008) (lf 13355835527)) (node (lf 33538393350157) (lf 9150566958536455831630) (lf 33538393350157) (lf 33538393350157)) (node (lf 134704738771155) (lf 118760409915460) (lf 134704738771155) (lf 134704738771155)) (node (lf 13872528070710259515448) (lf 1098959680723877908) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 5570207763) (lf 981897974504865808) (lf 5570207763) (lf 5570207763)) (node (lf 101717107957911) (lf 105012756086796) (lf 101717107957911) (lf 101717107957911)) (node (lf 68725718605853) (lf 134153237332048) (lf 68725718605853) (lf 68725718605853)) (node (lf 1007727) (lf 882796793409601574) (lf 1007727) (lf 1007727))) (node (node (lf 33537050976269) (lf 1117024657037197336) (lf 33537050976269) (lf 33537050976269)) (node (lf 614467) (lf 1099000914557960212) (lf 614467) (lf 614467)) (node (lf 16443613413) (lf 891787497708060680) (lf 16443613413) (lf 16443613413)) (node (lf 3195173) (lf 945863679390810160) (lf 3195173) (lf 3195173))) (node (node (lf 1466531) (lf 981897974504865836) (lf 1466531) (lf 1466531)) (node (lf 120959836651660) (lf 129749620613168) (lf 120959836651660) (lf 120959836651660)) (node (lf 62129722695729) (lf 9002776796880513089548) (lf 62129722695729) (lf 62129722695729)) (node (lf 3440993) (lf 1062950674377605176) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1812045835) (lf 16107724912) (lf 1812045835) (lf 1812045835)) (node (lf 855780147877691534) (lf 1135026961187078234) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 134705007206549) (lf 108858027147334) (lf 134705007206549) (lf 134705007206549)) (node (lf 1153058410180837560) (lf 9002839851673342902292) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 46731190542357) (lf 783712100156669976) (lf 46731190542357) (lf 46731190542357)) (node (lf 66524279136281) (lf 118756651819020) (lf 66524279136281) (lf 66524279136281)) (node (lf 16980353237) (lf 14967046248) (lf 16980353237) (lf 16980353237)) (node (lf 2023647) (lf 828755796904312874) (lf 2023647) (lf 2023647))) (node (node (lf 103914654638229) (lf 7822347314543632957468) (lf 103914654638229) (lf 103914654638229)) (node (lf 56630687948871) (lf 1004423674323501094) (lf 56630687948871) (lf 56630687948871)) (node (lf 1925227) (lf 7305757404690416893960) (lf 1925227) (lf 1925227)) (node (lf 3506479) (lf 6979977264) (lf 3506479) (lf 3506479))) (node (node (lf 8486322024707362447522) (lf 102266258800686) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1071978770998018190) (lf 945860937054306354) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 7852679219) (lf 828739302619283468) (lf 7852679219) (lf 7852679219)) (node (lf 3441009) (lf 972886383780216892) (lf 3441009) (lf 3441009)))))) (node (node (node (node (node (lf 155655) (lf 3277173) (lf 990895278289190972) (lf 155655)) (node (lf 3288670247) (lf 11677728814) (lf 3288670247) (lf 3288670247)) (node (lf 62128917192783) (lf 1004423675128807474) (lf 62128917192783) (lf 62128917192783)) (node (lf 16443662515) (lf 7231970430594467725324) (lf 16443662515) (lf 16443662515))) (node (node (lf 10403029131) (lf 116559172075604) (lf 10403029131) (lf 10403029131)) (node (lf 26941189365801) (lf 860268901815189512) (lf 26941189365801) (lf 26941189365801)) (node (lf 9003002017000365523092) (lf 122610043633734) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16980599027) (lf 846758100785922068) (lf 16980599027) (lf 16980599027))) (node (node (lf 117108525670547) (lf 1080949679992307736) (lf 117108525670547) (lf 117108525670547)) (node (lf 136901614297257) (lf 122604942589964) (lf 136901614297257) (lf 136901614297257)) (node (lf 1826911) (lf 134154915053663) (lf 1826911) (lf 1826911)) (node (lf 9445859000902036996286) (lf 8707709972986590625834) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 121506572181645) (lf 8855392004271011168284) (lf 121506572181645) (lf 121506572181645)) (node (lf 127008023044231) (lf 105014769352746) (lf 127008023044231) (lf 127008023044231)) (node (lf 7181262891) (lf 7305793433487435923464) (lf 7181262891) (lf 7181262891)) (node (lf 3391803) (lf 120960775323696) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1597587) (lf 3539327) (lf 107759119499332) (lf 1597587)) (node (lf 11342758024) (lf 963872581281824826) (lf 11342758024) (lf 11342758024)) (node (lf 120410953392339) (lf 105015709335608) (lf 120410953392339) (lf 120410953392339)) (node (lf 139104664576213) (lf 891789699013197836) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10537246859) (lf 927827290380009488) (lf 10537246859) (lf 10537246859)) (node (lf 837769598262853778) (lf 891787499385962504) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 9076798002144061472918) (lf 118760813355082) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 114852675792889672658419772) (lf 945837291111841812) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 12282159239) (lf 11677319192) (lf 12282159239) (lf 12282159239)) (node (lf 9224227824150619963546) (lf 882810540257738772) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 942187) (lf 6272523563778688778248) (lf 942187) (lf 942187)) (node (lf 3260675) (lf 118759201587248) (lf 3260675) (lf 3260675))) (node (node (lf 778263) (lf 95668786282536) (lf 778263) (lf 778263)) (node (lf 1477224662940811272) (lf 1062954526829281322) (lf 1477224662940811272) (lf 1477224662940811272)) (node (lf 13429788193594314407980) (lf 8117513223126915891208) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3359055) (lf 846774591849726002) (lf 3359055) (lf 3359055)))) (node (node (node (lf 13221666949) (lf 10939531288) (lf 1098987168514834502) (lf 13221666949)) (node (lf 8633913991695749628042) (lf 16107044960) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 64327135158341) (lf 1099000917242314812) (lf 64327135158341) (lf 64327135158341)) (node (lf 16712130803) (lf 801722100888240148) (lf 16712130803) (lf 16712130803))) (node (node (lf 44531361882121) (lf 12214255632) (lf 44531361882121) (lf 44531361882121)) (node (lf 958521) (lf 122604674154504) (lf 958521) (lf 958521)) (node (lf 9224371956933029675210) (lf 14967046224) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 139104664395965) (lf 1098959680724336660) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 12550643867) (lf 1135020364117164056) (lf 12550643867) (lf 12550643867)) (node (lf 138551150198940) (lf 990896931314827284) (lf 138551150198940) (lf 138551150198940)) (node (lf 1876069) (lf 765686706665242632) (lf 1876069) (lf 1876069)) (node (lf 3424537) (lf 891816085010481200) (lf 3424537) (lf 3424537))) (node (node (lf 1826959) (lf 95663954444332) (lf 1826959) (lf 1826959)) (node (lf 14832722117) (lf 12818448432) (lf 14832722117) (lf 14832722117)) (node (lf 16175194343) (lf 747674510937079820) (lf 16175194343) (lf 16175194343)) (node (lf 3359067) (lf 972885284000137272) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1677860873) (lf 138549404860460) (lf 1062968273408983122) (lf 1677860873)) (node (lf 59927477723149) (lf 9298239990318203011150) (lf 59927477723149) (lf 59927477723149)) (node (lf 134704470319301) (lf 122608700686404) (lf 134704470319301) (lf 134704470319301)) (node (lf 136905775554745) (lf 801722102901522452) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 12013707411) (lf 116554675683344) (lf 12013707411) (lf 12013707411)) (node (lf 100617327796375) (lf 882782499154460684) (lf 100617327796375) (lf 100617327796375)) (node (lf 12839492374438441861204) (lf 990907379560972370) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 115457138689183988937637950) (lf 801734195516145706) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 85837127537679366701088780) (lf 954848888547016732) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1728707) (lf 860288695038050342) (lf 1728707) (lf 1728707)) (node (lf 7047274567) (lf 74773770403848) (lf 7047274567) (lf 7047274567)) (node (lf 3162407) (lf 1098986069003108400) (lf 3162407) (lf 3162407))) (node (node (lf 10847144907794660253702) (lf 1080980466318344236) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 1695823) (lf 1004403883919212594) (lf 1695823) (lf 1695823)) (node (lf 111225898279995991999184976) (lf 891789696731316236) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (node (lf 3162467) (lf 1062968271664152632) (lf 3162467) (lf 3162467))))) (node (node (node (node (lf 1138821) (lf 3424633) (lf 990910677894529084) (lf 1138821)) (node (lf 57727649128487) (lf 963865984212058158) (lf 57727649128487) (lf 57727649128487)) (node (lf 6510223377) (lf 1062954527366152242) (lf 6510223377) (lf 6510223377)) (node (lf 16846315699) (lf 7748479264659274694668) (lf 16846315699) (lf 16846315699))) (node (node (lf 13624270987) (lf 119857706958938) (lf 13624270987) (lf 13624270987)) (node (lf 62125695688745) (lf 860280996443275272) (lf 62125695688745) (lf 62125695688745)) (node (lf 12617996332616565440534) (lf 108858631249990) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 16846315739) (lf 7748515297854340235284) (lf 16846315739) (lf 16846315739))) (node (node (lf 116558702747794) (lf 927833887449874456) (lf 116558702747794) (lf 116558702747794)) (node (lf 16644513960) (lf 1099000914021089292) (lf 16644513960) (lf 16644513960)) (node (lf 778319) (lf 1062970465587028060) (lf 778319) (lf 778319)) (node (lf 8658034801) (lf 8707746001783609655338) (lf 8658034801) (lf 8658034801))) (node (node (lf 8117288054694580748428) (lf 8855419025868775440412) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1035945575395639430) (lf 882798991828877354) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15906726059) (lf 8117450172732132589576) (lf 15906726059) (lf 15906726059)) (node (lf 3178821) (lf 120953259130928) (lf 3178821) (lf 3178821)))) (node (node (node (lf 73733) (lf 1597456) (lf 945863680867319876) (lf 73733)) (node (lf 1400875) (lf 136353267253326) (lf 1400875) (lf 1400875)) (node (lf 120410819158163) (lf 1099000916973879352) (lf 120410819158163) (lf 120410819158163)) (node (lf 139104664461525) (lf 76972793921548) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 5301739535) (lf 1134992876326060048) (lf 5301739535) (lf 5301739535)) (node (lf 8929061901273685835922) (lf 1004413776705437704) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 14564376788) (lf 1004423676739420234) (lf 14564376788) (lf 14564376788)) (node (lf 139105067245805) (lf 1098959680724140052) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 31337759285257) (lf 13825064984) (lf 31337759285257) (lf 31337759285257)) (node (lf 4094124061) (lf 1004411578487455764) (lf 4094124061) (lf 4094124061)) (node (lf 1925349) (lf 7231754255613330292744) (lf 1925349) (lf 1925349)) (node (lf 3178765) (lf 1098976173398310960) (lf 3178765) (lf 3178765))) (node (node (lf 1319063) (lf 116559507521576) (lf 1319063) (lf 1319063)) (node (lf 12175328519692063694914) (lf 105015306240048) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16175177963) (lf 9003001974662858768392) (lf 16175177963) (lf 16175177963)) (node (lf 3539279) (lf 9002893911361545863218) (lf 3539279) (lf 3539279)))) (node (node (node (lf 4764803079) (lf 11275624488) (lf 1098987168515031110) (lf 4764803079)) (node (lf 4094009387) (lf 138554572243056) (lf 4094009387) (lf 4094009387)) (node (lf 51132995510293) (lf 909834883244310596) (lf 51132995510293) (lf 51132995510293)) (node (lf 16577880279) (lf 891794094777827348) (lf 16577880279) (lf 16577880279))) (node (node (lf 82208726765350394861289480) (lf 14362001424) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 7852236821) (lf 1099000913752653832) (lf 7852236821) (lf 7852236821)) (node (lf 9224371956382669815962) (lf 12818645072) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 9445872513900345000124) (lf 118758396264486) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 12550627467) (lf 1117009263874179096) (lf 12550627467) (lf 12550627467)) (node (lf 516151) (lf 81370840555540) (lf 516151) (lf 516151)) (node (lf 860261) (lf 765686708812726280) (lf 860261) (lf 860261)) (node (lf 3359007) (lf 118759872757808) (lf 3359007) (lf 3359007))) (node (node (lf 6509830173) (lf 14227767340) (lf 6509830173) (lf 6509830173)) (node (lf 14832722061) (lf 14497079344) (lf 14832722061) (lf 14832722061)) (node (lf 16040943791) (lf 7231889365801174908940) (lf 16040943791) (lf 16040943791)) (node (lf 3244381) (lf 972886383511781432) (lf 3244381) (lf 3244381)))) (node (node (node (lf 92368171745412) (lf 12215148598) (lf 1098999269853921372) (lf 92368171745412)) (node (lf 91276186993368266130636814) (lf 9298140914424935563348) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 134705007239381) (lf 1098986074036666436) (lf 134705007239381) (lf 134705007239381)) (node (lf 136905641107641) (lf 6936804515414115024916) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 12013756563) (lf 119853210615824) (lf 12013756563) (lf 12013756563)) (node (lf 9076653869361651925142) (lf 909832137485139980) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12839492374438441811996) (lf 122609640210514) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 2105567) (lf 891806189405732906) (lf 2105567) (lf 2105567))) (node (node (lf 85837127663781805736230924) (lf 102265050841116) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 14295801989) (lf 1004410480183771174) (lf 14295801989) (lf 14295801989)) (node (lf 16577781959) (lf 7231952413996934955016) (lf 16577781959) (lf 16577781959)) (node (lf 3195179) (lf 1062958370958917680) (lf 3195179) (lf 3195179))) (node (node (lf 127005338443943) (lf 119853210615852) (lf 127005338443943) (lf 127005338443943)) (node (lf 131405532717255) (lf 882803389875388466) (lf 131405532717255) (lf 131405532717255)) (node (lf 140753663541484) (lf 76972793659404) (lf 140753663541484) (lf 140753663541484)) (node (lf 3178861) (lf 1062950674377801784) (lf 3178861) (lf 3178861))))) (node (node (node (node (lf 1138823) (lf 3187075) (lf 1062952873401057340) (lf 1138823)) (node (lf 7046832169) (lf 136351656640566) (lf 7046832169) (lf 7046832169)) (node (lf 1728595) (lf 882810542673657912) (lf 1728595) (lf 1728595)) (node (lf 66528306159701) (lf 8707709956493916209164) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 7453250302387237781643) (lf 1117024662070427760) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 62125695672337) (lf 1004400582565707784) (lf 62125695672337) (lf 62125695672337)) (node (lf 119311441748119) (lf 1062972120894373958) (lf 119311441748119) (lf 119311441748119)) (node (lf 16846119099) (lf 9002893894868871446548) (lf 16846119099) (lf 16846119099))) (node (node (lf 1677910023) (lf 92365419511832) (lf 1677910023) (lf 1677910023)) (node (lf 103916399648923) (lf 105013292957716) (lf 103916399648923) (lf 103916399648923)) (node (lf 70925010313297) (lf 1099000919389798492) (lf 70925010313297) (lf 70925010313297)) (node (lf 17249050865) (lf 1062942977796210730) (lf 17249050865) (lf 17249050865))) (node (node (lf 8117414157133615890572) (lf 9298239962830412316700) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 4765294601) (lf 105014769614890) (lf 4765294601) (lf 4765294601)) (node (lf 16846250155) (lf 891787498379329544) (lf 16846250155) (lf 16846250155)) (node (lf 3342661) (lf 134148204068912) (lf 3342661) (lf 3342661)))) (node (node (node (lf 172037) (lf 131952334995472) (lf 1062968272469459012) (lf 172037)) (node (lf 10994736881380184383498) (lf 131955623329876) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 8043744303020015894674) (lf 103360469008444) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1117027414004498644) (lf 118756651892748) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 13892706443) (lf 92365419511824) (lf 13892706443) (lf 13892706443)) (node (lf 499763) (lf 945830694914506760) (lf 499763) (lf 499763)) (node (lf 16644776148) (lf 1062972121162809418) (lf 16644776148) (lf 16644776148)) (node (lf 139105067180221) (lf 9002956945263654748180) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 10330428900450345598984) (lf 786456) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 68723570860061) (lf 81370236452884) (lf 68723570860061) (lf 68723570860061)) (node (lf 1925351) (lf 8707493781512778776584) (lf 1925351) (lf 1925351)) (node (lf 3440913) (lf 101160438923312) (lf 3440913) (lf 3440913))) (node (node (lf 1269911) (lf 131952670539816) (lf 1269911) (lf 1269911)) (node (lf 99740291233317385788735498) (lf 122608163455024) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16980517101) (lf 666609713886167052) (lf 16980517101) (lf 16980517101)) (node (lf 3162451) (lf 1098997068280528946) (lf 3162451) (lf 3162451)))) (node (node (node (lf 11208302727) (lf 107214597963820) (lf 1098993765584617552) (lf 11208302727)) (node (lf 4094042157) (lf 9298113889528636407886) (lf 4094042157) (lf 4094042157)) (node (lf 12544308438262509764628) (lf 122608700489796) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 16577650871) (lf 990873288056373268) (lf 16577650871) (lf 16577650871))) (node (node (lf 1204243) (lf 16643981328) (lf 1204243) (lf 1204243)) (node (lf 93696104730989123407855638) (lf 1004393985764278284) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53332555816989) (lf 129749620613200) (lf 53332555816989) (lf 53332555816989)) (node (lf 1056887) (lf 846767994779959334) (lf 1056887) (lf 1056887))) (node (node (lf 15944730714125) (lf 1117012562409111576) (lf 15944730714125) (lf 15944730714125)) (node (lf 1564847) (lf 1062972117538930708) (lf 1564847) (lf 1564847)) (node (lf 7852564549) (lf 828737101985349640) (lf 7852564549) (lf 7852564549)) (node (lf 3490079) (lf 1098981670956531760) (lf 3490079) (lf 3490079))) (node (node (lf 1319068) (lf 16107044908) (lf 1319068) (lf 1319068)) (node (lf 15906414733) (lf 122610311200816) (lf 15906414733) (lf 15906414733)) (node (lf 8855513644349823500462) (lf 8117333081340843999244) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3318163) (lf 118759604486200) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11275411590) (lf 14631067738) (lf 11275411590) (lf 11275411590)) (node (lf 131403384971431) (lf 1135024762163822678) (lf 131403384971431) (lf 131403384971431)) (node (lf 134704738771093) (lf 909835982755938374) (lf 134704738771093) (lf 134704738771093)) (node (lf 9445854497302812229816) (lf 7748461254658811691028) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1220629) (lf 138546787385360) (lf 1220629) (lf 1220629)) (node (lf 3825655849) (lf 122604942393356) (lf 3825655849) (lf 3825655849)) (node (lf 16980353243) (lf 120960775348316) (lf 16980353243) (lf 16980353243)) (node (lf 2056415) (lf 1062942977795948586) (lf 2056415) (lf 2056415))) (node (node (lf 103914386186381) (lf 131951865233436) (lf 103914386186381) (lf 103914386186381)) (node (lf 5839118407) (lf 91265841102886) (lf 5839118407) (lf 5839118407)) (node (lf 8121098345) (lf 828737105206640648) (lf 8121098345) (lf 8121098345)) (node (lf 3359023) (lf 115454224498736) (lf 3359023) (lf 3359023))) (node (node (lf 100617059360903) (lf 1117024657037197356) (lf 100617059360903) (lf 100617059360903)) (node (lf 1071978770998051014) (lf 1004413779524010034) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 17181843692) (lf 6936804511016068513804) (lf 17181843692) (lf 17181843692)) (node (lf 3342701) (lf 882808888037507132) (lf 3342701) (lf 3342701))))) (node (node (node (node (lf 1204363) (lf 3539325) (lf 8707755023276515573828) (lf 1204363)) (node (lf 57727649128457) (lf 119859250413626) (lf 57727649128457) (lf 57727649128457)) (node (lf 102157552558725185994768402) (lf 101161445752888) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 8389566549) (lf 882782499758440460) (lf 8389566549) (lf 8389566549))) (node (node (lf 9887652990688889487364) (lf 196624) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 102816619585683) (lf 882810539452432392) (lf 102816619585683) (lf 102816619585683)) (node (lf 135804116164807) (lf 111057050402890) (lf 135804116164807) (lf 135804116164807)) (node (lf 68727329366109) (lf 9002902902068126203924) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 3691175943) (lf 116553870049304) (lf 3691175943) (lf 3691175943)) (node (lf 138001260109995) (lf 860288693830090772) (lf 138001260109995) (lf 138001260109995)) (node (lf 12987084341976450596896) (lf 134148204068959) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3187075) (lf 828760191729549360) (lf 3187075) (lf 3187075))) (node (node (lf 778273) (lf 981877083783659560) (lf 778273) (lf 778273)) (node (lf 7047094341) (lf 990885382885965866) (lf 7047094341) (lf 7047094341)) (node (lf 68727060930605) (lf 118756383260680) (lf 68727060930605) (lf 68727060930605)) (node (lf 3162443) (lf 972878686527619122) (lf 3162443) (lf 3162443)))) (node (node (node (lf 10000343173) (lf 13086588952) (lf 1062957271447568452) (lf 10000343173)) (node (lf 837765199679471754) (lf 131955757547606) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1744981) (lf 122610043551804) (lf 1744981) (lf 1744981)) (node (lf 8121147479) (lf 8707610881700160389140) (lf 8121147479) (lf 8121147479))) (node (node (lf 927837190347636870) (lf 116553870049296) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 7852154901) (lf 990866691188293640) (lf 7852154901) (lf 7852154901)) (node (lf 51133398212635) (lf 115455096930384) (lf 51133398212635) (lf 51133398212635)) (node (lf 141304224653533) (lf 1098997066267262996) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 6107144219) (lf 963883575726948376) (lf 6107144219) (lf 6107144219)) (node (lf 68723570745373) (lf 1004418175557320724) (lf 68723570745373) (lf 68723570745373)) (node (lf 1990891) (lf 9002677715489687502856) (lf 1990891) (lf 1990891)) (node (lf 3293461) (lf 101162049536048) (lf 3293461) (lf 3293461))) (node (node (lf 1237135) (lf 8855364989270316662824) (lf 1237135) (lf 1237135)) (node (lf 15772377291) (lf 108864469516336) (lf 15772377291) (lf 15772377291)) (node (lf 7584211023) (lf 666609717644263436) (lf 7584211023) (lf 7584211023)) (node (lf 3342675) (lf 9002857885863061717048) (lf 3342675) (lf 3342675)))) (node (node (node (lf 11208417415) (lf 113260637044780) (lf 134154915053648) (lf 11208417415)) (node (lf 59926672416781) (lf 9298140911126400680014) (lf 59926672416781) (lf 59926672416781)) (node (lf 119311307530389) (lf 122610043617348) (lf 119311307530389) (lf 119311307530389)) (node (lf 13872496543863466164280) (lf 6789203541226405904404) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 5570256915) (lf 113256140750864) (lf 5570256915) (lf 5570256915)) (node (lf 135802102669491) (lf 860285394758287372) (lf 135802102669491) (lf 135802102669491)) (node (lf 68725987057749) (lf 134148203995216) (lf 68725987057749) (lf 68725987057749)) (node (lf 1007711) (lf 91266445082662) (lf 1007711) (lf 1007711))) (node (node (lf 51129237020685) (lf 756690502258327580) (lf 51129237020685) (lf 51129237020685)) (node (lf 680003) (lf 860280998456541222) (lf 680003) (lf 680003)) (node (lf 15906676933) (lf 74772159791112) (lf 15906676933) (lf 15906676933)) (node (lf 3227941) (lf 118760409694256) (lf 3227941) (lf 3227941))) (node (node (lf 368681) (lf 113256140750892) (lf 368681) (lf 368681)) (node (lf 129755929673868) (lf 129757338239024) (lf 129755929673868) (lf 129755929673868)) (node (lf 70926084186161) (lf 801717702841729036) (lf 70926084186161) (lf 70926084186161)) (node (lf 3473761) (lf 1098979471933440056) (lf 3473761) (lf 3473761)))) (node (node (node (lf 2885787659) (lf 16912769148) (lf 2885787659) (lf 2885787659)) (node (lf 1071961176664260774) (lf 9298239996915272777818) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 134704470204565) (lf 122608834707526) (lf 134704470204565) (lf 134704470204565)) (node (lf 2056315) (lf 7231970434992514236436) (lf 2056315) (lf 2056315))) (node (node (lf 1677893637) (lf 10469212184) (lf 1677893637) (lf 1677893637)) (node (lf 3825541145) (lf 122610043158540) (lf 3825541145) (lf 3825541145)) (node (lf 14832803997) (lf 129756869156972) (lf 14832803997) (lf 14832803997)) (node (lf 2023615) (lf 7231970447087142141994) (lf 2023615) (lf 2023615))) (node (node (lf 121506840682645) (lf 8043708243428550230044) (lf 121506840682645) (lf 121506840682645)) (node (lf 47834057990151) (lf 105014501376038) (lf 47834057990151) (lf 47834057990151)) (node (lf 7449976939) (lf 846751502105542664) (lf 7449976939) (lf 7449976939)) (node (lf 3359031) (lf 129749620490288) (lf 3359031) (lf 3359031))) (node (node (lf 8486285992611741450374) (lf 113261375242286) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8781650092016033906830) (lf 118760075051058) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7718199347) (lf 972878683977482252) (lf 7718199347) (lf 7718199347)) (node (lf 3457393) (lf 891816087292264508) (lf 3457393) (lf 3457393)))))) (node (node (node (node (node (lf 155659) (lf 3309941) (lf 103361072988220) (lf 155659)) (node (lf 3825541159) (lf 131953073193006) (lf 3825541159) (lf 3825541159)) (node (lf 53331750412305) (lf 105015306682418) (lf 53331750412305) (lf 53331750412305)) (node (lf 16577880275) (lf 7305757406889440149516) (lf 16577880275) (lf 16577880275))) (node (node (lf 11476770955) (lf 116561319559252) (lf 11476770955) (lf 11476770955)) (node (lf 26941189365777) (lf 666607518017028104) (lf 26941189365777) (lf 26941189365777)) (node (lf 9003002018649834291348) (lf 990900776048754758) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16980599019) (lf 9002857866071852417044) (lf 16980599019) (lf 16980599019))) (node (node (lf 117108525670533) (lf 92361929850904) (lf 117108525670533) (lf 117108525670533)) (node (lf 12416630952) (lf 1062926485121916940) (lf 12416630952) (lf 12416630952)) (node (lf 794719) (lf 134155385634932) (lf 794719) (lf 794719)) (node (lf 8658067577) (lf 7305793452179133595690) (lf 8658067577) (lf 8658067577))) (node (node (lf 121508719730837) (lf 9298113862040845713436) (lf 121508719730837) (lf 121508719730837)) (node (lf 1035945575865442498) (lf 122606955397162) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16040960235) (lf 882780299124572168) (lf 16040960235) (lf 16040960235)) (node (lf 3506491) (lf 14496366640) (lf 3506491) (lf 3506491)))) (node (node (node (lf 7158066364012550996100) (lf 13086425104) (lf 1062957271447371844) (lf 7158066364012550996100)) (node (lf 101166412513416) (lf 116562057658446) (lf 101166412513416) (lf 101166412513416)) (node (lf 133605092925651) (lf 122607895380024) (lf 133605092925651) (lf 133605092925651)) (node (lf 139104933028069) (lf 8707754992490189996044) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10537246853) (lf 954848888546885648) (lf 10537246853) (lf 10537246853)) (node (lf 1089973376620322978) (lf 1004411577682149384) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 9076798001593970114710) (lf 118760812568650) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 114852675792889672658288700) (lf 990873288056635412) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 14429642887) (lf 12214255640) (lf 14429642887) (lf 14429642887)) (node (lf 9224227823600260169882) (lf 882786897200971796) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 876611) (lf 630578717843881992) (lf 876611) (lf 876611)) (node (lf 3285391) (lf 990889780730806320) (lf 3285391) (lf 3285391))) (node (node (lf 778255) (lf 100066832859176) (lf 778255) (lf 778255)) (node (lf 1477237857751449608) (lf 1062972119015325738) (lf 1477237857751449608) (lf 1477237857751449608)) (node (lf 13429788191944845590572) (lf 9002956938666584981512) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3440975) (lf 972880885550907442) (lf 3440975) (lf 3440975)))) (node (node (node (lf 882786900221427845) (lf 131954482479128) (lf 118760544206918) (lf 882786900221427845)) (node (lf 3288703019) (lf 16643981408) (lf 3288703019) (lf 3288703019)) (node (lf 46734814781461) (lf 891820491177246788) (lf 46734814781461) (lf 46734814781461)) (node (lf 16712130791) (lf 828743699055116308) (lf 16712130791) (lf 16712130791))) (node (node (lf 44532435656717) (lf 12482723856) (lf 44532435656717) (lf 44532435656717)) (node (lf 7852204053) (lf 1062924286098661384) (lf 7852204053) (lf 7852204053)) (node (lf 8191345281055680184474) (lf 120959097602128) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 139104127525053) (lf 9003074038853966594068) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 14698127515) (lf 981901273039798296) (lf 14698127515) (lf 14698127515)) (node (lf 138551150198940) (lf 990873288258060308) (lf 138551150198940) (lf 138551150198940)) (node (lf 7315726437) (lf 6936741458422261956616) (lf 7315726437) (lf 7315726437)) (node (lf 3490073) (lf 909830483788398640) (lf 3490073) (lf 3490073))) (node (node (lf 8191210140627507527822) (lf 12214255660) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 15906463941) (lf 6375997488) (lf 15906463941) (lf 15906463941)) (node (lf 16175194319) (lf 765688905688498188) (lf 16175194319) (lf 16175194319)) (node (lf 3391835) (lf 882806689014251576) (lf 3391835) (lf 3391835)))) (node (node (node (lf 2751602697) (lf 138551552344108) (lf 990907373722501202) (lf 2751602697)) (node (lf 1433647) (lf 963886874932985940) (lf 1433647) (lf 1433647)) (node (lf 117112149942421) (lf 1062957277017636932) (lf 117112149942421) (lf 117112149942421)) (node (lf 136905775325369) (lf 972875385979420692) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 14161191059) (lf 1080980466318344208) (lf 14161191059) (lf 14161191059)) (node (lf 135801968418983) (lf 891817738975625228) (lf 135801968418983) (lf 135801968418983)) (node (lf 12839366271999406669852) (lf 990907373118521426) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 2105595) (lf 828755793683021866) (lf 2105595) (lf 2105595))) (node (node (lf 85837127663781805736280084) (lf 981870486713892892) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1613893) (lf 1004403883113906214) (lf 1613893) (lf 1613893)) (node (lf 7047274535) (lf 1062924286098276360) (lf 7047274535) (lf 7047274535)) (node (lf 3211559) (lf 108857020432432) (lf 3211559) (lf 3211559))) (node (node (lf 10847144912192706764806) (lf 1135023662652096556) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 44535523139655) (lf 860290894866645042) (lf 44535523139655) (lf 44535523139655)) (node (lf 111225898279995991998988336) (lf 76971183046668) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (node (lf 3228003) (lf 1098997068683182136) (lf 3228003) (lf 3228003))))) (node (node (node (node (lf 1204357) (lf 3449251) (lf 118759873118268) (lf 1204357)) (node (lf 57727112241161) (lf 116560447045686) (lf 57727112241161) (lf 57727112241161)) (node (lf 7583965201) (lf 1098983324385181746) (lf 7583965201) (lf 7583965201)) (node (lf 16309182643) (lf 972880883000770572) (lf 16309182643) (lf 16309182643))) (node (node (lf 11476885643) (lf 119859854442586) (lf 11476885643) (lf 11476885643)) (node (lf 62125695688721) (lf 1004396184519131144) (lf 62125695688721) (lf 62125695688721)) (node (lf 12618104422856248672278) (lf 122608834904134) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16846315707) (lf 972885281584218132) (lf 16846315707) (lf 16846315707))) (node (node (lf 116558232961156) (lf 954855485616750616) (lf 116558232961156) (lf 116558232961156)) (node (lf 1531963) (lf 860278798225293332) (lf 1531963) (lf 1531963)) (node (lf 1827035) (lf 1062972122370768988) (lf 1827035) (lf 1827035)) (node (lf 8658034785) (lf 891806191687614506) (lf 8658034785) (lf 8658034785))) (node (node (lf 8117414157133615939732) (lf 9298140883638609985564) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 8486466157489704943750) (lf 1004410480452206634) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040943819) (lf 882780300735184904) (lf 16040943819) (lf 16040943819)) (node (lf 3227973) (lf 1062970465587003440) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1409392645) (lf 113260637044752) (lf 9002956971651933814852) (lf 1409392645)) (node (lf 32438747504683) (lf 117661971955796) (lf 32438747504683) (lf 32438747504683)) (node (lf 133604958691475) (lf 882810542942093372) (lf 133604958691475) (lf 133604958691475)) (node (lf 9298276040563618513108) (lf 1062926485121794060) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 5301723147) (lf 92361929850896) (lf 5301723147) (lf 5301723147)) (node (lf 4094107699) (lf 105012487913480) (lf 4094107699) (lf 4094107699)) (node (lf 136354006221012) (lf 111057654505546) (lf 136354006221012) (lf 136354006221012)) (node (lf 139105067245789) (lf 972892978165727252) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 10330320810210796666888) (lf 14227767320) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 8389107771) (lf 909808494965243924) (lf 8389107771) (lf 8389107771)) (node (lf 1990885) (lf 7305541231908302716936) (lf 1990885) (lf 1990885)) (node (lf 3244301) (lf 846777889042399280) (lf 3244301) (lf 3244301))) (node (node (lf 1319055) (lf 117659019165736) (lf 1319055) (lf 1319055)) (node (lf 12175256455500754599946) (lf 122607492284464) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16980484331) (lf 1062924286098735112) (lf 16980484331) (lf 16980484331)) (node (lf 3211601) (lf 9002902918560800620594) (lf 3211601) (lf 3211601)))) (node (node (node (lf 4765048839) (lf 95668450738220) (lf 1098989367538090058) (lf 4765048839)) (node (lf 3020251149) (lf 8043735292514105196622) (lf 3020251149) (lf 3020251149)) (node (lf 64327672045589) (lf 1004413780731969604) (lf 64327672045589) (lf 64327672045589)) (node (lf 16577880247) (lf 81369229557780) (lf 16577880247) (lf 16577880247))) (node (node (lf 82209907356971112272592904) (lf 14630469648) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 958485) (lf 860268902083624972) (lf 958485) (lf 958485)) (node (lf 1810525) (lf 6980100176) (lf 1810525) (lf 1810525)) (node (lf 9445872513899808129212) (lf 91266444820518) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 14698111115) (lf 117654187327512) (lf 14698111115) (lf 14698111115)) (node (lf 516143) (lf 122605479460884) (lf 516143) (lf 516143)) (node (lf 7852630117) (lf 765686710423339016) (lf 7852630117) (lf 7852630117)) (node (lf 3408159) (lf 990895278289027120) (lf 3408159) (lf 3408159))) (node (node (lf 2214797329) (lf 14362001452) (lf 2214797329) (lf 2214797329)) (node (lf 15906463885) (lf 14496292912) (lf 15906463885) (lf 15906463885)) (node (lf 16040911055) (lf 7305676342096147333132) (lf 16040911055) (lf 16040911055)) (node (lf 3277149) (lf 891813888269008952) (lf 3277149) (lf 3277149)))) (node (node (node (lf 9195012228) (lf 1080971125167358006) (lf 129756868477032) (lf 9195012228)) (node (lf 91277957943850287122169870) (lf 1080980466318442580) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 121510599237781) (lf 1098986069003329604) (lf 121510599237781) (lf 121510599237781)) (node (lf 141303956054201) (lf 7231952420594004721684) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 14161240211) (lf 1080983764853276688) (lf 14161240211) (lf 14161240211)) (node (lf 9076653869361651826838) (lf 909804096918732812) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14832853205) (lf 1062964968028889170) (lf 14832853205) (lf 14832853205)) (node (lf 2105535) (lf 93463857463338) (lf 2105535) (lf 2105535))) (node (node (lf 86322065875085) (lf 113260167282716) (lf 86322065875085) (lf 86322065875085)) (node (lf 15369543813) (lf 1004411579695415334) (lf 15369543813) (lf 15369543813)) (node (lf 16577781927) (lf 828737103596027912) (lf 16577781927) (lf 16577781927)) (node (lf 3244331) (lf 1098987168514752560) (lf 3244331) (lf 3244331))) (node (node (lf 100616656707719) (lf 1080983764853276716) (lf 100616656707719) (lf 100616656707719)) (node (lf 113813078204559) (lf 1004410480989077554) (lf 113813078204559) (lf 113813078204559)) (node (lf 16175186156) (lf 1062926485121531916) (lf 16175186156) (lf 16175186156)) (node (lf 3244397) (lf 7305793462074738245692) (lf 3244397) (lf 3244397))))) (node (node (node (node (lf 1204359) (lf 3219847) (lf 891820483728162884) (lf 1204359)) (node (lf 3825541129) (lf 981884780768084022) (lf 3825541129) (lf 3825541129)) (node (lf 50033618231379) (lf 1004410481391730744) (lf 50033618231379) (lf 50033618231379)) (node (lf 68727597867093) (lf 7305793435686459179020) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1155085) (lf 85763786211344) (lf 1155085) (lf 1155085)) (node (lf 62125695639569) (lf 1004403881100640264) (lf 62125695639569) (lf 62125695639569)) (node (lf 135804250415303) (lf 1098987168514957382) (lf 135804250415303) (lf 135804250415303)) (node (lf 2072701) (lf 7453376399873705295892) (lf 2072701) (lf 2072701))) (node (node (lf 3691192343) (lf 1080956277062172696) (lf 3691192343) (lf 3691192343)) (node (lf 138001394393267) (lf 122605479002132) (lf 138001394393267) (lf 138001394393267)) (node (lf 12986944728738600452128) (lf 129749620686943) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 17249018097) (lf 1098971775352045610) (lf 17249018097) (lf 17249018097))) (node (node (lf 270363) (lf 819747494782402600) (lf 270363) (lf 270363)) (node (lf 7047094343) (lf 93464864358442) (lf 7047094343) (lf 7047094343)) (node (lf 15772246187) (lf 972886380290555912) (lf 15772246187) (lf 15772246187)) (node (lf 3424585) (lf 1099008059235991600) (lf 3424585) (lf 3424585)))) (node (node (node (lf 4630683653) (lf 131954482479120) (lf 1098997069488488516) (lf 4630683653)) (node (lf 102816082649227) (lf 136353669906516) (lf 102816082649227) (lf 102816082649227)) (node (lf 8929188018558074372242) (lf 122608163618876) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1135041812513980628) (lf 1062968268711362572) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 11745222791) (lf 1080956277062172688) (lf 11745222791) (lf 11745222791)) (node (lf 4094058517) (lf 1004418174752014344) (lf 4094058517) (lf 4094058517)) (node (lf 1794139) (lf 1098989367538212938) (lf 1794139) (lf 1794139)) (node (lf 141304224719085) (lf 990910675210174484) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10330428900450345582600) (lf 16107044888) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 4094009373) (lf 122605479264276) (lf 4094009373) (lf 4094009373)) (node (lf 1990887) (lf 666607514862911496) (lf 1990887) (lf 1990887)) (node (lf 3457297) (lf 945857082320945200) (lf 3457297) (lf 3457297))) (node (node (lf 1269903) (lf 136350717116456) (lf 1269903) (lf 1269903)) (node (lf 14698537163) (lf 107764957872176) (lf 14698537163) (lf 14698537163)) (node (lf 16980484325) (lf 6936642381429482881036) (lf 16980484325) (lf 16980484325)) (node (lf 3227987) (lf 1098976173398753330) (lf 3227987) (lf 3227987)))) (node (node (node (lf 13355786375) (lf 1335340) (lf 120960775323728) (lf 13355786375)) (node (lf 3288702989) (lf 963883576398102606) (lf 3288702989) (lf 3288702989)) (node (lf 121510599237843) (lf 945863680263340100) (lf 121510599237843) (lf 121510599237843)) (node (lf 2039929) (lf 81370840170516) (lf 2039929) (lf 2039929))) (node (node (lf 1812111379) (lf 16912449552) (lf 1812111379) (lf 1812111379)) (node (lf 93696104730989123407757334) (lf 860280996711710732) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 68725718605909) (lf 129757338239056) (lf 68725718605909) (lf 68725718605909)) (node (lf 1056863) (lf 8117414160427787976742) (lf 1056863) (lf 1056863))) (node (node (lf 51129237069845) (lf 131948912312344) (lf 51129237069845) (lf 51129237069845)) (node (lf 565315) (lf 1098983322371915796) (lf 565315) (lf 565315)) (node (lf 958565) (lf 846751500763267080) (lf 958565) (lf 958565)) (node (lf 3522847) (lf 891820483057057840) (lf 3522847) (lf 3522847))) (node (node (lf 1368227) (lf 16643981356) (lf 1368227) (lf 1368227)) (node (lf 15906611341) (lf 14966128688) (lf 15906611341) (lf 15906611341)) (node (lf 1974385) (lf 765688909446594572) (lf 1974385) (lf 1974385)) (node (lf 3375457) (lf 990893079265935416) (lf 3375457) (lf 3375457)))) (node (node (node (lf 11275411588) (lf 1335392) (lf 11275411588) (lf 11275411588)) (node (lf 131403384971407) (lf 1080983764853325914) (lf 131403384971407) (lf 131403384971407)) (node (lf 134705007206597) (lf 1004413780866187334) (lf 134705007206597) (lf 134705007206597)) (node (lf 1121531563521802424) (lf 972878684514353172) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1677893651) (lf 756690501989793816) (lf 1677893651) (lf 1677893651)) (node (lf 3825655833) (lf 945832893937762316) (lf 3825655833) (lf 3825655833)) (node (lf 14832853149) (lf 122610312216668) (lf 14832853149) (lf 14832853149)) (node (lf 2056383) (lf 1098971775351783466) (lf 2056383) (lf 2056383))) (node (node (lf 121508719730843) (lf 136349911810076) (lf 121508719730843) (lf 121508719730843)) (node (lf 6912860231) (lf 1004418176765280294) (lf 6912860231) (lf 6912860231)) (node (lf 7584161833) (lf 9002839845076273135624) (lf 7584161833) (lf 7584161833)) (node (lf 3408175) (lf 14496170032) (lf 3408175) (lf 3408175))) (node (node (lf 127005875364007) (lf 1135039055815114796) (lf 127005875364007) (lf 127005875364007)) (node (lf 999912930287337614) (lf 105015306485810) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 1990771) (lf 7231952416195958210572) (lf 1990771) (lf 1990771)) (node (lf 3285391) (lf 9002893916859104002108) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1335435) (lf 3359103) (lf 945863679390908484) (lf 1335435)) (node (lf 101716168335497) (lf 12483035194) (lf 101716168335497) (lf 101716168335497)) (node (lf 102158438002440724053245970) (lf 1004418177973239864) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 112434676557187077582389332) (lf 8707745985290935238668) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 9887652997286160605194) (lf 116553869885456) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 133603213631667) (lf 882780300131205128) (lf 133603213631667) (lf 133603213631667)) (node (lf 9076798002144061571270) (lf 122609103142986) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 68727329366077) (lf 909808493958610964) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 5838921751) (lf 119852807585816) (lf 5838921751) (lf 5838921751)) (node (lf 7010609527555859234970) (lf 1004403881905946644) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 843877) (lf 134155384815720) (lf 843877) (lf 843877)) (node (lf 3219847) (lf 846774590507466800) (lf 3219847) (lf 3219847))) (node (node (lf 221207) (lf 92365419544616) (lf 221207) (lf 221207)) (node (lf 5436383241) (lf 1004423674591936554) (lf 5436383241) (lf 5436383241)) (node (lf 13429788193594314408036) (lf 74773770665992) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3244363) (lf 828760194950823986) (lf 3244363) (lf 3244363)))) (node (node (node (lf 13221568645) (lf 1335320) (lf 1098986069003403332) (lf 13221568645)) (node (lf 1053944579064422562) (lf 14630518874) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 51132995625029) (lf 103361073111100) (lf 51132995625029) (lf 51132995625029)) (node (lf 8121147447) (lf 9002758786880050085908) (lf 8121147447) (lf 8121147447))) (node (node (lf 26939175854093) (lf 6442811408) (lf 26939175854093) (lf 26939175854093)) (node (lf 499769) (lf 1004423672310235144) (lf 499769) (lf 499769)) (node (lf 104576584825608357357961242) (lf 122609640030288) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 141304224653501) (lf 990873288862040084) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 6107389979) (lf 981897974504865816) (lf 6107389979) (lf 6107389979)) (node (lf 139100906021021) (lf 118760074805268) (lf 139100906021021) (lf 139100906021021)) (node (lf 1990851) (lf 747672308155727880) (lf 1990851) (lf 1990851)) (node (lf 3326229) (lf 1062950674377408560) (lf 3326229) (lf 3326229))) (node (node (lf 1564823) (lf 8855419032465845207080) (lf 1564823) (lf 1564823)) (node (lf 15772246155) (lf 122608834625584) (lf 15772246155) (lf 15772246155)) (node (lf 7584210991) (lf 8707529812508821061644) (lf 7584210991) (lf 7584210991)) (node (lf 3424597) (lf 7305793459875714990136) (lf 3424597) (lf 3424597)))) (node (node (node (lf 13355901063) (lf 113262784528428) (lf 1098999263142838352) (lf 13355901063)) (node (lf 4094009357) (lf 1080977167783559246) (lf 4094009357) (lf 4094009357)) (node (lf 121510330785989) (lf 990899676537126980) (lf 121510330785989) (lf 121510330785989)) (node (lf 13872528070710259417144) (lf 6936777493816350752788) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 5570453523) (lf 1080977167783411728) (lf 5570453523) (lf 5570453523)) (node (lf 101717107859607) (lf 1004403881369075724) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332555767837) (lf 134155384815696) (lf 53332555767837) (lf 53332555767837)) (node (lf 974959) (lf 1098969576328790054) (lf 974959) (lf 974959))) (node (node (lf 51131384569877) (lf 6862945485923151052828) (lf 51131384569877) (lf 51131384569877)) (node (lf 1614019) (lf 122606686961702) (lf 1614019) (lf 1614019)) (node (lf 16443547845) (lf 945830694041813000) (lf 16443547845) (lf 16443547845)) (node (lf 3260709) (lf 990899676335603760) (lf 3260709) (lf 3260709))) (node (node (lf 1315106069726691332) (lf 1080977167783411756) (lf 1315106069726691332) (lf 1315106069726691332)) (node (lf 129757137682572) (lf 134153237332016) (lf 129757137682572) (lf 129757137682572)) (node (lf 62129722499121) (lf 828739301008605196) (lf 62129722499121) (lf 62129722499121)) (node (lf 3490145) (lf 9002956965054864048184) (lf 3490145) (lf 3490145)))) (node (node (node (lf 5033271307) (lf 113260637192270) (lf 5033271307) (lf 5033271307)) (node (lf 1071961176664260750) (lf 1135039055815114848) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 9003002018649834406084) (lf 945864779774967878) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 8389615707) (lf 7305757411287486660628) (lf 8389615707) (lf 8389615707))) (node (node (lf 5704458261) (lf 927827290380009496) (lf 5704458261) (lf 5704458261)) (node (lf 8120639529) (lf 990868890211549196) (lf 8120639529) (lf 8120639529)) (node (lf 139103053717661) (lf 129756868477023) (lf 139103053717661) (lf 139103053717661)) (node (lf 1958111) (lf 846770193803214890) (lf 1958111) (lf 1958111))) (node (node (lf 103914654638221) (lf 927827291588378652) (lf 103914654638221) (lf 103914654638221)) (node (lf 127008023109831) (lf 1062954526560845862) (lf 127008023109831) (lf 127008023109831)) (node (lf 8255283307) (lf 972880882732335112) (lf 8255283307) (lf 8255283307)) (node (lf 3424567) (lf 134148203872304) (lf 3424567) (lf 3424567))) (node (node (lf 8486322021408760414342) (lf 116559910174766) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 6510223439) (lf 118759201955890) (lf 6510223439) (lf 6510223439)) (node (lf 16577896691) (lf 828739304229896204) (lf 16577896691) (lf 16577896691)) (node (lf 3482023) (lf 8707755018878469062716) (lf 3482023) (lf 3482023)))))))
set_option maxRecDepth 524288 in
private def p27826 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1d2a893c68b06411476283851c86e300fc1b851258b8a170c2a151238fb62036407880ca0d3141c0e684df0a31290651a8a3d082e290281dcec12076111c83451218dd21bc436444378c1e03c421b511f86c6165c2a1432386a20c8a3b9c7890ee544760738438a2371444257511980aa07fa88bc50f0a2210ca88ac56f0ad61c12889c28f141144461b280e7086d443e3458322a21b0d9421b472b8faa1caa3fcc03d00e51dd62f487f90ee9442e0558270864b0d44192510986a21a2c1925107828a0642882c5970126090a881c7070c321a9a140c355050108c603e8230a20309f487fc5d10b9a150a87ed0fd20660e6c80c481f84a6207a87ec3a1072a411a694cd291aaa03146ef4d298192032c69450fb8de21b9c33c50d38e121a9a7e8c0331b1936b61a886010c0a0c8211ac081046936963198603090136362a88368903f15442c1835700fa00cc11a90d306d11e4e3ea87928e7b1f5439e47e78ab61b0c31847718d8a1dbe23686328e7f1e2439f47699b4a36b42228d8c8e6f15c47e846418822074c38885070b7e0d3c055830f0fae1f7441087ff0e9a1dd440f87370ffa43e413880d101a6179c2f4822d0ace012c03e802b0b06151c11a87710ede1f5440487290fce1da4004852903ce046c32081a90dca04e433e8324a1f316fc1a7828f015609ba87bc5070e22104428d47eb8a9e1faa87acfe70e261c12879c3610a2614441c750f1810208ca875c0f108750b561a682d4a1b3009c09082a105d943462889097004e05040e350cd90421dd2849c7d90e93206c3a44fe78d0e1a142a14fe59d9608246ae4fe18b1e17520fec1d703f93f460eb90929f8b1a2427c86ce9f7716fc14685e887f3144c05d83f88fdf1a3421584c88fbf1f843ef47238a1e0d4434a87048e3b18a436641ab8c1e03c415441958bfe150c32386348327064c0d581948cf714a438e85a68b4317242f8401f9fc6007c6b8821b005a3f147e885450cf615747f2858121b2077c3ae87230fde3eec86685a09f77007c6b8821b005a151433d855d1fca43640ef875d0e461cbc7e28fd11f763f9c34e8fe121d601fc868809c9f3b01040c181088cf7007c7ce8d708cef19ec3748676a19f1c543644fc5803e35c47dd8fe70a8a433c7e2855d1fca086c1e283c91fc237f47ea869d04c617640ef85a521df43843ae50cf803e0e846b847c18f8220843a04f9d87423f1277cc21b03bd3b4634e85a69cef00ac062809c803f007c7f2855d21a9008610a824703bd007e2cd8e771f761584010801e8ed714a438ec7ed102a1f92010c5810041007e2cd8fbb0ac239dc8678fe71fa202246fe8031003e1dac38e87591da20aec7ce401f9cee3f440498ef90b06166c7dd8561219e01e411a830f003d43b62ed85a2a1d70f4c6fe50e984c6439e2ec90dd8b02168a73bcfbb1fce437401e82cf1ced437686e8fbb1fce14cc2988027059e0aec73b80e51f394396054816f02f2071a871c78f21c320243f750df82fe02a286ec0571f9a0e5c7ea50db82a6042a869d0d30ed5436612c8f389f77157c7dd8fc4a1ab43547e24fbb873a3f52768cfe30a8a14cc298852f0a56308461182cf03be39dc101821b04160b2c02280e51ae23b4415582a91f76015417281fd062a009c05981c702f6042286bc65502520bb286acfd5073a3f8a3cec79d21a720543c650d181863ce200fc52f003e00742af8fe705760aac7ce40218aba3f948678fe30a8a14ac03c835b1faa176401085a30eda0ec2867c25104c63be40438dfc8043008400a83e507ce0e2c7e650cd8bb63ce2865c015001a01ba864c79d102a1d6201bc555006e11441b450c78c1a1a5415550c58caa04a425150c38f3a205439650c182ba028a85fc1190c7a42f609a865f21771d1c3f08812a17311d408650b78b8e17c269ac5c90501202e1a681170c7e0b5c32f877d1042202a089c68909910436089800f021916a612c82571a6901de04380a880eb01dc00580748b4b16a429085a48beb42cc08445ef8bde1bac2fa50b58b02169a859c0e301c2071a1fcc5d307f142c61aa827e8da7144c2e983fc8da31b4437386d2a113076c84450af8a260fe23fcc8210ff142b640a879ca15720543b550a98002429e2c182328fd71a7c2d347b98152007408447278e4e1ee238fc71f0fd542963cf88090f6d428e2d3876d8f3a20543f6427b86aa09ea3b3c767102e1db2850c473213d1d9640a8764a13f0d7c1b8509d81ce1174088509b8fba42663ff8736a12f048c0938026824304940908026a12b1a240a384c8a12701840ff50918a1e0edc1fc463981ca0aa2319c6390a5e18ca50ad091142a0bd44db509185f20bfc4d3508fa11e0c0417c8926a11f285417b8938a11b37646e382631de9376612c8257048e3762845c26304b237c250ed08b143a0cac4e884d113a5287650f84d11439422e4e6832b14353fb62f185df1fd9422607286050551421e0d681b5032114e60eb801b0a720802842c1af036e0642841c3930742365a840c2d9061141ee0eb8537053e08027d0cfa1210241ea83bd077057e0ac47d25081858a0ac47d54fa1857e3e8283ec2bf20f941fe15d8f1ea0f741ec7d0c2cb056a3e8283ec2cb1e8141ee7cc82bb1f7941e683c85df0bb23d4283ccf530bc6405283bcf9b056a3ee283ac05900ba071a839c0410221) (q (ReplayFast.packedGroup 6 0x6f417851d980ca04d28ebc595048547560cf83108d5319fc35451d3857635a28e8c03d00dd473e40d806ea39b0fa43d4c7a90fb905060a081050319472e26e81d10d4d472607282a4904b04a425246a7a2862094353443b887612128e3d12d050143e605d82808eef08bc87c87770621469e08b840d234d47161fc91051da1470e01e806f2383005c08451bf816e01ba8b8c3b7237d1eb68b887a68e9b1d343d64755823e190c3aa51bf8dce1bac8dec4cb237706dc857481d8dd21bac8d84785903a05a23bbc7850eed1ca63a28728a373207435351b7808202a225fc13d097d46d60db84caa367045c09851af83d209f413d86f9235d46c60f48281235f06f417751ad8ae201841c651ab884a0e32768c0bb1da146a63998794a34f0bdc8b551a5807a206c013514d8d1245328d1c47d213d4686072810ea33f14b429e8634a33b1f0c3ed519ba20a0f62068c0ad01a1200e2de80ad100546661308f7ca32f3d2412f8de6a32b13f431951938282050c0135191822e04d239dc57700ce1cea39ac73501a5463e0a29108a31b0504082818ea307147489e8136a19b16fc05587d70fba433484c87e921f2460c068518b8e661fd28c4c22f1dd1461e3268704a30b17041f446098c121c128c1c2530bcd460601980a0a2ff015c037517d8d260c927ddc7dd0fd242643eb90cd052e02ac2df8fbb0fc2083c0694641851e1902340c13b0d020c428bdc58d047d45e62af909ea2ef095c6e851758f321f728b9c1e905de06f469a51718f8612428b7c06501a545b60a3914ca1cb43942f3516b83a601948b4c51d227a04d28b3c0a7020e06328b2c27b0502173412147358e8a1cd28b1c0b107d54586208851ca2bf1a54266515d86ea456e321811f092144062de9100a2b337441238de6a2af1a3c0a482a3064d20763a5881ca2ab01540fe515381a642643ee851ca2a3051c265514f8b360f8a8a6c3b70995452e87785a6a2930eec04a5147876e45160a886950995059e07d8166a127424c0b4510b8b6a42da880c0ad07d143c62de837507d543963ef851ca1bf00ec40d8070a1b3105c25f47df8fbe2002860c5c921613b462e990b08e77034c39d85e89b1b1c9c3c848258fca1f62411d0f70ee7426c06947538ee61d4a410c46f0219206e0288053038d1d560d48754900703442f3873b8e76200a40cc01500d9205e2e4827c902b03c4407c60f055519061a8864084f30d5413c480b80824392404c35321b109fe0eb827e900b0d5488045198e1e14623ffc02f21811ff62a78ed08fef0bec40547e1869e442a3eac3571b191eae2c290f08f1700ec86f471d8e261c72010c54d004109be1a7826e876b0d6c1da451b8a0e146a16bc34d05ad09c61a7827084db0d3c13643b186b60ec21b4c35706d1107e1ae841e88370d7420d442386ba108a20ec35d08390fa628683e88e9b1e2c3a6473b8f161cea0d4c7e103511e6e3f087aa8e731f8439c47898fc21e6a3a3c7e10e8d1d8e3c487628e671e2439940098faa00223e8c7d50fa11ece3ea87b28e631f5439847bb8faa1eea3f4c7ff0ff91ea63ff87a88f331ffc3cc47798ffe1de23dfc80f0f7d1f0e40787c28f2f203c3cb47e5903620623e3c81b0f8d1e1640d87848e4b208439247c590421f123d2c8210f491e0e41087828efb20843be47cf8fee20123e6c7f70f9d1ed640487cc8f3f20243cf472f90121cba3d7c8170f5d14a640a8528869720541a54757902a1ed2372c8250dc91d5641186e48a531f9429447538fd214a20d4c75503511d463a981a88e9b1d5c0d447298ea206a2392c74d0351002639480088e431c94004471b8e4200221a5c71b00110c461a58310897f142425f448f8a16123a246c50b09191246285849087d714341f543af86b60eba1d9c35b07650eb61ad83ac88430d7421051438a0e146228bc5070a2d449e1a8912686e30d7c1b841138a1e044a88cc1d72231447e0ec911ea21f0d44887511d86ca447287bc1d321ed08d62c28234a1d7183c875403786ae00da863c1db218d1fbe28787ee9a6b0d5469a509589f2425213ec35504f90a0e1aa828287fb144c1fe423d83b208f2120c1d9048108fe0ec823e898b143c26243c386c60f0a31cc1db0c710fde28983f687eb144c1fa43fb8a260fea175c35305d50bbe1a982ee85e30d4c178443386ca10ca193c351064d0c861a88320863f0d4418f41ff83ae07fa0fdc1d703f508060eb82008487076412142a583b60a92154c1db055110ee1b2843a886b0d9421a41f983ae07e21c6c3610719129e28884a6894b144425244a38a22128a176c35305d90ab60ed82ac854f076c15342ab83b60aaa122c1d904890e3e1b0838e87170d841c5438786c20e1a1c4c361071110e61b28438893f144424f44a18a2212828a0c5c72121133628784cc8993143c26444c78a1e131a265c50f099544be1b0912ea22f0d9488b510583b24412862c511218906ae0ed81aaa1af0d4c86b513f826244f63ed8745901e1d1213fc1f903fe15ac13f513b81ce044289cc27b016e01b23a7c74f035144de29b8630a26b0114084477f901e1dfa899c059038d44c62d585b10a8509e63828279038d44be0308571071d44b605b80b3004d44ae72a8f4f02b637aa894c2910526234a21bc365086d40ae224902a8fc71c3c26f9069039a1f8c0b3874b8f16) (ReplayFast.packedGroup 6 0x77a3a9c07f09720eca1f3c3e715a6498c3a9927b17e11f8687785a28ea71f841cb8ad307ce49ec5fb43e78fc215345428a9d15920f9c02183c907a61d4c1ac8565151a077c3ac875d21c22a8c1cb8c9b198e160485a85290d3a17f466d8cbb0abe119484f4aa38fc21d4c54e83e707aa2b023a9ca9d07ce0f241ea8ac9150a1f842a68ad324c6324463c8c730bb216042d187f50ec6077c101821b24522a8a1f3cac9150a1f842a68ad324c60f9c54681df0ea61d745de90e1251e160c2c08b9124de31ca546c7e115a6080c10a821b18291d4e3f083e715922a142a681df0eba43841cb8bc5251e160c2c08b9524de326a29cc0a109b642d21f3c3e715a6498c6488ac10fc10f9e54e87e115a6498c38081c30dde0f1c1fd85f30a722b9c5788aed15b6178c1f38a2a8a73070c54e83c707a22b2454287e10a9a2b4c931835306aa14e40eb81b90ea648a402a803f0406077c3ac8761215a1cc45468095004e2aa403e927316ba2b5c63c8c9b24ce161407383b324d20ec256bc07d15a6498c0648bbd174a2f02554c7e115a6498c5c8839717292a3692f8ad28ea71c043778a9d0be60f1c5648a850fc21534569926306a20d54554821b24ca077c3b0873124e6027454680790ea52a363f08ad324c62e441cd8a8c95932a741b38ad317c62b2456b4be395a6497c12b824f17092a763f08ad324c62f8c54e8c46982b48a45484be38fc22b4c931839d072631e25d2c58507ce0ec256bcad324be2b5c1288ba495930f541e4927117492a761cb8c50950b00b401c802905620aec5f18a85153a468c5644be395a61bbc1a986fd06aa015493f8201182a2f8c615852b0a6e48ec23e86790c692b061cb8cd28fc32b4c3f0927f184a0ac494547e195822b4c9318c8b073233323bac07d0eb21d843ae90ab0e624384119809d1cee168c2d385bf01861c243ba87e0a52b2edc1ea8bd8a5270a1c503528f8a8e2b4c2ed85a30496097492f8ad6955f01548e84aa983861c041fd8aa315222abc55485e301920f9c46f4ba595a6497c5d28bb717b22e141ea928d849e2b6a5d2cad324be095c123928f15ae0f545d24be3a4f64a3458e82b917c54a36161928c950b00d40168a84a523180c886528f848e497c5c5528d856249ec58c47538b1a091211ac5850ea608d2945d27b180d497e1a8835306aa08fc92f823c8217061c0855289a17604c2943c28f13fd4a162608432a50714f431852818016005c087527f843e48a293ec2bb17d549ee1a8835306aa49e615382a50a6e005c100527786a20d4c6368b6517d549d60438244a4e701f404e52718dee0d44380835306aa49c429a85990402005411e527186a20d5412c8251047e2e12937c35106aa49b62cb8093048949ae2c283b0a4d30f9c66384b91975499e663815d1665499606180c517891eee3dd8760a4c70d4c1aa92618ae20184100525f8a6a0054100522d80fe48b292ec5d90b45496e249925980ae0e3292bc07f0141495624984aca49f1e4c1b4522d8ec21cc4050522b8c0618ba5c0c35106a603c430782ac96ff48bc04e4b7d86a20d549234b7186a20d548bd4b698a8e43b25b2c605054d2d868c580a096bb01f40504b0f803a043a569d22d040648ac5b082b9056a0aec5878b6917022dfc5b28b7d0a9a2dc40c18ad30062077c5ae922f8e5e1d725b8c351245e04325aec35106aa054c0c18ad3014201e403e807f16ba2dc42cb824496cb48ac5b082b1249e2d925bfd22b16c20aec5c082b516d20ae4587835106820d0c0c186c316fd494e02291a2a4a30d4c3368308a49f0d4c184524d807a48fa925c18520e549263608632a48f021c11e52438eb61c7c3ae90e10a9a09642ed9242a48b195c18452438b46148c2bc511189264442920c03d08d248fe073810ea47b157c2388370a47700f423a9178a347157c8d14b7f96fe098c5695239808a427a91bc55f06e148d63618342a467180c88e523186a60c1a916d22b16c20d4c158922ca45f18a41a2522d860e2d92915c35106a60a9c8e48605161e0b3c5c0522986a60d5402a81f8a44f07640eb827ca44b1c5c2f646098c1a1822911ce73059e3f72910c6250c5a43fa8c2c0b12309487e37c85eca39b074c05691cd0a3948760a8869509911a9e38586a6a4370744032840d2305486632982f082ab072c3eb87dd0e4a42640aa80ce81a3074c20380d0a42f074c206851c8d030cf4117868082d313840b452159ed60e547b05213a426086c1098f3ca427355410a8d749303102c1ff8980a423102c53e5093839a04f426a9093228503be17d80eea41f0bec08b920d8c7e0b5a905c26304b237b2904c26304b2377a700c2571c01481e7c982571c7136ee0af81611b75481626984e112cd38de71b826304b237a271bcf8904ae38da901c129094d48060e88134a3ff18f432d40ef822e47f2075c0ef01d6071a8fec70f22d307448b451fb86a205140e351f9828a0c928fbc6e70be546460329190a3eb13f48b38141004d47ce2e980bb07f545260a180b5229147c66f0824f1dd147be0bd90b2a3db021c8f5c58d048147a62da85eea31f0cfc8c751e78a021b3a8f2c145221d478e30286348eef1a0c3bb48038e22074c40151e1823e190c0d4878105a9454e0e99152a3bf00ec0544735839603e40328735026d47762ad8630a1f3174c87c51db84f6))) (q (q (ReplayFast.packedGroup 6 0x54c3a084eb09ce1a6435081d122d231043928183160a030404d4943958a15541b4878d0eae17e421080db01aa02bc20d81190f221f3416289870d32250a5ebc725160a02b404d4943969e02bc288851317ae139c0a98395128604225ebc1d102621d143ed839f0a39261e3e785550a222bac30f495980ae43ca1bec451088a0df45a74955886a445c007852f213d2536336911a928f157c2389238928b14442898bc09287311c647493f8a6e0aa249ec46717e1248e22c83709243143c4c38a6d09aa29c248fc50f0a26024c2cb83c291431b1428148078c0a0aaa0abc0c917ad02be0578cfb0fbe11bc5a7846d02ad1cfe00a80a889171444256437d97e233b21bdc2bd169d02be28980af06f625144ac88a1080e33421bdcd0b0a1e24d4269893282b30c4c1a140af8352342c4038b4f02b20ae46058aa319da110c4a380af067e1814153892306f6322c182894c86f7342c4038b4f02b20ae46058aa319da110c3028947015e0cfc15580d50d8634642a98035124624f428785130c5230ac4a18955191e12e420c837b196106a62888657182905664038157169d02be4038b4f015e055e1678d1e815f201c5a78035128e248c1798d0b127a2a04282850f0a26184c3618d190572154c6058aa319da0d7406d8443120218a46158c8f091633ec2388c6506d21e343ca873f020605640ab891f12a624fc4aa837d0e1e19841a58813015e06a248fc807169e0ae46058aa319da342c48f89209203143c4804c2b8a26144431484b30712015c6074aa38a22143c5f3491f9a16247c4038b4f0572302c4a386c31a32154c01a8923127a1444287836321d633b406d841708320dec64789418a22143c2898387071214d400a83c286f70d74288850f0a260df41bd8cfb0cda12bc2388c6506d21e34294834b0af601e41e1491f8a2623fc26a8940900f201c615891e924312e4658491f900e347c48f8b050082042407282bb1815247e4038d0b1546247c26a8c511241247e2878c51123d2a8e62888f8901f00e45514807900e302c4a38183160a342c28782bb1a3e1b0c4078d1904c62484268891e901f060c58286c31a32098c639891c900f251c0c18b05067e1a5c68586ed0df60394155880f0bee18146768d1f0882155c0188c790cae19c430f88070f260da46328c9b808a3246239810e9917243c0ee891c98f3144460a4c5184ae2f5a4a3c6f50dda06cc0dd8c410d9a251c628819100820ad460580e5021e31ce23a8cfa98a3251c37a86ed18561b32623c00b0711251e62082c9169d248e4918d1f058a309a480c947129213544804c15896633ea491cc271a16143c60a8c47057e0b0c1588c41169e302c0c1860501ca2c1415583131746093c490891f09a6248a623cc47184d30566138c15188f0b0c5a78c2ba17233ea60acc27182a0afc6204c15984e342c28786c31a3230ac60a8183160a098c490891f09a22472615c33f184e070437d86290c4a423c60a82ed020a0aaa60ac2c3169d254633984b28fbf14442568cfa8e5f16d42f645e98fbe17a238dc72f0e35253e37f86ed0be524f637f86ed0be6144c288893d129e25442028cd0981f33ec55d83a31989303602a807298070b641834bf18a22143c5f84bf78c06445a5f8c0e708692f9e1b290ea97c71444575c65709652b56575912f15a92f0602b83888d571c2c3554bbd8d2a05441924aed8b0215445764ba98a0e137430b85192246196a5d2c7170cf11fce064809c8fa31494210451586264412276c4490bf2036c0ae87fd0fda1fcc3f887570e7a1f443e7841f020604642a784490bf2036c0ae869d0ffa040c276861f0a2a0b1c8fe45158d3a05742a784490bf2036c3f687f30fe21d5c39e87310fa21f3c20f81030ffe13b430f82c7018e145485f4b9586260b641524b918e2e487c338476b8ed649725c4c68909892e0603f809c96af12d45a287170e092d460a384cc968b12d432484ac876301fc2c083b096730b640ff4b258caa480a58ec07f0b02428c1d84b199b1a0da2588c20503bd2bc601c855906d12b761a89234959f00845678beb05722c92567caf100422c4456e82b9159d1dc6336877096232c4458e8b19089a11446018b39181d2c7658882b9163a2d1415d8b3916ad2c762258b57167e49441588b1c96232df45a88b1116fa0ae45c44b5197022d4458c82cf181d2e065a882bb05722d5a5a8c55900720d445c083690f2a1d8c5c8825106861b0c5a84b8197020ae41a8923518192c8606f8b209723156401c83e703be082c5a54b8184a20ae42ac803907ce0da43ca876303be082c6034b3986a206243628344964317f42104af180422bc45f382b916412cce3608b098ab618da578c021056a0b2458c4ad38b06169a554c76503c92a763c8803680430a6401085590aae49da010c02115822a745548ad3153a2b040108aa9059e2b3a554caa9059e2b2468d4aed86d22b9e87185a295530d441a982a717022ce45648b57088a2c5429e8aa9162200e41f38205048e2a8a56bc44506d12b4e5648b0895472a8c0ef4ac986a20d4c5b24ac186a20d4c8e44aa986a20d5493a402186a20d4c8e48a9d00420e745994021953a00e45c0835106a60d5416782a5054e007429e8605048a2ea46788447154600845ef4aa3a49e1d8254ec29906a20d4c8e49277151b0b3c5924a8584c6) (ReplayFast.packedGroup 6 0xf44018854d127a1a843ca876315d62f42576c0e502112bae018854d04ae08540ef48eb977631542f180c90a22143c4754ae786d246a40504ad792aa02ba55bc005068e11e421e80af0a8e24f455b8ca31786313c1ae85db15ce3f4255bc005068e11bc23c843d015e317457685d90bb62f22559c35b0eb21d843c9836918b231c41bd85f90a512a8685683b08b4f143c3b0875d0e62438405085a702a61a5c28148ef891632a2475c8e711de105c4754a9b8a9a3be254ac54d03bd22860c3850f08f6228252dc58d048525561d08393073a31f44a28ab2927b118c5f848a58c0a11ec59946a198ba341c56b8ce2800b00141a3c0af166e0e5c596894507462a22107c5110a1e11644aa4005868e2294002820f0d42026c49e86ed0df619c4287851319c612e453c8a5b07fe3312350c0050d422a3e05787df981e2514642874d872e3312350c65708e6446a107cca9013711cc2454005914a0d1c0578c151286083c1ab854b0066001404d8ca3197210fc2fc83690f1a14a428885130ace15945b9912f18ed026e057854b0d420e8404d46a1806610fc3a9879d06d1026e0578943013500164528347182a083c0578943000a0e8404dcab7128a0e4c6404005914a0d1c60a820f015e001404d87de8d331d341f4409b868e00144528c15041e02bc4a2839318ed00164528347182a083c01980af0a9610fc1b4878d0eae1d942928523012e1bb428881b303761bec2c284b90e42108400280d501362eac60883a1159a00f42598673169e04245c181910416079c18982d10549026e2928347114a3054107843f006602bc2a583690f1a1d5c25c842101aa42b403f83af0e4216143c887cd0f9e1e54399857b0d322f8c30f86a107422a5454d8a8f01360c4c00682428d3301fc2888063007a2bac04dc61f0d3204240a980a10136139c12b8407015a454a107c20f189d0dee28885130ace159411acb6d225e312a107cc711286316422085f9015e152403f86ed0df62f5c339820f18960e6c2b28aa1169e2db4027823517de00c41bd4235807a025c0d981bb01ca04240c88235133a0a9211ac35b046926761828074846b0c3c1898b8f049e08d2107c94318b212e403f80970a2206cc0dd850f0a2644bc1c3838916da14dc0058049002e015c550802b041e0dec5f782ab0c7204241828191062626741278b8e86f70d6c39080df06f530561a38d07181e00f415d8c011546039423f810e96f314442898b79225e32125a7c03d043e3032556c5110a262e0c8978c98914b2ab45a788a49817015c3fc4bd78a2212ca5d1c94519112d3e2398cf6960b0114562c55d213d0df65bd912f19110d1e1a3837d09da2292556c48b19ed2a0621f848b18b926262c685b892cf1c4487248a5812e0f6a3efc3a1155913b62af923886fb122c5a14347812e02bc0d981bb087a0df45a48b31031a01fc2768b550fbe22942328b290a9600cc1b4878d0f2a1ccc0508161068e2c8a452cb49012e06cc0dd818d167a12e4287896713da05849028b230d8627c23efc37d04ae2c5a390c4b916410d1e3618757215a10f41a38721167a12e43a98b210b0a2c6c1898b128e43116c5a144ed80fe10f405785470b021c8459e8465165200cc1b4878d0f2a1e3c856873321c20ecc13184ec8e4316040578753215a1fb413185810a8e43b458b469f8c0a14e607282aa89db01fc29c437d88ea11f421e80af0a9a00c40968c5d06d21e543b181df042a2f420d4c2d9211104b612b8bd081bb094c5ae91a90fa902be0d48c650fbe0374057851119f611d45a784b30cda309c0968ac509da015c1be44ed8a2206a4632851307120df6647839119a106a63ef80dd08e233ea06ecd1f0dfe1bd4376850f01ba31940d48cfb07a6342c3ef845919da33441e483d51962346436485eb09721a749088a7a835303746328d1f035233ec4a28c8f160a14440d981bb0a1e144c256846b08b211cc6858ced169e06340ae837d196212e44be837513110df628884ad08e62d3c22c8ced08d6342c031802f123e0f1c5d18d1904a6160c27641a981ba319467d848b158a06a46858b05036606ec2898473169e06340ae8cd1018a22941ff88aa86f71c9c39041a988d633ea06ecd1f01ba10f41be40dd8072347c16780dc82af448c32f40dd83522d3c68f837b0bf203742aa83690f221f3c3ca87330c3e2a0468581571a321a7c620818717ad055e5a78d0b02ae054c5ebc82119f5055e1eb83cb160a3344658807f02ae026a540c50f0a2612e426d869d1962346448f83cf0b160f0c5d18b0500f2093c050437b9a3e1444287837a81bb347c288850f01ba0dee676836521d6302c67d837b128711745f840dd9a3e15541b487910f9e1e343ab85f90836108406d8b4f01ba342c5eb89430c3e195c5404bd78dda1bec1798673150333ec4c3c46f2235250e6858b4f1a3e02bc37686fb0a1e250c534846f0c3219c453c49438232074438584eba27e450a06ecd1f0aaa0da43c687570bf2108406d8b4f01ba035400380af083604643c887cf0f2a1ccc54086ed0a0a1bec287851309d629a45278cfb03a2446c32b86730c3e0bcc2708131021a043c3a080a717ad13ae0578d1f0aaa0da43c884150bf21e343ab841b0842036c2678b4f01ba035400381190f9a1e5439983671502141423f894300c600f416281090266)) (q (ReplayFast.packedGroup 6 0xe2a65dc69d13ed32c600380a0995340a41d08da2992b1bcc190832304ea323e0478240991709d411f4c818a16478263ec1d1230531e637991f698ef0a5486648098a7e2022639c55321d1169e2a785a697531c1c5d445478a8e4972635c2152485319620391cc98a3482c90348038812200a0b4c1cd02d1313e38591ca9897073c8c84c47881a45aa542c0311509310601983688aa3154485a4c318a8e439a615c4fd22cd2f0e20090f08a33141c28c425384a62f0a5c1c12517052a6e0168a9a984f11748884c1589ea45325f9c4f722d90d5e1ab8fd097df11a49194be38a1e42525ebc255048e3bfa5e8c34317970d240a28326842308449094bc380fa429a5dfc03d021d209632a8824976713cc5d942d58c7e0b525ddc087010642c25dac51b0f520faa5d9c425175f051c26448db91b610342018a5891b723b41ff88da975700fc03748f380be0e2246fc1b5035a063246ec8df11ba100c2078a5e91bb237c46e840111e52e9e2c783c291bf103420583ff11bd2e3e2b4838a970f016c0e34b8383de0bba5b5c40314512d9e16482b51ccd2d8e5c18b6316d60e6c5b34b6397062d8c6c383971b1d2e0e5c38b6b17062d9a5c3cb631b092e0e5b583a3202d1dd62c1877496cf2d9c8124b6b873e2daa5bccb7907260e448304b79a09a0e748224b778ace07925b9cb7305720b3c7d94b739d5a0aec7324b6f96de0aec15c8e9c96df398c1678fae96db2db47db82cf1cd12db615d82b91d892dae1d0839520852d9e1d1839920352d8e5b18d9f072636525b1c39d072236625afc3e7041208145484b558c120aaa5a7c1d706c215c47f34b398f6a1eda59bcb37020203e44974b3791fa03fc4b84b178b96150a589c6f3215d179e2ce87090bcd2b5605684090b7a0faa55bc08704852a9e37586f30d912a2e38986708e9b1c3c8ff427f9972247c5d541a984fe1d340d44a658306021c8db4a5380aa01ba4dfc6050c6109fe13f87d118aa0e5c0d448e7a4720d1a3e8c47109151d4e38790928e07294c537840711cd0dee25c87d10ea509fe1c981a8846b110c67141a98e0609fc55681a915160e845bc823508e60b3c1a3427f86f600141a38ab716f211d44ca827f15a90dee1618ad516f219b45eb42358a22144c11a427f80820afc158827f06f625660c1895581ca0442381c48b16f115961c4800b213d09fe2888513162d06a64a28c7d128a09fc6188b6f0aca06a42b1c2c9068d06a615a82bf06f606a456a427f928a2efc2f186ed0dfe17cc5b785650ac614d4287821504fe00141a38ab712aa22844a08aa7191231dc25c89bf03e2087c8448ad505620dea13fc94516de01542b185370e06071415c82c306f62b5416c821f054e0c4c13f4639830646da2b2c945155a0b3c5b785630a6e0d1c15d82c506f62b5416c86388ac7158c1bd8b3915aa25645b78b13058a0afc0028347155a30c455b80e503062d5483945638ac60ac456a456392b20ae45b78b4f068d026e2b185670aca026c545895916de2cdc1a38a6506f60ac45a78ad494cb158c2b3856501362a2c4ac8b37068e2ce456a82c514ca2ab45aac47516f12cde2b3856501362a2c2b18b6f16270ae4161837b166e2b521bdc5110a262c4a04dc5650ace2de404d83a106f5026e2b285670a22026c56a82c5155a11c42564a658aca159c0028347156e0ac415f8bf314ca30c204dc09b0ac62b5c2b28567059e2ab4238866d0abe18d430282b917e5026e04d8346967325145b78b37843e015459c4b338c520d2258bcc31225e2daa589cbf3225e2d8a553c5110a262ddc8978c80951714442898aa7225e2a2a56bc5110a260e1a56ac5110a2630648978b66956f14442898ad49567087c88c4a7d810e0902532c0e5030641ca4cac66d1329297652e82b1057e2fa252ecc13056a2f924f5ca4f09ba29724cac475223525562348bf09283143c2898089078524f61c98c5c91df061c08645298b0214a2475c2a9064d1fce47789948e9729fc1ff8a648dcb255462a46a18e961b922d3c69d0c3d106600e8110800b001405786a10832169c5aa476b882e29422d3c941192a0e4c680809b18d510662d38b1711d6001448f86a10fe6169c05786ff0dda17b420c8bcb12862f4220cc54d083225045df44198b0615945e4835d0a22143c2ec876b13d610644f748ef94fa135453f48eb800a247c2d38b868fe7098c1278ba68d4302bc4aa8005078e2eec2d3c031015e0014287851304ae2bac3b087310b4e162c1e383c312aa01e43f98c548b4f02bc575875d21c2095c2a68005123e169c58986a116a9169e48f86ff0dda17b40578aeb0eba438412b854d0b4e23ac49e88ee91d72bac3ae90e10ec21e4c12b80310a9a10f448f836911d611cc680893d8a1e176c87685a513e627bc2c184d3173d23ae6358b8f0d43160c87645a78dfe1bb42f680af15d61d843c980310a9a24f435083c511d500160578005068e15340188ad715662bac55b85a711df122c68045a7815e1534018825715d62adc2d388ee956f1d843c986a1927a11e423d846f0d412ace002834715ae00c4057854d17862f742c082630b4e2ccc5da8187156e04322d3c58100fe24f42d3843d08f211ec5594b338062153454282030432082c15a8bb316be300c5d74ad796660f44057893d129e23ae56b88eb18b12cce057847b08de) (ReplayFast.packedGroup 6 0xb5c3a04801844a07a43fbc30904551e66024879905a91eae87e9082823715d408d47998aba08940f585d3171e2d8a16ac2891a022752146c2d5051a27523c4c03906d11dd62ba86a18e22334c28e46998e22102c8b445e591d608922eec4b5084a12ca168c151029210e20f1c1352176196a024cced03c60b442e9828900910b4667681e30a5a14ac2ea82d104b2376412b82750a5631441128cc71c4e0e5c717452782520bba1d4cd251b9e0e6c6eb42d199da078c024c04913a904ee23788ee826f102c45f411b8e1a1fda024c0490512174c14a88c904ae09648a64049809214ac1688d010ba6331c10185450236047409b8a850eb21d942ed8d010ba61df44e582670406410c09d8edc826f176c68085d30efa38b208ec03f14a5046e02485db0a560b4468085d3198e1df44e582670406151408e87590ec21d943c9811b075200c411182f30ac2184c2ed85dd1a02099c03182030a4e04ec76d87d51dc2429c48d813713ad149e17985610c26176c2ee852713ae0e9c3cc86608a4f429c82343a99b8a04ec712411b8a8a080c2ed811d0eb2087c08d411d83be2a1401c8e1c8237176c08e8d0104ce42ac129811a823b340413a90451df5046e2ed90451bfd012629582d11a02174c66380630a8a046c1b3855f007e04741b5804886ef2aa43ac40499a02174c4e5820300921d943ac81df006a00c46de8231977e079600b806e8093087c6808267040607944e6821f1a02099c101891b00de03fc024801716ee043c71e411d9a02174c3be86eb0b761be433989d70e1a15d42f283a90f12200208dc52b05a234042e98cc70efa272c13382030a8a38bc01881df0eb2046c3b28223023a07968258ee302770de41bb81e4823b15d44eb90a7206a0e4c824411b9a02174c3be89cb04ce080c2dd805503d209d45c789c70eea00c40ef811d02361d6208ecf1b1e1a0e4c788411ba15600c40ef87610e620d3428687ab00fa08c45ae86a1046604ec0e580ad0a4e1a6408d811d06951dd671c91291c3d0b463ba8dd905a20a223bac5451a02174c3be8d850bb608940f082750406367c7168f13005a1dd454250a9939643a44e74d85840638bc8548d850d4143a61ba8ad4a153089413a8f150bc63c6a6d7cdaf207a0e548254eab8de61bac3fac33f0d9d0c962c185a30fda1fd485587632152077a0f1cced03c6095412c8289064a174c46e8eaa864b091c12c82890ba623741924eaba1d24022192cf1505a309d411241e393aa0c946768d0103c60b42405c1d30a3a426c06742d1807614bc37986f921d201bc865801700a207ac5c191df22ca0514154832283c7087c68085d30efa099c01d82030a5e151438086f30dfe43a403790cb0092005c028805323be4594405814506463aac01a81df0eb21d9415482d1060a078c4eb85751db90c964ea8ced04560c946764d8f83122a9a475c1e906111df6207840111750c9668085d30a5e1bcc3758225123607ac5c78b630abe010c47586cb064a0cbc83c8d8f1af90b5e3be82d6862b03b418a515381d610e28a6c4011c5d1a8601883b324e500060188001076748bc0ef4197820227920b6d0c9076505ae0b5819702d905a628386a102d106663878c7c826f03fc33088130e8e04ce09b8199026544a61c98e269b7b36f42ed8dbe9be70aec6f94ced857a33b44ea511b871602dc13d5119873a37da88bc4b50966115c253511192520a544ad8cfb85f2231250cc2951195256e14a88d49253256c18082f91251256e50c82f712b522de45b88b3080a22d2144ccfb052a0a2446150f3860224927f6cfed1fb6176c7ec50f1880a26ca876c9b70526292a80bc085202d43ae1f883d8a1d3432c01d901721961c0437f803b0f16473a15ec2bd22520a5445850e789ea1b2216ac2d505120a4c4d242d585aa26d2872c06103f93be602e8ef89b4302cc6d050cd880628aa85fca451456292c0e980ad080e1c3c1f587a90a39420e6d490831b1539a60db8e6904f53b0e02f849907190c5618a82aa826307440984cfba526234a098c63f022e1c3c09842d5850a281a15eccfb225222da098c51d0fb61d143bf880d05aa04c415e865a9d573b0c755505ba0b2176c82d4ec38bc6177c7614eab9d56176c75450a78cda1582851c05500a60bc284ac70f2127074428e473f80161cfa731ce6313ad413648d830113ad4116680891b03d2407617b89c6a0370c4c55b501782ea02a268fc0411a3d3f4608b91688ecf1d9c0f24ef985be07fa73bc66d061920468ba851c8ff71c343fd47998f322042734c319011e4592733c70f02ad398e17c89c69b43021c13d4d9981f2365689f851c9b1f019445c4d8781fe04c2146c99b051a270a666c39b07424072475c6f30dd634040f48275199a1b240c480a90682007404288ea999b09d437986ff0dd61be41a18349028a05fc66682789b0b38bc0618da09a3f060c3dc4d19803a02a2685c4fb0d91333666683269a03270c14788b882af055c28e49658602246a051c0ff12c9027e33684b48003028c000809e99f70a444da49df880e277a676c8b9052e266a671c39f200d336e891851c86070c0c48d47fb8c7e179432f880d0ff5334e3ee87e90bc9334619c8a0a992b09d42ea432f93920cbc4ec43258a5e14b429586f3192a0b6415480170292080413a8324999b03a41544cc780ae)))) (q (q (q (ReplayFast.packedGroup 6 0x171c2e185bb0df2197c1d288530aee1234254885710bd0a2e14589d2825f100c0e78065025d0a2e02480f717861e9c48d85c30b8e171427586f90dd619e42568851139a213c80e828a909f213c17b885290a31be45c190d702522e3c40984a689d7246c1798305139a213c145c9c70516045c275862113b10a2e0e885c71396271c08b80ff07fe13ac145910313b1213e2e285c30f36214c08b84eb23d2216a3d3c9d31786171c8228bc30b8a033c4cd8ba922aa2dda3cbc6c30c6d1236431886122490e96428884f22490dd6037803f07b904be1ba811922c61e9c3a287970f8604bc1d28447091944fe1ff8375227e14725e1cbc313a93c364e583ff1e1944fe3d49162a27b00641c5457781620ffc2bb512981ca492a786c9c31396273c78689c6a2470f542f751038de61bac26791029dc714dc29e85d48cbb045c31f8ee282671f6c3a287bf101a04cc22a83a10cb9342e2188be2991f14042da8aa698fb0bb4175812503f925961908c8f0645219e0a6824090cb06644e648558c4a1bcc375886489d71c2c275485390aa214c89248658b6a342a42dc86510ce150a07bc8b913ae259448d89d317862754024912312c631f442b885b01ee44944ec85b5219903de0678bc313aa171c4e584070b7603da63ec0cf178627542e389cb080e16ec0e882910fae1e943ed880d0e1e270c4e689cb015603fc30d83eb18fa0e6c32e51238e1e03e490d51038b6a1b2287ec4070261340638381cd1a0143b637986eb23cd43a61c58b2489d7074407f84dd09d5433637986eb09fe189436450bb88560edc26250a980820422841c5870b71412e27e8192a087075c0ed82ea9d73164453e4d99a2461972680c33b09c21864632d04322852f0e2eb80cf1a012c5e17d8130938b173c58b40fd839e03f21bcc6f906f1033e06785c913a9247689e812e8dab04a436a8b2490bf0de441d854290bb0cec4b148599d76176c75c472588562eba38dc0ff0c363b8a36ac60f05e1033e06789d286f312a442e4155822e074417b8d9881af07a45e18129198e0bc44098b24819f174c4e587110a0e099c4e2891d0b761be442c88b903a602b490b8c650fb61f5c3ee87450f4a42648548ad506f21b5448d8065019e01fc42f89c7069a045c392812f01ae0554017871a90bf07a418285268dab174c4e588b90e22485c3eb87a515aa0dcc8548267138a275c2ba90591236275c02485d10b9a217c2a08267138a019425a80ef0daa271a5e1c1e90449217e42b885b0a852176213883d8946127c093838a90770d941b0849e9027076c1b2860f0a851e6e41d883d0a85197e42e885f0a85066e31e871102ae197c0cd88130f362f0a770c03b00e524762e48cec91f3074407d913f20d11b565928365084e43fa051c0a3123a040447c4661842a0814770465d8cc21b5432e504991a20a1c502504587fe272a668c0bd038d2ece38788c3208a33445058619242e1f6c821880d09ba134c3a689ff1766280a822c70f19a2282c4b48619242e138482148bb87fe22ea821c7db0fb220343f2865b0db2440a7e5c33f0d9536f62528dbd093d3c6604582409e2b4164810839320813c4e26681b5094d258607f89609e1309647844f0d816215de08f85769e13091c78a4bb3976628022bbc3750c8615da77dc24704b23c6276ec215040a350a713cfd91f960e4c7e04c4f88b2129a5d4c2151751012671385ef00912ea61028edc833307445d486170db2313a0b1c14709ee132a09ac4f922a103f6032813481ef274c48d83010e0e03f44e18859139631940b18065015603da07ec7070676246c4e188591396274c03280ab18ca03de405807f060201940cc8c4701fa03dc08a871b8e360282771d2890cb53b6e189823e95530c043878aa88f0f1ce43c342918e1e1472145d13f0a2d0a16145829111720a14461429191620a2e76d82910516270a76dc99b050e269271ecf1307423c2271cc12905e106661ff81989c4f16cc0244dc9842a4182247c11f091d1eb620587ac9b8b36848b2498581f226126c2c61b01fe36124c2c0ff1309361612b8dc0814703e40514aa9866e058e0e8851d0fb21d2407c8d9518fa067c0618162935f07a411149ab83a2073c45a47fb9d8a0e7474a47438c321c1c3a187470fca204c35286d90cb51f0612b82471b911eb62ba87fa8f33015c1fb477588161dd22bbc7ad07d501262bb8049126d1a8620b848e809315dc350879900c6012452281d10512234c2e990cd145602b412b80cf21321f7490b870b0b6e2932350c57713a904d608c8aa90f8204d22bbcd85051a174c3cc80490aee0a4c4d5855b1216100414980630dd61be435090ed0ce619c44d982f30e2245a463e8119135e12a407f89ac8d430a4c2cd85bb0aea26cc20286a08aef166c4e5899b0b76246c2bb840113a61a860e886a09a030a246804dbd824610e26c2c79900c601242ad859b0dd61be46c28295051223442e98711119210146de895b0ce60c1417988c51fa222726dec29511a20a242e988c90b76227420281d10ee9367e07f8c7c9b0b1e64024859b0ab6018c6c249c5881627142e9840113b9361637585bb0df2274c48d871108160744350857513ae19cc18282f31fa2271a554c11915512dde10a8b7699a706d417847998f3233b25bbc2131b3d2aa61ba863d09211d06388851c85af) (ReplayFast.packedGroup 6 0x3ff276ec4e50f1f1ed43c74ecb849e3bfa73ace751cb6112c7254e75889e11347b24d3f9ef6082c76541fb8ad607ea64ace751a7d268e2b58c94932f094484640ef932e267c48380ef13453b4e7ea8d7107463f8a767cf3d1e620e846aa4d3388960da2697cd2f072634ca758c08124d534961268d249b4f112c21f8da69ceb084c76e4d439cde39ec2228e749a830f4c36442079d62350410c82071a8535066a08d749d63085c10d82091da53a462a685530ab240f271ec56b03f935061058d409c5f155c2ac8f649c4b389422884471fbd38967e484491f8538062ec8d669b7f3bc41288f8888c70104231913a9a7f36fc69f8d649b7f086c1048ece9b3b08646b24d3f8436082c69f4d979efa09447774d7f9ed235841cd8f869ab73bcc1268f509aa32c942594d4d99f634c66ae8f7b1a170e847ac4cfb99f60e741d18d5899f735941cf8f6099c7338c6b28d5b07263562671d21507360e847ab4cdb9ac2086c7c34c659f8235bc1d08fd8912b22546a48d4f073a353244ace3d07462252627cc4f1b0235e41ce8d7c989f313c1d183a11fe1313e6718ff4978709d42754bb384c6452a421c60f10850cc6198897296d7096412b8e2e943f098c6f34a0b943e282a554cdd9019d29361288eec947b28f445a8f6107223daa51ecf591ece0e4c7bd4a1f84c2093477a4a0b9dd209447a94331943e0cc44e949ff896a272e62784b29277389c1ce83971f7d10d6075843492631d042ba85e891f31c0437f915291ab3ac42228e90916b0e5c1ce8f5691670e547124895873e3c2a441c3b707ed219e8938867221d21ee23784b48e9b156c4df470f8e1e336c3a6487989e21b22437d0cb044921ae6fd80c31add059e2718166857b0bec15e4827904e2312431c22b05be0892430c82d0449217e9438a3490b7072445146599faa417432c905890ab39b415c8f988d4f1c0437f86a722660802429c22b0446214601d8a52909f0394854484782fe0752421c0f1087120fe46a83011139202e180880a904f209c509483989e6129a41bc28f12d120c6526828f141520b601d806e905333ec46a4827851e27e2405c70f00ca103462381a310152036468880d1489204646a9113149520361478a048fdf2dac46847ada35a197a3d3d1ad04491e6e37986f91e251e0e18482228eeb0bb410f82f0803f12d400f43a790220e9a3a9c973143e0cd45244749856a3eca392cfa50576402a38dc569071d1aae80485db200d1aa63878a4485271bcc37c842f05251a9e02e81cc8cbf197c35383a3072e365a353cda90732411a340d05b0bc6177c837467fa01e3fcc1d08d7e8cbf367482c839b208119766ce90210742416232dc569070d18fe295852d0ba918f63168aa6839b1c0437986ff0dd60732042c0850106071a30dc043015115de45a83ff116513ce02d838a89d716441204379848e096478d8f1107363542148d09f16c5073688a820082d7040448141658902121c3018630804b039c0844023804a008c8ab9124826704a440982f082630e8469840fb89de131207bc3011a01035e06b80cf01ee2274143892481ef04c406b80cf09d604cc14388d10092033c143882b051220b489288d703a203dc451833901f6232c180819881f71bcc067804910560a24416912506720de4467867f09a6186435340f783a21c1c143833d09c2450c3eb87d90f061d243f28681039a231c46780f7119603ec30b816b04ba1aaa099ca05019e13ac3798301176504c606b80cf00920a242758131026621a4435912520921c3c2e389fd080e1bcc3758aa912d216d428086cf219a3aac19489ff052227ea099c13101ae230a098c0cf01ae13ac14388d10092033c143882b051220b48928165114613cc18081d10e1e186c07f8131119a342c46784d1026614620b2c30102ca13ce42a88ca89d7282414388d4857b03e40e487070c321972149c6250c210a2e30c870f18c903de0a880f684b713bc90e41cd89c21c3c3a9825d0d51059638781648337164411f416583a2137c14580fb20d223e412d87d9033e1d240b24157802a02dc8b24131823218f4180871a81af04c406b85c9148904c6067829501ae234207ec25904ae36fa07bc4ef0fdd035e07b893901ee172449b80f70092033c149840b1216210c41f90ff01ae249c184908f0c7e15d438785bb0f5a055c7f1859b0b3a073425a893b219a23f206bc5750ba624b42e685d10df226bc06b82f3033624c207bc5c901ee292c07b895b019d03de0e885c90ba6033c2dd86f911ba03dc27582bd060204c450988d3145607a407e90bf147a0dcc36a44eb819e16ec12c8774891b482470043a58de61bac36583d70d990a2e47c819f05150de627987248523074414887d70f061f6c40683010c3603fc32d8d95048e1b648ea428b81f61f8a07bc5c9019e012407b837921fe0e94145848d052a21bc17d8846891b20a417d88268517033c2e485d305150e9644a829510710a2e145886f106e211c87e888285170a5441488310516209a1bcc879052a20aa145c405026103de2e486f901ee43fc43d8295105903de0ec81d703b6476a067c9d3009203dc5e1828b0b8a171c2e180cf0dd616ec37c83790cf219cc25486230c5212343cd865f074a216c0e8870b227d0de62dd80cf178617142e387a701ee0a2c024830509d60de478644eb8b8a)) (q (ReplayFast.packedGroup 6 0x2ce45748a830a6e2e72040c50d0a1202042c283b4805300d429580290aba042c68b83970746324c5638cff24b633bc2ae8d1706d60dbc68683d3078a2c1c65985470f461d8c5758bda86df1424283844116161edc3da84e7059e054c0868b52821713a42ae852f0a5a15141b5836f02160f1468484e519d60b3c91f8b4c821732bc2c083ad0f4242b439387cd0fda1fac61f810b19d61db468483df0d3a297c85a844f04a22d345d0911d228a2ada3b6cbe11771042e284850b0bf2139458584231a12112406a810b169913a62a2839707461764274876d06de1f24555917f18e91f261d6859f0f421c9c30e8b0a8edb176429685450a561f243b683ad0b3e42b434e87ed15fe31cc1e98ae915062e7692d8afa8edb2aac653925b18e9167e2c083ad0eda167a57fcabd190e2bfc92c47c98bb2328463f8581075a31bc85683f90fda31cc618859f15ee094434e83d314fa2e72298c3ad0f92297a274c3a3072e0f2429884e89543116463f44e98a5614bc2a2836b06de0f145508c6f076e13a2637c387198e2ae42498ab495432a946418aa118fd13a62748ab9156a124c21944e9a4b22bfc2748ce1223a0b3c5a044e98d3a015c284850709262bdc131803123961f3427482cf02a6043459d4aff99ce124c67a453187920e8c1cb85330a62151429585090a1617e41b784e5078a2bfc55e8c8704c600c402b8cc723960eec3938c6f004d2d1e27282cf19ea11cc5a34c6f81aa108a5dcc2cf17712f8616782cb169a061c61f4bb9a2762d325accaeb17711fae13087ea963b187458e484f8306213a014c0290069151e28685090a8d2ce657b8ad115d2309c57d4a5f8a12141c52f4b0b8a12142c2fc841a8053151429585090a162c2c1cf839d07222b0c67c8c8d00ae49642498ceb088a17e420d87270f2201bc01483689617318c1cb83a318922a7c02b806f007a0b3c59344e58a12142c2fc844109ca2ce420d44e58a12141c34e844109c902260448026800f00f42fc85090a16098c0188b0b0eb21d843ab87310836108c21e800701aa436c0504b0b807a468c54247b18a12142c22285f90f621f52550c2cf165611749264a5f8d3a13923d8cd8d08350eb628685090b020eb22a3c07f075d00d601a918318dd00d68c88a5f16b200fc8ba8d210a8e2c2c6828aa10a56151468e8397006a325c02b9259092633cc3d88727239609645f04aa1a2ea34842868509213e0f2421e8459196e33cc2c083ad214a46723d8d19d08860f4c689454794be2d6401f91751a421434284850b005e1ec484f8d1d0a5615141cb8263192e341402b9259092633cc06d91cb0e4e467421184430a4a344c2a383c50fda2a8465b51cb8ebe077c8d1c20300e11ec652f8b5923961ec48d151cf82ba46748e6cb3909cd468e52f8b59007e45d4690850d0a0e468a8e5c43d0a12141c39387cd233a33cc22f8d1323530574273519d8a12142c06d841ca2eb143428485070aba0f5484f8b0b07a20f1c21e8d13196e057403f84e715970ebc3e4d0ad0f91297e68e8a5f230631bc02291a9213d297e52f8cb7230631bc28685090aba34842c083ad215a1fb45b48be094bf472c8ce91cd076e341428685071a4234742ec8a5f096a1c5c8ba83970bd62b2c7888c96a39b467469085090a0e34742ec85ef14ed472e8c18c6f235311cc68251a3a352468c20951a98bbe2f828d1c0c917c146768c183c718dd46468ba8acaa3070e7468e517587463472588c559162112463a0919d092145b60cd926d215d45ae3108627138945a61a9864b0e0941d62e48f6a9d9b01847664f0b8c9219ca783d0750401398616782bb1cc135267838f0b07363522711ce1b1c460e4c71a4ecd8ae20e2a330c6611d99459e32884a4a2cb0c6c8eb51638b9234d48a9d15304f9458630482a6a2ab005405981ff1a69181e30586070e09454e0598242a29b18042ff8704a297087c03a50bb8d1a42ea8a1c68b064d308e0828107225930866118c21038d44fe32386450a8544f638b91310c8a18843395133839e4762881c7112205444e38986c8a207074c8b050fd8c422a2a872cd611f0e0e847ae485f90be232a866c58b078542fe2b68704a11b0f7c56283da8cb746b414085d30cb541ae21f844b20d541be9138027225a0154140506983ae0a0a74cce991d51416e81c84432059416629b863480b7016c1fa4a4b8c0610ca50cc9cd143228d24adc9d712b6292a824c53b2279410629b84f29ceb39d47af8f9108a2395281ec44d1eb5407629585350b71016e1c6805b215d3f3e7af83a11ac53f267af8f81088e39527e1c5890b713efe27d86d092631c3420589309f4b41e47a44f998de61b9c2f841a9835202ba7b5c7170be52da62c0825916d13da60ae81611c913a6674583931d313c4e1b08f129ecf136c51f4ef394ee29fc26d89909c4f37b41278ef29277389c49d8fc707223f3a4cbcdd9132d268e2c889a288c70614231485b839e216a354c70d0d511b5632a86d4991716446454a858aa62a1209ac6890269149e32a85269eaf15c48724f1b867e479239dc40f0e7537e66ff8df9072637da789c5690a8524760e8891c932f265c846824f1bdd04ce09990c49a7f2ea469f4073802200640394f1180ae2e3a786ce13049e3c0a766cf8704163b3277fca3312e213545184ef5a20a0f6a776c391073a) (ReplayFast.packedGroup 6 0xfd41fb86f9037a129a2f8c1b70999042e08580370052142c28385f10f360d943f587f114ea224c34647f1821600dc3f884f508611fc63cd80fb087a49523f5c50b0a0e42bc1fa81b70926305453a479b8be2042c01b80290a0e1e6c0dc83610fd642bc28181b711261a2426647eb806e042c2f884190a0e1fac20784f511e91fae01b810b0b8e17c420c850709ea29fa3cdc4190a16141c27a8a748be303ec30e803488630fd41fb86f32369106626284c70de646ea085c50d0a0e00d407d810b083110ae0a8915e821703ec0038029006a13d421e810a81f700dc286850b0a0e17c43e480fb14ae2944531842509e22e2207dc50b0a0e10ac3e485f1006e00a42838431095203ea218c885110e29c42818689138a10c427a84c481f700a401b87c90be2141c25a85dd01f642bc1fa81b706c2131c28184f1112503ee3e485dd096a00dc37980fa8be300d428485070be21e6c53484a90c3229e23e4c5070a1228fa3cdc5f1006a1434283879b14a212a430c8a608f3700a401b85f10a0e1e6c85783f5036e0d842498503098e1ebe27788848f3700dc2f886f30f36109407d479b8b8e141c537840f11c91a3621889c48be3142c283842b94ce142c28380370a1a295c1fc8a0d0a1229cc0038029085642bc1fa80b501720e3429a84ef228a28941228ba1045e27a2215c50b0a0e22242868a570a1229cc44586f3138a10ac07d450387ea42bc249837f036e06c426641b98f360fd20d8c68d0d22150a046c5c7215d00de286850b0a0e02341db8a57011a0edc01b8007005200d4684810b000e10f421281b919d5042e286850702162942046c037000e34240d8808d096a10f40dc8ceb0926116422fcc8d0722318a0dcc007006a13945858d170e4e0f1c1e7879118c62c0c2aa8c40836300dc0468007005200d42848507095229a4085cd090896113c048cc6324722d32046c5090a16141c53940378a12142c283803714e614342858507076e295a01bc037078a001c6314037811a117c08581b1006e02441e181b7036a0d8c01480350f5e0fec24b837f037211bc2f841b98a0e142444681b90a0a29a42818451088a05cc59d41b188be0d8c01480350a1a14242828507035a06bc0d8888d14b202343d783fb092e0dfc3e48a6908a2111459d817d0a051f26283845f0a120e7c00384a912a629e418086e1033a069436b90bc8a07140c87a84b48f5f1be41f684a6811b001c2498391191900de22f850d0a12141c52c8037092602340e1870107f5023622f803708ae12542498363006a14242828507038e02344468a6908a214141c8839f16562a9407391a4806f00dc22f8007006a1ebc2228cea8f5f11bc284850714d100de01a8555079a1ebc2228b0b0e4e1e4401b836900662b423d7c035059e2cea2f8c007006a33ac5a6844516161c9c54e44e9873e2b0a22fc0350a1a141c27a83b709de294420cc61d14c50ef6006841882170ef408543b58e2a17c2085c50d0a12141c1dc8a58800f1ebc274839d000e2b941ce83a3165d001e3d7810b09d2117c01a83b5073a0e8c54f8057059e2c9c237800715ed1ebe085845f006a00a42358371213e01141d182cf150d042e22f87af076a00d408587c908b22d1c67347c98f5e042c01483710fd5042e1d18029006a042c21e844f06e21f22085c0350a920ed42ec869d0b3e1394274837314be1f343f885a50f962aac1e482cf04c6042a3e5c03f22fd1ebe274845f006a0ed41ce85d90a92317c272869d18ae167c62683a315de2a7a274c4e908be00d41da839d00520e5c1d18c49190e2a942728aa106e113a622f839d00520e5c1d18c49154a11ac1b8445f806a0ed41ce845f18b613a467a84e519c113a622f83b5005200d41d18ab919c20dc41e2843d194e2c2c85283ac88bf0e7462d845f15f613a41e98cf489d300d41da839d18b617642a4869d0b3e0f24653445f806a0ed41ce8c5b0bb200a4286850707462ae41b8843d08be33d452f87cb0f5e2a0c20943b5876a13a41ce8c6889d30ed4274839d072e0e8c6248b2f953e2bfe01d917e95ef495462b44e9876a13a41ce8ae5189a151c57b87a295d30e5c62444e9873a00d41da84e915d22b941cb8c4915fe2c1e1d18a9e95ff2bbc62b8b0b0f7a2bde3b18b5895df1424285850709262f041db8a7295d30f2c1ce8c5f089e11045938c57072e0e8c6248a9f184e14dc92d4ad9807a45fa274c3b509d12a0e0648bce89d30e7462d43b5805200d42848507076a0f541e883c709d22bec67a8ca70a8e1e8439387cd07462ae41b8843d09ce2c2c0ae8ce108ce2d02274c02909d210f41b880350fd6113c1d187c88fd70e8c55e44e9805200d427483710fd60e8c54147eb86e21fac2a383a315551fae1b887a10f9a0e8c55e83710a12141c273815d0f9348e454344e98a12141c239845909d21edc5858af719ce328459d854702ba1e843b6c7cd09cd13a628685090a0e1e7c2748aef075e020403c8ad923d6296c1fc914514b113a63da879f0a12141c2a38cab23522cba1dac0350a12141c67f84e90eda2c1c3e4854719660f1468683b508e611645a98cef02ba473458543b580520ed23e4c4e919fe00a401a87a10e4e2c2c677845907691db60218cff006a00a484f8473059e2d4a2c2c043213d13a6014843d076b0dc41d18ac686df162c2a1410b95ee))) (q (q (ReplayFast.packedGroup 6 0xf9c1348b8a809f42cc5df404d9d7640d4223906480973da46da815f1bc1002666580af0342012c630804d1912251455f8a9b0eba438400483c9195a30c40dc404d815e0e5c665404b809606fc55f404b815e0e4c5d14009834a2c040268c61001232b41e38d0f150a1d74870891f173e160c2a981a10b46332c2ef8bd48013012c55f804d18c200242ab8d15247a33da004cb0100fe012c55f80310342077c0028009059e3452004c761128a32241ac800501b2002402781a8809b2c0401881a10ab2077c3b0879306d210f40268d1517ee33a42238004809b11442228cf71692250c674404b96022f540258c89073602ba025c213009600c40d085110a2644bc5bd804d195a247c5cf826900f9013603f835b0186012c01881a1013a1cb41a580d90009012e2888513009601341be41bf874202ba0d0c1a1173e091c5ea41b987aa343a0d0c6ff038a144428981a117aa095c58091ed05020f548978c6119960e4464441a19a1e09645ea40d981b603640d041a5815e08545ea41a1980a2a8c67441678c522a2a03ec07d02ce148428f87670465059e0ef81670eb2148c855823282cf0ddc0ef414f9e360514883818f00824682091c4d9097d042e31586230a8503ee1aa85d10e09024689285f28113053c250403780760222003c5070a1a001c51440298f1e139a003c091111600a43e48037000e45c435c84ef0c6d02463e48029000e19a48b886b90edd00de01b80070c06150429f852f00521bbc37586e90a12142c2838a730122128c86281b5035a06f40918a1712a642bc1dd909701f6042c3128623185629ec53c82bd1315042e28485050a0e29a46708ab906e2469462d8447168103ee284850700ca23b2048c0370052001c334809108e212d2048c5090a0e001c370819d034a1b5c0b3806314f2184c0f18952806f001c30180290dd61b9c1db83f5006e42ba014c0070a0e00a41a2841901f6180c2ff810b08be0244251846d1465042e2848507076e28fa07dc419068a00a40038507099a042c07d846d110a06844e283b70a0506862838029000e106407d846d099a156c85b8a6f076e001c2ad855f099e184c36e81a1033a141c27b84f507ba260c5388097067606fa07dc88b068a133408584190052141428387af01f5042e1b2836306c206e207dc9c50f36042c0d88543078242bc0e180fb0e09133620c802908bf001c284850714d211dc2368886883314242838419147d078e18081e288330d1401480070a0e0edc20c843106ca180c212837f0926221422f91bd0d2206c43f5855b07b1117e00385cb0fd6221a1f9c3b723790d161a280290a0e142c53385090a0e142c53983b70a12141c2858a73000e106422d8465110d0d1628585070052299c28484ef14e50cd63008603175d00d60a8842b086e00d20dfc78521a500d634a8322805300a42858507147500a601481c3006a06fc00385090a0a141c447888d11da29e4324840f14ee171c8a687050bd6156c2c4854306fe117c1e383f4837f14242838035005223b421e8007081e29dc2e381bf0ab617aa0dfc1c30a0a001c284850711da103c53b85c7229a195c885862e82cf1fc42748c6281f71bc424e8036806b00d401481b7182a070c2828007229a10f407d862f096a222207dc035076e0fd41bf8361005206dc60a81c30a0a001c8a680b9037a10f436e81a1033a1b5c28386490e461c1434887eb02ce128c26183db105a03ea0b3c43d06fe0d843f583b70c26124c20c84f702ce150c2ad83dd105a1d4c1a28c4e806b00a40de843d000e1be42e785cb07e6129c1b286030fd6117a014c7c921221f243798029087a220c24983ed099a052c0a7842b08322d442e985c70b960e041b085e3000e184c36e81a1033a1b5c28384f502ce009c19a923d0fd6011401a81bf0746255c4c28a8682cf224c422884b02ce21ca19ac361004e001c283833507ba156c78981bf14890cd601d83351e2600d43f8c39d160d0cd60248cfa82cf138c19a91b902cd1fae2af909f0022150a2f1c5cf06fe0fea22fc45f073a2ba201ac0070c0618142fb8034837f001c30186050bee00d42ec839d0bc60e8c3f5883b17da06fc3f8483b8c0614bc21e923d213e0f4455a8045157a110c54347f18a12142c6268c5715ca037c21190a50a8d06fe284850b037e0f546268c57171a037c21190a501011fae634923d158d06fe8f68bda806b14242858caf181233ac06f84230f6e1e7c1d680810a8e345c5d091ed160500a600385090a161fac01a85cb0ba606fc2fb86050c0600a41f68ca719c22ffc06f84230f6e1e7c0408547173629f457d41bf8df2172c21e80071b7a221c2af909f00223c4a01ac43d000e141485783fb037e0dfc44383630abe427c008803486df0d8c2ad836e8fd71fac84841bfa29a180c2ff81bf09451fae44580070fe2180c37c883b0b96173c3f585429117001c444c55f110f316c1ce8cf88fe31be401484a307da02423f5c5c70a0e224420788328f3714dc29d837f021512860a58026821727141fa83fb078206f48b3854281f7316c1cf8ab8812306d40de8b13099900de0db83ef099900a6250849f037a1be41fd40078052001c67c40358772150a014c50d0a12142c2838037021629cc52c802909260fd42e388ed081e29da014c0fb000e00a401a843d19d6111422480908d1b) (ReplayFast.packedGroup 6 0x376a554c69d0b49298613a8aa89383095c12c8e1e9123095c12c8e3a80e7080c0eb8073192922061ed84c508b24232390c43f0e4121e634488788a8300e45884287884e0a1a134c54104d10a760a4829c8c1700e44e042bd8c160af2166c0b9059921fe2e4832489871554261487d8c8a43f243bc4ef217521d60439164800f001c59a4871800e2f1a436c00718a521a60038ab09093001c6674835800e3322417c00716e920ae0038bf89013001c60e4777800e2e5a353c00715e51a960038cd48cfb001c64e433d800e32f2199c00719b90c7e0038c7a85a7001c66142978026099c0dc912c850f14dc874426b869a3202134c64f101105a62b586a682a304fc3bb413990ae04e40b481b903b205448c4413983b6076409c912710e108be1268dc682d3076c0ec8139224e21c41958856827306e442b8139045e07641998ee902a306e4143882a827321c40ec833310ae075c19e8139052e0ccc42b81d902a23c1412c8a0a82a306e442b81d904d2282a09cc1db03b20c7c0a28097109221f40a8887509b620bc4368139064219f419981b9069e075c1eb8fa91e023b5c43b82d304d61c2c0b4433d86661a9442b433390fa215c0ed81d9067a0ccc53088489067001c61a482f83b6075c0ec8321063e1bc466942979d92094476c41b98372213400cc1d7003208920dcc86903ae076440b886903720a5c419882f106a101c440483383ae34fa14bc8690406075c0ec8011112220cc14b882f22723f92417c869037221fc417883290ff21a40dc8411081221fa417c405105d0cce42b887d066621c230bc617201506e605d85d303712ba67658e0a8d4b07643528709848e095c6e546a583b247c234ac7090b3a1a920a8c1510d290066008801900dd0a7614e832695cb0c8c18f859514f92b8e33186690e092b7637c86eb0ce101c601f807095a341fc7aa4ac789b2138c26f8a7a8097012c8954ac38b8e3daa55fce0b200a0574740469583b6076434a8326957b2af46bc839b1fe92af61ca83931b012a6e3888a9a953b190c54e4ab58e2e19ca555c6f30d992a961d08f0e95431bc43664729822e0bec3948c4a953b105c2474a9b83a23652541c4ff09091f063e08a82951b3b9c1288f3e8677074c19d4a839dce093c6ef473b852e1cea53fcefb1b7d29e653c8dd304ae3bc253cc247049e37a2390c0390ab22c643904a678c960baa530c145063d28967fd8393201d285e78a8391073a411a506c50b0a12108a407c559101d277e86384c48c8319042088fba938315640ef44cd8de21b2a250c1bf16de0e4c5b64361899a12821afc2e103fd0a2e37c827c80370744145401380360d7c009836100de2d8a4decd251a55255e79382bb1f2116f62de896692a706d40d6818e9287419c2238ebe923f171c1fa46d381761b4a483c52b0a6e068244dc73721f1224e7ee82bf2015223e8d690f9178110e634481670871223627d848491171af435987048f5f156c3d74889881626d2443c56d0caa49621d3c7110aea0e9a442c56d0c924962441c2f7134d21ce2ad86709097161c2c48704908b045c17d92009077021466841338caa04ca412c4fd07b51fc630186368f5f43fc2a1858d2161177e3d785df079612023f5c985020224123f0c6e70c211f2638986788f5f0f2c243479b84ae383a3c7c8c10f0b277c4f9476f8a5a4a0a3b3c9bd080e27023a9c0f121891cbe50982f7126d1c8e37c86eb0cf11c6e31086270a851aae83c86aa8dc33f040648df68dbb13ec24346b98c92128a318c717012118be1408d350092420a29fc58d0a7d17a638a85f28bbf180c1b745a38dd21be42f9453f94b608fc04582808a43171c38d451f8b1a2ada282c25504c2097c6f74069819e17b2033c067115e01a444d406780ce019448345038caa38e2274cf2d0572396a260c4c11085133615d82cb059e397a250c4a105720b247d544a19d0e0ad4735432583d20a02091c4170db6048a166c5c707020fea11ec23d016a45b215bc52d0a7a18da129cda50c61081615b8cfd04a62be45be8b9907ce33045e682510aa6081413485df0649094e5e682b719fa098c01882cd07ce0d441aa8205150a1d643b090ab0e62094c5cc926d24ae329215bc2b718760d4491a84a11a050b3615b8c3b06a2054c1a0425384d2094a15bc2cd099a2cfc15b8ac917f90b362668b3f059a340a266c35106a6472415a8bfc8987112c62044bf89822fba250c35106a60b3c15d8b3f23922ff222fc511230d0dde38a837684b7109412d42ad8c120ab2219c5c9076910b6094865521ae0bc40f4830c8297052c21684c6883342cc087437d861a0bba1bbc5c90e5d0d96766882484bb08f411f801d04b90d8e6b48f9507423d921acc1fb0be50d2e29585370c6d0d1614785bf0e22440c20885e886771c44881841118ed0af62618432853738946a1425d8a6a14f41558c7c8497210c59242499fea3fc41cb8fee84670f6c86683e283c724b42008936837f39847d682b91d2906e60ec9068834b192c17641a1a24a17b204ec0c3013903662a987e1150901f65db80d918ce01f45be8ae304ba0d4c4e3835113920d5411f853d047a007415681a480fb03646338bb7171601f412581a0834b0a6c5f541a186aa270a06ccbb706aa03645b88b8b00fa09244e140d9985e2b746368a8d06a20d4c8e4927c80fb)) (q (ReplayFast.packedGroup 6 0x4fc0968009046a09fc58f86430ee22d0a240c00b238109fe0968009030e228415d88211a0d09ae09683d7001108d61358b23027e304c4ca8c3c836711bc5df413f846a06cc13f80e5027e0b1415f8aad188a122c0968009030e11bc5df8111159a01141ca8c7084ff0ac41628c10846b06a409fc13f0bd106ce1618480827f0bcc37d81c103c20bbc376813f0ce604b4004898705e61bec0e081e105de04fc376867505e61bec0e081e105de423a09fc2f3025a002484488a114b904b60e086fb025a04fc13f81b3046909fe2f4813f04fe305c05783a1152e0e4c25e427f827e04b437685110df613b413f45e985860d1a276c47112a112f64a28c1889170b1468341b3835211d40f082ef036512061628b5a86f742b43ab837a838b094456941bb83762c7c15f8b2283770b0c1648c12836704fc0e281c1036606ec610908905623002188c2f7142109fe09f81bb038a07040d98c2084d709ac62282b5182104fe0578235025a04fc23887de827f04fc11a851104fe19b4259427f81ea04b4267848115462c6a09fc235025a0d1c23a847d127a31741d0813f157509ae15d82cb17d108d64a780af046a09ac28988dd0dc909ae05784cf0dea1bb44a7826b07aa1b2413f8b9719ae09642ed8cba84ff144c5e48bdd0bb21a743a5426b929e09ac28988dd15e909ae1678004846b253c28988dd19bd077645688a909a622aa096c48b181e02bc0968191927a04fe4a28c84825b04fc1a3848b04d607740c8812d0dfe17a411a8cc484d707740968900846b144c07c8985130610144bd420f94de294209fc4ed027d077609f820f0abe077422188e6841f2a040eec13f17ee04b40ee8c59089a043459e41dd827e2fdc2af81dd24722cf20eec13f17ee1f4411a413f8dda1bd42678191027e1b220c8c12d032223a449041918a1e2b1c0c884d109ae264a0c8c50f158e263c26e898a827f04b4287813f0322083c0ee826b04fe2b1c26f85b514ed09fe28783ff131509ae26884d709b2264c2da899083bb077426c850f0a2625f426f8a58841f04fc0c8850f0a26083c26c84df08022962107c13f032204b420081dd8a1e144c4bf84d112f906460c88cbf17e2337c227820e8323110466f413f825a143c77f412d83ba04fc0968cb9059e238a096c13f03ba238c26781bb036604b40c6876b079e0b3c13f82511a4504fe0ee88e3099e06ec0d9812d031a2fdc09f8443089a328c1e48c58827f133c0dd81b3025a06340c881dd065204fc1e786c316121814598413f899e06ec0d9812d031a06443b5851304d628cc09f8cd71196101c513413f812e200c289825104b228e4194833f1436232c5138683027e0c443c380d084d7133c0dd81b3025a06340c881dd0ed60ca434b82b7128232d41288b9320362cc20eec8e303ba09ac07f893484d7077426888e30a1e03fc49941dd9006238c3b584b9097a28cc2888513145e289c46582cf05860ae40ee81d3015a101c13589ad0e1e283c51b8305185a2fdc60f48e99466143c2698a3091c704b41a348038a1e28c2107cb4316b611042258b3d041e2ca2096c1910ed6060c245812d15f91dae4e989cd0a1e13444e841918a1e0644401876b11c6279c26989e091c7137426889f08ed70644401876b09ba13442878a428ed706443b58803186e238c2698a3891c7143c19c8a6c90071dac40188e911c630da474c5110a1e27a44f6841713c5238e0c888030672238a401c76b099e06cc0dd818f17e232fa3b5c191099e06cc0dd818f17e2200c3b58c3913d623a44f1833914e127ae28789ed067229ea474c51309ae298c20188f48ed7064440185110a1e144c4748a590ed6295a474c191100623a420188e491d3200c471850f0a26135c46d48e38a22143c53a8a7b082e29c2401c513100613442698a55080e23a2401c50f0a26200c20389ea9007238c26e88f08323133c0d981bb031e2fc40c880970dea1bb428986cf0b360f3c2da83d514d223742878513186e327c62a8cbf097210fc52789e114d6238c12a880294d306ec26781b303221bd437686cf07aa0f3c0c78bf10a1e2e6464f8c55197e12e421f8a689733133c37a86ed0d9e16d45cbc51311b92cc66198bf503060ae45984b1b85723002321c64316b60aec58d4643859e0ae4608448f8c86123a5c6c5ad0b66150a5c5c5af0b6e2caa537c407081229ba5c4c2cf1cb92e1e34490e696fb10443874b7b8a060c225bacf2305763dfa426cddd057637c2039cf4105763c7200cc01900e621325b7d1d31aa516fe2df896696b3396c15d8e448f2f156c3cb405f80be2e1a5a9cb0703192d4659a818c969b024c2cb8240969302e401342d18d8a180c168910e968f3d5c1fc8ecc904710440e9882296831be437586728c6301140738467021d15a62b490be8027004c31847af80261eba38dc0130e35241e0098906967f004c8e3410b8026042a01bc013006d06c600981b08343004c0d0408980260222048c01301212cee009906e9673004c6114b358026464a597c01322792cae009913e964f004c8b549c58026271258cc01324412c4e00991f49623004c87f4b0780264692581c01322612c060099124900b004c4024afb802643d257cc01321a10656009819495ef004c7f3412180260482579c013212d009e00980268a87004c2a14aef848e45da558cdb3059e) (ReplayFast.packedGroup 6 0x1c243a3878100da04c41a147819da23b343c041318f560d54036831b128a095c09847478d6a1afc3a347ab84ea174c5c78781848e23a23a3c945027e19248d687aa852b16dc4a8411b852a046c907811711a61e043a3913293771cbc3e049958a7e09f24c9c58d0a85262e76888dd15dd261e12b8dfc92ff00740954295918a0a54509497d8d8e0d224bdc24704ae2ac24a8c26703720d542c6827511750c6618c808f14b5253e35a86bf027d253618489458cce19bc09f429b8536286217dc2fb1269250629384b2927b44646fd49338dde1c042f6424984923bb480383931ff124866d78ccd1b220e4c6cd48e99a9223a45528d4a91d30e4c1ca8d4e87330e646c089211af90e664748ffd0732401a474c8e912430e5c1d18d7a92032cac3394323957a0c8c7f748e987363fe2098ce350262386a46ac57315ed174646a8e0a874b17441d248e78e5e489484748d58192030c6be435f8ade0d7a45fc7150bda012406b8b010c422d0245dc8e30b711cbe39788ab052a0bdc46248ab913a0a5449b48a983c20f9c096812108d51ebe00b8b3a87ff1fbc1ff88c8831f06dc0d7818e8f371bc437386728e130f3c1fc8ecd16c50e9637c86eb0092035c2c390830e3619ca12ac3550ab61ebc45685b880db0954036825904ae385480a9009072e0e8c7ff8aff1b050c8e7fe83a11af501b645483a50b9217cc37387090f36147c0368d35036e0c8c0d7808707aa09541eb8c4f027200ec8ef88ab167d05267de82cf1cd901b61d288a90b9217cc37387090f3609542d983d5189e021c28f858d027200ec02a802702920c8c151854303da01b23cdc25504ae384c705825504ae22ec45490f90e1216341d291630b660e7470283d1078e38448a28e090746236c695879b09720dc422c8e0c874b095445488bf07aa2354627813911ce18bc14085b701ae2c4431083a491cf02dc41648e3965606ea46ac8bf10a20f5412a8c4e917f22a445d90f904ae095446e8e0a9177095c12a8e1304ae095445488bb1c0a0f1c70583f91d9a0e5c70348bb915222ec0f681e904ae09541d08d2b155e2acc6db82c31be922ee12b8255074201d469548ad8d6e11b2455c0e5031d1c2612a824711561c22454c8a9048e095416a85ef23da22ae1ea8bd71e060e7477e48a984aa095c7098e0b04aa1c2412c82571c2a47ac1d190cb1a55229e16c9260914311d4319489fa19647aa44bd0cb23bd222e5d286770ab62caa425d1eb1077432c115479b84aa1e6a3ccc0510f311fc62af84650fe1206e40d80ff0202225a40dc89f01f2229a401caf70d911e268458f968807100c3c447df96d6287c7be47d19f160aec7924403a08a100c4ee4789917622fa274c2cf09d11e1e5268f6c8af712349048f3e8767095c1d944b7950a43bc55443c38a4a15ec21084b707850ece064803107661daa3b8c2c51d591dae0188b808e1f0b1472d416d8b0205b2382cf091b2d1bfe8ac809715de093c77746fb868e0aa2200c40112fd1bd62c983c28ddb394c15c8f248dcb0b241658e5a8d071a0c16182b11cc91a0e73982b91f3519d615f82b11e3d15de0a68149004d02762bb8403081a26ea015c02b013917c651e8f111a990c865e5832087830f0434885f107f906a60d48213042a36c2321c31310290a0e14b82828c13017402c812c8c0f05bc09645f98bf2181c75a844b1d19181e21f84411d2917e646a8ec08beb171c85783f91e3117a6047812c83533e5410d8d6880bf04b459a81a8800b001402f4569800a437a2b2c0050ad1158e0028b528a5300145714513800a4582288c0051075143e002884a89db00144454419800a1062156c005055903ee00280fa809f00140274435800a10d225ec00516a90216002808489170014303446d800a4532235c0051e0d0e3e002916886bb00145ab4347800a182214cc00523dd09fe00291fa81d700140754279800a2c1a135c005103508d60028278838f001488a41bb800a2bea0d4c0050be9064600290b2827f0014382412d800a071a057c2f3042e08446ce409b800a075c35686b70b5e44542a14009882226ea002c005025a0024547813b151e04b40048511013611ac256409b827e02bc1c98a8f01362514057819103520e8409f41a9825a0024288851315ae11ac29585648137026c59682cf1931064604d8acd059e2a2209fc09b18e20b3c594409b800a026c09680090ee202bc09f827f000a04b400486c501361dc411a84770abe18dc3028c00827f001404d812d00121dc409f812d0012317423b9236827f02bc002809b025a00243b883670321001609f812d00120014236847b0ac630f2002c13f013608d40968009035200141a38995180244a457e41a9827e026c164894d187904fe09f8c450592341c11a8c1116b60394096800908de492c0028b0c827f0b2c11a8be9059e2c8c072812d0012001457081852151026e09f81a9185a02bc2a4809b0a1e144411a8be517ce307c2fc835d025a0024167800505322b7c60b826b088a0f3461487890376306a14cc12d001200141e98ade8383007412141bb8a521e320d4c13f046a2f9409680090382144437d85130c0a02bc0d481e105de4224154801703761b1414c852b0abe0e3c60b839318310a66302812d00121bb437d89bf0c6e11b433c4235856a0ae411a427f95760e8462e42358532))))) (q (q (q (ReplayFast.packedGroup 6 0x8dc024889f046e1bfc4228247073a015c5d5831a848f211412383970dfd09662ca825884af166407e4247848e095c6e740238b6647b40528023004d15a601d90170ad121ce2ad876f0b7121462db85af01f9211e23691dc846f0a242f78049046e0a123f5c01512fd19362b2838d0c9a2c0a1bbd0d723590c6e12382571b99096618d823e846f0a242da82590aba01b41a48343028a01241158225051216b41e38c79046e218c18282d905c20c9c8f585f5001a3b3484f89cb0cbd08de024822b044a08dc144926106ee47ac00a81cd1ed60c2212cc225046e09640f8806d0686012400c82890b6616b45c6858916c61fac3224845848e095c6eb47eb9d9a1ebe5a685f48f5b0eec8574237851216d4112822b009247b4144806d06920d0c0ba83d5046e229c63c83268f0326143f5894a86f300141c641f98c1207e2144c04905110d1e49f838a84b30124112926104ae0d1a11bc04904b2091c8f688e88423071c2354049809201d411b8211102e0de47688ecd0f020f541bbc25706ed0de610883788f57172413381b906aa1d1e2d587150b621ad43a1c0fd027d19161a1829f064107fe1aa827d216201640ff462f802a19121a3c3471a5e0e844594211846e08442f743198e260e3a175c0452141084610885b5046f0124676421180da0d0c18d858d009233b42d98435042201b41a1831b063208dc18982ea886b172413381b906aa1c5c595813e84230c3403a821085d70124036834919da17244d989b90b36099c0dc83550be61ba438b830d0e8610b417682eb035a06f409081f7014e30ac5c68633095e184421a914109ee44bc26583c70c5d1d0e0368329142a22c448589b7134e1d0c58b80cb108907fe0e381fe868f385c70e839b1a590126024806d068e1d1c2d0871506851d1e1a3804900da16d41a1448d889a17e21d4c5f908a240ea1bbc24707510d1e02485ef00920ddc40b81e903da0d1c55990c100b220b43e09075211d0c461888934868f12341bb8049102e07a40f690c1036e172413381b906aa08ac18487170e8e0c9c1a38b8c8e8f1bc44398588891b01241bb881703da43040db85c904ce06e41aa822b091a16241938945210116262c4868f0a8512362d9804886ef01241bb848c8c8b002c3d7445f88be19442a1448d80da0d0c1898645009217242468d35044606f43a385f2891b01b41a1831b0472191402485c903da07a40f58ab3105a01bc01f848d0f5601242e4848d04ce06e42d98b8d0f5a188c5958ab48f5b423c443448d91ce12323d5c82d0b92099c0dc835506ba222c84789868eeb12d478584ac8e8f1ba438b877506111cbe26b8a3e8d270c6c1a142fb94220bec523464580920ddc322466f814e011a322c35500da0d0c11281e900921724115831b129a07b413381b90612489438b81570ce219145c6466b83a22272245c48b090916a638d8b4089431a4c2a1429b91b2101447241bf81d64432098c451089e40c208dc565071503f6329864f0a850126098829b0092088c24681e90e5d0126098829b1bb2046c07e821f060a38dc03690cb22ca43e413381b906aa199c337866d128a01242e68f111622090c18986110b52248c0368e6906aa06fc250817b04d516a61a48aa71042115c1b884a0828306bc0a045938e26099c0dc866501f61c6a14dc0fd0536088c0f5882c874b164c09f429b80da03f401d901706aa087c6d082558f1609ac416411b8262046c12a8223091a07a488842558262046c62880d701fa087c14080b700de00fc4e0839d16d5046e07e80d7177600ec0f28b3a81fb04c41aa806d044a08ac12a8dd914c2046c14d8e370cda25144489165001a007464882cf01f9046e08d822484ab08940f581e903da08ac098826703720d5403685a9100209540ba837904e609d40438875025a25341d2804315e61eb21d2c25904ce06e41aa80a5014e0e3457c82731df5095613381b906aa01b41a483410d160e941bc87ab04a90e961a083490d161c4c02183d3074a405c05486c92286007431082a88b53211c0364561923a424a24ac4950c210e9643a83a506910de67688ecd06f10e96389835504ea055c6a0429b98a216a41d089c084b3096449042558472055c2b088e282af1994335813e826304c40ab822303d62eac3a38157044607ac0f481ed0262095441689ba84ab099c0dc83a50b1a09cc42882550cee01bc397803d1156223c24984a9053522ae12b8df8910f095c49e8dfe8e8f055c111811b83d207844ad88ab2222046a384ce211c320e4c716462f84ae388a0abc13104ce06e4036821f0c5e00fc2ae83d506e21c2437c86f301ae2c448418b19151601bc22c898b02ae0c4c3084709807e087c8df82808c5f04c410f806d0e120c1431786b50d7e1b0c0df805100ae055c13d833f0626120425041bfa1f201b4037882d001e00f40df8f1109420a94189897a837f00f400783550df6251409f81bf110a285a317c8ab00da39a487c901d0c5e0d2466381af016e01bc01e8c2b143203fc46e8e988e1304c410f80d704fa01b44ca831306360a0405b835500de00f438486bf0d8604fc184888709411c26098821f01ae0a0405b806f007a22ac13e882d0b1a02cc0d7895b00da39a413381b90b72156c1a48d8516262862098c22503d607b41158801026215741ea8951131504c61aa806d0f56) (q (ReplayFast.packedGroup 6 0x23b21e0c3c109220c0c0338d7089230f0417f8b2887830f04769448f8c922e921e0c0af00320814596872321f62bbc2ce891511320f0448b8717174a11b41c786470c922424488848f123216ac2f5448f9132074c206870b0a3a1f6c3e1915b06e6197a1e0c1d3081a43ec391861322061f6c3ec87dd0f861f943f485e712321f243138629063218ec3248b2b121e2424488915d091e047c2488a9d121a10541b983c11225179e19c86950bcd167687d87230c2626ac4d986db05fa167438b838e8b3b26e419c859c8db70c6417e459d804622244da89b90e8216743ec89670fca1a5636d8694965b2cb46b88b2900cd2cb633b82fe9653008c79c4aef95de266a130c02304c12b1e83e8f2e94c7039424144dd938a0fd2268cac709ba1342496ce8f1d5e10fc75b47678a7a1d9a470c4fb07c5222644489b28e97172400c85ad14d203f40fb8572881324b449a44058e96101447a840914c51016202841111c1235655388d4964737cc71d45bd880a16f258fc2cb056a3eb258dc6b70d5a1d0a496c89d080e24b23c4c1b50f1106060c081770259263e325898e962f05fc0ba812c80931be40244b0d8a5644da583c2ab1dc612f250bc0e9142d17e6534848d8b8a15ca1d4c3a90bf2113c24648839cf20ae47cf42fd85fa220a581c55b0a1e1ab42dc4aff9c9610fc7284afd9eba394c2268f8495f70c1c4f34af9a28a205257ace4d059e3dba493c2c9124d037606e8ee695df0bf448d4ae3932e0c4c282492785723c7a17ac2fd05ea249a570c7130ce52b7e1678e4e93cf1c3c4f34adb8c0a18da2c7ce4705723c721d2c58f07492b5e117899a85430a841784abd90a22af2387c2c30e1d2b361c88e9a957b033c27649e793ce3d0255dca3f15460e745564ab39c8e0b247974ab18586393a4dbc0fb1df208d217fc2ff12160c044db48ab91563dda556ce4f154b0b3c7bf49e38b2a16440ab48bd93c622f2551ce57059e3e5254bc3530c96143a4f8c9f116b12a3e4b7918512d12a36389890095131c4c366474386a61d0a540d0051c56056c753489b913647ca53dce3302b63ada53bced1220a1b4a53acf311e6a0e7479e408f828a023a48ec91d1e91278e4f1841113c929c6213854293232d344cb49818aba0dc2200c98108022642537cf311c8e111c79b48b78ee2253c11747678a5e16e21b7c36f07b5002645b8767116e43c40044a6d96220a02448ce5705723ca23c4c1ad03151e1e44887888b83008c3c3409b8b6e026a097c5c1025d23660e88d8688731a1421c485d91b221720e2c55303890b4623082d094d7489c59f4069804601a206ec03301b9282e0118a0a8bcf008c2f34805803220121e0c5cb078129a600c8b8c94c310248804541804615022d5c5b10b56297600c8542838f07840e347558a161d5221cc6f10871053e19f814e874f102c1d340d984c60362036c06d1ab52966720824f1b69033e01180ce94af0b241658e7a94ab02f40964a519ec6098c6f14a4f804639641318db486070c0c4cd4a4da06240dc2278e8e9487392c15c8f20947f3d941678e4a903f3e247ae8ef1103e37a231cc639244527b630289ec946f0bb482181209463084c6d4448d888612348174a2f83ee34d2513cb01071d0a1e25982870969287e1808a36942f03b409644e989d2391a509cf3d073a3cc24ddcb671375241e57984a2884b109426342458e2a241c2f685c30e362b72047c08f04890ea681d83a9205617e2508c7150be617bc2e28b41165e1b0c09c445f88be04fa4f8c0f509d1217642e89d893db180c07949eb8c1207f24f4c3170979279e1678e4693c30f442f849dd8de61b3a181c30313ad071e1f381c686f315941bc486593a6275c48d886513b1022604484c69397093c6a349c184be09346ea49bb9d060ae47d34895989e093444a49a79e02093c708498f86a60484013812d01da0bc24c6cd7304363fa2009c7170b46004c2ad8672815f02bc90949399e2a285c80c839720650bfe17e82ff1271262e21282328ca319442b947219e623ccc79d8f1d0e423cda4c3cdf1049e3bda4c2cf6505763c824bfc0231bc6093c77544d189a2263a4bdcc6512f325e41d1839f1f8d25e66b6839d1ae925de339923d0cf12546238863284c33cbc1308f3e8a07008c56d826317b10d961b28502929b0e846b3494b9ea2355c1d08f42927f12cc7a6493d87263792499c3d51a9924861ea85f0923b3d441cb8f4491d33d247a8839d1e85239e011824d1dcd2396011824d1ddd236619b833912f1227e0119196845f227c12f8023045d22ce7aa82cf1c9122ae7c3839d1eb91dc65b88770913f008c8f8488f80463cbc12f8dde910f16ac2d88af70e85141601185051bc2098c7a9484580462a3240cc3c70be1024638a85b101211dc6011928d170918e61618770877b0ef431c47f38b1642ba2b4c03b10321e2c2b4475386260a9c29e8ab68d1f08e4189864d81fa0bc2245c46d0915128632a830885f30c9c34784a0851325dc17c896a84af1fcc27084d3131909563a990d6848f2a9c0dd42378d1e0c9a024c6f104ad008e11b806d0512091c011893304a9008e14485b5046e091c03682890092008c06b85f30dde095601d901721960952011c03b202e006438b85f30e0200ec1a1834902fe09ac0114599965619c218dc7150c9a04fa123c2890bde) (ReplayFast.packedGroup 6 0x1d4e3a9880493930cb44e4496d92da2ee25d9cbc91c952e1e011891a91ab1b2489088d49333159c0f3467f90ba19fa37acb870dea1b22365c6eb0de61b2a4c6c55317662a12355c6ab1f4925762b2838c8497092c86b432b865626644ae4217842e26325e7c52b20b12f3609c8af715112f2e44984a69793395c1d08d36978f18a47df4bbd90ce26225dcc9c9065a258a581c6f10dce2c0a5bdc21516f528c666d821514612ede82882bb1f611a4690e910504861a442624baf86920d0427d868b22252e8e5d181cf11a12e8e33589348853007421489069743008c4eb4b9f90ce08ba290c7170a412e760528a5697370ad47224325819e0c9416a4b9983d243e25cbcd37163f0b3c6b449ab963e26aa5c9c0cf05aa0d5409f466b83a619aa533c9271c91294600c802714a202a237dca670df521f601189cc8ba3143c2e844ef90fa2a2c32385b709dd257e225843f1f05148629085f281f7194c07d44ef803213ba195c3370656257a5c7c1f106112dee1098daa95d3368c71880c31efd2afe38d8b2b01f529b6020810e94b3071c1004a499e920b247274a23a10a288a4b3c10f247e29224a0cf81088a3e4210cc9671281085e10b82191b55138e271820e94a32cd407949e980462962443c02314a11dc61a9888680370c0400d46d38da62afa381c01914d90ce63738702865f0ce41974591814a4522281c7710a0509de2c88276932707644c946418e221902443c715110d004e00985ee8d1f076434748a983ae22a23aac34d0ea91c0e37989e8812302442f7429ba15e1e3a107c703041e0a6a3c7c77d0f1d10de22e84368d1b03c43464a8193d6420a271c40109c61012494c281132a06dc887420f8822083a17dc2fb105210444944999865a26624b6c337065625b2511c09514ad0ce619583391445295e0838105004d057e0af8a80949303842534a39819e265416a48678b1a219c8bd48e591ca3d22076c2a9054e03b4884491992322ba213bc2771e3127062c68f18934f27044d3491984be09346e8464f8a6e193c63e490d851e231a0a4c91914ae0522449c6e91219179e2f382c51125179e2f3889292330b0c15f82c51d0d1da648c8768942f285c152414383861c04857409582860252078c60f01e22e124b8cb7b089e110475244d189a225c45248a3880e301540384b8d9ca63e2c2278f8496530fe47ab8b28970b291c4e290ae957f0fd41fb80590399057e0af8abe88932dec82984491d4d2e067c08e5508923e425bdcead20aa110c82f4b719ad2358c2208d5e96d723747bb4b679afe2d6e76683f9165928965128ff296b311746a84acd82f605c41354589873a2b320f2c00f03c90d461a8858912890c5e16e8317027d2d5e1ce8a3e96ab203c7ac4a6786a20a923d6c027148e1eb2504c2cf1ca508861108de291af0894186406b805a01aa402c80524c10e7e5048a67073a0e7c6d848319062235a402ced11009196e32d80b701760e222f2c5e50619242e7e78f8c900b2014766852b223522660bc8898819303244854b539e8e3d3c25c8f4a82bf057c0b08db896933d241658f7e96870a5c13d4b3f9eb63d942208f5e967b3f24221903c966308941829260965f0b6493c4b2da35a43149304a1b94360cb44b842e185c20c22594c3f707ea02e471e4437892610da52ac60905be2952587c493225d20167688ecd100a410413d4aab87423572257cb7b095d0a2e0f4828a8c9b1dbc3268308854306dc0d7818a85170a2c150472f83c20f9a235c225060a11aa268c4d10e5d2a865bb8f7b0436357254ecf8d0436358a150c80504f606f4150829694cf364c1d1903e949313847b345d58baa04fa523c0b51691285602c83fa8e4b27143924a09995241824f5c6eb15551d263748aa08e4b0dfc328417d8e921c920b9c17d02e604b24dcc00d161d17560e385d49367415c82e844b204126ae7d182bb1fed183630691f8933f048417845598ab2155c2a6903e92cf41ac8168441207d25068389039088a419a48ccda71b1211046c9445f8dd2117a48bd05320be1114811472f8e5e292248ac441203d117e37886f908bd244e4218bbd10291d2616587489223244416582b51f69244680982bb1f4d243637886f90dfa117a2e8c5650a850ab68798a088383165418e81c10559032e0c391208193174406480cb1a55242e6f08f49018a355a457c6db115d17a604585e89213003c68c48f3810a46da33cc0e5097919ce011904c81df19cc0778717019e17ca339c0ef11e6299c38b864b0ce61814293801900261c5c32586730c0a19e400c81a10c5612b2479c22905ea3b3a245c6b10a5110ee85784dd01720e32127cd45049e349a144c4a9091610ea110cded0742349a077c22101de0f042598527142903be114820705120f044a080ee8513008c76740ef81de267c20688ae8133026414448ed9052103417d40ef80ce03ba473c9350602291a44cc10502de0014013486b8c4a18b42a147e994ce0bd23f2cd77059e34e217ec1bd0d710bd617a82fc8fb3071c4f547c991ce3cba1c3cecd070d16762ce8f9a8e8341f456382c51ea91b6e694886b1e690e1e293838711e615b4177465d8cba1b6c6d4839d1b151b6e1d1839f20651a566b382631a4d13be2d7854287e713bc1f945e785963ee22d5c3b907b10bf617e890a8b3b0aec7ee449189b6))) (q (q (ReplayFast.packedGroup 6 0x3c225cc329124d070637981c0892f0d4c55e44898ab62c6a211c1af1856291a210c68b09fe0cfc38e41a19f32006438a86c90c4a068220fc04508ce44ea209c3c714790f960118a7a8787008c45543b3892e196a1c1c51f1de90dd67bf82c51e690c6e83d854303e20aa20afc15f113e258a150c893165612ca0eccecd0445062e06381d902873ddc7c383a31ac1031e2e783f507062eac06382a10a5614d42e7814307ea15b485780b50316477c5fa85b8818f031c2e783f506fe0e0c290418b8b9e0fd41c182a1018e42bc1bf856d028614840d781b70a6a14ac416818b129e16e2150c5cf07ea0e0c4168374818f07642e783f506fe0e0c2b883f907ca031c25982a110c201d2150c66114f237a47c38f731de200c475890c91529062e8e8818a842b203c7e041d987f20b541fc85cf07ea42bc05a81af036e0dfc1c181430a7614842f78c79063607620f3c18f07ae0a820ecc02313a62e841428571044a088c56c89d903b20bcc011882d031634044b141d98ae20a14112822300460bcc29d8329069220b45898864818f173c29a8b4d1e3242ba060d0f90ae247ca044cead0ff63af47628be71a7a03046e083d51d8e3ab42ec80c7042a0f4c7608ea3007e079c1b8852b0a660e5c74e925b1d6a022425c81d8842b3ab402b83971d39079e22c8ead018e3a8c0608dc107a63b0475a84b917ce34f401f8ec5072e3a7402b81e7098e022426281b720921bcc84841e79d5a3b140608dc107aa3b1c2ec81d997f6396c01189ee818f03041e48dc081832f9c69e803f1d8a0304101820b181a38fa060cead01823a8c762854d0766396a060c3c71d8e03041e28ec081833b1410a8ec51d5a17645f38d3d04c600c401f8a85072e03643ac87610eba3a7429285830afe15f43b287570e621ecc87080571c8616940ec80930d363af401380d501820dc4295925924b6122475a842309ae107a060c5250a4610f422c8eb50786107c21083e50912136c26984bb082646b405080c1018e38fc001875503cd05b603f8a8502da160413181df09b626325f3cbe71d892fee61c8c3b17f6370474a8e5b1d8a153475685ef07660f1c7514c3b97f6448c74a4bfb97f63ab261cc2151d892fee1ce8ec4842b085472d4bef840601d25f3c3a31d592f4e1588c1c86bb171c1ae4bc583ca089256ecadd1ed517c62f985c70be10a263148288836707940d94bb18326100c5afc15f12c525c6011840291e706dc0d7818c906f064c4b147b988ea027a13cc04104f21ee2270c78f02f909e6239846f004205e40b78019014a010444c8183231a09e45b1425784ae3bca248c4e109211c0600c8021035e06f404180b914ae23ca377c021014a09e2338c1850da110164ba88371145008610286ef02761bbc2318701080a01f404b8671004600845d8897116be307415a8c4296bf11144074971880a025c0108bb119e20aec5fd470197622f7c04b840518791bbe04b840500422ec43778c3b17bd1bbe5d886ef1a221014011867100fa01045f7843d088a30e2377c40500fa19c45d883e70a821d843c9802300822fbc5f3843d089648fc6784671840601d45af4405987e0d54338828d17620f245ef83670dee1c040e186ef12e20f4c94a8bc5215e2f4c34e84048ce319c4102872f88e612d2338cbb10dde1bf4338804108e64a04037872e987f1c0437785f2987b008461dc2bb17592ec661d923106a60bd41aa8285176130ee1f381e1040a49441114c39a47e339261bc0231bd6098c7c74c3588e60432619c1e519352b9e0198ae6986320b402a8c149823022c6084b6180fe2d825bfc65b23e509de1fa827707ed089e11383c0869b0d344e349618062098c5bf8a848fd703e44b0449f8fd617a222fc45f093d30be2af84710b0930b6238809e822b04540f34c29808a11cc8d04c238d8621ca610c55b1f86420c0ab8872983b3ecc7db8c1d074635aa60fc03d213930767db8fb3072e0e747d787cb1f5922ce38a8cec8dcb1b944594c1b850e28c260cc13f0a52467c0ca455180fe15448c59180943f287c49746cb8d960ed260bcd992129133637484cc8feb1a2c3fa4b3f85aa27c2401c5350a5a467c40145d583c20f9c358919f0ba9257e03a8ece92832cfc4af894081bb3cfc6ef80dd1e61305611180748f371e6c3644c13870e2c920efc031245a077a016c031005a349a608d16504ee04fa607c20300ea02ba5aec66d23c52b4e5ae918b15a5302616a90e48e5f1cbc112467f869219fa602c03d0461294e01e807514a6088a600c22b078129ee0c98a7b12c52ffe368916522250486052812097fb04f486c4bf9819e489416a451d8c9646c20e8c70b03a214745fc87da91b3045c17b88d897f31d1408c913290fb21f44554bf788ba48fa54dca9b13a91fa63f482fe97eb13b41ed4bf1819e22ea5f7c80f00f92fb64078f3097d73cc479d8f410896203a4eec6eb13b92fa603a83c097cf10fc5784be5827e0b7428941df8062077a555caab1eb12f862808192942b498450a82008ca3124c3284bdd9e52086c6a949cba2aa296a4dec9bd04be272a5edc60906bd2f6628086d097af259c25647e18dd21f824a6c94d1ec529ee5eb8dbb14f52f5e7418e0f02ba40325eac02313a51b7e36f8e6697933aa4167906092e30f546a0444992e211225dcd06304c638c254dca9b13a5) (ReplayFast.packedGroup 6 0x1f435383d3075d0da6222836881030ebc03e86a701020da61e9886c81030ebc19980810d4a153c03e86a700720da43c690ad075a0f3433e43af866602043528835075e113c4368a5f08af1f343c88af0889f01f43538835075e02043528333079214c433e43af81021a94199869d0a9e01f4353844b10da21241e4867d0b3e176c438407d81020ccc35283af106a01f4167800680fb0b4c34e895d10da130c19e8467089e01f418f444f89860cf434e895d10da119c9268849073621a21d7c33301021a94261833d05a6115c227886d075e19f426082bb10550ebe2a7850d075e1e72227c3c50cfa14341d887a30e66130c19e803104c60b3c92b844f000d130e261886d0f2a19f427283c510691e5628683b10f421c9c1d78b0a898700cc3d8444f82a6107a1d7c54f04c62c7203fc07f0a1a142456589828103113c4368795000e143428484c3010201fc1d787a30e660ccc2aa879d088a00cc169833d10e2008c4a8925710d2054c60f408181021a9a261c4c30cf91e5622784c301021e5419949838a12141c8d4476d8f2205743b647958d4e19f4436855508a21e72227c4c301020ccc2ae86a70cfa113c1e88834889f142428385470f421c9c3e68795000e113c8d44795a472119c21e8b0b0679130e04083330d4e130c1e3886c898721244c184c30f2a1d8c575887093070f2c41a495d8a12141c261844b1db9254603f8547218600aa3cec5470f3a31023bbc00702760b4a040c33312a20f3c1eb83d50eee19f443688350102112c856878d15e12546438802323da143428483cf07f2276c28f83d72289253e17a81a505fd13de27e84f7049612b237ec6fd114525264a480f9130518262808aa68b5316a43044945896a3ce2498c02313cd216642c8e529177141453d416d9f1237a47c2816d1ee511065c088bb1ca211040444829819e42c416a46fb8e861bea04cce63013220a237bc1ed0ded235600c82250f962352493c22b023b04741114917922e022415c8c1c922f0aec5c442ef91ae0bba061c0c30ffd24563e5822491c7258c0e588b8918f17a48b248bb9702110c2278f828997132c6b141f981f2140a010c02103f10d76010835c85130084144449f8042127a45bc021159917a601085e8915b008460c445f8042117a2b4c0210ad1227e0108bf0913300845f2486580422572123c021048d211e0108a16862f008418b45d1804217423a3c0210e8d136e01084da82e700840b9446b804211aa33cc0210cf1122e010848a838300840e047d980421f620c0c021030120e60108b02906f00844f141bf804206fa3fdc021160d1fbe0108b16874b00841d247b38042253a1bcc02106f11da601088468237008408d4211804208420abc02102ad1d6e01089448eab008445646098042238a2b2c0211175158e010860880bf008402f400580420012294c0210ac9144e01085628a230084294450f8042144a276c0210a2112f6010850e88db0084276441980421062027c021009d0ea601084bc810b0084042439f804211b214cc021053103ae01080ea84d7008413541bb804206ea0c8c021032104fe010813e825b0084096421984320ea48e8839f0ed20e8c1d08915122d0ffe1ff840d0fdd09a6134854287cf11341f3474d88e245e23a5c2c501111ca619685028e3f06f441c41cf839e45ba38ec0ed224d1bde8a987028137008404d40bd80424a0405e8418839307248d946df926215d420586de8d37268c11146998aea305a305c1cf0e51012e282804b106d178688f80c11699132e2678d6916e2113c2258d611a6e35640228bf683af156c0eb86050e9a150c35686b7038d03ce07984cb1495175e1018075192915e6580922484ef47cc5a682768a073a1474085790a0639f41cb87cb1cfd15e61d18d3a8a073a141ce8e8087cf112c04443558bb2268209bc13711810d4e0228aec8453265c7be8de71dde0836018855315a5082e03a8d4c840b00846104115820223da03ed2390a5e309a010c355004230fc16a40218dee2b045d6802124a60aec5ef402187ce00840f08c150419008617981150d3601f41a980210a06082c2eb839d061208143368bdf138e246c16781171535082e1f3869b0ace01f42a583530416182c3ad871f248a15e2106c1150d3601f41d08a90822b0f9c0f08355022a0894142411584520d4c18483e70d36159c03e85410eb61c7c1ce87590eca018c38e820d0a96195c2bc85e1170e2f5434c8fd102291c76179822987ce078460a83e703c20d5411480ef05191bf619688c68043025c01046f7962a1bdc56482cf17bd1bde15c8bac8d371a6c5608c070dee08143dc82b118491bde68d869b15820aec603469b96961a6c68d8ac90572301a34dc2cf169512ae24984aa8d1b160c4c6402180422b3a335c4932521198652383f68c9b19b44a841039962040a098ca4d0262113483641f985be07e2320c45b0969181e79787410cea0b0c34f8e4889ff13fc72b457f9652237227fc203043601d469b44f989fe13e4421416d8aa605b20e1c1c31821136626c8bfc8afb1bf45ed4429801e10a20e0c6e7038115363358ba286731bdc19c40a9808202a40bc80210c0d14d64df864c88d711ac115453383a61902291c35314a910ee4e2843a8a43076c34644db8082226226bcb310455131e2d9874a897722dc4cb40f183b6)) (q (ReplayFast.packedGroup 6 0x70c1bb81f7024a070c0a88307061a192c1bc825d0f660ce21bcc30700ea05cc1afc2db05290ce6186807515121a143458539052b019c5b7425d852a27aa0fbc12515de07dc12e8303824a01d4174c0671aa9097667690c1050907de0e18151003216340fb868b1e360cfc072874119da033c45985b10df507de0e1812502a2054c52d807500f200741e08c9b15de26e421e83771c5e377c5738f30824b070c0a8812503ee097419f818302f605c435f86b50f6619e41818075025a0f0424d833914b614fc174849e86731f0485887d90fd10c0e12e833f03ee05440e186bf0cf2060c09281bd0116253c3e0408b8116296a12ec12504b3008c3a041ff80823c6c8c780e5052e47b20fbc1f703861be40928151067e060c12c825d03fe1f0212ec0750b0e1be4011825d1916458c87c820700120dd212cc02323920bd403941258046054409286f90dd61bcc12c817b02e20a540de8235037a1be403a8307061a0bc407286f900462a2c64d8d4c846b08d43ec429582a205c40bd86f30dd61be403a8191025a0c1c18681291516326c1bc8ce284b304940fbc50113d504960e1815100320c1c186864b0e260c643d9846d0d1619e40928771010242145178b9e824b0c343898151060e0c6434586790386192c3d98125035a05e4178822f173e07dc14a4125838616dc186871302a20c1c18c868b0cf2070c325846d0f6600645e6825912520bc45cf81bd024a0104052898e84b3192c5a781f715162e7c13c804117ad083600c88508387054415e81c317b205ec0c38aa7041a265c183830d06321c4c46382df04b108360a88bd9030e2a9c0e18075041a0414183830d06321c4c1d7833900ce33b45b7420d82a22f640c38aa7041a33b445985ec841b27340a8807517b2061c03384ca83872f640a882bd0d2e054c19f835f03861c4c45983031e823cfc6ef80310aae083477391051e662d8485a41c386be2bbc0a882bd067e061c89086c9038605ec0a98aa700ea0f041ca83a908e61dd21d4c95f050a0f8476880b30de90e5603a83c1032242c464d828501ba3d0479d844b1e61070e0c3817b220a070c8b28191002a1fe41e08c9b07c10d7e0a8818722420af42bd81ff95c20bfa0a8c1ff0046279c0a88713061905461d881ff00460e5419f83dd02a20f9c8bd87ab06be174c0048aac86bf296c00e80150d6a1ecc18c853f07520d7c17f84e887cf14040a883b103fe008c1ca8aa70d920f3412c415182a207fc157c9e9059e0aba1eec3b103fe008c1e685d682a307fc01183b1072a0cfc0c48151079b27c416c89e682a30ca42eb83cd154e1b242f6868910ea09f445889a9136a26c40a889a4879b175c01189f1102a11041ea848513590ec60ff802315f50eb615289f084b31bc412c81c3050107fe1ca833f00320eb46768285019e22cc03486b50e8e1ecc4ca81ff0ade272a1d7cf99071d0eb64cd806709fe01d458f439597b21b941bbc5b519d90da601187c8867b16d446e431f967a2bfc7e442d38046215a15ec1830ce10abe01189868263293409883e71d6d07ee2e4864f03f603ba0d3c4b317d106761e385ea81bf1b9c38a8bd081ab00842b184ec81030f54014407d84f229b2014c7171ed6033c2f84007800e0b4c4248029074221b2014c0df0051001e0ce81a710d201f4003808105a60cf4336845b0955020600380d500fa320c63f866d0c81001e06a831f005201f402b82d31dc21ee410f800710e220bc04087bb0a81069e40481a7157200a403e82c305620afc5438a931532010423a8958834f035418f805723a20b0c003419d80fa0b4c0ce923d10d90676169802900fa30bc54f416186ee201206ac2d30052035406fc0430e9a01f206ac86d07262122040c447233901fe2ad86b70b5e14a42a14033a3a208aa014c07f00fa00a4003803308f6037c03f80d506ce0f7406a86a500fa00a4003803300fe1a9c25f833d01021ef43b18849034e0e8418f88691816080c54240df9056039442483a101bd035601480330eee20cc03e8007114a20ac23d82d3249201f433682af101100ce014800700fe01f4284850b0a0e00cc35282bd02c220cc3618333067a2bc43c687570836107459085f701aa20ac5849089100e11d4862921d14e5058615e883500fe1a9c284850702c20672199c4690c061e5a15ec83500fe10fc19e82d30052001c03e8603184e0c7c21e80e7072a037e5df8868806701fc1b3914e80531a9c03f80330a12141c01486a501be20d4226876d0fa9037e16980291092069c18f807d01be0cf4230807f0c060d9c249928507b9069e1c9807e805300a4424419d88ae139a014c0df067a01fc35385090a0e152c0ce8835089a05740148c40833b01fc03e855b0d821184915839307420b4c18f88690cd2015c24982bd10c9037e353807f088e46743db87270f3e1ed43c883570d4a142428385470cfa0f2c8d4883480ff1a9c03e886d24a6157c0038849033a48dc84f8869001e0e6c169821b063e19ac19e807f106a0f441e280df0d4901fe221815d0a12141c03f84e70cfa1f4c1e38763150a1a920cec07d0a12141c21e847708ca20d48e7833c81bf19f428683b1215a1fb43d187630e661b8c0ce81a70dae154c1318a850ed61cec86e40818bfa037c506407d80fa0ccc35383af01020da419e83ad10da11442318006875b) (ReplayFast.packedGroup 6 0x1f602f800500ce212c8c7407980be04ac16a800511ba0dd202fc00500ce26bc02f8005019e174c2e48b41211e237479a405f8a0201e402f807d1f32433a03ec0790b6a017a03cc501000a019c8d881e922421d2419f899480bf001403c833f00fa423c02f91c511ba3f6c7ec8f35024b176c076c02313a9017e03e908f00f2001400c87b30b6e16bc150805e80fb01e40028501003201f45c587b280fb1c4c3cd40798a021d240028ae1211e2b1c01181370bcd017e7ea8f39004604da002c12500f203b403e805f000a019c2808aa7031a06460d788eb050106360c688eb1cd104de09b840d081e27ca092c0ed00be0c2409582d500f20cfc03e800513e20f3440a82dd05b604942808b8d090638dc4e6412580be001403384b5150624544ff407981da0cfc00286bf0d6a01e437c889913e203b4095833f00be019c51c88eb05a901e609580ed0d6a1afc5c987b3000a01f436388df067e017c03381530b6e01e40928485102a27c2092c019078e049446e89c5238a27c43078b2f0906089425987cb094d04961018125033609d44378a5a80f301f4076812b0b6e1ad435f8b930f660014363833f00ce064403c8371079a08920c8ce7507b62ab410783ed147904ae2da8c8f076903b603e800517c101f602f800500fa070407682d50176008c3c7895b13aa15d45e440ed82560cfc0c88815038203b40c48aa700fa001403381c3150620542208aad041e22f451f80bb248e0f641f783910b81070e1e48aad11ba0fe41fa8b2f1229064600289f1038201f4002802305aa02ec0c841c1825601f402f800500ce1fbc18482db064a27c2095cbd901db01f402f800500ce140407686bf031e1b94192830881db01f400280ed031e1b34345851f10521b92076c05f00321ad4076813f020b214418440ed87aa033c0028aad02562a8a03ec5b50e2a1b2c6c785ec80bf017c2da805f00ce01f4182801905aa033c38985af0b6e2e2c44f87b3027e14dc0f68929038203b203ec00513e200140338305020a017c2da807d0cce1b94551833f0f660a9400b812b1756089493c85d311b904ae0028b56820b0014556407d89de017a03ccac5001e0eb202fc06700be199c03e810500f2140438980190256235203cc067060a1c4c03c852f054e14b42a281050866001410189f102a62db40e18ab7220a008c4ea85db1646077c5db41c380463b440c8c78f16e5041630480670e2601e41828005244a143c59f407d80be199c389807900ce0064853807d17f2033c3ad81bb0d0a1a1c37b407d80be429c333806700320414280807d025707b412341058e2601e40338305020a0a945978bc4820b00144f8407d954e09f414080b317fd01e63458fca80bf2a2c2809120800b001402f807d151601e2065c78f045102562b1822480f30014280807d17b22a9c033807906120ed4112880105aa0b643e8407d80fa1cbc0028501057a0f8a03ec00517b201e403380050a022f64389817102f60af41f18c9b08e6007414c807d0dea0f7a03ec0bb08d614ac91c4079916e474202fc0cb0999013e02991d0800b0014033801902a614042da85af0b6e013c21e809513d61d24082855900be1c4c2108bcd0b3219e40f981ed04f2219c52b82d5097601e44d58ae71099017e0338105043e140404a874913d6013c08385b500fa006484083091002219c16f81ef00be295c0bc859109761382082c501012a27ac02785b70b6a001403e806705020b540828309044a2b645ac88aa820b1d244f58bcd044a2b642b94095809e04142db85af00fa019c19f817b02e21afc35a812d012a09ac02e8224812b00648e8812a809f16dc2d7807d00ce006404a833f02f605c435f86b50532013c09692810257089416f81c723920c240958543165612542cc409580fa02540a8c04102f2106204ac501000a0f6c2da807d2502474404a88291a99025628089eb07062d343458f1b05022a248404005960a01f41e385b507a211cc00289eb215e2374045d00305964172002c46700fa11cc1e885b507aa0f1c00285af0aba019c00c833f02f605c435f86b514b645ec0968015238a046c22f849f03d20b6c42886110e0500160228067040600640a98829012a0494045817b02e20a6401388dd000a1982045c9eb045e0a6a03ec07d07a216d41ea9085067e1afc04541258dfe3dfc6f38f710aae077a045c045036e006456281051672108c16a88dd0ff62dd203ec1af00ce006428085b50b5e16dc03e802305aa033c59c80bb0f1e28640a789b314720a8425a81ed0f662f3203ec5b500fa022c0c181ff0a3e239446e80b923a23532045c07d0b6e16bc2da85010032421419f86bf01160f6c37f88dd07e21ecc33c82a10fa101f62da850100ce080c09283db00fa1e3c05c83ef23a2338a092c5b50a02019c1018019008201f43c787010172291c45e80e7043101f67ac8f7f1ef2112c5aa4067838601d41bb8933038601f40c8837700ea04942809085067e0544183829500ce0b6440a8d5916e232544074151838601f428090850d6a1afc19f85b502a206441bb81bd035e06dc0928019008a08d408281f6846b006414b8a470ff61e3c5ba41f7860e4684428823505e106460928aef03860ddc181407d82a207dc0bc80750322097403e83c084bb05440fb816f02f204b403a81c3024a0c1c1bb835e83ef)))) (q (q (q (ReplayFast.packedGroup 6 0x54207dc005003e1b0c360908501f6053c37c90b1000a007c36086c3032642140a780fb01d204120c8c2230456015452c41058bfe1be42ad86ad0d6e041401986352502088c1c78a588067080c21e85b50c5211f44148032820b00643328104829f001400f86c30d8203ec8c786ad0d6e04fc067814f0c42189419a8189896a05a20a7c005003e1ab435b813f019e12f436186c1032603ec8c7869f210e156c00c85430ad6088c1129219061219b4920862917c605a207dc005003e1b0c36081930ab61ab435b801901f503a6002801f0ab61b0c35686b70d8200640748193045e03ee2c6814f0c0a42244c984890ad603ec43784ea829f007c2c680050d861ab435b80191e36219c121814f027e2c644dc414f8b1a156c37c85ff0dee264a074c005003e1ab435b80cb01d2053c0bc816f0312084401186c30b6a239411186ad00320c240ab8b2711b90626002814f003e01041e781350196463c34f80230d861b0400c85af10a2029451b899f03e21ee44358168829f06240a78005003e1b0c06580230ab600642d7848911ca23744e2818d8c0a019a0c4c005003e1b0c065918f00462d94033414f8b6a007a074c0cb231e001400f86c30d8203ac0658005003e156c020828b01d103ae2ad801912a6063c8588dc5162207ac05280a70c06181452840e9800a1b0c06e8309211e0da206ec55b0d5a1adc00c85af157d032e002801f0ab61ab435b801923da147c2c68abf1e3618144c981ed01f61e0a03ecf2b0572396200fc0eb01ba032c00f850100fa053c07480050c4a18b400c88dd014a062413b84db0bc242bc1fc818f067e08f20c4c62d141629fc07984710b560a82074c0050e0a3ddc0748f4908e20cfc8cd414f81d6007c03e80050c52053c71b8505211e12cc32a80f2800f001c3054175800e1d3a0b8c0070ea1053e71b85050af612cc25080f38d761ac409f40eb81ba032c002801f0c5241342a689d313aa1b7c4eb40dd800a007c3148023209a032c4ad8613026e274c4ea86991235032e03e83b4806741345f6401f80fa0ed4280807d000a00cc0a780dd02e2007c19f86bb027e032c03180f301d6226410f84af0dd903ce8268a1912b61aa44e988b913aa246c2088d9e803f053c06e904d000a467c01985010326063c079832510520c2455b8f1b0c0a007c31a40f381ba053c019850100fa03ac033818f032600148cf908123c60a042af8a7d122603ca0b8c005233e2f3c00c86b10d162bdc0c9818f0abe2adc4148067102a03ce18f89cc81bb00cc280807d000a006438986270c421fd406e86b10d0e2bdc0c986f705aa03cc182850f00cd03ce00c862715ee088c11581f31059037628087130fea0014313807d003204fc0ab838f032a191c32482230456143c02a8201105a00cc280807d000a006406e8171166a2d440d790b1220a08ec0798b3a82e31404002800d001e00fc948925917c629dc119414f8066140403e8005029e05c404381930d761ac409f90cb019505c60528996829f01f4002814f132e282c0ba817f0d761ac409f80850195053e0a7807d000a090c343919f106e14441158c311c6d053e280807d000a3c6c8c7833f0fea053c57180870e26467c1208191103a423c1304127932e060c505403380664a04002807d0032494c3dc91d102e2189c3328157044a06ec5a781ed024d05c64008c0882d33e1450e8f4c824f0b546bf4033a50200ca075d04d128903a60119198819708ac112815705c101f600280e900fa140492983e280fb03a4002807d019e032c07581270d8a019a093c0050032180c4e2855f07c503ae27c8eab1029032e00c800500fa2c9c0658127210208ac075812ba1962f0a093c07d019603a42e585d3044a03ac76d8be081d70014302918f03ca0aaa065c00501d2006403e85cf0b9621ac59385d302a63c6c0cd80eb019503763c486c511bd032e0678997209a032c06e40eb924e032e06780ca81d301f400281710a5e157c074812b01d6060c0b440eb81d204ac0bf8189003200142e785cb10d62c9c87587ef11f203ac0df81350252049c01b87f681d3174c75c918f055603a428089dd21d61fba0b4c019000a173c2e5886b164e033c0958189063e05a20b8c019000a173c2e5886b164e033c4e286030c0a04ac0c4818302e2161418f41718c0a033c0b4ca1f0196163a095c0cf13ba0614033407d825601f4429412b80fa033c37986eb000a006434b8153044608ac0e380550a023aac645899717563a44095904d0c4228443138b111fc20f82095c9971e623cfc7738ddf00722b4a06eca6f01b901f62808eab00fa04ac1ef85ef220a265c3c7412b8a023aac03e80cf0d2e054c1ef91050451032e04f86ec80fb1404379800513ba05d40bf807d0b9a164c042880080fb27740bf81750196089403e8168819727740bf8175010b09ac416407d844a218c042852280cf299c25c8b9a800b1404002405fa31e26e48f5400580fa16d4033800500be01e203ec06700be001455383b500f30b544f3406780ce01e4368833f057a017c09582d50d2e054c1ef91051322032a033c0790da205ec0b882bd00ce0014115801900fa0794289407d8b22013c2f4407980be0014033801900f201f48bd818d0d7e05c40bd86b5044608ac1088563038e00f410684bd0b6e1644134418d80be04ac16a80050e81) (ReplayFast.packedGroup 6 0xa7c193822d169a09b42fa877b0e7208ac03180d3080e10241808a2c8323004c84740cd85e6004c84780cd0386001411189af038a17bc3b486e9161a18cc3b781d705da13f40da81ad037a237c61580a51151033600981c305e6006400286f9211e18cc5c180cd1076295a066c5c905e6004c156908f107e06442e181c301ae16ec37c80ab044608ac0f0806304e21dec39c85ef03ae153417680cd012e237a0c8c013000a4652009c1c305e6006438b85ef0102071400985370a7a14bc44589010c0a18040c8819b0349064683a871705e60642009c01905e6004a0e2c2f3038a070a0edcaaf044507161118aaf0455070e2f782f305fe1c5c17a864b152e2ad42ad864b156a006463c8013086a1814327411982321a820d0c5b5076a18f40d041c18b6e16bc2d441bf81ca2e520dcc58106b615242b3861d0cf5030e01180c2833b2ac479a419b91be3b0c27b41958fd623dc080890e831f09e4242416981e6094a0a8c0a7014a15b41c28429004d053e02883fc8153432c02791d100a202a209ac019107a241c1dd883d094606f4046411b80321eb2089c2cf201504161bd872d24ad03ee0ee849111e2135447a40eb807a4744074c8b702110376161874a819709e44849072817b008c34a40858076432c80b878b010902de2aa8d328147021c8ef408390860b42034d08111ad012687181c4806f1b0c02480370d8a0f8a024c04900bf00141a04049809218142af81db16020ed2024c049001e157c84f8313006e11c44cb81371eee1a044ea40498c0a157c01b86c50d76076c1ef804916020672024c6c5006e181415483df00920c4c2af8315000a076c02f80cf138a020c0898997083e1194051405f8d8a00dc30282a907be0c4c2af86bb0d62076c1c780f30e86200c17383b908e20db446e828305aa3dda024c55f006e181436286bb0d62076c02f81c70091017e189855f006e1aec358860503b6017c29486530ae6033c58089c50bae265c34b878f1bce3df43468eee80bf18142af80370d8a076c024c543077e0f7a01bc605000a242415486bb0d62076c01b80490c4e289a024c005121200dc02f86bb216e1814154873f062a01242d082e50179017e362862d0341012601b80cb0626205c35d8005216e181448482a90e7e0c54358863500d2157c06e811b0ad2338a01bc0050196242439f83130d8a0124839805f01d23b448a382d510860c7c01b88610bae26b201bc05f0d8a00140658909062603a476880b70a561814154873f03b60b640fe822b006e0f62074c0b70c4e017c00280cb12120124839860505520c4c36286bb0d6203a416c82e70baa46bc5c98075078202bc4d6831f161e338a074c627121241cc30282a906261b1435d85d701d203cc13e83170caa0b54111910d063e26b2074c9090df218fc5a1827b007606f417740b780be0124302800512120aa439f86c50d761ac40ed86350c960e3c5938b9307b200dc46e8d3080bf012402f40a381461e3c72740498c0a0014065890905520c4c35d86b103b618b405b83c9008611c40248b8517262daa05bc62d0c0a0014065890905521cfc36286bb0d62076c1ec803701d233b405b87431e2628f205bc3b9016d03a60ed80370c5a181415486bb044a0b9c0f483a50635037611182db0179032e002860512120aaa05ec1d509d902de08d8b62810718140ed83e3174e157c4e24033939e274c4eb88b916fa275200fc0191601002613381b91621001600f807500120f04186800500661a2c05b81568067007c03a800907820c34389803301063f140028019048a33b43148665016e04fc3578168816f020c01990ec8107007c03a800907820c34002803300320914676866501e62c9c5b540098066007c0028083067e39dc05e85ef00ea02bc06582ff1e6a02dc0048845238a08f2065c0190c4e18842458b27162200240cd8705133502f600c80bc8107001400f8e770066006404180bd917e33b2041c005003e39dc03a803301060bfc13082e8816f3cfc0578f3d0bde0d52041c0330e26020c28087f48107007c0028e7700661c4c7e286290c0e287428082bf1e75017e2af85848067001436186ad0d6e1b0400f80190066064c8438083060e0c3418c8a970c52164c38d928100be38f434f92188107001436186c10066064c00f80750ab61ab435b8019078211d445689b90b0e020c55f8c0f23d62b5a041c0050d8600cc00f82ff181e223c4cd4033803e01d4019808305fe0f544bd4083803e01d401983c1000a156c35686b7003218a431086630ba2029c1484033803e01d4002830d06ee0f5433690e4803f001400f801901d203ec065918f010602dc0bc816f00821a7c09684190c5200cc18482df05c621bc4cf40b7810603ec06580e9000a007c36180b7017a41342da8829156502f6310809b044502de04180fb0196463c002801f0d8602dc3028755019e019a05bc5b50ab61b0c35686b7003220a40338899138a2482041c0b701f6032c8c780e9000a007c36186c1040606bc0c7808307aa01042da85af079e0b5409a80bd087a1c043c78b54817b156c36186ad0d6e1b0400c80bd032a04fc5938188816f03ec065918f000a007c2ad86c30d5a1adc3608019079e04d407580b3016e063c52b80dd0b6a16bc0ca8b93031103ae07d80cb231e001400f86c30d82006485880eb1632)) (q (ReplayFast.packedGroup 6 0x12a48d681970342066601982d4832f21741a4832282bf0434002801b82be006c5c3417d8062167207bc005056d030642e8349005502ce060909e812f1c4c144401b804622e45ea80b302fa006c26983010332008c07b89630e0e1a5c206921b101607444e680f5012e273c4e8904b04b60d0a0bec02301662f5407b896306021c1c19488b92436202c07a80ff012e412c4e640b397422f540be870b008e033c01191a7138e0c1432591b11ed60b52019c17d008e00cc4ad8b87060a06e408b8bd505e6008c4ea8711188d00ce5ea82f30046065c019815f000a258c5c380f9243622e2019c6570d2e1c641798033008e033c184832503d210b432a80b304fa04fc2ca81ac8067195c5ea80230c3222e40e98032833f137c28c87e30fb6067c4e3877f241906e601189c6832f1c344ea415f804627620a4d1d10291044e786824d04be375a02ac8dd01d100ae02a802b247a057c0dc402b822602a4089802b08f211cc02a80750406065a0dcd0030bde2372089c50302be01542f788dd0225047608e807482bf071402a85ef0056057c91e84730a06044c02a8505026d057e03a81c30372494c1e2815e8373070c1e2820300aa065e28286ab2022383c80684b72025057e45d805587a20f54015805508e6065c0dc88dd02bd06e60cb83d107aa00ac02a847308b20f1c01f8c7902be22045d888db00462d4a0cbc055247a0f442ae81970b8e2a020cbc3c70f960fd202ac3d1078e0f540cb81b900a9065e0cb88dd2005083602380e883731e648e84197832e0f541e88054832f400c2d6802b078e157409c925308ce2b6448f845f0806008c56e893e82bf064c0af405587ca3d32015c03f246e083c3e581e500de01540dc820d0a062b1435585ef123a008c01583c90326065c4b1402b80461b440f281390cc227dc46089f50056185c4f241b9958a04e41e283d30d5617bc3308505118227d401589e52012402c80090071daa18540dc420f841a48dc107899d007e427c29781e505520d82107c20d246e0522106c03f046107fe28182c310a9053e02b814e83fb052c4ef41f78c0a00dc31b419d840601d455040e99eee03a40fe81f71efe11d4238843d033a19b4550820c83ef07f40fb847315bd07f60fe8aad1ef603a46ae8d0b03fa30a45ba41fd83fa393c92981f683fb03a47bd8aab0abe03d455882b91e6a2d7479141f79a6203a607481f717de07f40ff8aad0cda08367ac8e4f14920ae47918605006e1f9c3b7880f0fbe406c38241ff83fa3d640fb80e91c9e10f42288f7f0cda12c40748e4f03fa3d642238f75092628f20fec0e91c9e48f455241f783ee48f47bf80e91c9e0b1c79a41f783ee3d62074c03d00de4a0423a8017007a03a45a441f7833a294c1b38d4c82e305c43bc826e83bf42bc17e843a831316dc00c91f305aa062420984dc831347cc16a82770d861b0431086251b5a077c218818883bf0b5420941a7873e026a0cdc6ad0335042e2eb857f154102662db85af0d8e04e404c83cb09f613d4360810b151a069c1258b470a4d042e2db85af0d661b1c09c86bd01321d0c24b83d709f613d42da810b0d8207dc0fe824b21ae3c4c14f823f03bd07f636086c7021616d41eb80990272125c2db85af0d661af43a18851170621940fe81df83be08bc09b41fd84ee1a6a0fbcb9911ba077e7a482c11efd026628083d709f616d42db85af02161b1c09c86c1151a0bec25a80991c5107760868b370321042e0ae810b0d8e04e43608b8b15c1075e25a815c839f0bdc507415d82ba43520e2c3c903871e645d5417d804622e20aecfd51fc605746b883970f963f320aecfe307463f520a9d09b039d04161a4814882071c4c43c40d9808e012a061c2a50c1a0aa205fcea71fae0b1c82f40a1a34205f203dc2d90ea500c61628bd280571df43c240079b9238c40188bb920c22a548318c6b0cae001c1f1905d10f60412003cdc91c6200c45dc9061152a418c3ae90e116d2413c63587610e621d643b28cd9078a417c01580c3007e070c044815d0ffe028405f800300f601bc003805513323b7a061d06320c23724718803117722a543ae90e116d2413c1e2905d20be1d843988da301b2030c0a98c35011103668318553177238c46d18ae904260002015d0631c62417c5dc803120c2372454a85db0ec21d7406c90e10b06169478b86a3201600ac04481030892190c5b9402b977238c46e4803120c22a543b0872b0e6200ac1f181c398664172015ce311b462ba4015800300d5040e398873d02ba040a082ce3120c62a147bf8023011240a4407843d088e417482a906118d62de432b84aa805f00bc0ae8104835b0c74121419b8d6e04fa0c8ce79032239bc1ce8e728323064469c8e791ce60e5c3e58e70832339e41d18e72821713ec25a40c182161662023cced0bde0a1402380c112e20642023c19119da0a1416980cf004617cc201807523e6226c8e290f907f22dfc03083c7079e04a4534865d15de0a7c24989790fc21ee402387ad0aee27b20c3c18712f9064667685ef0046064457780751fb2008c6b7897b043a0f5445741918046266c5d4914b16ed034e33280f30c42189c58840cd81ba1f92009c0050026033406982f3209a0d0c12c40d38322070c17985ef18f2088c0f881e100264134011883f0b4645cc15680ab028a16b42a688e714d2) (ReplayFast.packedGroup 6 0x42405990a30c8a0a7c197802a821301fc2d183c70386071423889ff1ed6033c07482af080502ce03f855d0b5a006418487170165035683a8717060a2962060c07f0b6a03041a4885d11d221741a48023031e258c6278ad903f2246a060c3d50182035442e83490193032445c40d58042030411283c7004603543f8864d16cd0356011855d01520bac1a987d0815308d4074409fa28a45441a0407f80fe0f1c05480d50042081404f822481ab01fc1e381990386015203fc0a9003220e40cc80d500aa0814361818900fe2b640c6409f83320154054809b03121894301809f16b502a60cc80e9021204dc46e80a9079e044c87c8b4d0259044e08481990042087c6a640a982122374054819907f205340a2811313e20f3445386d2829b16348f68edb07b6061c59f4145821204dc0548021044a0214096c97f073a0782089cd1f030e0f6a084c01911ba15741e38109022606dc05c80a900be04b401081c3044904b61fc812d09ba15c445382f8825b41ec11b411391ba00642ae83c7215e27148418005021202a41ea813700be455c89a82ae821323741e383f90aba02a40cc858d131247ac76d8005001a007408489f0815302a42ae83d5078e044446e813707f20f44540822f138242ba088c19901d102a60cc805503320084074813701aa087c87c86e523a202a4865814f045d03560cc8d4c811f0e846f140718a6e07c40e8406d83262d7a010c047004203a2033cb7b15390086105815f048202742eb8b47004216cc2d68c79086a175c03a830b098e07d460d4021848202742eb815f0b5a019c0368f19047e47ac0a681d5004204b2036c0670482100c0af85b500da0f5c1a4822e80db090404e85d7168e100c03883d502b5019e120809d0bae100c0af8c7900ce01b403a823b05b20444089406d80da175c047807123d600541868e3d1ed5023e0bf80d480e3175c02383db03c201c410d824e80db175c5a385ad008e023c0a2805f045e01b41ea88b480cf100c0af85ad07ae019c0478177045d019e27e809d0bae057c63c8047035e08ec16c82df02e6060403341af8bae06bc1078717047909060af8ac30619057e46e888902be082e1e38047041508f603a84b51461044e44a83d502262462099c133071908ee1ac8717061508d655183a3172d044e4de83a3022508c60c183bc845323743414219808e34dc15c8d52834738046b2418f82b647cc10c85c7031e2d8c0d1821f147a3dac339893a8347056c8f9821916c6171c7b580d71829056e51e8033019e3dac06b893b002600cc06785f30e2a2d8c49c85ef0392068c01184030452258c0ad8349049100ce019821985aa28f2019c18f16c600cc10f8219127508a60d687088067063c51e8033044508665b182bf0586092407581a281af035c51e41a383463a620d6c1ad16c6432c01d8a3d019e079459d82d4835b2d8c51e822901ae30c20d1c5891d323a241cb8e92831f01d45b140d7831e00cc0c791f300322d8c49c80752296035c2d1848d1a6a07948658027096a12cc0de871f0076445c4c5418f96c624e48a582d50bde168c25983090daa17e20c2d23d045503ae0f280ea800f001c074414f969a13ac0a741158fd604520b7c18f07b504e6259815c8243068c3b94119922e0b140d640a589b21b6408c4095814a08c404a830d046a0c1c0c18179030a463409c816f00820864090812c812b060c0bc81850462463409c816f0dde05e40b78183046204e404a8b9c846b1c5c0408b910bd6188c315801e8463010408781e504620294929865c84630294020818323422442052c279095a09e40c18041234205bc0528ae5000a1ee425a822905aa0cbc5684229810217ba052c0a9008246840c1813902de05e45a284b5014a2bcc09680bb17ee259c38f8ecd045248641834229860a089426b82731009087613f88468433006414b8a47051a0152013c02703d629aa107c57d041d06d6165907e834f1adc0d3408388c2020a08dc5c7023500860da802083a314ec0e841038c52040a109cb33175d084609c8a22841f26dc3ec41e18046389a0efc2f30fd1076e5e087a683a314ac39241c980ea076c0e2c019007a452c8e8801500a6015c02880a917ee120445b81c91a6a16b42d991eb179608bc25981c51ed50726071805521f247ac117813701d1071606785c7080603a20d8c473130106b60448c1d0566245a07dc0fb081e095a0d0c767203a0dba0cfc19f1d7e3a4c21f8eb2833f416c2268942832f006446e83b70862052c295836b07b6065c3798bf3098a1cfc8d54197876e424402d81b70849052e1db814b10ee27145c283f306da06c480e83d882cf27140c581de82bf2ca42eb4087810e186a02fc05f0685045e2af8b5c822316344b2823e81c7006c02382d5022207a40714111819e004453580e51251038e2d785b7000a0b5402380cf002204e40718aed125207b42b2886b06123e82071c5af0b6e008c00288e312c60b5402380cf002203d409c811112aa28640718929221e07840f689c90aca398c4ad819f17a9041e2068a4480e70b141b14031806201ca008c03d008e089411580cf0022041c18485e503e20b5400d87710769041e023803d04560c1411281e105e6008c0af810712c6011407a8b87032e19fc0b381b90c76072408b82d6832f00f4023822b044a057c083804508de))) (q (q (ReplayFast.packedGroup 6 0xf1c2ae800d00420dc4115810b11110086010833d078e16bc018800d003215742388a8d007e1f2c010833d078e02cc00688891652081a01fc4590aba006402c83f6806300841b683c707a20cf400c855d006213740c483f50cc20a4c2178a6280631f2c2ae8019004216bc19e83c707f200c40068226806315c45968a712359008646e83c7038600c446e80190aba0f440a58021001a08ac033403191ba001c1e8802107aa0f1c2ae90831f86262409b91bd006203ec0fb89a680430f1c2ae800d007e2c14010800703ee23741fc8078807f0f441ea83c711ba00642ae8017210642ba018c3c700321574841876707a20f54018803f06da23745c28141215d00fe1e3855d07a200c41ea908311ba42bc58288f2806315741e3876707a2001c018901d2106003401f836d11ba029c02d852107022eac11580be807f0f442ae8fc321060f1c01f84d1237a138a01fcac507a2003401f821704562222018c019008a03945c288dc800f003401880070aba03341b880910d050336018800d023211c400c800d0062046400380db03fe1b0c3f883c70aba308c3b38167045100c6929855d05d600347d080eb0061024611580af111100c60068c00800f0d9c00680310122001c3414091801a41da018c00d019a00c49298fa08063033431885a318f20064006925300621844023809104560d240e4801380260572066c00d01b607fc08c80cd01ad036e15f82c90321035e00681190b461b0c31987171ed61c8c4bb80cf030a08641d18890819b168c006847108ca2e944dd86c3161a0db409a8349002604e2033c88901f6019a05fc0bf042e2222017d23d005d031e17a86f918fa15ac0ef405d80ba2522050c213178d01962df85bd13f9009e03280268117001c063804524a6022c23980a08117494c0454007818e0674929800720ba035c0664007808a11cc06b9253000e060c4aa817c800f035c2399253008a2b140038c3301d217bc11589b5058a3fb206bc00d0bde044206ac7cf0b4d0336162815c818f03540748047018e409c006822b155e033206ac0c7204e00347e082c31d1503360748047018e409c064c00d0445031e2cd80e9204a17bc09240c394c21ea487b40c1882203a205cc0ab051e208a05ac00d182902264fd890d144100be00680b50362030405a82cf036202e406181b101121574491800d005e0b0c7ef402f836202241e8800d005e0b0c7f5402f836202242ae8371087a0034017802301ba3d02061c3d5001a030c06e8e028187003416780c181ba064205cc1b1078e00343e580b9059e3a5c74f83971d4102e606e8fd2816b0034066855d05d502ce006822a8153025485440a7832e03ea040c9e7109e00c203fc8fd05ee25aa03dcb270375017607f816a80b306f45e584b280a303e40c8402f81b600ba015cb2701e5009e0e9840d212604842b0402187aa15741e892390325005e05c88f3016a295a006c00d07aa01fc060800507a201440158c79004e16cc00b8bab004248e402c8210804301fc060800d000a0f441ea8017175600ac63c802700b2064a006c0c100fe31e4028816300ba0144010807f18f2009c06080050032171c00683f5011a025405381e7148e017c5e8807b054608940638a6880bb0144015807f0042168c06085b30b5a0064184805d010202a41eb80170712035a054c3db03b606b2040c36502521294862881310860544412405d80560c24028807f018216cc0028021096612d427e805d14d2007c8ee81f10ca205ba02ec309096604a425a8019050e109c0f7853502dd0146060800500360f3c1e3800d00fe0f2c0158c79004e030400280e908060144119822f219601660348bd080a301fc06083c700560f2c63c814709921774455402b80fe3dac56180cf00a22064015405180fe3dac0678ac313c100ae015807f010200841ed8225002e2eaa015c07f004231e4040801701a9009e03f802723d6008401585c51ed62e3c437402b804e47ac010807f18f200542d68b4d0bea29a41c5802b175621bc06a8201050e197a015c07f0b5a009c5a685f523d600541c5818e804f01fc0109075004e23ac40b402780fe008483a85c9004e23ac29f402780fe03040138017004241d42d98309100221fc0f491d1037a1a3c0f3402780fe008483a85c9018200645dd80a7004e07944004029878e3b442c685f4801b01fc2e38f6b004200345cc8308801b01fc00b800d23a200742e38f6b004231e40608005061200a425a84b3209601c43228a68805301fc006801723a22eac01085c71ed60c242d985ad043e168c060800500520f2c0c9816502d204c443e4029831604cc48f401d8b1a1eba006c07f0042171c2f98f6b0182001400e800d23d60c241128c7905b2037c1908028803b01fc01082250b8e17cc7b58c79002e0304002811b003a47ac18482d9053a037c014c32f045e032200bc015004200a4005822503d647ac0f981ef00c2017402c8017031e01fc0108a69044a03042d98019213e0f4401586050186087415281ab02f6120c8408351019e02a2015c07f18f203040028bd106420cbc1cc40298056014403f80290611014603f8021043e16b406085b30056015c00c8005060a03f485185f9053e1b5402f832f09662892015c05100fe008410f8d3500ae014c00a800b018200142ae909f18f2168c2fc91eb091a) (ReplayFast.packedGroup 6 0x79421c892d033e002c02687810bb62bf201ac6270c5243ec0198371031d00ce3898529198e2214027401380261b143148005021a140c0028629166d004e0198035000a216c01380ff0c42189c009801f001201c42dd86c5099e18a4309869700c20cb446e803f0a2e1f6c3eb87450f861efc3d287c511b2114c20a8063140e27ec4fc89fd01862b541d5837308562c9450180a51401018e20a85170fae1e9408680ab00c60a3c02c882714560fac8c2837307562c942158a4080c702ac0a98516807f001400986270c4201c40048035006628141988a2909ea020c01f82f30622018c6098a3a80c704bc013403f8012007c406807111ba00fa030c85b080225cc20280ff0a2e1f6c3eb87dd0f7e1e9484c845512de25d44b48065151e034419d8550806700d431086270026007c00480710b76133c01380050c26228c42d80ff11a2234c46e86fd11862324388851702aa02c43ed87d7118a2ed43df87a506e6114c1f48415075610ac5928033119d00d644e86210c4e004c00f800900e216ec267800503c600d4481890511f623fc0e9871101720d140558060806b18843138013003e24dc0e5832d066e18843138013003e01c40f180090d8a133c01a406187362ed201ac935113a2494420892b0e22018a018c0050c520432009c6270d5e1c4c09f80750c92055c1c786c10d8a009c3108629000a25b438e822d0b2e08e401a8bf900260cdc03f81dc8027258c4e1834d1172238c4e389cf13a202ac08f813d02ea004c3e38122804f018438980270c520e3c0188061004e055c05940278c521884313801f146a28cc388800910be00144658b37004e24ba031c5330a35001e3108627000d018600286290d161ac408680a680af00ac02a4019860a1472003c0070031013e313807a802b00540a74039881e102c4684033882e2332017c47f06a6120a005c0070016003401780330072008c023813704463b3402782d50176022a027c00d008e088c8d680070456072402786770d720ccc07140398066001c00580390ab6420c41c85111312015c1eb80e914f204da02bc02f019a015c003800b007201e4416809c80730034019806d0ced00ce0178061000e002c80e84f3017600cc031803900db01e4074800d142635340e4870e8073001c01189d5102204dc2ba803920c100ce03080070016407401784f301760b540194061805e002c003800d017e088c766806100da156c019802312b604dc32c406180c2001c0448023026e00bc00680bf04463b3400581c901170034036855b0c710226017800d017e088c766800b00da156c064406d800e16e484187f280c7001c4394061801a08ac05f403380f222aa017c02f0016001c0198023026e063c1b383d50aba0f44045898911e620a2017c02f004600ce0748021031d00be01783d5035900be00381370016063c1b383d101160d24036400b801a02fc115800700c2008c09b800d017e088c044800b000a018c019802f0cb2256a031c063004627541b9895b17aa238c1d3406180f201840c74079804203a2030c5af0b6e003405f8223235a01e400280990112001c02a80610f6600343a04061801a088c2b88a5d00c246b40038a81016a435c14f8340811316dc003800d0d86026c0d38605019e01542e98189177a0582005c0bf001a1c4c11185b70b5e02340058088817f011c05f40c9819208aa066c0e900423532064c1c913cd02fe074800702bd02d62e981cc804b2be40fe401180220092059c51102b902b608388d28153039405440a7966e286c2814019803215e2015c019005501ee00c807a813b00640d040918032034a046c0190381022600c8a8c80f30064449407580322caa038c0191389019e00c8af680b702043a04059880a217c04481010e5100e640886191061007601c869d08960072024c00f136900fe4b98a29015a1cd2018c1cf125d00a61628f948043001c010401d80921f5200bc471022d004e1a78170801f17bc003c00f000e247c1e3818e801f0ffc0078007002600bc0c74013801a001c49c811d001f0034115820c80171ab40e34007803a00a403a8013002e0034766838701de2b14005800f068e001a009c01300ea005c006803108e63b34103809d0c7100a600b8013001a007403a802908e200c676680ee8053004c00e80750ab6005c2da800d16120d2c3198adb07163dac005874d03f5007600b800d03b1005e009800d0b8e007402b807523a200a42b891ad005e3dac63c8a6906ba30c421e80170c0a435c8478031004629d2018d08f040622e410a8bed11060e743704017801a004c00e80290b6a171c63c8c3103ca432c1ae91ad005e015c8e88017020900be031802e805302d400ec0b30b8e003400e8f5701de175c1ea83c7008e3dac2d1808d01d206f41be88ed0db622c200ec013001a0ecc32d90f909320dfc39b82ed238a0a7c5344013801a2fa400991ad0191004e0068029070e2e6400e8013003201c486290d704aa183c01885430b1602340db917d055500c600685a31706156c0a4822a80530034064857100c246b47669261091e02ec014808d0cba006400691d10bbe423c0eb4013802600345f44013801a03248d68013091e43145ad83c702ba0f0c73140139d9a171c24e87b3001a004c1a4401789fa006416680170236295c1fd85e30cde121c92d84848043)) (q (ReplayFast.packedGroup 6 0x3a401c80348007002c00180071416008401d802300de00c400a85d30c5d001e0018023010a0002001c023000600cc00689f08007002400180071142293c011801700660ae4013400d8a0a00340174033932e14140018158805f008c00b80090276453a003c02f000e00243368505132e15ec34981590a2200cc115812b044500ce0ef8275018d00be00180090f0e265c28286570046005c0ac8027001a00bc2fd888713e2213409d8357186e03543c840278046009a017c59b110e00bc845843d0b36112c01e8033006e06cc05e403d8b3630da01bc59b07423142019c0231bd209944778f4c805f422c2cd8a4f08a2221a013c2631bb90036006802180460002006c023002e1f2c62880e904c60e5c6f24009801638da001c009000a003400180331036008c060805c801b00140118021001a01e450580870a090036011800900420b0c00282c91e5e003450585050146252a010c023001203d400280370d8601f4448826304a20ae47728ddd0146021c6a983a11485002600280090042004401740218012008c0c8802105620afc72280370a0500864988009801a002452780090046003400b800504a2390405180871765002600280270011004600290b90013000c086400181d23534010814300220004004801f185a2e5a004c0e91a9a008400081a3001100066a68143002203a40108017074637b4062803d0aa6007c05780011cad00f607483a3028635340108011003e395c1678c2d1f2900466178010801f003c0764035801e02b2019c00f0f0100ae00781368053003c16a4027804a494c3dc88aa802300440098029004e007455140278022004c013801d172d00a61e481c3006100460078013001a03a4008802b026d0046008804307920f4c84f8483006203c44f84011801e0f4c5c680e906d628d40088aa28027047400980291e79004e00780af045626d407480118042176400b4003801600140508033002600441b684fb00164484012800313e201a403787cb1412014c4ff4033802600444f38927008d004e008800508e6004c017cbe9238608aa009c00f002211cc23384fb000a066401787d08023002c008888d09f611fc13c83e2802300cc00880e71f3a00d2008c4fb00162a9c00980050dba00f401a890913ce025c008403d801e066455d403580162382019c00b1f7d00960078198802713c4009800b0da1004e005800f006600fc0cc8013004a00d401e403f820600cc002803f0023008c5c38963209a0044028403f80be0c3c019843d0026009401a845d0102207a01ec05f061e117421e8d1f103d00ce2788032806b13c43188033a43a017a012c4f1004a1d0400686d0804b1a24278809f002613c428a80930d2211743e8401389e227c401283b70061000e7ca803300263d92000c263150a25840008761000603e4395806a806703a47ca83a3072e35a43e58af48063003c02a402d8082007413c802d01d2468402d800f04f2010408780e1019605e420c80050c660d2c07b8c0f034a237405d83f114fa28540938223133500b613c8041234209e4118804117ee007433a8720803b1ee400e8bef186600b456c800d002e00c41318887127a482a018c7b9003a2fbc61980311eca0b2c0758f428063203c21e8c04805b00f4006809500560434576802c803b003400b87b9003e010404a802b186a0434576801d005b10f44078984803b025441080a90f7226144ab802d14ca00c415d801d1dc900c63dc81a8805b06d456882b51839007e00b801f0062184c16282cb005a349c4268ddf1bc230a409d8de31bd6112c00e880f1b8e08240df8dc2805b00c415d8613005a30a4794802716dd00b601882bb058a3b3c01682030bae300c5ee402d803e00c40168017150a1d74870875f0f9e1d843c982cb0c26154c671894b0276242c34e8aa9016e1ff47b089850a4a15d421b89410c3d00c60188d69004e3e52018d2531a99007e00b8263003e1e1c4a38220803f184c00b920b017a098c4268c29011d005e7c9801f1ace005c7c48ad91eda30cc1c98f62805702540208d1f00ee282a00fc017003e3d8c9298f97008a3e2423982bb23423caa00fc3a11f25005e7c98017003e253200bc0171f11009e1d180e8802f009c72c82cf00fa005c7cb40279e7e0b0c72c401f9f12007c72c923d059e3e5a00fcf631f26004e1ce80e8801308ac0578048800f002c00f80070cda08ac0578031002618843138629000a1c4c01386cf0a2200dc0048195018e0642013c01f000e19b411580af0062009c31480050d621a2c19581150a05001e0188013004e189c314800b00561ac4003804701b2161457e40078c4e00ac033868b0d62007c0058031000e004c0138629000a08940f68059009a1614025402b803e002c00380130c4e18a438986cf006a00fc01982030456089416a866502ae071c2c2802b1fc205b2019c01300161c4c3678007008e00cc33280568067011c00f800b0062001c3148005015e00cc0ca8858807f004c00f800b0e261b3c0488c00806b00c4003801f0026009c57e80470456024402640338f02394a00fc01f000a00cc331819b247a004c44b83e280671bcc00f923d0066063a00fc013006a1884313801f0012009c3148005021a00fc026c2d515f900fe313862906e100d6313862906e2003c0028629006a0434013801302ae) (ReplayFast.packedGroup 2 0x240038025000e003c067800b170e008c00d800517aa00ac4b18711000205545d081b90032000a005c2670051000607c83010001000e00189c2800305740c880010022006a000c01d14a600344a38001001600b400f400d803a02bc0008003002601cc5f5400183660002004c047000f))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27826 : (runProg 6 (evenMask 217) (s27826,get4 s27826 0) p27826).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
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
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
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
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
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
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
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
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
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
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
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
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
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
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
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
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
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
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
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
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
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
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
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
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6649 := (m.poolC false [39, 57] [30] 0 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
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
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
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
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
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
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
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
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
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
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h18 h26 h32 h36 h44 h72 h76 h82 h86 h88 h90 h96 h100 h102 h104 h112 h116
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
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
  have u15 := Z724
  have u79 := Z725
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s27826 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3831,(R Z7705 u104 104),(R u1 Z4 1)⟩,⟨Z969,(R (R Z5458 u32 32) u96 96),Z969,Z969⟩,⟨(R u36 Z2036 36),(R Z6432 u44 44),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u113 Z2943 113),Z6980,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u1 Z213 1),Z4638,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1180 u88 88),(R Z5942 u116 116),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2184,Z6580,Z2184,Z2184⟩,⟨(R u63 Z3128 63),(R Z7121 u104 104),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u26 Z478 26),(R Z4914 u76 76),(R u26 Z478 26),(R u26 Z478 26)⟩,⟨(R u26 Z1410 26),Z6088,(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R u102 Z2394 102),(R Z6684 u44 44),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u127 Z3261 127),Z7440,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z713,Z5169,Z713,Z713⟩,⟨Z1809,Z6290,Z1809,Z1809⟩,⟨(R u49 Z2706 49),(R Z6836 u116 116),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3578,(R Z7553 u88 88),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3881,(R (R Z7749 u44 44) u104 104),(R u65 Z30 65)⟩,⟨(R (R Z1017 u82 82) u88 88),(R (R Z5660 u32 32) u96 96),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2108,(R Z6474 u44 44),Z2108,Z2108⟩,⟨Z2992,(R Z7002 u104 104),Z2992,Z2992⟩⟩,⟨⟨(R Z272 u38 38),(R (R Z4750 u72 72) u76 76),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1277,Z5992,Z1277,Z1277⟩,⟨Z2237,Z6607,Z2237,Z2237⟩,⟨Z3196,(R Z7149 u116 116),Z3196,Z3196⟩⟩,⟨⟨(R u79 Z550 79),(R (R (R Z4948 u76 76) u86 86) u112 112),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1495,Z6126,Z1495,Z1495⟩,⟨(R u49 Z2510 49),Z6711,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3321,(R Z7491 u88 88),Z3321,Z3321⟩⟩,⟨⟨(R u15 Z734 15),(R Z5205 u86 86),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u36 Z1834 36),(R Z6339 u116 116),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨Z2775,(R Z6867 u104 104),Z2775,Z2775⟩,⟨Z3666,Z7577,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4079 u32 32) u76 76) u96 96),(R (R Z7777 u44 44) u104 104),(R u65 Z66 65)⟩,⟨(R Z1072 u86 86),(R (R Z5744 u32 32) u96 96),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2142,(R Z6524 u116 116),Z2142,Z2142⟩,⟨(R u63 Z3031 63),(R Z7068 u88 88),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z357,(R (R Z4796 u72 72) u86 86),Z357,Z357⟩,⟨(R u26 Z1301 26),(R Z6018 u116 116),(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨Z2326,(R (R Z6634 u44 44) u104 104),Z2326,Z2326⟩,⟨Z3220,Z7169,Z3220,Z3220⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z5032 u76 76) u112 112),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R (R (R Z1547 u86 86) u90 90) u96 96),(R Z6151 u44 44),(R (R (R Z1547 u86 86) u90 90) u96 96),(R (R (R Z1547 u86 86) u90 90) u96 96)⟩,⟨(R u113 Z2538 113),Z6767,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3432,(R Z7511 u88 88),Z3432,Z3432⟩⟩,⟨⟨(R u79 Z753 79),(R Z5307 u112 112),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1911,(R Z6370 u88 88),Z1911,Z1911⟩,⟨(R u63 Z2826 63),Z6900,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3716,(R Z7645 u104 104),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4290 u86 86),(R (R Z7831 u104 104) u116 116),(R u65 Z130 65)⟩,⟨(R u18 Z1094 18),(R Z5833 u112 112),(R u18 Z1094 18),(R u18 Z1094 18)⟩,⟨Z2168,Z6556,Z2168,Z2168⟩,⟨(R Z3097 u44 44),Z7097,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4882 u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1376,Z6060,Z1376,Z1376⟩,⟨Z2364,(R Z6655 u44 44),Z2364,Z2364⟩,⟨(R u63 Z3242 63),(R (R Z7389 u44 44) u116 116),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z691,Z5066,Z691,Z691⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6242,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2593 u82 82) u116 116),(R (R Z6801 u44 44) u88 88),(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,⟨Z3495,(R (R Z7528 u88 88) u116 116),Z3495,Z3495⟩⟩,⟨⟨Z917,(R Z5398 u86 86),Z917,Z917⟩,⟨(R u102 Z1975 102),(R Z6399 u88 88),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z2877,(R Z6948 u88 88),Z2877,Z2877⟩,⟨Z3763,(R Z7678 u44 44),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3854,(R Z7716 u104 104),(R (R u1 Z18 1) u17 17)⟩,⟨(R u18 Z973 18),(R (R Z5462 u32 32) u96 96),(R u18 Z973 18),(R u18 Z973 18)⟩,⟨Z2040,(R Z6439 u116 116),Z2040,Z2040⟩,⟨(R u113 Z2953 113),Z6984,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4678 u112 112),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1186,Z5960,Z1186,Z1186⟩,⟨Z2189,Z6588,Z2189,Z2189⟩,⟨(R u127 Z3153 127),Z7128,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z4924 u76 76),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),Z6098,(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6691 u116 116),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3266 63),(R Z7446 u104 104),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z717,Z5178,Z717,Z717⟩,⟨(R Z1813 u100 100),Z6298,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2731 113),Z6842,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3613,(R (R Z7559 u44 44) u88 88),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z35,(R Z4000 u72 72),(R Z7753 u104 104),Z35⟩,⟨(R (R Z1021 u88 88) u116 116),(R (R (R Z5728 u32 32) u96 96) u112 112),(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨Z2113,Z6488,Z2113,Z2113⟩,⟨Z3003,(R (R Z7017 u44 44) u104 104),Z3003,Z3003⟩⟩,⟨⟨(R (R Z294 u72 72) u86 86),(R Z4763 u72 72),(R (R Z294 u72 72) u86 86),(R (R Z294 u72 72) u86 86)⟩,⟨(R Z1285 u90 90),Z5998,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2271,(R Z6612 u44 44),Z2271,Z2271⟩,⟨Z3201,(R (R Z7155 u104 104) u116 116),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z557 79),(R Z4988 u76 76),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1500,Z6132,Z1500,Z1500⟩,⟨(R u49 (R Z2524 u17 17) 49),Z6719,(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨Z3325,(R (R Z7498 u88 88) u116 116),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z5247 u32 32) u96 96),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R (R u36 Z1844 36) u44 44),Z6346,(R (R u36 Z1844 36) u44 44),(R (R u36 Z1844 36) u44 44)⟩,⟨(R Z2779 u38 38),(R (R Z6875 u44 44) u116 116),(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3684,Z7584,Z3684,Z3684⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4146 u32 32) u96 96),(R Z7789 u44 44),Z88⟩,⟨Z1078,(R (R (R Z5749 u32 32) u96 96) u112 112),Z1078,Z1078⟩,⟨Z2146,Z6535,Z2146,Z2146⟩,⟨(R u127 Z3050 127),(R Z7084 u88 88),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z369,(R (R (R Z4851 u32 32) u72 72) u96 96),Z369,Z369⟩,⟨(R u26 (R u18 Z1305 18) 26),Z6026,(R u26 (R u18 Z1305 18) 26),(R u26 (R u18 Z1305 18) 26)⟩,⟨Z2344,(R Z6639 u104 104),Z2344,Z2344⟩,⟨Z3224,Z7296,Z3224,Z3224⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z5038 u76 76) u112 112),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R (R (R Z1552 u86 86) u90 90) u96 96),Z6156,(R (R (R Z1552 u86 86) u90 90) u96 96),(R (R (R Z1552 u86 86) u90 90) u96 96)⟩,⟨(R u49 Z2543 49),Z6783,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3452,(R (R Z7515 u88 88) u104 104),Z3452,Z3452⟩⟩,⟨⟨(R u15 Z759 15),(R (R (R Z5352 u32 32) u86 86) u96 96),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u102 Z1957 102),(R (R Z6376 u88 88) u104 104),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u127 Z2841 127),Z6934,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3742,Z7651,Z3742,Z3742⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),(R (R Z4326 u32 32) u96 96),Z7839,(R u36 Z161 36)⟩,⟨Z1130,(R Z5843 u112 112),Z1130,Z1130⟩,⟨Z2172,Z6563,Z2172,Z2172⟩,⟨Z3109,(R Z7104 u116 116),Z3109,Z3109⟩⟩,⟨⟨(R u65 Z446 65),(R Z4888 u72 72),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1387,Z6067,Z1387,Z1387⟩,⟨(R Z2372 u38 38),Z6660,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R u127 Z3249 127),(R Z7400 u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z695,(R (R Z5091 u32 32) u96 96),Z695,Z695⟩,⟨(R Z1737 u38 38),Z6250,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2632 113),(R Z6805 u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3501,(R (R Z7534 u44 44) u88 88),Z3501,Z3501⟩⟩,⟨⟨Z948,(R (R Z5404 u86 86) u112 112),Z948,Z948⟩,⟨Z2001,Z6408,Z2001,Z2001⟩,⟨Z2884,(R (R Z6954 u44 44) u88 88),Z2884,Z2884⟩,⟨Z3774,(R Z7682 u116 116),Z3774,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3862,(R Z7725 u44 44),(R u65 Z22 65)⟩,⟨(R u18 Z981 18),(R (R (R Z5604 u32 32) u96 96) u112 112),(R u18 Z981 18),(R u18 Z981 18)⟩,⟨Z2050,Z6448,Z2050,Z2050⟩,⟨Z2961,Z6988,Z2961,Z2961⟩⟩,⟨⟨(R u65 Z238 65),(R Z4710 u112 112),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1194,(R Z5974 u88 88),Z1194,Z1194⟩,⟨(R Z2214 u44 44),Z6594,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3164 127),Z7133,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z510 u90 90),(R Z4931 u76 76),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1471,Z6110,Z1471,Z1471⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6698,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3272 63),Z7459,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z721,(R Z5187 u112 112),Z721,Z721⟩,⟨(R u36 Z1819 36),Z6314,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u113 Z2739 113),Z6846,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3637,(R Z7563 u88 88),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),(R Z4020 u72 72),(R Z7759 u44 44),(R u18 (R u1 Z41 1) 18)⟩,⟨(R Z1044 u17 17),(R (R Z5733 u32 32) u96 96),(R Z1044 u17 17),(R Z1044 u17 17)⟩,⟨Z2121,Z6500,Z2121,Z2121⟩,⟨(R Z3013 u90 90),(R Z7021 u104 104),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u15 Z320 15),(R (R (R Z4773 u32 32) u72 72) u96 96),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u26 (R u18 Z1290 18) 26),(R Z6003 u104 104),(R u26 (R u18 Z1290 18) 26),(R u26 (R u18 Z1290 18) 26)⟩,⟨(R (R Z2292 u76 76) u100 100),(R Z6620 u116 116),(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨Z3210,Z7159,Z3210,Z3210⟩⟩,⟨⟨(R Z588 u44 44),(R (R (R Z5006 u32 32) u76 76) u96 96),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1508,Z6140,Z1508,Z1508⟩,⟨(R u113 Z2528 113),(R Z6726 u44 44),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3378,(R Z7502 u88 88),Z3378,Z3378⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z5263 u32 32) u96 96),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1894 u38 38),(R Z6354 u88 88),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2790,(R Z6882 u116 116),Z2790,Z2790⟩,⟨Z3692,Z7610,Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4256 u86 86),Z7817,(R u65 Z115 65)⟩,⟨(R u18 Z1083 18),(R Z5819 u112 112),(R u18 Z1083 18),(R u18 Z1083 18)⟩,⟨Z2156,(R Z6542 u104 104),Z2156,Z2156⟩,⟨(R u127 Z3061 127),(R Z7089 u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z377,(R (R (R (R Z4855 u32 32) u72 72) u96 96) u112 112),Z377,Z377⟩,⟨Z1341,Z6031,Z1341,Z1341⟩,⟨Z2349,(R (R Z6644 u104 104) u116 116),Z2349,Z2349⟩,⟨Z3228,(R Z7338 u44 44),Z3228,Z3228⟩⟩,⟨⟨(R u79 Z660 79),(R Z5044 u76 76),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6162,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2547 49),Z6791,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3463,(R (R Z7519 u88 88) u116 116),Z3463,Z3463⟩⟩,⟨⟨(R u15 Z765 15),(R (R (R Z5368 u32 32) u86 86) u96 96),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u102 Z1967 102),(R (R Z6384 u44 44) u88 88),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u127 Z2850 127),(R Z6939 u104 104),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3747,(R Z7662 u44 44),Z3747,Z3747⟩⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u100 100),(R (R Z4470 u32 32) u96 96),(R Z7850 u116 116),(R (R Z190 u72 72) u100 100)⟩,⟨Z1154,(R Z5849 u112 112),Z1154,Z1154⟩,⟨Z2176,Z6568,Z2176,Z2176⟩,⟨(R Z3118 u116 116),Z7109,(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4897 u72 72),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1393,(R Z6074 u104 104),Z1393,Z1393⟩,⟨Z2380,Z6670,Z2380,Z2380⟩,⟨(R u127 Z3253 127),(R (R Z7406 u44 44) u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z703,(R (R Z5141 u32 32) u96 96),Z703,Z703⟩,⟨(R Z1762 u100 100),Z6262,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2636 113),(R Z6824 u44 44),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3524,(R (R Z7539 u88 88) u104 104),Z3524,Z3524⟩⟩,⟨⟨Z952,(R Z5411 u86 86),Z952,Z952⟩,⟨Z2019,Z6414,Z2019,Z2019⟩,⟨(R (R Z2909 u88 88) u104 104),(R Z6958 u88 88),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩,⟨Z3814,(R Z7690 u104 104),Z3814,Z3814⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3874,(R Z7736 u44 44),(R u65 Z26 65)⟩,⟨(R u18 Z985 18),Z5650,(R u18 Z985 18),(R u18 Z985 18)⟩,⟨Z2095,Z6460,Z2095,Z2095⟩,⟨(R u26 Z2978 26),(R Z6994 u104 104),(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨Z261,(R (R Z4734 u72 72) u76 76),Z261,Z261⟩,⟨Z1235,Z5987,Z1235,Z1235⟩,⟨Z2224,Z6600,Z2224,Z2224⟩,⟨Z3189,(R Z7138 u104 104),Z3189,Z3189⟩⟩,⟨⟨(R u15 Z519 15),(R Z4936 u76 76),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1481,Z6118,Z1481,Z1481⟩,⟨(R Z2477 u44 44),(R Z6704 u116 116),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R (R Z3316 u96 96) u112 112),(R Z7481 u44 44),(R (R Z3316 u96 96) u112 112),(R (R Z3316 u96 96) u112 112)⟩⟩,⟨⟨(R u15 Z727 15),(R Z5196 u86 86),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u36 Z1825 36),(R Z6330 u44 44),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2750,(R Z6853 u116 116),Z2750,Z2750⟩,⟨Z3656,Z7567,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),(R Z4044 u72 72),(R Z7763 u116 116),(R u18 (R u1 Z45 1) 18)⟩,⟨Z1064,(R (R Z5737 u32 32) u96 96),Z1064,Z1064⟩,⟨Z2134,Z6512,Z2134,Z2134⟩,⟨(R Z3017 u90 90),(R Z7034 u116 116),(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R u79 Z344 79),(R (R (R (R Z4788 u32 32) u72 72) u86 86) u96 96),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u26 (R u18 Z1296 18) 26),(R Z6011 u44 44),(R u26 (R u18 Z1296 18) 26),(R u26 (R u18 Z1296 18) 26)⟩,⟨Z2300,Z6628,Z2300,Z2300⟩,⟨Z3215,(R (R Z7164 u44 44) u116 116),Z3215,Z3215⟩⟩,⟨⟨Z618,(R (R (R Z5010 u32 32) u76 76) u96 96),Z618,Z618⟩,⟨(R u26 Z1518 26),Z6146,(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨(R u113 Z2532 113),Z6736,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3397,(R (R Z7507 u44 44) u88 88),Z3397,Z3397⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z5267 u32 32) u96 96),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u102 Z1900 102),(R Z6363 u88 88),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R Z2801 u86 86),(R Z6894 u104 104),(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3703,(R Z7636 u104 104),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z4271 u32 32) u86 86) u96 96),(R (R (R Z7824 u44 44) u104 104) u116 116),(R u65 Z126 65)⟩,⟨(R u18 Z1089 18),(R Z5828 u112 112),(R u18 Z1089 18),(R u18 Z1089 18)⟩,⟨Z2164,Z6548,Z2164,Z2164⟩,⟨Z3086,(R Z7093 u88 88),Z3086,Z3086⟩⟩,⟨⟨(R u1 Z414 1),(R Z4876 u72 72),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1369,Z6043,Z1369,Z1369⟩,⟨Z2355,(R Z6649 u104 104),Z2355,Z2355⟩,⟨(R u63 Z3237 63),Z7351,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z684,(R (R Z5053 u76 76) u112 112),Z684,Z684⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6167,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 (R u18 Z2551 18) 49),(R Z6796 u88 88),(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,⟨Z3488,(R (R Z7524 u88 88) u104 104),Z3488,Z3488⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R (R Z5372 u32 32) u86 86) u96 96),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R (R u102 Z1971 102) u104 104),(R Z6394 u88 88),(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨Z2871,Z6944,Z2871,Z2871⟩,⟨Z3759,(R (R Z7670 u104 104) u116 116),Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z194,(R (R Z4542 u32 32) u96 96),Z194,Z194⟩,⟨Z1174,(R Z5864 u112 112),Z1174,Z1174⟩,⟨Z2180,(R Z6574 u104 104),Z2180,Z2180⟩,⟨(R Z3122 u116 116),(R Z7115 u116 116),(R Z3122 u116 116),(R Z3122 u116 116)⟩⟩,⟨⟨(R u26 Z471 26),(R (R Z4905 u76 76) u86 86),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨(R u26 Z1398 26),(R Z6082 u44 44),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨Z2384,(R (R Z6679 u44 44) u116 116),Z2384,Z2384⟩,⟨(R u127 Z3257 127),(R Z7429 u44 44),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z708,(R (R Z5147 u32 32) u96 96),Z708,Z708⟩,⟨(R u36 Z1772 36),(R Z6276 u44 44),(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨Z2669,Z6829,Z2669,Z2669⟩,⟨Z3540,(R (R Z7548 u88 88) u104 104),Z3540,Z3540⟩⟩,⟨⟨Z964,(R (R Z5432 u32 32) u96 96),Z964,Z964⟩,⟨(R Z2027 u104 104),(R Z6423 u104 104),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u49 Z2920 49),Z6973,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3826,(R Z7698 u104 104),Z3826,Z3826⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3832,(R (R Z7713 u44 44) u104 104),(R u1 Z8 1)⟩,⟨Z970,(R (R Z5459 u32 32) u96 96),Z970,Z970⟩,⟨(R u36 Z2037 36),Z6434,(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R u113 Z2946 113),Z6981,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z221 65),Z4640,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1181,Z5955,Z1181,Z1181⟩,⟨Z2185,(R Z6583 u44 44),Z2185,Z2185⟩,⟨(R u63 Z3140 63),(R Z7123 u44 44),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z481,(R (R Z4917 u76 76) u112 112),Z481,Z481⟩,⟨Z1414,(R Z6091 u116 116),Z1414,Z1414⟩,⟨(R Z2397 u112 112),(R Z6686 u44 44),(R Z2397 u112 112),(R Z2397 u112 112)⟩,⟨(R u127 Z3262 127),(R Z7441 u116 116),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨Z714,(R Z5174 u112 112),Z714,Z714⟩,⟨Z1810,Z6292,Z1810,Z1810⟩,⟨(R u49 Z2707 49),Z6837,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3589,(R Z7556 u88 88),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3885,(R Z7750 u104 104),(R u65 Z31 65)⟩,⟨(R (R (R Z1018 u82 82) u88 88) u116 116),(R (R Z5662 u32 32) u96 96),(R (R (R Z1018 u82 82) u88 88) u116 116),(R (R (R Z1018 u82 82) u88 88) u116 116)⟩,⟨Z2109,(R Z6476 u44 44),Z2109,Z2109⟩,⟨Z2994,(R Z7004 u44 44),Z2994,Z2994⟩⟩,⟨⟨(R Z273 u38 38),(R (R (R Z4757 u32 32) u72 72) u96 96),(R Z273 u38 38),(R Z273 u38 38)⟩,⟨Z1280,Z5994,Z1280,Z1280⟩,⟨Z2238,Z6608,Z2238,Z2238⟩,⟨Z3197,Z7151,Z3197,Z3197⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4951 u76 76) u86 86),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1496,Z6128,Z1496,Z1496⟩,⟨(R u49 Z2514 49),Z6712,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3322,(R (R Z7494 u88 88) u104 104),Z3322,Z3322⟩⟩,⟨⟨(R u15 Z735 15),(R Z5206 u86 86),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u36 Z1837 36),(R Z6340 u116 116),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R Z2776 u38 38),(R Z6868 u104 104),(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3670,Z7578,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4080 u32 32) u76 76) u96 96),(R (R Z7779 u104 104) u116 116),(R u65 Z68 65)⟩,⟨(R Z1074 u86 86),(R (R Z5746 u32 32) u96 96),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2143,Z6530,Z2143,Z2143⟩,⟨(R u63 Z3037 63),Z7081,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z365,(R (R (R Z4802 u32 32) u72 72) u96 96),Z365,Z365⟩,⟨(R u26 (R u18 Z1302 18) 26),(R Z6019 u116 116),(R u26 (R u18 Z1302 18) 26),(R u26 (R u18 Z1302 18) 26)⟩,⟨Z2327,(R (R Z6635 u44 44) u104 104),Z2327,Z2327⟩,⟨Z3221,(R Z7170 u116 116),Z3221,Z3221⟩⟩,⟨⟨(R u79 Z646 79),(R Z5034 u76 76),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R (R (R Z1548 u86 86) u90 90) u96 96),(R Z6152 u44 44),(R (R (R Z1548 u86 86) u90 90) u96 96),(R (R (R Z1548 u86 86) u90 90) u96 96)⟩,⟨(R u113 Z2540 113),(R Z6776 u116 116),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3433,(R Z7512 u88 88),Z3433,Z3433⟩⟩,⟨⟨(R u79 Z754 79),(R (R (R Z5316 u32 32) u86 86) u96 96),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1923,(R Z6372 u88 88),Z1923,Z1923⟩,⟨(R u127 Z2834 127),(R Z6918 u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3719,Z7646,Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z141,(R Z4292 u86 86),(R Z7832 u104 104),Z141⟩,⟨(R u18 Z1095 18),(R Z5834 u112 112),(R u18 Z1095 18),(R u18 Z1095 18)⟩,⟨Z2169,(R Z6559 u116 116),Z2169,Z2169⟩,⟨Z3100,Z7098,Z3100,Z3100⟩⟩,⟨⟨(R u65 Z437 65),(R Z4884 u72 72),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1377,Z6062,Z1377,Z1377⟩,⟨Z2367,(R Z6656 u44 44),Z2367,Z2367⟩,⟨(R u63 Z3244 63),(R Z7395 u116 116),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z692,(R (R (R Z5077 u32 32) u86 86) u96 96),Z692,Z692⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6244,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2594,(R Z6802 u88 88),Z2594,Z2594⟩,⟨Z3496,(R Z7529 u88 88),Z3496,Z3496⟩⟩,⟨⟨(R Z938 u17 17),(R (R Z5399 u86 86) u112 112),(R Z938 u17 17),(R Z938 u17 17)⟩,⟨(R (R u102 Z1976 102) u104 104),Z6402,(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨Z2878,(R Z6949 u88 88),Z2878,Z2878⟩,⟨Z3764,(R (R Z7679 u44 44) u116 116),Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3858,(R Z7717 u104 104),(R u65 Z19 65)⟩,⟨(R u18 Z974 18),(R (R Z5463 u32 32) u96 96),(R u18 Z974 18),(R u18 Z974 18)⟩,⟨(R u36 Z2047 36),(R Z6440 u116 116),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u113 Z2955 113),(R Z6985 u104 104),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4680 u112 112),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1188,Z5968,Z1188,Z1188⟩,⟨Z2204,(R Z6590 u116 116),Z2204,Z2204⟩,⟨(R u127 Z3154 127),(R Z7130 u104 104),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R Z507 u76 76),(R (R (R Z4926 u32 32) u76 76) u96 96),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R (R Z1444 u76 76) u90 90),Z6099,(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6692 u116 116),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3267 63),(R Z7450 u116 116),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z718,(R Z5183 u112 112),Z718,Z718⟩,⟨(R Z1814 u100 100),Z6310,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2732 113),(R Z6843 u44 44),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3620,(R (R Z7560 u44 44) u88 88),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4006 u32 32) u72 72) u96 96),Z7755,(R u1 Z36 1)⟩,⟨(R (R (R Z1022 u82 82) u88 88) u116 116),(R (R Z5729 u32 32) u96 96),(R (R (R Z1022 u82 82) u88 88) u116 116),(R (R (R Z1022 u82 82) u88 88) u116 116)⟩,⟨Z2115,Z6490,Z2115,Z2115⟩,⟨Z3005,(R Z7018 u104 104),Z3005,Z3005⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4764 u72 72) u112 112),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1286 u90 90),Z5999,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R (R Z2289 u100 100) u112 112),Z6615,(R (R Z2289 u100 100) u112 112),(R (R Z2289 u100 100) u112 112)⟩,⟨Z3203,(R Z7156 u104 104),Z3203,Z3203⟩⟩,⟨⟨(R Z562 u76 76),(R (R (R Z4991 u32 32) u76 76) u96 96),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u26 Z1505 26),Z6135,(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨(R u113 Z2525 113),Z6720,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3357,(R Z7499 u88 88),Z3357,Z3357⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z5260 u32 32) u96 96),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1871,Z6348,Z1871,Z1871⟩,⟨Z2781,(R Z6878 u116 116),Z2781,Z2781⟩,⟨Z3686,Z7587,Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4174 u112 112),(R Z7794 u116 116),(R u1 Z91 1)⟩,⟨Z1080,(R (R Z5750 u32 32) u96 96),Z1080,Z1080⟩,⟨Z2153,Z6536,Z2153,Z2153⟩,⟨(R u127 Z3051 127),(R Z7085 u88 88),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z372,(R (R (R Z4852 u32 32) u72 72) u96 96),Z372,Z372⟩,⟨(R u26 (R u18 Z1306 18) 26),Z6027,(R u26 (R u18 Z1306 18) 26),(R u26 (R u18 Z1306 18) 26)⟩,⟨Z2345,(R Z6640 u104 104),Z2345,Z2345⟩,⟨Z3225,(R (R Z7313 u88 88) u104 104),Z3225,Z3225⟩⟩,⟨⟨(R u79 Z657 79),(R Z5039 u76 76),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6158 u116 116),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2544 49),Z6784,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3458,(R Z7516 u88 88),Z3458,Z3458⟩⟩,⟨⟨(R u15 Z760 15),(R (R (R Z5365 u32 32) u86 86) u96 96),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u102 Z1958 102),(R Z6380 u88 88),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u127 Z2846 127),Z6935,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3743,(R Z7653 u104 104),Z3743,Z3743⟩⟩⟩,⟨⟨⟨Z162,(R (R Z4328 u32 32) u96 96),(R Z7841 u116 116),Z162⟩,⟨Z1142,Z5844,Z1142,Z1142⟩,⟨Z2173,Z6564,Z2173,Z2173⟩,⟨Z3110,Z7106,Z3110,Z3110⟩⟩,⟨⟨(R u65 Z447 65),(R Z4891 u72 72),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1389,Z6068,Z1389,Z1389⟩,⟨(R Z2373 u38 38),(R Z6663 u116 116),(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨(R u127 Z3250 127),(R Z7401 u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z696,(R (R Z5116 u32 32) u96 96),Z696,Z696⟩,⟨(R u102 Z1755 102),Z6252,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u113 Z2633 113),Z6817,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3517,(R (R Z7536 u88 88) u116 116),Z3517,Z3517⟩⟩,⟨⟨Z949,(R Z5405 u86 86),Z949,Z949⟩,⟨Z2002,Z6410,Z2002,Z2002⟩,⟨(R (R Z2906 u104 104) u116 116),(R Z6955 u88 88),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩,⟨Z3794,Z7684,Z3794,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3863,(R Z7726 u44 44),(R u65 Z23 65)⟩,⟨(R u18 Z982 18),(R (R Z5605 u32 32) u96 96),(R u18 Z982 18),(R u18 Z982 18)⟩,⟨(R Z2054 u38 38),Z6452,(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨Z2965,(R Z6989 u116 116),Z2965,Z2965⟩⟩,⟨⟨(R u65 Z239 65),(R Z4718 u112 112),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1195,Z5979,Z1195,Z1195⟩,⟨Z2217,Z6595,Z2217,Z2217⟩,⟨(R u127 Z3165 127),(R Z7134 u116 116),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R Z4932 u76 76),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1478,Z6112,Z1478,Z1478⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6699,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3291 127),(R (R Z7471 u104 104) u116 116),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z722,(R Z5189 u112 112),Z722,Z722⟩,⟨(R u36 Z1821 36),Z6320,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u113 Z2743 113),Z6847,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3639,(R (R Z7564 u88 88) u116 116),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4034 u72 72) u112 112),(R (R Z7760 u44 44) u116 116),(R u1 Z42 1)⟩,⟨(R Z1046 u17 17),(R (R (R Z5734 u32 32) u96 96) u112 112),(R Z1046 u17 17),(R Z1046 u17 17)⟩,⟨Z2130,Z6504,Z2130,Z2130⟩,⟨(R Z3014 u90 90),(R Z7027 u44 44),(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4776 u72 72),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u26 Z1291 26),(R Z6004 u104 104),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨(R (R (R Z2293 u76 76) u100 100) u112 112),Z6623,(R (R (R Z2293 u76 76) u100 100) u112 112),(R (R (R Z2293 u76 76) u100 100) u112 112)⟩,⟨Z3211,(R Z7160 u116 116),Z3211,Z3211⟩⟩,⟨⟨(R Z589 u44 44),(R (R (R Z5007 u32 32) u76 76) u96 96),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1509,(R Z6142 u104 104),Z1509,Z1509⟩,⟨(R u113 Z2529 113),(R Z6728 u116 116),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3380,(R Z7504 u88 88),Z3380,Z3380⟩⟩,⟨⟨(R u79 Z746 79),(R (R (R Z5264 u32 32) u96 96) u112 112),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1896 u38 38),(R Z6356 u88 88),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u102 Z2791 102),Z6886,(R u102 Z2791 102),(R u102 Z2791 102)⟩,⟨Z3694,(R Z7617 u104 104),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4262 u86 86),(R Z7819 u104 104),(R u65 Z116 65)⟩,⟨Z1086,Z5820,Z1086,Z1086⟩,⟨(R Z2159 u44 44),(R Z6543 u104 104),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u127 Z3062 127),(R (R Z7090 u44 44) u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z378,(R (R (R Z4856 u32 32) u72 72) u96 96),Z378,Z378⟩,⟨Z1356,Z6038,Z1356,Z1356⟩,⟨Z2351,(R Z6646 u104 104),Z2351,Z2351⟩,⟨Z3229,(R Z7340 u116 116),Z3229,Z3229⟩⟩,⟨⟨Z671,(R (R Z5047 u76 76) u112 112),Z671,Z671⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6163,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 (R u18 Z2548 18) 49),(R Z6793 u88 88),(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,⟨Z3464,(R Z7520 u88 88),Z3464,Z3464⟩⟩,⟨⟨(R u15 Z767 15),(R (R (R (R Z5369 u32 32) u86 86) u96 96) u112 112),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u102 Z1968 102),(R Z6386 u88 88),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u127 Z2852 127),(R Z6941 u44 44),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3749,Z7666,Z3749,Z3749⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R Z4498 u112 112),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨Z1167,(R Z5853 u112 112),Z1167,Z1167⟩,⟨Z2177,Z6570,Z2177,Z2177⟩,⟨(R Z3119 u116 116),(R Z7111 u104 104),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨Z455,(R (R Z4898 u72 72) u112 112),Z455,Z455⟩,⟨Z1394,(R Z6075 u104 104),Z1394,Z1394⟩,⟨Z2381,Z6671,Z2381,Z2381⟩,⟨(R u127 Z3254 127),(R (R Z7408 u88 88) u116 116),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z704,(R (R (R Z5144 u32 32) u96 96) u112 112),Z704,Z704⟩,⟨Z1765,Z6264,Z1765,Z1765⟩,⟨(R Z2645 u116 116),Z6825,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3525,(R (R Z7541 u44 44) u88 88),Z3525,Z3525⟩⟩,⟨⟨Z953,(R (R Z5412 u86 86) u112 112),Z953,Z953⟩,⟨Z2022,Z6416,Z2022,Z2022⟩,⟨(R (R (R Z2910 u88 88) u104 104) u116 116),Z6969,(R (R (R Z2910 u88 88) u104 104) u116 116),(R (R (R Z2910 u88 88) u104 104) u116 116)⟩,⟨Z3816,(R Z7692 u44 44),Z3816,Z3816⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3875,(R Z7738 u116 116),(R u65 Z27 65)⟩,⟨(R u18 Z986 18),(R (R Z5656 u32 32) u96 96),(R u18 Z986 18),(R u18 Z986 18)⟩,⟨Z2104,Z6464,Z2104,Z2104⟩,⟨(R u26 Z2981 26),(R Z6996 u44 44),(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨(R Z269 u38 38),(R (R (R Z4735 u72 72) u76 76) u86 86),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u26 Z1236 26),Z5988,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2225,(R Z6602 u104 104),Z2225,Z2225⟩,⟨Z3191,(R Z7142 u116 116),Z3191,Z3191⟩⟩,⟨⟨(R u15 Z524 15),(R (R (R (R Z4941 u32 32) u76 76) u86 86) u96 96),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1482,Z6120,Z1482,Z1482⟩,⟨Z2478,(R Z6706 u116 116),Z2478,Z2478⟩,⟨Z3317,(R Z7486 u116 116),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z728 15),(R (R (R Z5197 u32 32) u86 86) u96 96),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u36 Z1828 36),(R Z6331 u44 44),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2753,Z6854,Z2753,Z2753⟩,⟨Z3658,(R Z7571 u104 104),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4058 u76 76) u86 86),Z7765,(R u65 Z62 65)⟩,⟨Z1065,(R (R (R Z5739 u32 32) u96 96) u112 112),Z1065,Z1065⟩,⟨Z2135,(R Z6514 u44 44),Z2135,Z2135⟩,⟨Z3018,Z7036,Z3018,Z3018⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4791 u72 72) u86 86),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u26 (R u18 Z1297 18) 26),(R Z6012 u44 44),(R u26 (R u18 Z1297 18) 26),(R u26 (R u18 Z1297 18) 26)⟩,⟨Z2302,(R Z6630 u104 104),Z2302,Z2302⟩,⟨Z3216,(R Z7165 u44 44),Z3216,Z3216⟩⟩,⟨⟨(R u15 Z621 15),(R (R (R Z5011 u32 32) u76 76) u96 96),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u26 Z1519 26),Z6147,(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u113 Z2533 113),Z6737,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3399,(R Z7508 u88 88),Z3399,Z3399⟩⟩,⟨⟨(R u79 Z750 79),(R Z5288 u112 112),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u102 Z1901 102),(R Z6364 u88 88),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨Z2806,(R Z6896 u44 44),Z2806,Z2806⟩,⟨Z3704,(R Z7638 u44 44),Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z4272 u32 32) u86 86) u96 96),(R (R Z7825 u44 44) u104 104),(R u65 Z127 65)⟩,⟨Z1090,Z5830,Z1090,Z1090⟩,⟨Z2165,(R Z6551 u44 44),Z2165,Z2165⟩,⟨(R Z3094 u44 44),(R Z7094 u88 88),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4878 u72 72),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1370,(R Z6046 u88 88),Z1370,Z1370⟩,⟨Z2358,(R Z6650 u104 104),Z2358,Z2358⟩,⟨(R u63 Z3238 63),(R Z7359 u116 116),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z688,(R Z5054 u76 76),Z688,Z688⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6168,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2572 113),(R Z6797 u88 88),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3489,(R Z7525 u88 88),Z3489,Z3489⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5392 u86 86),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R u102 Z1972 102) u104 104),(R Z6395 u88 88),(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨Z2872,Z6945,Z2872,Z2872⟩,⟨Z3760,(R Z7671 u104 104),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),(R (R Z4544 u32 32) u96 96),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R Z1176 u88 88),(R Z5865 u112 112),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2181,(R Z6575 u104 104),Z2181,Z2181⟩,⟨(R Z3123 u116 116),Z7117,(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨Z472,(R Z4906 u76 76),Z472,Z472⟩,⟨Z1404,(R Z6083 u44 44),Z1404,Z1404⟩,⟨(R u102 Z2391 102),(R (R Z6680 u44 44) u116 116),(R u102 Z2391 102),(R u102 Z2391 102)⟩,⟨(R u127 Z3258 127),(R Z7431 u116 116),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z709,Z5165,Z709,Z709⟩,⟨Z1782,Z6280,Z1782,Z1782⟩,⟨Z2700,Z6830,Z2700,Z2700⟩,⟨Z3542,(R (R (R Z7549 u88 88) u104 104) u116 116),Z3542,Z3542⟩⟩,⟨⟨Z965,(R (R Z5443 u32 32) u96 96),Z965,Z965⟩,⟨(R Z2028 u104 104),Z6426,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u49 Z2921 49),(R Z6975 u104 104),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3828,(R Z7700 u44 44),Z3828,Z3828⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3847,(R Z7714 u104 104),(R u1 Z9 1)⟩,⟨(R u18 Z971 18),(R (R (R Z5460 u32 32) u96 96) u112 112),(R u18 Z971 18),(R u18 Z971 18)⟩,⟨Z2038,Z6436,Z2038,Z2038⟩,⟨(R u113 Z2947 113),Z6982,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4658 u112 112),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1183,Z5958,Z1183,Z1183⟩,⟨Z2187,(R Z6584 u44 44),Z2187,Z2187⟩,⟨(R u127 Z3151 127),(R Z7125 u116 116),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z492,(R Z4918 u76 76),Z492,Z492⟩,⟨Z1429,(R Z6092 u116 116),Z1429,Z1429⟩,⟨Z2401,(R Z6687 u44 44),Z2401,Z2401⟩,⟨(R u127 Z3263 127),Z7442,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z715,Z5175,Z715,Z715⟩,⟨Z1811,(R Z6294 u88 88),Z1811,Z1811⟩,⟨(R u49 Z2719 49),Z6839,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3591,(R (R Z7557 u44 44) u88 88),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3886,(R (R Z7751 u104 104) u116 116),(R u65 Z32 65)⟩,⟨(R (R (R Z1019 u82 82) u88 88) u116 116),(R Z5694 u112 112),(R (R (R Z1019 u82 82) u88 88) u116 116),(R (R (R Z1019 u82 82) u88 88) u116 116)⟩,⟨Z2110,(R Z6482 u116 116),Z2110,Z2110⟩,⟨Z2997,(R Z7006 u116 116),Z2997,Z2997⟩⟩,⟨⟨(R u102 Z282 102),(R Z4760 u72 72),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R Z1282 u90 90),Z5995,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2240,(R Z6610 u44 44),Z2240,Z2240⟩,⟨Z3199,(R Z7152 u104 104),Z3199,Z3199⟩⟩,⟨⟨(R u79 Z555 79),(R (R (R Z4955 u32 32) u76 76) u96 96),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1497,Z6130,Z1497,Z1497⟩,⟨(R u49 Z2518 49),Z6716,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3323,(R (R Z7496 u44 44) u88 88),Z3323,Z3323⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z5211 u32 32) u96 96),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R (R u36 Z1840 36) u44 44),Z6342,(R (R u36 Z1840 36) u44 44),(R (R u36 Z1840 36) u44 44)⟩,⟨(R Z2777 u38 38),Z6870,(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3680,(R Z7581 u104 104),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4106 u76 76) u112 112),(R Z7781 u104 104),(R u65 Z70 65)⟩,⟨Z1075,(R (R (R Z5747 u32 32) u96 96) u112 112),Z1075,Z1075⟩,⟨Z2144,Z6532,Z2144,Z2144⟩,⟨(R u127 Z3045 127),(R Z7082 u88 88),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z366,(R (R (R Z4827 u32 32) u72 72) u96 96),Z366,Z366⟩,⟨(R u26 (R u18 Z1303 18) 26),(R Z6020 u116 116),(R u26 (R u18 Z1303 18) 26),(R u26 (R u18 Z1303 18) 26)⟩,⟨Z2342,(R (R Z6636 u44 44) u104 104),Z2342,Z2342⟩,⟨Z3222,(R Z7171 u116 116),Z3222,Z3222⟩⟩,⟨⟨(R u79 Z647 79),(R Z5035 u76 76),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R Z1549 u90 90) u96 96),Z6154,(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨Z2541,(R Z6779 u88 88),Z2541,Z2541⟩,⟨Z3434,(R Z7513 u88 88),Z3434,Z3434⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z5323 u86 86) u112 112),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u102 Z1955 102),(R (R Z6374 u88 88) u104 104),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u127 Z2837 127),(R Z6929 u116 116),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3733,(R Z7647 u44 44),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),(R Z4310 u86 86),(R Z7835 u44 44),(R u36 Z159 36)⟩,⟨Z1096,Z5836,Z1096,Z1096⟩,⟨Z2170,(R Z6560 u116 116),Z2170,Z2170⟩,⟨Z3101,(R Z7100 u104 104),Z3101,Z3101⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4885 u72 72) u112 112),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1381,Z6063,Z1381,Z1381⟩,⟨(R Z2369 u38 38),Z6658,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u63 Z3247 63),(R Z7398 u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z693,(R Z5081 u86 86),Z693,Z693⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6246,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2597 49),(R (R Z6803 u88 88) u116 116),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3498,(R Z7530 u88 88),Z3498,Z3498⟩⟩,⟨⟨(R Z940 u17 17),(R Z5400 u86 86),(R Z940 u17 17),(R Z940 u17 17)⟩,⟨Z1977,Z6404,Z1977,Z1977⟩,⟨Z2880,(R Z6950 u88 88),Z2880,Z2880⟩,⟨Z3765,(R Z7680 u44 44),Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3860,(R Z7723 u44 44),(R u65 Z20 65)⟩,⟨Z977,(R Z5495 u112 112),Z977,Z977⟩,⟨(R u36 Z2048 36),Z6442,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u113 Z2956 113),Z6986,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4694 u112 112),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1189,Z5970,Z1189,Z1189⟩,⟨(R Z2211 u44 44),(R Z6591 u116 116),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u127 Z3162 127),Z7131,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R Z4929 u76 76),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),Z6100,(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6695,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3269 63),Z7451,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z719,Z5184,Z719,Z719⟩,⟨(R Z1815 u100 100),Z6311,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2733 113),Z6844,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3632,(R (R Z7561 u88 88) u116 116),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),(R (R (R Z4008 u32 32) u72 72) u96 96),(R Z7756 u116 116),(R u18 (R u1 Z38 1) 18)⟩,⟨Z1023,(R (R Z5730 u32 32) u96 96),Z1023,Z1023⟩,⟨Z2116,Z6492,Z2116,Z2116⟩,⟨Z3008,(R (R Z7019 u104 104) u116 116),Z3008,Z3008⟩⟩,⟨⟨(R u15 Z309 15),(R Z4767 u72 72),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1287,Z6000,Z1287,Z1287⟩,⟨(R (R (R Z2290 u76 76) u100 100) u112 112),Z6616,(R (R (R Z2290 u76 76) u100 100) u112 112),(R (R (R Z2290 u76 76) u100 100) u112 112)⟩,⟨Z3208,(R Z7157 u104 104),Z3208,Z3208⟩⟩,⟨⟨Z579,(R (R (R Z5004 u32 32) u76 76) u96 96),Z579,Z579⟩,⟨(R u26 Z1506 26),Z6136,(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u113 Z2526 113),Z6721,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3372,(R Z7500 u88 88),Z3372,Z3372⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z5261 u32 32) u96 96),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1892 u38 38),(R Z6350 u88 88),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u102 Z2782 102),Z6880,(R u102 Z2782 102),(R u102 Z2782 102)⟩,⟨Z3688,Z7596,Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4210 u32 32) u96 96),(R Z7795 u116 116),(R u1 Z92 1)⟩,⟨(R u18 Z1081 18),(R (R Z5751 u32 32) u96 96),(R u18 Z1081 18),(R u18 Z1081 18)⟩,⟨Z2154,Z6539,Z2154,Z2154⟩,⟨(R u127 Z3056 127),(R Z7086 u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z374,(R (R (R Z4853 u32 32) u72 72) u96 96),Z374,Z374⟩,⟨(R u26 Z1307 26),Z6028,(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨Z2347,(R (R Z6642 u104 104) u116 116),Z2347,Z2347⟩,⟨Z3226,(R (R Z7315 u44 44) u88 88),Z3226,Z3226⟩⟩,⟨⟨(R u79 Z658 79),(R Z5040 u76 76),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6159 u116 116),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 (R u18 Z2545 18) 49),(R Z6786 u104 104),(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,⟨Z3460,(R (R Z7517 u44 44) u88 88),Z3460,Z3460⟩⟩,⟨⟨(R u15 Z762 15),(R (R (R Z5366 u32 32) u86 86) u96 96),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u102 Z1959 102),(R (R Z6382 u44 44) u88 88),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u127 Z2847 127),Z6936,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3745,(R Z7655 u44 44),Z3745,Z3745⟩⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),(R (R Z4426 u32 32) u96 96),(R Z7845 u44 44),(R (R Z188 u72 72) u76 76)⟩,⟨Z1150,Z5846,Z1150,Z1150⟩,⟨Z2174,Z6566,Z2174,Z2174⟩,⟨Z3113,Z7107,Z3113,Z3113⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4894 u72 72) u112 112),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1390,Z6070,Z1390,Z1390⟩,⟨(R Z2374 u38 38),(R Z6664 u116 116),(R Z2374 u38 38),(R Z2374 u38 38)⟩,⟨(R u127 Z3251 127),(R Z7402 u88 88),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z697,(R (R Z5127 u32 32) u96 96),Z697,Z697⟩,⟨(R u102 Z1756 102),Z6256,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u113 Z2634 113),Z6819,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3519,(R Z7537 u88 88),Z3519,Z3519⟩⟩,⟨⟨Z950,(R (R Z5408 u86 86) u112 112),Z950,Z950⟩,⟨Z2015,Z6411,Z2015,Z2015⟩,⟨(R (R Z2907 u88 88) u116 116),(R (R Z6956 u88 88) u116 116),(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩,⟨Z3810,(R Z7685 u116 116),Z3810,Z3810⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3866,(R Z7730 u116 116),(R u65 Z24 65)⟩,⟨(R u18 Z983 18),(R (R Z5606 u32 32) u96 96),(R u18 Z983 18),(R u18 Z983 18)⟩,⟨Z2083,Z6454,Z2083,Z2083⟩,⟨Z2968,Z6990,Z2968,Z2968⟩⟩,⟨⟨Z244,Z4724,Z244,Z244⟩,⟨Z1198,Z5980,Z1198,Z1198⟩,⟨Z2219,Z6596,Z2219,Z2219⟩,⟨(R u127 Z3166 127),Z7136,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z517 15),(R (R Z4933 u76 76) u112 112),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1479,(R Z6114 u88 88),Z1479,Z1479⟩,⟨Z2468,Z6700,Z2468,Z2468⟩,⟨(R u127 Z3292 127),(R Z7472 u104 104),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z723,Z5191,Z723,Z723⟩,⟨(R u36 Z1822 36),(R Z6322 u104 104),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u113 Z2744 113),(R Z6849 u104 104),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3641,(R (R Z7565 u88 88) u116 116),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),(R Z4038 u72 72),(R Z7761 u44 44),(R u18 (R u1 Z43 1) 18)⟩,⟨(R Z1048 u17 17),(R (R Z5735 u32 32) u96 96),(R Z1048 u17 17),(R Z1048 u17 17)⟩,⟨Z2131,(R Z6507 u104 104),Z2131,Z2131⟩,⟨(R Z3015 u90 90),(R (R Z7028 u44 44) u116 116),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4780 u72 72) u112 112),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u26 (R u18 Z1293 18) 26),Z6007,(R u26 (R u18 Z1293 18) 26),(R u26 (R u18 Z1293 18) 26)⟩,⟨(R (R (R Z2294 u76 76) u100 100) u112 112),Z6624,(R (R (R Z2294 u76 76) u100 100) u112 112),(R (R (R Z2294 u76 76) u100 100) u112 112)⟩,⟨Z3212,Z7162,Z3212,Z3212⟩⟩,⟨⟨(R Z590 u44 44),(R (R (R (R Z5008 u32 32) u76 76) u96 96) u112 112),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1510,(R Z6143 u104 104),Z1510,Z1510⟩,⟨(R u113 Z2530 113),Z6729,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3394,(R (R Z7505 u88 88) u104 104),Z3394,Z3394⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z5265 u32 32) u96 96),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1897,(R Z6360 u88 88),Z1897,Z1897⟩,⟨(R u102 Z2793 102),(R Z6887 u88 88),(R u102 Z2793 102),(R u102 Z2793 102)⟩,⟨Z3697,(R Z7626 u44 44),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4264 u86 86),(R Z7822 u104 104),(R u65 Z117 65)⟩,⟨(R u18 Z1087 18),Z5822,(R u18 Z1087 18),(R u18 Z1087 18)⟩,⟨(R Z2162 u44 44),(R Z6544 u104 104),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u127 Z3063 127),(R Z7091 u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z406,(R (R (R Z4857 u32 32) u72 72) u96 96),Z406,Z406⟩,⟨Z1364,Z6040,Z1364,Z1364⟩,⟨Z2352,(R Z6647 u104 104),Z2352,Z2352⟩,⟨(R u63 Z3233 63),(R Z7346 u104 104),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z676,(R Z5049 u76 76),Z676,Z676⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6164,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2549 49),(R Z6794 u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3465,(R Z7521 u88 88),Z3465,Z3465⟩⟩,⟨⟨(R (R (R (R Z810 u72 72) u76 76) u96 96) u112 112),(R (R (R Z5370 u32 32) u86 86) u96 96),(R (R (R (R Z810 u72 72) u76 76) u96 96) u112 112),(R (R (R (R Z810 u72 72) u76 76) u96 96) u112 112)⟩,⟨(R u102 Z1969 102),(R Z6388 u88 88),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2855,Z6942,Z2855,Z2855⟩,⟨Z3756,(R (R Z7668 u44 44) u104 104),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R (R (R Z192 u72 72) u76 76) u100 100),(R (R Z4534 u32 32) u96 96),(R (R (R Z192 u72 72) u76 76) u100 100),(R (R (R Z192 u72 72) u76 76) u100 100)⟩,⟨Z1168,(R Z5859 u112 112),Z1168,Z1168⟩,⟨Z2178,Z6571,Z2178,Z2178⟩,⟨Z3120,Z7112,Z3120,Z3120⟩⟩,⟨⟨Z459,(R (R Z4900 u72 72) u112 112),Z459,Z459⟩,⟨(R u26 Z1396 26),(R Z6076 u104 104),(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨(R u102 Z2382 102),(R Z6675 u44 44),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u127 Z3255 127),(R Z7409 u88 88),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z705,(R (R Z5145 u32 32) u96 96),Z705,Z705⟩,⟨(R u36 Z1770 36),(R Z6267 u104 104),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u36 Z2664 36),(R Z6826 u116 116),(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3536,(R (R Z7546 u88 88) u104 104),Z3536,Z3536⟩⟩,⟨⟨Z960,(R Z5415 u86 86),Z960,Z960⟩,⟨(R Z2024 u104 104),Z6420,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R (R (R Z2911 u88 88) u104 104) u116 116),Z6971,(R (R (R Z2911 u88 88) u104 104) u116 116),(R (R (R Z2911 u88 88) u104 104) u116 116)⟩,⟨Z3817,(R Z7694 u116 116),Z3817,Z3817⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3879,Z7739,(R u65 Z28 65)⟩,⟨Z989,(R (R Z5658 u32 32) u96 96),Z989,Z989⟩,⟨Z2105,(R Z6467 u104 104),Z2105,Z2105⟩,⟨(R u26 Z2984 26),(R Z6998 u116 116),(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨(R Z270 u38 38),(R (R (R (R Z4740 u32 32) u72 72) u76 76) u96 96),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1273,Z5990,Z1273,Z1273⟩,⟨Z2229,(R Z6603 u104 104),Z2229,Z2229⟩,⟨Z3194,Z7144,Z3194,Z3194⟩⟩,⟨⟨(R u15 Z529 15),(R (R Z4945 u76 76) u86 86),(R u15 Z529 15),(R u15 Z529 15)⟩,⟨Z1491,Z6122,Z1491,Z1491⟩,⟨(R Z2479 u44 44),(R Z6707 u116 116),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3318,(R Z7489 u88 88),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z730 15),(R Z5203 u86 86),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u36 Z1830 36),Z6335,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨Z2768,(R (R Z6864 u44 44) u104 104),Z2768,Z2768⟩,⟨Z3661,(R Z7573 u44 44),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4060 u76 76) u86 86),(R Z7766 u116 116),(R u65 Z63 65)⟩,⟨(R Z1070 u86 86),(R (R Z5740 u32 32) u96 96),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2136,(R Z6516 u44 44),Z2136,Z2136⟩,⟨(R u63 Z3024 63),Z7066,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R Z349 u72 72),(R (R Z4792 u72 72) u86 86),(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R u26 Z1298 26),Z6015,(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2304,(R Z6631 u104 104),Z2304,Z2304⟩,⟨Z3217,(R Z7166 u44 44),Z3217,Z3217⟩⟩,⟨⟨(R u15 Z622 15),(R Z5030 u76 76),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1520,Z6148,Z1520,Z1520⟩,⟨(R u113 Z2534 113),Z6747,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3418,(R (R Z7509 u88 88) u116 116),Z3418,Z3418⟩⟩,⟨⟨(R u79 Z751 79),Z5289,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u102 Z1905 102),(R Z6366 u88 88),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u63 Z2814 63),(R Z6898 u116 116),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3706,Z7642,Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4282 u86 86),(R (R Z7826 u44 44) u104 104),(R u65 Z128 65)⟩,⟨Z1092,Z5831,Z1092,Z1092⟩,⟨Z2166,(R Z6552 u44 44),Z2166,Z2166⟩,⟨(R Z3095 u44 44),Z7095,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z4879 u72 72) u112 112),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1371,Z6050,Z1371,Z1371⟩,⟨Z2360,(R Z6651 u104 104),Z2360,Z2360⟩,⟨(R u63 Z3239 63),(R (R Z7380 u104 104) u116 116),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z689,(R Z5057 u86 86),Z689,Z689⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6234,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2573 113),(R (R Z6799 u88 88) u104 104),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3491,(R (R Z7526 u44 44) u88 88),Z3491,Z3491⟩⟩,⟨⟨(R u26 (R u18 Z875 18) 26),(R (R Z5393 u86 86) u112 112),(R u26 (R u18 Z875 18) 26),(R u26 (R u18 Z875 18) 26)⟩,⟨(R (R u102 Z1973 102) u104 104),(R Z6396 u88 88),(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨Z2874,(R Z6946 u88 88),Z2874,Z2874⟩,⟨Z3761,(R Z7672 u104 104),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z4550 u32 32) u96 96),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1177 u88 88),Z5867,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2182,(R Z6576 u104 104),Z2182,Z2182⟩,⟨Z3124,Z7118,Z3124,Z3124⟩⟩,⟨⟨(R u26 Z473 26),(R (R (R Z4910 u32 32) u76 76) u96 96),(R u26 Z473 26),(R u26 Z473 26)⟩,⟨(R u26 Z1408 26),(R Z6084 u44 44),(R u26 Z1408 26),(R u26 Z1408 26)⟩,⟨(R u102 Z2392 102),(R Z6682 u44 44),(R u102 Z2392 102),(R u102 Z2392 102)⟩,⟨(R u127 Z3259 127),Z7434,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z710,Z5167,Z710,Z710⟩,⟨Z1783,(R Z6282 u116 116),Z1783,Z1783⟩,⟨(R u49 Z2701 49),(R Z6832 u104 104),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3572,(R (R Z7550 u88 88) u104 104),Z3572,Z3572⟩⟩,⟨⟨Z966,(R (R Z5456 u32 32) u96 96),Z966,Z966⟩,⟨Z2029,(R Z6430 u44 44),Z2029,Z2029⟩,⟨(R u49 Z2932 49),(R Z6977 u44 44),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3829,(R Z7702 u116 116),Z3829,Z3829⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3848,(R (R Z7715 u104 104) u116 116),(R u1 Z12 1)⟩,⟨(R u18 Z972 18),(R (R Z5461 u32 32) u96 96),(R u18 Z972 18),(R u18 Z972 18)⟩,⟨Z2039,(R Z6438 u116 116),Z2039,Z2039⟩,⟨(R u113 Z2952 113),Z6983,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4660 u112 112),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1185,Z5959,Z1185,Z1185⟩,⟨Z2188,Z6587,Z2188,Z2188⟩,⟨(R u127 Z3152 127),Z7127,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z503,(R (R Z4921 u76 76) u86 86),Z503,Z503⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),Z6095,(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6688 u44 44),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3265 63),Z7444,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z716,Z5177,Z716,Z716⟩,⟨(R Z1812 u100 100),(R Z6296 u88 88),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2727 113),(R Z6841 u104 104),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3595,(R (R (R Z7558 u44 44) u88 88) u116 116),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z3976 u72 72) u76 76),(R Z7752 u104 104),(R u65 Z34 65)⟩,⟨(R (R Z1020 u82 82) u116 116),(R (R Z5725 u32 32) u96 96),(R (R Z1020 u82 82) u116 116),(R (R Z1020 u82 82) u116 116)⟩,⟨Z2112,(R Z6484 u116 116),Z2112,Z2112⟩,⟨Z3002,Z7007,Z3002,Z3002⟩⟩,⟨⟨(R u102 Z291 102),(R Z4761 u72 72),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R Z1283 u90 90),Z5996,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2241,(R Z6611 u44 44),Z2241,Z2241⟩,⟨Z3200,(R Z7154 u104 104),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z556 79),(R (R (R Z4980 u32 32) u76 76) u96 96),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1499,Z6131,Z1499,Z1499⟩,⟨(R u49 Z2519 49),(R Z6717 u88 88),(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨Z3324,(R Z7497 u88 88),Z3324,Z3324⟩⟩,⟨⟨(R u15 Z739 15),(R (R Z5236 u32 32) u96 96),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R (R u36 Z1843 36) u44 44),Z6344,(R (R u36 Z1843 36) u44 44),(R (R u36 Z1843 36) u44 44)⟩,⟨(R Z2778 u38 38),Z6873,(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3683,(R Z7583 u44 44),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),(R Z4112 u76 76),(R (R Z7788 u44 44) u116 116),(R Z87 u82 82)⟩,⟨(R u18 Z1077 18),(R (R (R Z5748 u32 32) u96 96) u112 112),(R u18 Z1077 18),(R u18 Z1077 18)⟩,⟨Z2145,Z6534,Z2145,Z2145⟩,⟨(R u127 Z3049 127),(R Z7083 u88 88),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z368,(R (R (R Z4838 u32 32) u72 72) u96 96),Z368,Z368⟩,⟨(R u26 Z1304 26),Z6023,(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨Z2343,(R Z6638 u104 104),Z2343,Z2343⟩,⟨Z3223,Z7172,Z3223,Z3223⟩⟩,⟨⟨(R u79 Z648 79),(R Z5037 u76 76),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R Z1551 u86 86) u90 90),Z6155,(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u49 Z2542 49),Z6782,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3437,(R Z7514 u88 88),Z3437,Z3437⟩⟩,⟨⟨(R u79 Z757 79),(R (R (R Z5341 u32 32) u86 86) u96 96),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u102 Z1956 102),(R (R Z6375 u88 88) u104 104),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u127 Z2840 127),(R Z6932 u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3735,(R Z7649 u116 116),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),(R Z4312 u86 86),(R Z7837 u116 116),(R u36 Z160 36)⟩,⟨Z1129,(R Z5839 u112 112),Z1129,Z1129⟩,⟨Z2171,Z6562,Z2171,Z2171⟩,⟨Z3107,(R Z7102 u44 44),Z3107,Z3107⟩⟩,⟨⟨(R u65 Z441 65),(R Z4886 u72 72),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1382,Z6066,Z1382,Z1382⟩,⟨(R Z2370 u38 38),Z6659,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u127 Z3248 127),(R Z7399 u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z694,(R Z5083 u86 86),Z694,Z694⟩,⟨Z1712,Z6248,Z1712,Z1712⟩,⟨(R u49 Z2598 49),(R Z6804 u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3500,(R (R Z7532 u88 88) u104 104),Z3500,Z3500⟩⟩,⟨⟨(R Z941 u17 17),(R Z5402 u86 86),(R Z941 u17 17),(R Z941 u17 17)⟩,⟨Z1978,Z6406,Z1978,Z1978⟩,⟨Z2883,(R (R Z6952 u88 88) u104 104),Z2883,Z2883⟩,⟨Z3769,(R Z7681 u44 44),Z3769,Z3769⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3861,(R (R Z7724 u44 44) u116 116),(R u65 Z21 65)⟩,⟨Z980,(R (R Z5601 u32 32) u96 96),Z980,Z980⟩,⟨(R u36 Z2049 36),Z6446,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u113 Z2958 113),(R Z6987 u44 44),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4696 u112 112),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1192,Z5972,Z1192,Z1192⟩,⟨(R Z2212 u44 44),(R Z6592 u116 116),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3163 127),(R Z7132 u44 44),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z4930 u76 76),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1447,Z6106,Z1447,Z1447⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6696,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3270 63),(R Z7458 u116 116),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z720,Z5186,Z720,Z720⟩,⟨Z1817,Z6312,Z1817,Z1817⟩,⟨(R u113 Z2738 113),(R Z6845 u116 116),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3635,(R Z7562 u88 88),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4018 u72 72),Z7758,(R u1 Z40 1)⟩,⟨Z1025,(R (R Z5732 u32 32) u96 96),Z1025,Z1025⟩,⟨Z2119,Z6494,Z2119,Z2119⟩,⟨Z3012,(R Z7020 u104 104),Z3012,Z3012⟩⟩,⟨⟨(R u15 Z315 15),(R (R Z4768 u72 72) u86 86),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u26 Z1289 26),(R Z6002 u104 104),(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨(R (R Z2291 u76 76) u112 112),(R Z6619 u116 116),(R (R Z2291 u76 76) u112 112),(R (R Z2291 u76 76) u112 112)⟩,⟨Z3209,(R Z7158 u44 44),Z3209,Z3209⟩⟩,⟨⟨(R Z587 u44 44),(R (R (R Z5005 u32 32) u76 76) u96 96),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u26 Z1507 26),Z6139,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u113 Z2527 113),Z6722,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3375,(R Z7501 u88 88),Z3375,Z3375⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z5262 u32 32) u96 96),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1893 u38 38),(R Z6352 u88 88),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u102 Z2787 102),(R Z6881 u116 116),(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3690,Z7604,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4254 u86 86),(R Z7802 u104 104),(R u1 Z104 1)⟩,⟨(R u18 Z1082 18),Z5818,(R u18 Z1082 18),(R u18 Z1082 18)⟩,⟨Z2155,Z6540,Z2155,Z2155⟩,⟨(R u127 Z3057 127),(R (R Z7088 u88 88) u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z375,(R (R (R Z4854 u32 32) u72 72) u96 96),Z375,Z375⟩,⟨(R u26 (R u18 Z1308 18) 26),Z6030,(R u26 (R u18 Z1308 18) 26),(R u26 (R u18 Z1308 18) 26)⟩,⟨Z2348,(R (R Z6643 u104 104) u116 116),Z2348,Z2348⟩,⟨Z3227,(R (R Z7317 u88 88) u116 116),Z3227,Z3227⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z5043 u76 76) u112 112),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6160 u116 116),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2546 49),(R Z6790 u116 116),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3462,(R Z7518 u88 88),Z3462,Z3462⟩⟩,⟨⟨(R u15 Z763 15),(R (R (R Z5367 u32 32) u86 86) u96 96),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u102 Z1960 102),(R (R Z6383 u44 44) u88 88),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u127 Z2849 127),Z6937,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3746,(R Z7657 u116 116),Z3746,Z3746⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u72 72) u76 76) u100 100),Z4460,(R (R Z7846 u44 44) u116 116),(R (R (R Z189 u72 72) u76 76) u100 100)⟩,⟨Z1153,(R Z5847 u112 112),Z1153,Z1153⟩,⟨Z2175,Z6567,Z2175,Z2175⟩,⟨Z3116,Z7108,Z3116,Z3116⟩⟩,⟨⟨(R u65 Z450 65),(R Z4895 u72 72),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1392,Z6071,Z1392,Z1392⟩,⟨(R u102 Z2379 102),Z6667,(R u102 Z2379 102),(R u102 Z2379 102)⟩,⟨(R u127 Z3252 127),(R (R Z7404 u88 88) u104 104),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z702,(R (R Z5140 u32 32) u96 96),Z702,Z702⟩,⟨(R u102 Z1757 102),Z6260,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u113 Z2635 113),(R Z6822 u104 104),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3521,(R Z7538 u88 88),Z3521,Z3521⟩⟩,⟨⟨Z951,(R Z5409 u86 86),Z951,Z951⟩,⟨Z2016,Z6412,Z2016,Z2016⟩,⟨(R (R (R Z2908 u88 88) u104 104) u116 116),(R Z6957 u88 88),(R (R (R Z2908 u88 88) u104 104) u116 116),(R (R (R Z2908 u88 88) u104 104) u116 116)⟩,⟨Z3813,Z7688,Z3813,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3868,(R Z7734 u104 104),(R u65 Z25 65)⟩,⟨(R u18 Z984 18),(R Z5643 u112 112),(R u18 Z984 18),(R u18 Z984 18)⟩,⟨Z2084,Z6456,Z2084,Z2084⟩,⟨Z2977,Z6992,Z2977,Z2977⟩⟩,⟨⟨Z247,(R (R Z4733 u72 72) u76 76),Z247,Z247⟩,⟨Z1201,Z5984,Z1201,Z1201⟩,⟨Z2223,Z6599,Z2223,Z2223⟩,⟨Z3177,Z7137,Z3177,Z3177⟩⟩,⟨⟨(R u15 Z518 15),(R Z4934 u76 76),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1480,(R Z6116 u88 88),Z1480,Z1480⟩,⟨(R Z2476 u44 44),(R Z6703 u116 116),(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨(R u127 Z3295 127),(R Z7473 u104 104),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u15 Z726 15),(R Z5195 u86 86),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u36 Z1824 36),(R Z6323 u104 104),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u113 Z2745 113),(R Z6851 u44 44),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3654,(R Z7566 u88 88),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4040 u72 72),(R Z7762 u44 44),(R u1 Z44 1)⟩,⟨Z1063,(R (R Z5736 u32 32) u96 96),Z1063,Z1063⟩,⟨Z2133,(R Z6508 u104 104),Z2133,Z2133⟩,⟨(R Z3016 u90 90),(R Z7029 u44 44),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4781 u72 72),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u26 Z1294 26),Z6008,(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2295,Z6627,Z2295,Z2295⟩,⟨Z3214,(R Z7163 u44 44),Z3214,Z3214⟩⟩,⟨⟨(R Z591 u44 44),(R (R (R Z5009 u32 32) u76 76) u96 96),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u26 Z1517 26),(R Z6144 u104 104),(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨(R u113 Z2531 113),(R Z6734 u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3395,(R Z7506 u88 88),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z5266 u32 32) u96 96),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u102 Z1899 102),(R Z6362 u88 88),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u102 Z2796 102),Z6890,(R u102 Z2796 102),(R u102 Z2796 102)⟩,⟨Z3701,(R Z7631 u116 116),Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R Z4270 u32 32) u86 86) u96 96),(R (R Z7823 u44 44) u104 104),(R u65 Z118 65)⟩,⟨(R u18 Z1088 18),(R Z5824 u112 112),(R u18 Z1088 18),(R u18 Z1088 18)⟩,⟨Z2163,Z6547,Z2163,Z2163⟩,⟨Z3071,(R (R Z7092 u88 88) u116 116),Z3071,Z3071⟩⟩,⟨⟨(R u1 Z411 1),(R (R (R Z4858 u32 32) u72 72) u96 96),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1366,Z6042,Z1366,Z1366⟩,⟨Z2354,(R Z6648 u104 104),Z2354,Z2354⟩,⟨(R u63 Z3235 63),Z7349,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z678,(R (R Z5051 u76 76) u112 112),Z678,Z678⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6166,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 (R u18 Z2550 18) 49),(R Z6795 u88 88),(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,⟨Z3467,(R Z7522 u88 88),Z3467,Z3467⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R (R Z5371 u32 32) u86 86) u96 96),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u102 Z1970 102),(R (R Z6392 u88 88) u116 116),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨Z2859,(R Z6943 u116 116),Z2859,Z2859⟩,⟨Z3758,(R Z7669 u104 104),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u76 76) u100 100),(R (R (R Z4538 u32 32) u96 96) u112 112),(R (R (R Z193 u72 72) u76 76) u100 100),(R (R (R Z193 u72 72) u76 76) u100 100)⟩,⟨Z1171,(R Z5863 u112 112),Z1171,Z1171⟩,⟨Z2179,Z6572,Z2179,Z2179⟩,⟨(R Z3121 u116 116),(R Z7113 u44 44),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R u26 Z462 26),(R Z4904 u76 76),(R u26 Z462 26),(R u26 Z462 26)⟩,⟨(R u26 Z1397 26),Z6079,(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R u102 Z2383 102),(R Z6676 u44 44),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u127 Z3256 127),(R Z7410 u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z707,(R (R Z5146 u32 32) u96 96),Z707,Z707⟩,⟨(R u36 Z1771 36),Z6272,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u36 Z2666 36),Z6828,(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3538,(R (R (R Z7547 u44 44) u88 88) u104 104),Z3538,Z3538⟩⟩,⟨⟨Z961,(R Z5416 u86 86),Z961,Z961⟩,⟨(R Z2025 u104 104),(R Z6422 u104 104),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2912,Z6972,Z2912,Z2912⟩,⟨Z3823,Z7696,Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3880,(R Z7748 u104 104),(R u65 Z29 65)⟩,⟨Z1004,(R (R (R Z5659 u32 32) u96 96) u112 112),Z1004,Z1004⟩,⟨Z2107,Z6472,Z2107,Z2107⟩,⟨Z2986,Z6999,Z2986,Z2986⟩⟩,⟨⟨(R Z271 u38 38),(R (R Z4744 u72 72) u76 76),(R Z271 u38 38),(R Z271 u38 38)⟩,⟨Z1274,Z5991,Z1274,Z1274⟩,⟨Z2236,(R Z6604 u104 104),Z2236,Z2236⟩,⟨Z3195,(R Z7145 u104 104),Z3195,Z3195⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4947 u76 76) u86 86),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1494,Z6124,Z1494,Z1494⟩,⟨(R u49 Z2509 49),(R Z6708 u116 116),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3320,(R Z7490 u88 88),Z3320,Z3320⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z5204 u86 86) u112 112),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u36 Z1831 36),Z6336,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R Z2774 u38 38),(R (R Z6866 u104 104) u116 116),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3665,(R Z7575 u116 116),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z4078 u32 32) u76 76) u96 96),(R Z7767 u116 116),(R u65 Z65 65)⟩,⟨(R Z1071 u86 86),(R (R (R Z5743 u32 32) u96 96) u112 112),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2141,(R Z6523 u116 116),Z2141,Z2141⟩,⟨(R u63 Z3025 63),Z7067,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z356,(R (R (R Z4795 u72 72) u86 86) u112 112),Z356,Z356⟩,⟨(R u26 (R u18 Z1299 18) 26),Z6016,(R u26 (R u18 Z1299 18) 26),(R u26 (R u18 Z1299 18) 26)⟩,⟨Z2318,(R Z6632 u104 104),Z2318,Z2318⟩,⟨Z3218,(R Z7167 u116 116),Z3218,Z3218⟩⟩,⟨⟨(R u15 Z634 15),(R Z5031 u76 76),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1536,(R Z6150 u44 44),Z1536,Z1536⟩,⟨(R u113 Z2537 113),(R Z6765 u88 88),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3420,(R Z7510 u88 88),Z3420,Z3420⟩⟩,⟨⟨(R u79 Z752 79),Z5304,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u102 Z1907 102),(R Z6368 u88 88),(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R u63 Z2815 63),Z6899,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3710,Z7643,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4284 u86 86),(R Z7829 u104 104),(R u65 Z129 65)⟩,⟨(R u18 Z1093 18),(R Z5832 u112 112),(R u18 Z1093 18),(R u18 Z1093 18)⟩,⟨Z2167,Z6555,Z2167,Z2167⟩,⟨(R Z3096 u44 44),Z7096,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4880 u72 72),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1375,Z6056,Z1375,Z1375⟩,⟨Z2361,(R Z6652 u104 104),Z2361,Z2361⟩,⟨(R u63 Z3241 63),(R Z7382 u104 104),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z690,Z5061,Z690,Z690⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6240 u88 88),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2575 113),(R Z6800 u88 88),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3493,(R Z7527 u88 88),Z3493,Z3493⟩⟩,⟨⟨(R u18 (R Z887 u17 17) 18),(R Z5394 u86 86),(R u18 (R Z887 u17 17) 18),(R u18 (R Z887 u17 17) 18)⟩,⟨(R (R u102 Z1974 102) u104 104),(R Z6398 u88 88),(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨Z2875,(R Z6947 u88 88),Z2875,Z2875⟩,⟨Z3762,Z7677,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4634 u112 112),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1179 u88 88),(R Z5870 u112 112),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2183,Z6579,Z2183,Z2183⟩,⟨(R u63 Z3127 63),Z7119,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u26 Z475 26),(R Z4913 u76 76),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R u26 Z1409 26),Z6087,(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨Z2393,(R Z6683 u44 44),Z2393,Z2393⟩,⟨(R u127 Z3260 127),(R Z7437 u104 104),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z711,(R Z5168 u112 112),Z711,Z711⟩,⟨Z1808,Z6286,Z1808,Z1808⟩,⟨(R u49 Z2705 49),(R Z6834 u44 44),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3575,(R (R Z7551 u88 88) u104 104),Z3575,Z3575⟩⟩,⟨⟨Z967,(R (R Z5457 u32 32) u96 96),Z967,Z967⟩,⟨(R u36 Z2035 36),(R Z6431 u44 44),(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u113 Z2940 113),(R Z6979 u116 116),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3830,Z7703,Z3830,Z3830⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27826 ok27826)
