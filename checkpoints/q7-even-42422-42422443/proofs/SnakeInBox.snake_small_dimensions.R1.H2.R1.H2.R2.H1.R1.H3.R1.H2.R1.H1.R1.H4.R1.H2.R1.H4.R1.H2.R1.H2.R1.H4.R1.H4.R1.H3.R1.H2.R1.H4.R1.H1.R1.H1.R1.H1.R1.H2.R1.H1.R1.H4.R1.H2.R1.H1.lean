import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1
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
private def s31344 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 102265520603160) (lf 57349) (lf 57349)) (node (lf 499755) (lf 1117005965339246616) (lf 499755) (lf 499755)) (node (lf 1728595) (lf 1004400584578973734) (lf 1728595) (lf 1728595)) (node (lf 2039929) (lf 1044926380263669798) (lf 2039929) (lf 2039929))) (node (node (lf 1138699) (lf 963865988708352046) (lf 1138699) (lf 1138699)) (node (lf 101717107957927) (lf 109963377033256) (lf 101717107957927) (lf 101717107957927)) (node (lf 1810525) (lf 1099000917242314812) (lf 1810525) (lf 1810525)) (node (lf 2105535) (lf 8117414170323392626744) (lf 2105535) (lf 2105535))) (node (node (lf 1482899) (lf 117661167542358) (lf 1482899) (lf 1482899)) (node (lf 68723839311925) (lf 1117002670831239220) (lf 68723839311925) (lf 68723839311925)) (node (lf 7449944167) (lf 909801896485928968) (lf 7449944167) (lf 7449944167)) (node (lf 3408175) (lf 1044943972449714246) (lf 3408175) (lf 3408175))) (node (node (lf 10551816850932691550222) (lf 1117004867438575632) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 8486466157489772093634) (lf 963883583377424462) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 62129722695761) (lf 828739303156154380) (lf 62129722695761) (lf 62129722695761)) (lf 3514795))) (node (node (node (lf 1597575) (lf 138551552344088) (lf 1597575) (lf 1597575)) (node (lf 16174669969) (lf 900818891990007836) (lf 16174669969) (lf 16174669969)) (node (lf 16443400389) (lf 122607894986794) (lf 16443400389) (lf 16443400389)) (node (lf 136905641238713) (lf 103359999082538) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 112710479093893) (lf 963877534721294388) (lf 112710479093893) (lf 112710479093893)) (node (lf 31339772813337) (lf 138546787123240) (lf 31339772813337) (lf 31339772813337)) (node (lf 1827035) (lf 1044957722384859206) (lf 1827035) (lf 1827035)) (node (lf 8658034801) (lf 101162318168120) (lf 8658034801) (lf 8658034801))) (node (node (lf 963870385950048390) (lf 1117005968225271886) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 138551150149788) (lf 1116992771199598646) (lf 138551150149788) (lf 138551150149788)) (node (lf 1908841) (lf 7231970428395444469768) (lf 1908841) (lf 1908841)) (node (lf 3473723) (lf 1099005860212703312) (lf 3473723) (lf 3473723))) (node (node (lf 2214830105) (lf 113254932480024) (lf 2214830105) (lf 2214830105)) (node (lf 12175328513094792527882) (lf 1117005970976735310) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16846332147) (lf 1044912086343876620) (lf 16846332147) (lf 16846332147)) (lf 3482023))) (node (node (node (lf 1155205) (lf 1080953531236483100) (lf 1155205) (lf 1155205)) (node (lf 133603213615283) (lf 1080949679992602652) (lf 133603213615283) (lf 133603213615283)) (node (lf 12618104419557713690646) (lf 1004406082942500914) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 16846315739) (lf 1044946171204288554) (lf 16846315739) (lf 16846315739))) (node (node (lf 11745222791) (lf 1135014320695902262) (lf 11745222791) (lf 11745222791)) (node (lf 66524816023577) (lf 1080977167783411752) (lf 66524816023577) (lf 66524816023577)) (node (lf 1892581) (lf 1099000918718709842) (lf 1892581) (lf 1892581)) (node (lf 3211529) (lf 909830484728037436) (lf 3211529) (lf 3211529))) (node (node (lf 12550643867) (lf 810727101253746704) (lf 12550643867) (lf 12550643867)) (node (lf 614467) (lf 1135017069743407162) (lf 614467) (lf 614467)) (node (lf 1117024664621465828) (lf 909801898767892488) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3162439)) (node (node (lf 827433) (lf 1116991671687872536) (lf 827433) (lf 827433)) (node (lf 112713566560397) (lf 1004393985495842824) (lf 112713566560397) (lf 112713566560397)) (node (lf 136905641320629) (lf 990883183660974118) (lf 136905641320629) (lf 136905641320629)) (lf 3416479))) (node (node (node (lf 7305658333200028598407) (lf 113260637044776) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11363716799950966136882) (lf 9150548916650155622428) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 51133398278219) (lf 122607895248952) (lf 51133398278219) (lf 51133398278219)) (node (lf 141304224522429) (lf 6936804531906789441586) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 720655664502898824) (lf 113262784528448) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 855787295844221082) (lf 7896026217641687826484) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1876069) (lf 630578720528236552) (lf 1876069) (lf 1876069)) (node (lf 3408159) (lf 909834884116725828) (lf 3408159) (lf 3408159))) (node (node (lf 12684861595) (lf 981863889644093456) (lf 12684861595) (lf 12684861595)) (node (lf 13758931077) (lf 131955086458944) (lf 13758931077) (lf 13758931077)) (node (lf 1957999) (lf 8560036924712169029644) (lf 1957999) (lf 1957999)) (lf 3277139)) (node (node (lf 8486322024707295297670) (lf 138546787123224) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12322785372643846045710) (lf 122604942082060) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 8121147507) (lf 882796793678037030) (lf 8121147507) (lf 8121147507)) (lf 963859940119330832)))) (node (node (node (node (lf 90119) (lf 13423108120) (lf 90119) (lf 90119)) (node (lf 7315218445) (lf 1135026961187029016) (lf 7315218445) (lf 7315218445)) (node (lf 12470512453668770955282) (lf 1004411579695415334) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 66528305946681) (lf 882806686598234154) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 13624254603) (lf 1116999921649516590) (lf 13624254603) (lf 13624254603)) (node (lf 135802102669479) (lf 102258876825640) (lf 135802102669479) (lf 135802102669479)) (node (lf 8389369885) (lf 1004418178778546244) (lf 8389369885) (lf 8389369885)) (node (lf 2056383) (lf 882806687403638840) (lf 2056383) (lf 2056383))) (node (node (lf 1482885) (lf 113263389466702) (lf 1482885) (lf 1482885)) (node (lf 4094074909) (lf 981896881033134132) (lf 4094074909) (lf 4094074909)) (node (lf 7449927751) (lf 1044909887320309768) (lf 7449927751) (lf 7449927751)) (node (lf 3309875) (lf 1098989367538155594) (lf 3309875) (lf 3309875))) (node (node (lf 1564833) (lf 109961631989784) (lf 1564833) (lf 1564833)) (node (lf 8486466157489704943750) (lf 1135020369217814606) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13577380161132323242064) (lf 7305757406889440149516) (lf 13577380161132323242064) (lf 13577380161132323242064)) (lf 3260771))) (node (node (node (lf 1335443) (lf 819744752848519196) (lf 1335443) (lf 1335443)) (node (lf 16107552912) (lf 918834390011133980) (lf 16107552912) (lf 16107552912)) (node (lf 1810629) (lf 108864469516330) (lf 1810629) (lf 1810629)) (node (lf 1153058410315284664) (lf 891820483057057834) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 918820095354028164) (lf 1135014320561684532) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 66524816023607) (lf 119860189937704) (lf 66524816023607) (lf 66524816023607)) (node (lf 8657805393) (lf 122609103142986) (lf 8657805393) (lf 8657805393)) (node (lf 8657969217) (lf 990893079266000952) (lf 8657969217) (lf 8657969217))) (node (node (lf 10330428900450345598984) (lf 981902379597906006) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 516143) (lf 1080973873946427446) (lf 516143) (lf 516143)) (node (lf 13282196226605860044900) (lf 8560136001704948105224) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3408193) (lf 120953527566424) (lf 3408193) (lf 3408193))) (node (node (lf 2214797329) (lf 136347495235608) (lf 2214797329) (lf 2214797329)) (node (lf 113813212455051) (lf 1135024767532761174) (lf 113813212455051) (lf 113813212455051)) (node (lf 16846315731) (lf 1044912086343942156) (lf 16846315731) (lf 16846315731)) (lf 3277173))) (node (node (node (lf 2617319431) (lf 95668450738216) (lf 2617319431) (lf 2617319431)) (node (lf 8929061901273753084066) (lf 927851484870721564) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 135804116066455) (lf 122607492595762) (lf 135804116066455) (lf 135804116066455)) (node (lf 16846119099) (lf 7248412714) (lf 16846119099) (lf 16846119099))) (node (node (lf 44531361898509) (lf 112162669617210) (lf 44531361898509) (lf 44531361898509)) (node (lf 12416630964) (lf 1117010363385823272) (lf 12416630964) (lf 12416630964)) (node (lf 1876131) (lf 134155384815704) (lf 1876131) (lf 1876131)) (node (lf 3375377) (lf 1044938474622943292) (lf 3375377) (lf 3375377))) (node (node (lf 12550627467) (lf 927820693310210064) (lf 12550627467) (lf 12550627467)) (node (lf 1663171) (lf 8855419042361449857082) (lf 1663171) (lf 1663171)) (node (lf 1117024664621449416) (lf 1098953083654373384) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3342663)) (node (node (lf 1368103) (lf 112162400288792) (lf 1368103) (lf 1368103)) (node (lf 990904631520952460) (lf 1004403881100640264) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 139104933028069) (lf 7231952430489609371686) (lf 139104933028069) (lf 139104933028069)) (lf 3383707))) (node (node (node (lf 9739988966106397196292) (lf 131952334995496) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12685058227) (lf 112161863352360) (lf 12685058227) (lf 12685058227)) (node (lf 12765696388745191374922) (lf 1098983324787834936) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 1153060609606779068) (lf 828760195219259442) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 5570453523) (lf 119859854393408) (lf 5570453523) (lf 5570453523)) (node (lf 1126004372998078618) (lf 112162266153012) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 860261) (lf 6789149491433807593480) (lf 860261) (lf 860261)) (node (lf 3260709) (lf 107759388000324) (lf 3260709) (lf 3260709))) (node (node (lf 12684894365) (lf 900818891184701456) (lf 12684894365) (lf 12684894365)) (node (lf 56630687948871) (lf 1117010363385823296) (lf 56630687948871) (lf 56630687948871)) (node (lf 7449731119) (lf 882782497342308364) (lf 7449731119) (lf 7449731119)) (lf 3490135)) (node (node (lf 31338833174537) (lf 119860189937688) (lf 31338833174537) (lf 31338833174537)) (node (lf 131405532717255) (lf 1004406080392364044) (lf 131405532717255) (lf 131405532717255)) (node (lf 7986896983) (lf 909818390100131878) (lf 7986896983) (lf 7986896983)) (lf 1135014318145765392)))) (node (node (node (node (lf 1106053) (lf 113260637044760) (lf 1106053) (lf 1106053)) (node (lf 1351139265865924620) (lf 109961632088092) (lf 1351139265865924620) (lf 1351139265865924620)) (node (lf 16309248211) (lf 122606687289382) (lf 16309248211) (lf 16309248211)) (node (lf 113643491687329514818043960) (lf 990893079265738794) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 1155085) (lf 878301994975412276) (lf 1155085) (lf 1155085)) (node (lf 7010591510958326464662) (lf 1116994970222805032) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 139103053766861) (lf 107764958199876) (lf 139103053766861) (lf 139103053766861)) (node (lf 1958111) (lf 891813886658396216) (lf 1958111) (lf 1958111))) (node (node (lf 3691192343) (lf 131955086876784) (lf 3691192343) (lf 3691192343)) (node (lf 103916399665309) (lf 8855401024664405458996) (lf 103916399665309) (lf 103916399665309)) (node (lf 16577798375) (lf 6936804508817045258248) (lf 16577798375) (lf 16577798375)) (node (lf 3359031) (lf 1098993765584617552) (lf 3359031) (lf 3359031))) (node (node (lf 1564827) (lf 1116978477548142616) (lf 1564827) (lf 1564827)) (node (lf 128106595131529) (lf 1135024767264325718) (lf 128106595131529) (lf 128106595131529)) (node (lf 17248952553) (lf 846753703007846412) (lf 17248952553) (lf 17248952553)) (lf 3309929))) (node (node (node (lf 73733) (lf 89620667170844) (lf 73733) (lf 73733)) (node (lf 32439284441139) (lf 918836589034422300) (lf 32439284441139) (lf 32439284441139)) (node (lf 1761367) (lf 12818513962) (lf 1761367) (lf 1761367)) (node (lf 2056315) (lf 1044942872669356074) (lf 2056315) (lf 2056315))) (node (node (lf 5301739535) (lf 112162401181750) (lf 5301739535) (lf 5301739535)) (node (lf 35737953542185) (lf 113263388508200) (lf 35737953542185) (lf 35737953542185)) (node (lf 1585337443753263136) (lf 122609103372362) (lf 1585337443753263136) (lf 1585337443753263136)) (node (lf 17249018097) (lf 8560280143281303289912) (lf 17249018097) (lf 17249018097))) (node (node (lf 84628054252200188107210760) (lf 1135024766928781398) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 11806208975238779568160) (lf 109963645550650) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 13282196226605860028456) (lf 7453367386077380771848) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 3522881)) (node (node (lf 270353) (lf 819754091852234776) (lf 270353) (lf 270353)) (node (lf 129207314800843) (lf 1135039061183922288) (lf 129207314800843) (lf 129207314800843)) (node (lf 2007157) (lf 1098955282677858316) (lf 2007157) (lf 2007157)) (lf 3424633))) (node (node (node (lf 10134560903) (lf 107214597963816) (lf 10134560903) (lf 10134560903)) (node (lf 1482805) (lf 1117002669220626460) (lf 1482805) (lf 1482805)) (node (lf 1108007568553853078) (lf 1099000916571226162) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 68727329235005) (lf 127550328864810) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 10035389081661512728584) (lf 1116999922454822970) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 16644513974) (lf 1135026961187029032) (lf 16644513974) (lf 16644513974)) (node (lf 1892515) (lf 127558314983528) (lf 1892515) (lf 1892515)) (node (lf 3375385) (lf 990895278289256508) (lf 3375385) (lf 3375385))) (node (node (lf 1286173) (lf 900805697044971536) (lf 1286173) (lf 1286173)) (node (lf 178125514752004) (lf 113263120072768) (lf 178125514752004) (lf 178125514752004)) (node (lf 7181262891) (lf 74774039166984) (lf 7181262891) (lf 7181262891)) (lf 3359055)) (node (node (lf 10847144907794660253702) (lf 1116994970222805016) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 120960037978252) (lf 122604673957896) (lf 120960037978252) (lf 120960037978252)) (node (lf 136905641205941) (lf 8560118003799113007142) (lf 136905641205941) (lf 136905641205941)) (lf 89619861536784))) (node (node (node (lf 110510650499207) (lf 138551552344104) (lf 110510650499207) (lf 110510650499207)) (node (lf 134702859493557) (lf 112162266054696) (lf 134702859493557) (lf 134702859493557)) (node (lf 138003542139083) (lf 1004411581171810364) (lf 138003542139083) (lf 138003542139083)) (node (lf 1056879) (lf 891810588123512882) (lf 1056879) (lf 1056879))) (node (node (lf 1728659) (lf 136352529055808) (lf 1728659) (lf 1728659)) (node (lf 35738222026781) (lf 1080962874132135988) (lf 35738222026781) (lf 35738222026781)) (node (lf 7852564549) (lf 747672310840082440) (lf 7852564549) (lf 7852564549)) (node (lf 3211559) (lf 1044942872938086468) (lf 3211559) (lf 3211559))) (node (node (lf 14832607389) (lf 112159850233872) (lf 14832607389) (lf 14832607389)) (node (lf 118211393167559) (lf 1135039055815114816) (lf 118211393167559) (lf 118211393167559)) (node (lf 16175194287) (lf 76971719868428) (lf 16175194287) (lf 16175194287)) (lf 3391835)) (node (node (lf 7046897705) (lf 113263388508184) (lf 7046897705) (lf 7046897705)) (node (lf 1071978770998050958) (lf 122604942393356) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16712130775) (lf 91266713518118) (lf 16712130775) (lf 16712130775)) (lf 13086556184)))) (node (node (node (node (lf 1597573) (lf 119859854393368) (lf 1597573) (lf 1597573)) (node (lf 11745419407) (lf 1080949679992406044) (lf 11745419407) (lf 11745419407)) (node (lf 8929206034056095482002) (lf 122606687453222) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 136905775554745) (lf 882808885621522474) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 112710479093899) (lf 112163273736244) (lf 112710479093899) (lf 112710479093899)) (node (lf 9076653868811560468630) (lf 117653516058664) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14832738461) (lf 122608834707526) (lf 14832738461) (lf 14832738461)) (node (lf 8658067577) (lf 909828287046959160) (lf 8658067577) (lf 8658067577))) (node (node (lf 14429642899) (lf 138552156905596) (lf 14429642899) (lf 14429642899)) (node (lf 103916332548252) (lf 9150666023434607001652) (lf 103916332548252) (lf 103916332548252)) (node (lf 16040911015) (lf 8117396129536604045320) (lf 16040911015) (lf 16040911015)) (node (lf 3178809) (lf 134148203937872) (lf 3178809) (lf 3178809))) (node (node (lf 1826967) (lf 102258474024984) (lf 1826967) (lf 1826967)) (node (lf 1044945627757707400) (lf 1117024662405972080) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7852679251) (lf 891789699281633292) (lf 7852679251) (lf 7852679251)) (lf 3309933))) (node (node (node (lf 565253) (lf 927848736091652124) (lf 565253) (lf 565253)) (node (lf 102816619602099) (lf 9297996768450533867548) (lf 102816619602099) (lf 102816619602099)) (node (lf 65426915254295) (lf 14966161450) (lf 65426915254295) (lf 65426915254295)) (node (lf 16980599027) (lf 108857020432426) (lf 16980599027) (lf 16980599027))) (node (node (lf 11745239183) (lf 981884785264377910) (lf 11745239183) (lf 11745239183)) (node (lf 66524279119913) (lf 136353133035560) (lf 66524279119913) (lf 66524279119913)) (node (lf 876647) (lf 12818677840) (lf 876647) (lf 876647)) (node (lf 3285391) (lf 882808886963765308) (lf 3285391) (lf 3285391))) (node (node (lf 6107144219) (lf 1135026965952036954) (lf 6107144219) (lf 6107144219)) (node (lf 11806492703664705568800) (lf 1116994970222854202) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 136905372803301) (lf 891787498379329544) (lf 136905372803301) (lf 136905372803301)) (lf 3227973)) (node (node (lf 1368227) (lf 927840484519739416) (lf 1368227) (lf 1368227)) (node (lf 8634004080183119200394) (lf 9150666042126304673878) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 13724936101522781798452) (lf 891803990382428198) (lf 13724936101522781798452) (lf 13724936101522781798452)) (lf 3187075))) (node (node (node (lf 13355835527) (lf 13086752808) (lf 13355835527) (lf 13355835527)) (node (lf 7852171315) (lf 981896879422521372) (lf 7852171315) (lf 7852171315)) (node (lf 66526426882073) (lf 1004413779926663224) (lf 66526426882073) (lf 66526426882073)) (node (lf 114852675792889672121417788) (lf 120953527566378) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 88520417976457) (lf 13423370304) (lf 88520417976457) (lf 88520417976457)) (node (lf 94905178124558541550600218) (lf 918833291707449390) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1990851) (lf 6789032397843495747592) (lf 1990851) (lf 1990851)) (node (lf 3391773) (lf 1044938474891575356) (lf 3391773) (lf 3391773))) (node (node (lf 85837127663781805736280076) (lf 109960826781712) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 13758963909) (lf 136352864600128) (lf 13758963909) (lf 13758963909)) (node (lf 8389501035) (lf 9003056017858387312648) (lf 8389501035) (lf 8389501035)) (lf 3211601)) (node (node (lf 819750800901554310) (lf 117653516058648) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 61028331806791) (lf 105012488142856) (lf 61028331806791) (lf 61028331806791)) (node (lf 16980549813) (lf 8560136018197622521894) (lf 16980549813) (lf 16980549813)) (lf 89619861864464))) (node (node (node (lf 900799099506311300) (lf 107214061174830) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1499191) (lf 1080962874132037672) (lf 1499191) (lf 1499191)) (node (lf 8191345281055680184474) (lf 122608163684412) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2105595) (lf 990889780731117618) (lf 2105595) (lf 2105595))) (node (node (lf 14161240211) (lf 13691846851) (lf 14161240211) (lf 14161240211)) (node (lf 8389107771) (lf 927851486481334324) (lf 8389107771) (lf 8389107771)) (node (lf 15638241477) (lf 828737101985300488) (lf 15638241477) (lf 15638241477)) (node (lf 3162411) (lf 1098987168514834502) (lf 3162411) (lf 3162411))) (node (node (lf 270359) (lf 963880281084444688) (lf 270359) (lf 270359)) (node (lf 118210990497927) (lf 119860459274330) (lf 118210990497927) (lf 118210990497927)) (node (lf 16040911023) (lf 1098955282677317644) (lf 16040911023) (lf 16040911023)) (lf 3408225)) (node (node (lf 3959808043) (lf 136353133035544) (lf 3959808043) (lf 3959808043)) (node (lf 5436465169) (lf 122604942622732) (lf 5436465169) (lf 5436465169)) (node (lf 16577781975) (lf 91266713583654) (lf 16577781975) (lf 16577781975)) (lf 98960543219736))))) (node (node (node (node (node (lf 90117) (lf 107214866432024) (lf 90117) (lf 90117)) (node (lf 352269) (lf 1080981565829988376) (lf 352269) (lf 352269)) (node (lf 63228026216531) (lf 1004403883113906214) (lf 63228026216531) (lf 63228026216531)) (node (lf 70926621122649) (lf 828760191729549354) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 5033517067) (lf 981880387217866798) (lf 5033517067) (lf 5033517067)) (node (lf 101717107957911) (lf 112162400288808) (lf 101717107957911) (lf 101717107957911)) (node (lf 8389369947) (lf 1004411581708681284) (lf 8389369947) (lf 8389369947)) (node (lf 2056439) (lf 8560136028093227171896) (lf 2056439) (lf 2056439))) (node (node (lf 12147990661) (lf 131954818441328) (lf 12147990661) (lf 12147990661)) (node (lf 4362575901) (lf 1135017069340753972) (lf 4362575901) (lf 4362575901)) (node (lf 7986815079) (lf 74772159741960) (lf 7986815079) (lf 7986815079)) (node (lf 3457327) (lf 111056580640842) (lf 3457327) (lf 3457327))) (node (node (lf 1319067) (lf 9150548910053085855760) (lf 1319067) (lf 1319067)) (node (lf 7896134315035445444742) (lf 981897981886939214) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 111225898279995991999184976) (lf 8117396131735627300876) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (lf 3539297))) (node (node (node (lf 1204363) (lf 89620666974236) (lf 1204363) (lf 1204363)) (node (lf 1425552) (lf 918833290499489820) (lf 1425552) (lf 1425552)) (node (lf 1728709) (lf 105015977410602) (lf 1728709) (lf 1728709)) (node (lf 141303956185273) (lf 990895278289027114) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 702640716170477700) (lf 981891933230809140) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 66524279136309) (lf 13691846696) (lf 66524279136309) (lf 66524279136309)) (node (lf 1827031) (lf 108858899480639) (lf 1827031) (lf 1827031)) (node (lf 1056889) (lf 1098979471933440056) (lf 1056889) (lf 1056889))) (node (node (lf 48930482233353) (lf 1117005970372755534) (lf 48930482233353) (lf 48930482233353)) (node (lf 532543) (lf 112163609296950) (lf 532543) (lf 532543)) (node (lf 62129454243881) (lf 846751502105542664) (lf 62129454243881) (lf 62129454243881)) (node (lf 3506491) (lf 134148204101712) (lf 3506491) (lf 3506491))) (node (node (lf 2214830097) (lf 117653515862040) (lf 2214830097) (lf 2214830097)) (node (lf 12175328519691862294538) (lf 1135020369486250062) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16443662515) (lf 76973062357004) (lf 16443662515) (lf 16443662515)) (lf 3506545))) (node (node (node (lf 13221601413) (lf 1116999920441557020) (lf 13221601413) (lf 13221601413)) (node (lf 102816619585683) (lf 1116978477548437532) (lf 102816619585683) (lf 102816619585683)) (node (lf 12618104419007622332438) (lf 1004410480989077554) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 16846315707) (lf 111057922768938) (lf 16846315707) (lf 16846315707))) (node (node (lf 13892706439) (lf 102265520652346) (lf 13892706439) (lf 13892706439)) (node (lf 66524279021593) (lf 1117005965339246632) (lf 66524279021593) (lf 66524279021593)) (node (lf 1925349) (lf 127558314950744) (lf 1925349) (lf 1925349)) (node (lf 3227913) (lf 8117477222917199183932) (lf 3227913) (lf 3227913))) (node (node (lf 14698127515) (lf 79169132363792) (lf 14698127515) (lf 14698127515)) (node (lf 680003) (lf 1080976073238118458) (lf 680003) (lf 680003)) (node (lf 1080992019110461640) (lf 74772696924168) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3211591)) (node (node (lf 434181) (lf 1135006070465789976) (lf 434181) (lf 434181)) (node (lf 121509793849485) (lf 105012487602184) (lf 121509793849485) (lf 121509793849485)) (node (lf 16980549875) (lf 1044926379994726438) (lf 16980549875) (lf 16980549875)) (lf 3506557))) (node (node (node (lf 1122313) (lf 113262784528424) (lf 1122313) (lf 1122313)) (node (lf 103916265447603) (lf 9298122869240100470812) (lf 103916265447603) (lf 103916265447603)) (node (lf 67626206978123) (lf 1004423675531460664) (lf 67626206978123) (lf 67626206978123)) (node (lf 1153060609606975708) (lf 828760193340211250) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1204243) (lf 117658683621440) (lf 1204243) (lf 1204243)) (node (lf 1126004373065261234) (lf 9150404814656219037748) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 7315726437) (lf 8117197971152999383048) (lf 7315726437) (lf 7315726437)) (node (lf 3490079) (lf 107758045757508) (lf 3490079) (lf 3490079))) (node (node (lf 103914386186381) (lf 1080943082922639376) (lf 103914386186381) (lf 103914386186381)) (node (lf 125907840311429) (lf 136353133035584) (lf 125907840311429) (lf 125907840311429)) (node (lf 7584211047) (lf 747674511205515276) (lf 7584211047) (lf 7584211047)) (lf 3342675)) (node (node (lf 3825541159) (lf 13691846680) (lf 3825541159) (lf 3825541159)) (node (lf 12322920481182758551566) (lf 1004400582834143244) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 8121147495) (lf 891803991053746214) (lf 8121147495) (lf 8121147495)) (lf 963877532305375248)))) (node (node (node (node (lf 155655) (lf 13423370264) (lf 155655) (lf 155655)) (node (lf 499725) (lf 1117024657037197336) (lf 499725) (lf 499725)) (node (lf 14698602707) (lf 1004413778718703654) (lf 14698602707) (lf 14698602707)) (node (lf 66527500640313) (lf 891813885987192874) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 13624270987) (lf 1135002774548742190) (lf 13624270987) (lf 13624270987)) (node (lf 135802102669463) (lf 109963645501480) (lf 135802102669463) (lf 135802102669463)) (node (lf 14832853197) (lf 122608700555332) (lf 14832853197) (lf 14832853197)) (node (lf 2023663) (lf 882806687940509752) (lf 2023663) (lf 2023663))) (node (node (lf 98966516678788) (lf 117661435715670) (lf 98966516678788) (lf 98966516678788)) (node (lf 8389107765) (lf 1117004869854494772) (lf 8389107765) (lf 8389107765)) (node (lf 7986798663) (lf 74774038790152) (lf 7986798663) (lf 7986798663)) (node (lf 3375413) (lf 1044946171472969802) (lf 3375413) (lf 3375413))) (node (node (lf 1826977) (lf 112160655245336) (lf 1826977) (lf 1826977)) (node (lf 128106595147973) (lf 981902379933450326) (lf 128106595147973) (lf 128106595147973)) (node (lf 13577380161132323209296) (lf 846753701128798220) (lf 13577380161132323209296) (lf 13577380161132323209296)) (lf 3178857))) (node (node (node (lf 1597587) (lf 878301993364799516) (lf 1597587) (lf 1597587)) (node (lf 16107552912) (lf 9150404801462079504412) (lf 16107552912) (lf 16107552912)) (node (lf 2007261) (lf 122608834625578) (lf 2007261) (lf 2007261)) (node (lf 1121531563521933496) (lf 909834881834975274) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 918820095555379332) (lf 100066497396790) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 31339772715033) (lf 131954818023464) (lf 31339772715033) (lf 31339772715033)) (node (lf 6241787937) (lf 122609103208522) (lf 6241787937) (lf 6241787937)) (node (lf 1056833) (lf 1044936275599753272) (lf 1056833) (lf 1056833))) (node (node (lf 10330573015638421454856) (lf 1080981571400237142) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 1564859) (lf 1117002670965456950) (lf 1564859) (lf 1564859)) (node (lf 13282160193960349040680) (lf 846751503984590856) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3440961) (lf 127550597431384) (lf 3440961) (lf 3440961))) (node (node (lf 4362346521) (lf 138546786926616) (lf 4362346521) (lf 4362346521)) (node (lf 129207314784459) (lf 1080983771027472474) (lf 129207314784459) (lf 129207314784459)) (node (lf 16846315699) (lf 76973062422540) (lf 16846315699) (lf 16846315699)) (lf 3309941))) (node (node (node (lf 4764803079) (lf 98966985670696) (lf 4764803079) (lf 4764803079)) (node (lf 8929043885775664726162) (lf 963880281889751068) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1108007568553951430) (lf 1044957721042681906) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2072701) (lf 134148203872298) (lf 2072701) (lf 2072701))) (node (node (lf 44531361882121) (lf 927843788759089210) (lf 44531361882121) (lf 44531361882121)) (node (lf 136351858475188) (lf 1135024762163740712) (lf 136351858475188) (lf 136351858475188)) (node (lf 1925351) (lf 1044957723861254236) (lf 1925351) (lf 1925351)) (node (lf 3457297) (lf 103361341423676) (lf 3457297) (lf 3457297))) (node (node (lf 14698111115) (lf 1080943082922508304) (lf 14698111115) (lf 14698111115)) (node (lf 1728707) (lf 9150566947541339553850) (lf 1728707) (lf 1728707)) (node (lf 1925227) (lf 945830694444744712) (lf 1925227) (lf 1925227)) (lf 3162443)) (node (node (lf 30239724216359) (lf 1116992771199516696) (lf 30239724216359) (lf 30239724216359)) (node (lf 112713499443340) (lf 1004406080123928584) (lf 112713499443340) (lf 112713499443340)) (node (lf 16980582645) (lf 828753596270444582) (lf 16980582645) (lf 16980582645)) (lf 3408255))) (node (node (node (lf 9740061023700435124228) (lf 136350381572136) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 134702859460787) (lf 819754091852234792) (lf 134702859460787) (lf 134702859460787)) (node (lf 12765696388745191374874) (lf 1099000916973879352) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 1139548161054572732) (lf 9002839868166017318962) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 1237139) (lf 131952334995520) (lf 1237139) (lf 1237139)) (node (lf 1548349) (lf 927840484519837748) (lf 1548349) (lf 1548349)) (node (lf 7852630117) (lf 6936723444023752441864) (lf 7852630117) (lf 7852630117)) (node (lf 3309861) (lf 1098986069003272260) (lf 3309861) (lf 3309861))) (node (node (lf 103914654638221) (lf 918833289694183440) (lf 103914654638221) (lf 103914654638221)) (node (lf 12027664488512300269574) (lf 1135024762163740736) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16175194347) (lf 891789696731267084) (lf 16175194347) (lf 16175194347)) (lf 3539287)) (node (node (lf 57728185999399) (lf 131954818023448) (lf 57728185999399) (lf 57728185999399)) (node (lf 113813078204559) (lf 1004410478438940684) (lf 113813078204559) (lf 113813078204559)) (node (lf 7986667575) (lf 909818391442309158) (lf 7986667575) (lf 7986667575)) (lf 89620666875928)))) (node (node (node (node (lf 1138821) (lf 113262784528408) (lf 1138821) (lf 1138821)) (node (lf 1433647) (lf 112160655343644) (lf 1433647) (lf 1433647)) (node (lf 14698569875) (lf 1004423674323501094) (lf 14698569875) (lf 14698569875)) (node (lf 113643749955258445145505848) (lf 1044936275599491114) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1946296333) (lf 98966985769012) (lf 1946296333) (lf 1946296333)) (node (lf 9076653869361651925158) (lf 13422297128) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 121510733389981) (lf 122608700719172) (lf 121510733389981) (lf 121510733389981)) (node (lf 1958079) (lf 891813887195267128) (lf 1958079) (lf 1958079))) (node (node (lf 5838675991) (lf 131955087138928) (lf 5838675991) (lf 5838675991)) (node (lf 139100906021045) (lf 9150548929844295155764) (lf 139100906021045) (lf 139100906021045)) (node (lf 15638257863) (lf 7231952413996934955016) (lf 15638257863) (lf 15638257863)) (node (lf 3408183) (lf 120952453791824) (lf 3408183) (lf 3408183))) (node (node (lf 1826971) (lf 1134992876326060056) (lf 1826971) (lf 1826971)) (node (lf 127556839325892) (lf 1080983770759037018) (lf 127556839325892) (lf 127556839325892)) (node (lf 140753663541480) (lf 7305793435686459179020) (lf 140753663541480) (lf 140753663541480)) (lf 3342697))) (node (node (node (lf 4630585349) (lf 107212853215260) (lf 4630585349) (lf 4630585349)) (node (lf 11289920813158069854226) (lf 7600896313666168111132) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 48934106587207) (lf 14965997610) (lf 48934106587207) (lf 48934106587207)) (node (lf 8389615707) (lf 107759387836458) (lf 8389615707) (lf 8389615707))) (node (node (lf 5301985295) (lf 927841589735833654) (lf 5301985295) (lf 5301985295)) (node (lf 35737953542169) (lf 117661435084840) (lf 35737953542169) (lf 35737953542169)) (node (lf 1585337443484827680) (lf 122609640030288) (lf 1585337443484827680) (lf 1585337443484827680)) (node (lf 3162371) (lf 990893080339775544) (lf 3162371) (lf 3162371))) (node (node (lf 10330573028833030774792) (lf 1080983768276009050) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 11806492703664705601592) (lf 112162668806202) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 136905372803303) (lf 882780299124572168) (lf 136905372803303) (lf 136905372803303)) (lf 3547567)) (node (node (lf 532513) (lf 98960341893144) (lf 532513) (lf 532513)) (node (lf 120410416439435) (lf 1135043459230433400) (lf 120410416439435) (lf 120410416439435)) (node (lf 68727597867061) (lf 828753594659717158) (lf 68727597867061) (lf 68727597867061)) (lf 3449251))) (node (node (node (lf 11208302727) (lf 102265520603176) (lf 11208302727) (lf 11208302727)) (node (lf 3825639475) (lf 1135017067730141212) (lf 3825639475) (lf 3825639475)) (node (lf 9076798001593970114710) (lf 860290895269298232) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 68726792364093) (lf 7248478250) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 10035389081661512712200) (lf 1135009371618508858) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 16644513972) (lf 1117024657037197352) (lf 16644513972) (lf 16644513972)) (node (lf 1990891) (lf 1099005867393450088) (lf 1990891) (lf 1990891)) (node (lf 3424537) (lf 103361341489212) (lf 3424537) (lf 3424537))) (node (node (lf 10478020867438799962124) (lf 918820095554453520) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 1459221259480481796) (lf 117661166649408) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16040943819) (lf 8560280116893024223240) (lf 16040943819) (lf 16040943819)) (lf 3457359)) (node (node (lf 10847144912192706764806) (lf 13422297112) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 1695823) (lf 1004418174752014344) (lf 1695823) (lf 1695823)) (node (lf 16712114357) (lf 828753598149492774) (lf 16712114357) (lf 16712114357)) (lf 89619861667856))) (node (node (node (lf 110510650499205) (lf 810743601377476654) (lf 110510650499205) (lf 110510650499205)) (node (lf 16443187381) (lf 927840484519739432) (lf 16443187381) (lf 16443187381)) (node (lf 121510733373595) (lf 122608163618876) (lf 121510733373595) (lf 121510733373595)) (node (lf 1007735) (lf 891810590002561074) (lf 1007735) (lf 1007735))) (node (node (lf 12013723795) (lf 138549404860480) (lf 12013723795) (lf 12013723795)) (node (lf 68723839311931) (lf 1116991671687970868) (lf 68723839311931) (lf 68723839311931)) (node (lf 958565) (lf 8117315064743311228936) (lf 958565) (lf 958565)) (node (lf 3309863) (lf 1098986069003436100) (lf 3309863) (lf 3309863))) (node (node (lf 121508719730829) (lf 1116971880478670864) (lf 121508719730829) (lf 121508719730829)) (node (lf 127007486189767) (lf 1135043453861691456) (lf 127007486189767) (lf 127007486189767)) (node (lf 16040943823) (lf 990868890009813004) (lf 16040943823) (lf 16040943823)) (lf 3490139)) (node (node (lf 7046766601) (lf 117661435084824) (lf 7046766601) (lf 7046766601)) (node (lf 1071978770998018190) (lf 1004418175020449804) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16712130743) (lf 1098969576328790054) (lf 16712130743) (lf 16712130743)) (lf 95668450738200)))) (node (node (node (node (lf 1138823) (lf 131954482479128) (lf 1138823) (lf 1138823)) (node (lf 16040452263) (lf 1116978477548240924) (lf 16040452263) (lf 16040452263)) (node (lf 14832787653) (lf 1099000915765919782) (lf 14832787653) (lf 14832787653)) (node (lf 136905775456441) (lf 891816085010481194) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 86321394720901) (lf 927840490224205876) (lf 86321394720901) (lf 86321394720901)) (node (lf 1515577) (lf 119852807749672) (lf 1515577) (lf 1515577)) (node (lf 16980353181) (lf 1004418178912763974) (lf 16980353181) (lf 16980353181)) (node (lf 8658067569) (lf 101160975990840) (lf 8658067569) (lf 8658067569))) (node (node (lf 12282159239) (lf 963883580894396494) (lf 12282159239) (lf 12282159239)) (node (lf 138551150198964) (lf 9298276004821570879540) (lf 138551150198964) (lf 138551150198964)) (node (lf 16577781959) (lf 8560117987306438590472) (lf 16577781959) (lf 16577781959)) (node (lf 3277113) (lf 120953527566416) (lf 3277113) (lf 3277113))) (node (node (lf 1564815) (lf 4295295000) (lf 1564815) (lf 1564815)) (node (lf 127556839325832) (lf 1135039060915486832) (lf 127556839325832) (lf 127556839325832)) (node (lf 7852679219) (lf 909804096448970764) (lf 7852679219) (lf 7852679219)) (lf 3285391))) (node (node (node (lf 9463472261) (lf 963877533110681628) (lf 9463472261) (lf 9463472261)) (node (lf 100617462112403) (lf 109961632284700) (lf 100617462112403) (lf 100617462112403)) (node (lf 47834326425623) (lf 134155384815658) (lf 47834326425623) (lf 47834326425623)) (node (lf 16980599019) (lf 1044943972181000234) (lf 16980599019) (lf 16980599019))) (node (node (lf 13892722831) (lf 1116992774085738550) (lf 13892722831) (lf 13892722831)) (node (lf 66524279119897) (lf 138552156323880) (lf 66524279119897) (lf 66524279119897)) (node (lf 942183) (lf 122609640079442) (lf 942183) (lf 942183)) (node (lf 3326211) (lf 882808888305942588) (lf 3326211) (lf 3326211))) (node (node (lf 6107389979) (lf 1135039058432458864) (lf 6107389979) (lf 6107389979)) (node (lf 1597507) (lf 1135009369000771642) (lf 1597507) (lf 1597507)) (node (lf 132506789388489) (lf 891787498916200456) (lf 132506789388489) (lf 132506789388489)) (lf 3260741)) (node (node (lf 1466531) (lf 963869282075574296) (lf 1466531) (lf 1466531)) (node (lf 8634058123378647646346) (lf 122606687084582) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 13724936103172250566708) (lf 909818389160345638) (lf 13724936103172250566708) (lf 13724936103172250566708)) (lf 3219847))) (node (node (node (lf 11208417415) (lf 13423108136) (lf 11208417415) (lf 11208417415)) (node (lf 4094107701) (lf 1080976071224852508) (lf 4094107701) (lf 4094107701)) (node (lf 8120901657) (lf 122607895183416) (lf 8120901657) (lf 8120901657)) (node (lf 114852675792886373586534460) (lf 127550597431338) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 9731940489) (lf 13691543616) (lf 9731940489) (lf 9731940489)) (node (lf 103916399648923) (lf 9150395804158429397038) (lf 103916399648923) (lf 103916399648923)) (node (lf 1990819) (lf 7231754255613330292744) (lf 1990819) (lf 1990819)) (node (lf 3490077) (lf 891820484265033796) (lf 3490077) (lf 3490077))) (node (node (lf 10478164998020038606860) (lf 112159850037264) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 15369576645) (lf 138551887888448) (lf 15369576645) (lf 15369576645)) (node (lf 7584194661) (lf 1098953083654602760) (lf 7584194661) (lf 7584194661)) (lf 3244369)) (node (node (lf 1035927981531652258) (lf 119852807749656) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 44535523106831) (lf 122604674187272) (lf 44535523106831) (lf 44535523106831)) (node (lf 16443547829) (lf 846767996659007526) (lf 16443547829) (lf 16443547829)) (lf 107212047908880))) (node (node (node (lf 109960357789828) (lf 109962841055278) (lf 109960357789828) (lf 109960357789828)) (node (lf 31339772796967) (lf 1116991671687872552) (lf 31339772796967) (lf 31339772796967)) (node (lf 9224371956933029675162) (lf 1044957721713770556) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2105591) (lf 1098976173398786098) (lf 2105591) (lf 2105591))) (node (node (lf 14161436819) (lf 113263120769102) (lf 14161436819) (lf 14161436819)) (node (lf 68723570860061) (lf 963880283500363828) (lf 68723570860061) (lf 68723570860061)) (node (lf 16443547845) (lf 846751500763217928) (lf 16443547845) (lf 16443547845)) (node (lf 3375405) (lf 108858899628102) (lf 3375405) (lf 3375405))) (node (node (lf 270351) (lf 1080973871396290576) (lf 270351) (lf 270351)) (node (lf 127008023109831) (lf 131955087179888) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040714415) (lf 6936804511016068513804) (lf 16040714415) (lf 16040714415)) (lf 3440993)) (node (node (lf 3154468875) (lf 138552156323864) (lf 3154468875) (lf 3154468875)) (node (lf 62127843434513) (lf 1099000914021089292) (lf 62127843434513) (lf 62127843434513)) (node (lf 16577781943) (lf 1098969576328855590) (lf 16577781943) (lf 16577781943)) (lf 107214463729688))))) (node (node (node (node (node (lf 155653) (lf 10939269144) (lf 155653) (lf 155653)) (node (lf 892971) (lf 1135024762163740696) (lf 892971) (lf 892971)) (node (lf 12470512453668972421186) (lf 1004406082137194534) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 66528306077785) (lf 1098976173398310954) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 9597722763) (lf 1080959579020197934) (lf 9597722763) (lf 9597722763)) (node (lf 135802102669491) (lf 1080963973643681832) (lf 135802102669491) (lf 135802102669491)) (node (lf 6241869853) (lf 1004413780731969604) (lf 6241869853) (lf 6241869853)) (node (lf 2056431) (lf 846777892263657528) (lf 2056431) (lf 2056431))) (node (node (lf 1286277) (lf 136352865214584) (lf 1286277) (lf 1286277)) (node (lf 8389140541) (lf 927853685504589876) (lf 8389140541) (lf 8389140541)) (node (lf 7047274567) (lf 74772696612872) (lf 7047274567) (lf 7047274567)) (node (lf 3162419) (lf 111057922818122) (lf 3162419) (lf 3162419))) (node (node (lf 1319063) (lf 85764591550488) (lf 1319063) (lf 1319063)) (node (lf 8486430125394151096454) (lf 1080977173689270350) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13577380161132323242088) (lf 8560117989505461846028) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3162467))) (node (node (node (lf 1335435) (lf 783715955829489692) (lf 1335435) (lf 1335435)) (node (lf 1966254) (lf 8043591149838238384156) (lf 1966254) (lf 1966254)) (node (lf 2007251) (lf 107764957872170) (lf 2007251) (lf 2007251)) (node (lf 1153058410315284712) (lf 1044938474622779434) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 918813498284261508) (lf 1116991674574110772) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 35737953558569) (lf 113263120072744) (lf 35737953558569) (lf 35737953558569)) (node (lf 1827023) (lf 122608834936902) (lf 1827023) (lf 1827023)) (node (lf 8658034753) (lf 945857082723811384) (lf 8658034753) (lf 8658034753))) (node (node (lf 48932092911641) (lf 1135020366734786638) (lf 48932092911641) (lf 48932092911641)) (node (lf 516155) (lf 927851486615552054) (lf 516155) (lf 516155)) (node (lf 66527500754985) (lf 846751502642413576) (lf 66527500754985) (lf 66527500754985)) (node (lf 3350935) (lf 115455969394770) (lf 3350935) (lf 3350935))) (node (node (lf 4362346525) (lf 119852807553048) (lf 4362346525) (lf 4362346525)) (node (lf 120410416455883) (lf 981902380201885782) (lf 120410416455883) (lf 120410416455883)) (node (lf 16577880275) (lf 945832893468000268) (lf 16577880275) (lf 16577880275)) (lf 3539313))) (node (node (node (lf 1613957) (lf 1134996726765027356) (lf 1613957) (lf 1613957)) (node (lf 133603213631667) (lf 1134992876326354972) (lf 133603213631667) (lf 133603213631667)) (node (lf 135804116164807) (lf 1004411580500721714) (lf 135804116164807) (lf 135804116164807)) (node (lf 16846250203) (lf 5906235434) (lf 16846250203) (lf 16846250203))) (node (node (lf 13892968591) (lf 107214866481210) (lf 13892968591) (lf 13892968591)) (node (lf 94300641405253634983526424) (lf 1135020364117164072) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 1990885) (lf 12818677848) (lf 1990885) (lf 1990885)) (node (lf 3293449) (lf 909830486070214716) (lf 3293449) (lf 3293449))) (node (node (lf 12550627475) (lf 109960826650640) (lf 12550627475) (lf 12550627475)) (node (lf 1614019) (lf 1117004870257147962) (lf 1614019) (lf 1614019)) (node (lf 1117020816129425608) (lf 1044909887320621064) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3227975)) (node (node (lf 827445) (lf 100059853537304) (lf 827445) (lf 827445)) (node (lf 121509793800333) (lf 1004400582565707784) (lf 121509793800333) (lf 121509793800333)) (node (lf 139104664576181) (lf 91266713206822) (lf 139104664576181) (lf 139104664576181)) (lf 3539325))) (node (node (node (lf 22541666164741) (lf 117658683621416) (lf 22541666164741) (lf 22541666164741)) (node (lf 12416622771) (lf 9150666010240467468316) (lf 12416622771) (lf 12416622771)) (node (lf 51133398212635) (lf 1044957721445335096) (lf 51133398212635) (lf 51133398212635)) (node (lf 1153060609606975676) (lf 828760193877082162) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 3422740499) (lf 117660831105088) (lf 3422740499) (lf 3422740499)) (node (lf 9224227824150620029082) (lf 9150422829054728552500) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7852597349) (lf 630578721870413832) (lf 7852597349) (lf 7852597349)) (node (lf 3178789) (lf 107759387934788) (lf 3178789) (lf 3178789))) (node (node (lf 121506572230797) (lf 1116971880478474256) (lf 121506572230797) (lf 121506572230797)) (node (lf 8412634141899923931268) (lf 138552156323904) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7584211023) (lf 828739301008556044) (lf 7584211023) (lf 7584211023)) (lf 3359063)) (node (node (lf 2751782921) (lf 113263120072728) (lf 2751782921) (lf 2751782921)) (node (lf 12322920481182758518798) (lf 860288693293219852) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 8121147479) (lf 891803991590617126) (lf 8121147479) (lf 8121147479)) (lf 1116982327450206224)))) (node (node (node (node (lf 155659) (lf 13691543576) (lf 155659) (lf 155659)) (node (lf 892989) (lf 1135043453861691416) (lf 892989) (lf 892989)) (node (lf 16309215443) (lf 122606687223846) (lf 16309215443) (lf 16309215443)) (node (lf 113643749955258445950943288) (lf 101160438923306) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 13624369291) (lf 1135014320159031342) (lf 13624369291) (lf 13624369291)) (node (lf 100617327796375) (lf 112162668757032) (lf 100617327796375) (lf 100617327796375)) (node (lf 16980353243) (lf 1004423676336767044) (lf 16980353243) (lf 16980353243)) (node (lf 2023647) (lf 8117450199120411656248) (lf 2023647) (lf 2023647))) (node (node (lf 1237015) (lf 117661435977814) (lf 1237015) (lf 1237015)) (node (lf 68723570810909) (lf 1135019268364009524) (lf 68723570810909) (lf 68723570810909)) (node (lf 6912794663) (lf 801715505831755784) (lf 6912794663) (lf 6912794663)) (node (lf 3391797) (lf 115454627168336) (lf 3391797) (lf 3391797))) (node (node (lf 1269911) (lf 963856087935844376) (lf 1269911) (lf 1269911)) (node (lf 110514274869385) (lf 1080981571735781462) (lf 110514274869385) (lf 110514274869385)) (node (lf 13577380161132188991568) (lf 846753701665669132) (lf 13577380161132188991568) (lf 13577380161132188991568)) (lf 3211625))) (node (node (node (lf 7158066364012550996100) (lf 837759151358033948) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1966224) (lf 837755296893321244) (lf 1966224) (lf 1966224)) (node (lf 2007237) (lf 111063492804650) (lf 2007237) (lf 2007237)) (node (lf 1153058410315186360) (lf 107757508788266) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1171471) (lf 107214598045750) (lf 1171471) (lf 1171471)) (node (lf 66524279136297) (lf 136352864600104) (lf 66524279136297) (lf 66524279136297)) (node (lf 8657772625) (lf 1044957722653294666) (lf 8657772625) (lf 8657772625)) (node (lf 17249050873) (lf 101162318233656) (lf 17249050873) (lf 17249050873))) (node (node (lf 10330573028833030774806) (lf 1117010366271782998) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 1564855) (lf 1117004869988712502) (lf 1564855) (lf 1564855)) (node (lf 13282196222757368004648) (lf 9002857859474782650376) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3473729) (lf 134148204101720) (lf 3473729) (lf 3473729))) (node (node (lf 270361) (lf 95661806960664) (lf 270361) (lf 270361)) (node (lf 120410282221707) (lf 1135026966556016730) (lf 120410282221707) (lf 120410282221707)) (node (lf 16309182643) (lf 990868891083964428) (lf 16309182643) (lf 16309182643)) (lf 3342709))) (node (node (node (lf 4765048839) (lf 107214463729704) (lf 4765048839) (lf 4765048839)) (node (lf 8929061900174174208146) (lf 981894680399265820) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 999917328870719638) (lf 105015306715186) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 68727329366109) (lf 115454627168298) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10035172900632860393480) (lf 981886984287633466) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 136351858475188) (lf 1080983764853276712) (lf 136351858475188) (lf 136351858475188)) (node (lf 1990887) (lf 122610311331932) (lf 1990887) (lf 1990887)) (node (lf 3490065) (lf 1098981670956695612) (lf 3490065) (lf 3490065))) (node (node (lf 14698373275) (lf 1116971880478343184) (lf 14698373275) (lf 14698373275)) (node (lf 1613893) (lf 9298140900131284402234) (lf 1613893) (lf 1613893)) (node (lf 7315742795) (lf 945830695786921992) (lf 7315742795) (lf 7315742795)) (lf 3195211)) (node (node (lf 56628540153895) (lf 102258876825624) (lf 56628540153895) (lf 56628540153895)) (node (lf 120960038027404) (lf 1004410478170505224) (lf 120960038027404) (lf 120960038027404)) (node (lf 139104933028021) (lf 828753596807315494) (lf 139104933028021) (lf 139104933028021)) (lf 3441023))) (node (node (node (lf 9740061028098481635332) (lf 136352529055784) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 16443154611) (lf 98960341893160) (lf 16443154611) (lf 16443154611)) (node (lf 12765696388745191309338) (lf 882810542942093372) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 1153060609204125884) (lf 846774592386596914) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 1269907) (lf 131954482479168) (lf 1269907) (lf 1269907)) (node (lf 35738222026805) (lf 963869282075672628) (lf 35738222026805) (lf 35738222026805)) (node (lf 7315693637) (lf 7231871349203642138632) (lf 7315693637) (lf 7315693637)) (node (lf 3326245) (lf 990899677409542212) (lf 3326245) (lf 3326245))) (node (node (lf 12684861581) (lf 9150395787665754980368) (lf 12684861581) (lf 12684861581)) (node (lf 12027736546106338197510) (lf 1117012562409111616) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16175194343) (lf 909804095509184524) (lf 16175194343) (lf 16175194343)) (lf 3277145)) (node (node (lf 57727112241161) (lf 136352864600088) (lf 57727112241161) (lf 57727112241161)) (node (lf 1071978770998051014) (lf 1004411577950584844) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16712130803) (lf 91265371340838) (lf 16712130803) (lf 16712130803)) (lf 107212852920344)))) (node (node (node (node (lf 1204357) (lf 117658683621400) (lf 1204357) (lf 1204357)) (node (lf 11142328850567594852366) (lf 927827290380107804) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 133605361377491) (lf 1044957720237375526) (lf 133605361377491) (lf 133605361377491)) (node (lf 113643749955257345633878072) (lf 101162317971498) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 86321394720907) (lf 107214463828020) (lf 86321394720907) (lf 86321394720907)) (node (lf 9076653869361651925142) (lf 13690732584) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 139103053766813) (lf 1099000917779185732) (lf 139103053766813) (lf 139103053766813)) (node (lf 9445859000902036996286) (lf 891813888537444408) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 5838921751) (lf 136353133387896) (lf 5838921751) (lf 5838921751)) (node (lf 139100906021021) (lf 9298122882434240004148) (lf 139100906021021) (lf 139100906021021)) (node (lf 15638257831) (lf 828737103596027912) (lf 15638257831) (lf 15638257831)) (node (lf 3424567) (lf 127550328864848) (lf 3424567) (lf 3424567))) (node (node (lf 1237135) (lf 98959536488472) (lf 1237135) (lf 1237135)) (node (lf 110514207752328) (lf 1117012567778066522) (lf 110514207752328) (lf 110514207752328)) (node (lf 1990771) (lf 882782500026875916) (lf 1990771) (lf 1990771)) (lf 3195245))) (node (node (node (lf 106501) (lf 112161126055964) (lf 106501) (lf 106501)) (node (lf 11289920815357093109778) (lf 8855274910680699322396) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 65426915254355) (lf 122610311200810) (lf 65426915254355) (lf 65426915254355)) (node (lf 8389615675) (lf 1098986069003108394) (lf 8389615675) (lf 8389615675))) (node (node (lf 9731956875) (lf 927848737836482614) (lf 9731956875) (lf 9731956875)) (node (lf 66524816023605) (lf 119860458373160) (lf 66524816023605) (lf 66524816023605)) (node (lf 843877) (lf 14965997648) (lf 843877) (lf 843877)) (node (lf 3187075) (lf 1044936275868319800) (lf 3187075) (lf 3187075))) (node (node (lf 1269787) (lf 1117012567442522202) (lf 1269787) (lf 1269787)) (node (lf 96718788228421268288241696) (lf 927843783054721082) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 132506789404873) (lf 8117450172732132589576) (lf 132506789404873) (lf 132506789404873)) (lf 3178821)) (node (node (lf 10805813393) (lf 109963242799128) (lf 10805813393) (lf 10805813393)) (node (lf 8634058124478226456770) (lf 9150548944137946316878) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 13724936103172250681444) (lf 846767993437634598) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 3506553))) (node (node (node (lf 13355786375) (lf 10939269160) (lf 13355786375) (lf 13355786375)) (node (lf 64325255864371) (lf 927853683893977116) (lf 64325255864371) (lf 64325255864371)) (node (lf 8120901719) (lf 1004410481391730744) (lf 8120901719) (lf 8120901719)) (node (lf 114852675792889672658419772) (lf 134148203937834) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 9731956877) (lf 1135014320964337722) (lf 9731956877) (lf 9731956877)) (node (lf 1531963) (lf 1135039055815114792) (lf 1531963) (lf 1531963)) (node (lf 1925315) (lf 134155384815724) (lf 1925315) (lf 1925315)) (node (lf 3490073) (lf 1098981670956761148) (lf 3490073) (lf 3490073))) (node (node (lf 10478164982626875817996) (lf 810727101253877776) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 1459221259480481796) (lf 119860189937728) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16846250187) (lf 990866692060708872) (lf 16846250187) (lf 16846250187)) (lf 3490127)) (node (node (lf 100617059360903) (lf 13690732568) (lf 100617059360903) (lf 100617059360903)) (node (lf 44535523139655) (lf 122604674023432) (lf 44535523139655) (lf 44535523139655)) (node (lf 16980549861) (lf 7231970444888118886438) (lf 16980549861) (lf 16980549861)) (lf 819744752043212816))) (node (node (node (lf 79174032212100) (lf 837765199141748782) (lf 79174032212100) (lf 79174032212100)) (node (lf 16443220149) (lf 963869282075574312) (lf 16443220149) (lf 16443220149)) (node (lf 138003407790235) (lf 1004418178241675324) (lf 138003407790235) (lf 138003407790235)) (node (lf 1007727) (lf 945853783786258482) (lf 1007727) (lf 1007727))) (node (node (lf 14161207443) (lf 138551552344128) (lf 14161207443) (lf 14161207443)) (node (lf 68723570860085) (lf 1135006070465888308) (lf 68723570860085) (lf 68723570860085)) (node (lf 827461) (lf 8560036922513145774088) (lf 827461) (lf 827461)) (node (lf 3326247) (lf 909835983628353606) (lf 3326247) (lf 3326247))) (node (node (lf 8117414157133615939724) (lf 112163608985616) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 113812943986823) (lf 113263389507662) (lf 113812943986823) (lf 113812943986823)) (node (lf 16040943791) (lf 1044912086343565324) (lf 16040943791) (lf 16040943791)) (lf 3318163)) (node (node (lf 57728185999369) (lf 119860458373144) (lf 57728185999369) (lf 57728185999369)) (node (lf 8781650092016033906830) (lf 122604942458892) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16577880279) (lf 945847187119161382) (lf 16577880279) (lf 16577880279)) (lf 107214061027352)))) (node (node (node (node (lf 1204359) (lf 136350381572120) (lf 1204359) (lf 1204359)) (node (lf 16040452239) (lf 1134992876326158364) (lf 16040452239) (lf 16040452239)) (node (lf 16443482323) (lf 122607492284458) (lf 16443482323) (lf 16443482323)) (node (lf 141303956283625) (lf 909830483788398634) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 112709673787525) (lf 963869287243235380) (lf 112709673787525) (lf 112709673787525)) (node (lf 35737953558581) (lf 131948912050216) (lf 35737953558581) (lf 35737953558581)) (node (lf 139103053652125) (lf 122608834773062) (lf 139103053652125) (lf 139103053652125)) (node (lf 1056893) (lf 990893079265935416) (lf 1056893) (lf 1056893))) (node (node (lf 14429642887) (lf 963883583041880142) (lf 14429642887) (lf 14429642887)) (node (lf 1135011022429913244) (lf 109963377115190) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 16577781927) (lf 828737105475076104) (lf 16577781927) (lf 16577781927)) (node (lf 3359035) (lf 1098999263142838352) (lf 3359035) (lf 3359035))) (node (node (lf 1826959) (lf 13422100504) (lf 1826959) (lf 1826959)) (node (lf 127556839309448) (lf 963883583645859918) (lf 127556839309448) (lf 127556839309448)) (node (lf 7718199347) (lf 909804097791148044) (lf 7718199347) (lf 7718199347)) (lf 3375473))) (node (node (node (lf 1122437) (lf 981874339434151964) (lf 1122437) (lf 1122437)) (node (lf 133602945179827) (lf 112160655540252) (lf 133602945179827) (lf 133602945179827)) (node (lf 12617969311018801217558) (lf 860288695843356722) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 16980599003) (lf 108858899480618) (lf 16980599003) (lf 16980599003))) (node (node (lf 11745222795) (lf 1116999922186387510) (lf 11745222795) (lf 11745222795)) (node (lf 35737953443865) (lf 963883575726948392) (lf 35737953443865) (lf 35737953443865)) (node (lf 942187) (lf 1044957723190165586) (lf 942187) (lf 942187)) (node (lf 3350935) (lf 8117459208518689669180) (lf 3350935) (lf 3350935))) (node (node (lf 10537361555) (lf 1135043458626453624) (lf 10537361555) (lf 10537361555)) (node (lf 565315) (lf 981894682412531770) (lf 565315) (lf 565315)) (node (lf 136904835899593) (lf 891787500258377736) (lf 136904835899593) (lf 136904835899593)) (lf 3293509)) (node (node (lf 434217) (lf 981883680853491736) (lf 434217) (lf 434217)) (node (lf 8634058124478159274122) (lf 122607492390962) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 139104933028083) (lf 91264834158630) (lf 139104933028083) (lf 139104933028083)) (lf 3375485))) (node (node (node (lf 13355901063) (lf 13423370280) (lf 13355901063) (lf 13355901063)) (node (lf 7852204085) (lf 1117004868243882012) (lf 7852204085) (lf 7852204085)) (node (lf 1549304248486510616) (lf 1004418177973239864) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 139105067245757) (lf 1099005860212703274) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 10805715085) (lf 13691805760) (lf 10805715085) (lf 10805715085)) (node (lf 138001394393267) (lf 112163609231406) (lf 138001394393267) (lf 138001394393267)) (node (lf 1597603) (lf 7305541231908302716936) (lf 1597603) (lf 1597603)) (node (lf 3522845) (lf 891820485607211076) (lf 3522845) (lf 3522845))) (node (node (lf 10478164998020239958028) (lf 927820693310341136) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 13490495621) (lf 113263388508224) (lf 13490495621) (lf 13490495621)) (node (lf 8389533805) (lf 747674506776330252) (lf 8389533805) (lf 8389533805)) (lf 3342673)) (node (node (lf 1035923583015338118) (lf 131948912050200) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 43435743043599) (lf 1099000913752653832) (lf 43435743043599) (lf 43435743043599)) (node (lf 9298276040563618513076) (lf 9002857875967457067046) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 109962102702096))) (node (node (node (lf 109960827576454) (lf 109964250431534) (lf 109960827576454) (lf 109960827576454)) (node (lf 93696104730989123407855638) (lf 1135006070465789992) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9224371956933029609626) (lf 105015977803836) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2105583) (lf 846777890384609336) (lf 2105583) (lf 2105583))) (node (node (lf 12147990675) (lf 113263121031246) (lf 12147990675) (lf 12147990675)) (node (lf 4362575925) (lf 981894682009878580) (lf 4362575925) (lf 4362575925)) (node (lf 134155989721284) (lf 882780298319052808) (lf 134155989721284) (lf 134155989721284)) (node (lf 3457325) (lf 1098987168514900038) (lf 3457325) (lf 3457325))) (node (node (lf 221207) (lf 1117002668415320080) (lf 221207) (lf 221207)) (node (lf 118211393151111) (lf 136353133691000) (lf 118211393151111) (lf 118211393151111)) (node (lf 8855513644349823500462) (lf 7305739392490930634764) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3473761)) (node (node (lf 7181131819) (lf 963883575726948376) (lf 7181131819) (lf 7181131819)) (node (lf 7583965201) (lf 105014500868134) (lf 7583965201) (lf 7583965201)) (node (lf 16577650871) (lf 8560280133385698639910) (lf 16577650871) (lf 16577650871)) (lf 100066497314840))))) (node (node (node (node (node (lf 548869) (lf 13086752792) (lf 548869) (lf 548869)) (node (lf 4093992973) (lf 1117012562409111576) (lf 4093992973) (lf 4093992973)) (node (lf 12470512451469747699730) (lf 1004410480183771174) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 66528306077753) (lf 846777889042399274) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10403029131) (lf 1116988376039227438) (lf 10403029131) (lf 10403029131)) (node (lf 101717107859607) (lf 1116992771199516712) (lf 101717107859607) (lf 101717107859607)) (node (lf 68725718605853) (lf 122608700489796) (lf 68725718605853) (lf 68725718605853)) (node (lf 2056415) (lf 9002857885863061717048) (lf 2056415) (lf 2056415))) (node (node (lf 1482909) (lf 113263389204558) (lf 1482909) (lf 1482909)) (node (lf 68723839311901) (lf 963882482523619380) (lf 68723839311901) (lf 68723839311901)) (node (lf 7047274535) (lf 990866690986557448) (lf 7047274535) (lf 7047274535)) (node (lf 3277107) (lf 111057922883658) (lf 3277107) (lf 3277107))) (node (node (lf 1319055) (lf 85766202163224) (lf 1319055) (lf 1319055)) (node (lf 8486466154191170060422) (lf 1117005970708299854) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 13577312605488510992464) (lf 828739304498331660) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 3228003))) (node (node (node (lf 1597579) (lf 878300893853155356) (lf 1597579) (lf 1597579)) (node (lf 16107552912) (lf 9150395794262824747036) (lf 16107552912) (lf 16107552912)) (node (lf 16443482309) (lf 122608700391466) (lf 16443482309) (lf 16443482309)) (node (lf 9445854497302812360888) (lf 103361341259818) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 918820095555379338) (lf 1116999922052169780) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 35737953558553) (lf 117661166649384) (lf 35737953558553) (lf 35737953558553)) (node (lf 6241853521) (lf 1099000917913403462) (lf 6241853521) (lf 6241853521)) (node (lf 1056881) (lf 945857084065988664) (lf 1056881) (lf 1056881))) (node (node (lf 48932092846089) (lf 1135020368882270286) (lf 48932092846089) (lf 48932092846089)) (node (lf 516151) (lf 963880283634581558) (lf 516151) (lf 516151)) (node (lf 66528037642281) (lf 8117414143935113560072) (lf 66528037642281) (lf 66528037642281)) (node (lf 3375425) (lf 1098993765584666706) (lf 3375425) (lf 3375425))) (node (node (lf 270365) (lf 131948911853592) (lf 270365) (lf 270365)) (node (lf 129206509478091) (lf 1117010369023246422) (lf 129206509478091) (lf 129206509478091)) (node (lf 16577880243) (lf 990868890010189836) (lf 16577880243) (lf 16577880243)) (lf 3178869))) (node (node (node (lf 1105927) (lf 1135014318951071772) (lf 1105927) (lf 1105927)) (node (lf 6863008549520194945170) (lf 112163609083932) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 118211661586583) (lf 1004418177570586674) (lf 118211661586583) (lf 118211661586583)) (node (lf 16846250171) (lf 127550328799274) (lf 16846250171) (lf 16846250171))) (node (node (lf 1187857) (lf 109963646361658) (lf 1187857) (lf 1187857)) (node (lf 136901614297269) (lf 1080981565829988392) (lf 136901614297269) (lf 136901614297269)) (node (lf 1876163) (lf 14966161496) (lf 1876163) (lf 1876163)) (node (lf 3326217) (lf 990895278289190972) (lf 3326217) (lf 3326217))) (node (node (lf 14698111123) (lf 112159849906192) (lf 14698111123) (lf 14698111123)) (node (lf 1630403) (lf 1135019268766662714) (lf 1630403) (lf 1630403)) (node (lf 1117024664621465800) (lf 74774039101448) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3260743)) (node (node (lf 1315106070263562244) (lf 109963377033240) (lf 1315106070263562244) (lf 1315106070263562244)) (node (lf 120960038027460) (lf 860288693024784392) (lf 120960038027460) (lf 120960038027460)) (node (lf 16443662517) (lf 6936804525309719674918) (lf 16443662517) (lf 16443662517)) (lf 3359103))) (node (node (node (lf 22541666230281) (lf 119857706909736) (lf 22541666230281) (lf 22541666230281)) (node (lf 134702591025331) (lf 109962840096808) (lf 134702591025331) (lf 134702591025331)) (node (lf 67626072694811) (lf 122607895412792) (lf 67626072694811) (lf 67626072694811)) (node (lf 9445872513900345000124) (lf 8117396152626348228658) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 5570256915) (lf 119857706909760) (lf 5570256915) (lf 5570256915)) (node (lf 1126004373065261210) (lf 109963242897460) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 7047258181) (lf 747672307753074696) (lf 7047258181) (lf 7047258181)) (node (lf 3195173) (lf 945863679793578052) (lf 3195173) (lf 3195173))) (node (node (lf 10805813389) (lf 1134986279256391696) (lf 10805813389) (lf 10805813389)) (node (lf 1630279) (lf 1117005965339246656) (lf 1630279) (lf 1630279)) (node (lf 7584210991) (lf 846753699786473484) (lf 7584210991) (lf 7584210991)) (lf 3424599)) (node (node (lf 7046766631) (lf 117661166649368) (lf 7046766631) (lf 7046766631)) (node (lf 12322920480632667160590) (lf 1004403881369075724) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 8121147447) (lf 891803992932794406) (lf 8121147447) (lf 8121147447)) (lf 1134996725959720976)))) (node (node (node (node (lf 9518817189505810874372) (lf 13691805720) (lf 9518817189505810874372) (lf 9518817189505810874372)) (node (lf 892941) (lf 85766202261532) (lf 892941) (lf 892941)) (node (lf 14430134419) (lf 1004418176765280294) (lf 14430134419) (lf 14430134419)) (node (lf 113643749955258445950812216) (lf 101160975794218) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 909811796654784651) (lf 819754099167117364) (lf 909811796654784651) (lf 909811796654784651)) (node (lf 135801968320663) (lf 1080966172666970152) (lf 135801968320663) (lf 135801968320663)) (node (lf 14832853149) (lf 1044957722250641476) (lf 14832853149) (lf 14832853149)) (node (lf 2023615) (lf 882806689282687032) (lf 2023615) (lf 2023615))) (node (node (lf 1677910035) (lf 119860458971226) (lf 1677910035) (lf 1677910035)) (node (lf 8389107741) (lf 9150512901047276126260) (lf 8389107741) (lf 8389107741)) (node (lf 16040927463) (lf 801715507710803976) (lf 16040927463) (lf 16040927463)) (node (lf 3424565) (lf 115455969345616) (lf 3424565) (lf 3424565))) (node (node (lf 1269903) (lf 981870486713761816) (lf 1269903) (lf 1269903)) (node (lf 128106595147913) (lf 1117010368754810966) (lf 128106595147913) (lf 128106595147913)) (node (lf 16175194345) (lf 8117414146134136815628) (lf 16175194345) (lf 16175194345)) (lf 3260777))) (node (node (node (lf 1089541) (lf 878304192388087836) (lf 1089541) (lf 1089541)) (node (lf 1466419) (lf 900822190524940316) (lf 1466419) (lf 1466419)) (node (lf 134155184259268) (lf 12818448426) (lf 134155184259268) (lf 134155184259268)) (node (lf 1153058410180968632) (lf 107758045659178) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 3154255887) (lf 109964250497078) (lf 3154255887) (lf 3154255887)) (node (lf 66524279136281) (lf 138551887888424) (lf 66524279136281) (lf 66524279136281)) (node (lf 1585337443753328672) (lf 111063493083210) (lf 1585337443753328672) (lf 1585337443753328672)) (node (lf 17249050865) (lf 1098979471933505592) (lf 17249050865) (lf 17249050865))) (node (node (lf 10330573028832560988168) (lf 1117010368419266646) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1564847) (lf 9150548930943806783542) (lf 1564847) (lf 1564847)) (node (lf 13282196226605860044840) (lf 7305793433487435923464) (lf 13282196226605860044840) (lf 13282196226605860044840)) (lf 3506497)) (node (node (lf 4362346513) (lf 112161863352344) (lf 4362346513) (lf 4362346513)) (node (lf 129206375243915) (lf 1117024662674407536) (lf 129206375243915) (lf 129206375243915)) (node (lf 9224480056519836713138) (lf 1044912086612508684) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3252619))) (node (node (node (lf 9597689991) (lf 100066497314856) (lf 9597689991) (lf 9597689991)) (node (lf 8929061901273685835922) (lf 1080973872201596956) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1108007568553951382) (lf 122607492759602) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 68727329366077) (lf 120952453791786) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 10035389081661512728588) (lf 1080966176089964602) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 136351858475188) (lf 1117012562409111592) (lf 136351858475188) (lf 136351858475188)) (node (lf 1892547) (lf 1099000919389798492) (lf 1892547) (lf 1892547)) (node (lf 3522833) (lf 945859281747066940) (lf 3522833) (lf 3522833))) (node (node (lf 8043618171440365453450) (lf 702640709391581200) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 178127595151426) (lf 13691846720) (lf 178127595151426) (lf 178127595151426)) (node (lf 7315742763) (lf 1044909887320686600) (lf 7315742763) (lf 7315742763)) (lf 3244363)) (node (node (lf 30239724199943) (lf 112162668757016) (lf 30239724199943) (lf 30239724199943)) (node (lf 990904631520952460) (lf 1004411577682149384) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16712114405) (lf 8117396146029278461990) (lf 16712114405) (lf 16712114405)) (lf 3506559))) (node (node (node (lf 9740061028098951421956) (lf 138549404860456) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 12685090997) (lf 109963242799144) (lf 12685090997) (lf 12685090997)) (node (lf 12765696388194831515674) (lf 1004410481660166204) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 1056887) (lf 9002857882564526833714) (lf 1056887) (lf 1056887))) (node (node (lf 1466515) (lf 136350381572160) (lf 1466515) (lf 1466515)) (node (lf 4362575931) (lf 981883680853590068) (lf 4362575931) (lf 4362575931)) (node (lf 893029) (lf 747672310303211528) (lf 893029) (lf 893029)) (node (lf 3162407) (lf 9003002007648207601732) (lf 3162407) (lf 3162407))) (node (node (lf 14832345229) (lf 109960826978320) (lf 14832345229) (lf 14832345229)) (node (lf 12027736550504384708614) (lf 1117024657037197376) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16175194319) (lf 76971182997516) (lf 16175194319) (lf 16175194319)) (lf 3359067)) (node (node (lf 3825541129) (lf 138551887888408) (lf 3825541129) (lf 3825541129)) (node (lf 999912930287337614) (lf 1004413776973873164) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16712130791) (lf 1044926379995037734) (lf 16712130791) (lf 16712130791)) (lf 10939072536)))) (node (node (node (node (lf 1335429) (lf 117660831105048) (lf 1335429) (lf 1335429)) (node (lf 11142328850567594819598) (lf 981870486713860124) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 120410953375891) (lf 105014501408806) (lf 120410953375891) (lf 120410953375891)) (node (lf 136905775554793) (lf 1098979471933243434) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 112709673787531) (lf 109964250480692) (lf 112709673787531) (lf 112709673787531)) (node (lf 9076653869361651826838) (lf 113254932676648) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16980353229) (lf 1004413780866187334) (lf 16980353229) (lf 16980353229)) (node (lf 2105473) (lf 909828285704781880) (lf 2105473) (lf 2105473))) (node (node (lf 12282159251) (lf 136353133650040) (lf 12282159251) (lf 12282159251)) (node (lf 139100905971869) (lf 9150566944242804670516) (lf 139100905971869) (lf 139100905971869)) (node (lf 16040911047) (lf 828737104132898824) (lf 16040911047) (lf 16040911047)) (node (lf 3506487) (lf 7248478288) (lf 3506487) (lf 3506487))) (node (node (lf 1564823) (lf 100059182333976) (lf 1564823) (lf 1564823)) (node (lf 1044945627757707400) (lf 1135026966287581274) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7986913395) (lf 8560181039900245147660) (lf 7986913395) (lf 7986913395)) (lf 3244397))) (node (node (node (lf 4630618117) (lf 927831143905607708) (lf 4630618117) (lf 4630618117)) (node (lf 11289920815357227327506) (lf 9150422815860589019164) (lf 11289920815357227327506) (lf 11289920815357227327506)) (node (lf 48934106587159) (lf 12818677802) (lf 48934106587159) (lf 48934106587159)) (node (lf 8255135803) (lf 909835981346619434) (lf 8255135803) (lf 8255135803))) (node (node (lf 9731956871) (lf 963870386754863158) (lf 9731956871) (lf 9731956871)) (node (lf 31339638497305) (lf 131955086458920) (lf 31339638497305) (lf 31339638497305)) (node (lf 942181) (lf 127558314950736) (lf 942181) (lf 942181)) (node (lf 3219847) (lf 1098979471933669432) (lf 3219847) (lf 3219847))) (node (node (lf 3959660571) (lf 1135026963804553306) (lf 3959660571) (lf 3959660571)) (node (lf 11806492703664705601568) (lf 1080966172667019322) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 136904835915977) (lf 882780301003620360) (lf 136904835915977) (lf 136904835915977)) (lf 3195205)) (node (node (lf 10805805200) (lf 112162266054680) (lf 10805805200) (lf 10805805200)) (node (lf 8043708269824413548682) (lf 9150566962934502342742) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 13724918087124272316468) (lf 882796790993469478) (lf 13724918087124272316468) (lf 13724918087124272316468)) (lf 3539321))) (node (node (node (lf 11208351879) (lf 4496818216) (lf 11208351879) (lf 11208351879)) (node (lf 4094074931) (lf 963882480913006620) (lf 4094074931) (lf 4094074931)) (node (lf 5973401625) (lf 1004411580903374904) (lf 5973401625) (lf 5973401625)) (node (lf 114852675792889672658288700) (lf 1044956066809085994) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 9731956873) (lf 13423108160) (lf 9731956873) (lf 9731956873)) (node (lf 94905178124558541550665754) (lf 1135043453861691432) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1925283) (lf 630578717441228808) (lf 1925283) (lf 1925283)) (node (lf 3375389) (lf 990895279363031100) (lf 3375389) (lf 3375389))) (node (node (lf 10478164998020239958042) (lf 79169132494864) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 1459221259480481796) (lf 131954818023488) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 137454927306954) (lf 1044909887589253128) (lf 137454927306954) (lf 137454927306954)) (lf 3178833)) (node (node (lf 127005875364007) (lf 113254932676632) (lf 127005875364007) (lf 127005875364007)) (node (lf 44535523139599) (lf 1044957718224109576) (lf 44535523139599) (lf 44535523139599)) (node (lf 139104664461493) (lf 846767995316830246) (lf 139104664461493) (lf 139104664461493)) (lf 837759150552727568))) (node (node (node (lf 900799099506311300) (lf 95668450885678) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1098981675520925874) (lf 981883680853491752) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 9224371956933029675210) (lf 105015977639996) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 14093889000144529899582) (lf 97862441107506) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 12013756563) (lf 13691846819) (lf 12013756563) (lf 12013756563)) (node (lf 4094124061) (lf 112163609280564) (lf 4094124061) (lf 4094124061)) (node (lf 16443580645) (lf 747672312182259720) (lf 16443580645) (lf 16443580645)) (node (lf 3424553) (lf 108858899562566) (lf 3424553) (lf 3424553))) (node (node (lf 270363) (lf 927851484065415184) (lf 270363) (lf 270363)) (node (lf 127008023060679) (lf 117661436018774) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040911055) (lf 76973062045708) (lf 16040911055) (lf 16040911055)) (lf 3375457)) (node (node (lf 10920940896786378440712) (lf 131955086458904) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 7583965263) (lf 1044957718492545036) (lf 7583965263) (lf 7583965263)) (node (lf 16577880247) (lf 1044926379995103270) (lf 16577880247) (lf 16577880247)) (lf 98966985670680)))) (node (node (node (node (lf 1335431) (lf 136352529055768) (lf 1335431) (lf 1335431)) (node (lf 1071961176664227982) (lf 918829991964557340) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1810643) (lf 105015708942378) (lf 1810643) (lf 1810643)) (node (lf 141303956283577) (lf 103359462211626) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 112710479126669) (lf 963869282075697204) (lf 112710479126669) (lf 112710479126669)) (node (lf 31339772813353) (lf 136347495432232) (lf 31339772813353) (lf 31339772813353)) (node (lf 1135028616763637916) (lf 1004423676470984774) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 8658067521) (lf 1044936275599687736) (lf 8658067521) (lf 8658067521))) (node (node (lf 14429905047) (lf 981897979403911246) (lf 14429905047) (lf 14429905047)) (node (lf 138551150198940) (lf 112162400370742) (lf 138551150198940) (lf 138551150198940)) (node (lf 15503777959) (lf 9002839845076273135624) (lf 15503777959) (lf 15503777959)) (node (lf 3391803) (lf 127550597431376) (lf 3391803) (lf 3391803))) (node (node (lf 8191210140627507527822) (lf 13690535960) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1663051) (lf 981897982155374670) (lf 1663051) (lf 1663051)) (node (lf 16577896691) (lf 76971720179724) (lf 16577896691) (lf 16577896691)) (lf 3457393))) (node (node (node (lf 13221568645) (lf 981891931620196380) (lf 13221568645) (lf 13221568645)) (node (lf 102816485367955) (lf 927827290380304412) (lf 102816485367955) (lf 102816485367955)) (node (lf 12618104419557713788950) (lf 1004403883919212594) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 16980598971) (lf 111056580591658) (lf 16980598971) (lf 16980598971))) (node (node (lf 13892706443) (lf 1135007172595253302) (lf 13892706443) (lf 13892706443)) (node (lf 66524816023593) (lf 981897974504865832) (lf 66524816023593) (lf 66524816023593)) (node (lf 13060808272824844976194) (lf 122609640243282) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 3178761) (lf 891816087560699964) (lf 3178761) (lf 3178761))) (node (node (lf 10537361547) (lf 79167521751056) (lf 10537361547) (lf 10537361547)) (node (lf 581699) (lf 1117002671233892410) (lf 581699) (lf 581699)) (node (lf 136905372803273) (lf 909801897425715208) (lf 136905372803273) (lf 136905372803273)) (lf 3342661)) (node (node (lf 335877) (lf 1080962874132037656) (lf 335877) (lf 335877)) (node (lf 121509793849541) (lf 127558314950719) (lf 121509793849541) (lf 121509793849541)) (node (lf 16712114419) (lf 91265371029542) (lf 16712114419) (lf 16712114419)) (lf 3391869))) (node (node (node (lf 13356032135) (lf 13691543592) (lf 13356032135) (lf 13356032135)) (node (lf 7852236853) (lf 1135019266753396764) (lf 7852236853) (lf 7852236853)) (node (lf 1794139) (lf 105015709204536) (lf 1794139) (lf 1794139)) (node (lf 139105067049149) (lf 134148204101674) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 10805715081) (lf 113260637044800) (lf 10805715081) (lf 10805715081)) (node (lf 138001394393243) (lf 819754092523339828) (lf 138001394393243) (lf 138001394393243)) (node (lf 8929278100447367282850) (lf 630578719991365640) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3359007) (lf 909834882774548548) (lf 3359007) (lf 3359007))) (node (node (lf 10537361549) (lf 963849490866176016) (lf 10537361549) (lf 10537361549)) (node (lf 15369609413) (lf 119860458373184) (lf 15369609413) (lf 15369609413)) (node (lf 13429788193594314408036) (lf 6789149493632830849036) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3162451)) (node (node (lf 1035927981061849222) (lf 136347495432216) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 61028197556239) (lf 1004393985764278284) (lf 61028197556239) (lf 61028197556239)) (node (lf 2023543) (lf 882796792335859750) (lf 2023543) (lf 2023543)) (lf 109964250185744))) (node (node (node (lf 109960827576452) (lf 112161864310830) (lf 109960827576452) (lf 109960827576452)) (node (lf 93696104730989123407757334) (lf 100059853537320) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9224371956382669815962) (lf 122608163848252) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2105567) (lf 846777890921480248) (lf 2105567) (lf 2105567))) (node (node (lf 1286291) (lf 117661167280214) (lf 1286291) (lf 1286291)) (node (lf 35738221977629) (lf 1080973873812209716) (lf 35738221977629) (lf 35738221977629)) (node (lf 1892455) (lf 891787497708011528) (lf 1892455) (lf 1892455)) (node (lf 3359023) (lf 990900776921169990) (lf 3359023) (lf 3359023))) (node (node (lf 221199) (lf 963882480107700240) (lf 221199) (lf 221199)) (node (lf 127007486173319) (lf 138552156946556) (lf 127007486173319) (lf 127007486173319)) (node (lf 1974385) (lf 828739302619283468) (lf 1974385) (lf 1974385)) (lf 3490145)) (node (node (lf 10994736881380318601226) (lf 1080977167783411736) (lf 10994736881380318601226) (lf 10994736881380318601226)) (node (lf 1513271052884099088) (lf 122606686912550) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 9150697582724241866934) (lf 990883184735125542) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 107214597963800))))))
set_option maxRecDepth 524288 in
private def p31344 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x128423b43bd86920ef21dbc349076d0ed61a483b49e7706ec79d43ef894a0fba1f6c4a507d90fce25283f285270cb41494297865a0a5a14cc32d05310ba619582e8a0430cac17142e186560b820efc1b903bd076e0dc81da83c306e40f042478376091a125c1bb049510661a5841883b306e40ec4387868e0e1a229c4a308a511462518450889f128c2274291865a0a4214ac32d0529093e0dd824e849306ec124424d837609321c4c34707110e161a3838487030d1c1c04383868e0e0a1dcc34907710eee1a483ba8897128c225444d89461132808c56f1e8111fe250847e88f7128423d4479894211e223ec4a108f939be1a48e6e96430d1c80844dd89ba2c827b1c4a31ec53e0e0dd8f829ed30cb47b44f0583723c1280fc12d203b1dec369c7b30da5077628f81dca037115c589501989ee150426685dc8e0b1c143dc87a70b6d1bde3d986f68ed31e043b447158f661c5280bc5b706ae1cf43d5501580ae03047d3501380a6017c1cc501180be147c1c44639837618fc31c824e8183030405e802ca01f133c0108fa6a01b1aac25749c7a01a271c4ce82a71501271e15e89c6a01b274c58e82ab1525402e0d282f1201304dc0ab5007829602d40cf5005834e1e0c0ab86dd8e661b727f7c1b31fdd400e31f82e2a00314542a24fff8ada15ac26f4ffd827a00b23d8c7b30f613fee7fd8ffd13360aa44cb4ffd85820abc53f4ffb85860ab415f89c490b33fec3f882c110b13fee16182bf100d3fe628a85409fef014c7fac03d00e93f8e10d858f04492a1e33d86830cc5272e54389ca946f3f8c52182ef146d25f64f6806712f93fce3578f8b1fca137a7f8c86d11e20af440f4fef8d5612bc7ca8f3c9643133c01081de85cb0cac1724a8796420af41538a8696432a7c1558b209397272c4d482a513bd3fb600c802100e93fae00e80749fd3093c016814905cd3f9e02981de9fcb147428c86949fc70bdc1818b389fc318fc1724b4596c629741788b449f171abc7c549c7938e0a944e947758f221b163ba86c49fbf218c40982bd11c13f7614b811b00f53f6e0dc851503b53f66057821685cf0cac1734fd7865618fc1734fd58d3216cc32b4fd389ce14b27e8c5790aea137a79cc43308b90d56273835495c73ce47e88fd315be0b045714fd3854e0abc5794fd19e7227044d882a913653f3e34186790c592ec65d5848317611cf63ba873c9f9b16442c786949e87147c7a14fcb8ace0ca40578214866f1a7419181b3060a0cda7e4c69f06693f1e35383fd09610d4e19e84ed06a53f1605586ad0d293f0e1a384a509460e227e0c61b0c461a527dfc21f011603141dc4fbd8f721c127ddc0bb01c137260f781e51b913ee627984ef1de53ede07d841884fb0c9c13e46c18d821cda7c8c3231f213ed601983529f670d1c02c80c5071107760dc805f043607727d8c2811e853ebe04483b69f5b050c09f83b69f57128c7a5802d027a067a37fc72703371f2437f41898312066c0704fa98ef23d6e3e086d88ea31a9c2b283e50b163d6c3a840ab8c7618e426f40a7814e004c0554fa7837207727d2c08907713d0e0dc8f429f4713dc2e585409f4305fc0674f9f827211b21f8c4a5018a0fc27cec08907753e6e320841108f53e660d98f911f2f12c47cac72f0eff1e043bf4f93864e0a947c8c1b306713e3e31b813b05ad3e3619586471f1715ac34a4f8989420cac32486949f0f01141b24f858b96199a7c1c5ad01f6092a7c0c2bd05562c7a7bfc4e9038d3df6286804d06dd3dee0358f798dce1b063dd86c09eef036c03a4f7587aa3a6a317c63f0d2918ae317867b0c553dce35786629ecf18f43314e0f9ece383a1a7c33d069d3dc601d80db01490d5e19e83569edf08347564f6d8146057c0b3819e8f2f1ebc3cb40d982d603640514f659eca3ab235cc6b90f5216e27b5c73506ad3da62fe811f05293d9e1048eac8e971d2c3dc87349ecb08147074f638bfa047c2274f61834e060425786df0f921dda370c1810ee21f043704f5f8c2e187434a4f5780860d927a9c6d50f021ed203fc63d08f501f603f801100f93c1628a828700b6077a1eec0eb02150f5e78283d707ba3bda782cf0507b63bd2377c10b004603ac06e80a281d703b4075819e8cdb3d5c37743f18af60fc2335c66b0cf219b279bc05d0059001e0dd826d1e6d000e00380031ea53d767a4819e8deb12941f846bd8d7a1bd27adc7c90f391d063dc874a8d6b1ad43a04f598e823d5e3dc878a8df31ee437c47438e861d32715c54f0a9a38aa38cc71905891d8635c87608003001c000878d8a0a0db235bc6b70f193d5629684bb0b691c1e35c87068e871adc3a14f538a9a0e82378c7bb0de13d463dc86ee9e9f001c00284069e9b1df4365c7a10d953d2e08c811d00593d2608d811700593d1e25080bb016e00b4209847b08f215541dc4f458c7a050c23d4f4380be077a7a0c4a1074a0fc279fc71d0f921ef279ec323066d3cee13280ef0495033604980cc9e733ce479d82bb0546271279dcf3916420a844ef4f39856a0a7415989ca9e6f03bc2d1824a9e6b06140c681749d0f27e422b8ba69cdf04fc0a183ba9cd7061c0c781749cc339ac730825d04a639ba735c25b1cd539867308e6b84be095c7354e619cc209647434f3387fa25d2798c2b3056a207a797c05700b6067a1a8c33d06a1) (ReplayFast.packedGroup 6 0x88404f8adb03f235cc1078e58819b0f847ae8b0b0d5e229c4528a27019a12042428b170c7a427482b90591ffe164c18c85450a223e22066c0cd20a2289a066ca2707c23d7458586af114e22946d6896d07f22c04587856f0b2614ec29a80ab019a1204242909d20b22c5a066c1a705d62bcc82d872f0d9a1b6c84880cc9b5b289c1f08f5d16161abc45388a5063218fc6d68481090a427458b905720b936b61758a27034e3d74579905b0e4e066c39786db04422b6c1f08b0b14f62c048509055161e02cc2b48217042a079410282031aaa036c6d650a19616125c1f0509d890242662e1866287c30bac58d8af303664274190905b1f2e1cbc24084830d9a1d545858b17028642644b6831b0c9211f41cf83a5161e02c41f080d106ce2c04031909f86b20e5284ecb1b1eba2c2c84c896d07f22c3c84e8483162e40440628222a13b42644b683f9161e2c0458582eb15e606cc82d87290f521cbc392832116361a7423483f1044511a61cf83a5162e18cc2348657080216c424c8359085d426e09d846ca1332c2c190809f1602425e24c9066a12b0e9458b509386b20f2a7ccc39f074a3e6458b509181960572847c515210d42361ac908b874a0f1a844c37309bd421e0298fa6a05740ac2584fa19f420562842c5710b25420e28a8fa6a103044c098507f8d3e3cf283ec14308f941e628f8386a0c7063c070501b8c6611b23e1c7250f853d761758b191616406c83c831515e61aa40d98f3d0e4e066c1168b1915ca418c1128f5d013e41ee5798a7b13820b4c15e8d7f040638327aec32f036a027c07088a7114a0fdc5808b0f00e201cc252857b07e20fcc1d4821f005a3d0c09e8f5ca0f32c6480d8b0b15e61aa41758a2720da069483c8f97090a2c5c240872f0efe12cc4e0831908ae0534589840b00fd41e61758a2715e641b439786db07ee2c04587849720aa121458b863d074a11f40a68318a0ab289c57981a5063218fc82a813502722c5c834c3a508f94156175906902b1411e0d39054a0372c2c58c82eb16361a6c1908af303663cf4396879f20363e5c2408483162e050c58d869b06361574324858908fa1594823501b85d62bcc58c8b1b0d3606cc79e872b0da629ec45388a507fa0fdc580896d161e027c0da84a501763eec031807100e6270415e831b044a0cac0a083f1033e0ea40868fab203604c283bc3a9011d41d61d283f0a0e70d9c1ca5071874a0534324847c8ce30dc41f7458d86e20fcc34584508b0f16343388586a0df069c258506d834a41ae3548f3ca0d30244833c35907a1419619784a507e21a541d3859f09bd418e05680b915b6159c0fc8214a0c31b34397505f8946102c7a2505da0b22c0282dc6ab1e7941667ff8359078e164c1d5853509bd415e2ea8662a0ab3f1c829cfa902b141460d382eb15e63e5e3558f971e79413e02080a8a09b02ec808504b8f3e162a824c13702b1411e1d28b0ea08b022405450438e621e92820d039096540fe36a872ea07b405403c503b896240e63bf87a2a06f15a410b50358a2a3f9a819c7610e7540c6319846aa05f15fc116502d962e0e7c7cf502b8cb240a63d48778a04f3f1c7a680d09f6b15bc8088fb50de940960a18b16a02b013c028819ea00f04147fdc0ff00593fce0c087888d9f033c2c486cf0f493fc62b783f2819b024c066817f02b13fa600d80749fbb13c480b4fd98f3612fa7e4c56f0b253efe1b884509f6b2c5c1cf8f998c663e7a7c9c0b101a13e2e34e8f85891212ba7b6c71d05ad3dae07d85ad04993d560dc8ff29e8f06ec7f449cb89e23daa42cc0b51e8d1bbe02086ee8f9f01047b647cd89ca3d523e5c32d1fb91f261a48fbe8f8f06e480a47c186463e623a8c3f70ea103360d180cc8f7f128480342e3865e0b8a1aac03306a91eee31d8f8a8f7321647f847b386523f623d7cffb13951e861918fc88f1b0cf47da4781867e1e323b9c6ab1f25036601d80d88e671ab47c2433986460ce210ac32904290dbe19f836e84ff0c9c13f42178652085a1d0c34107410cd6191833486670c8c199433186460cc2203c343080d0dae19f836a86db0cfc1b6440586861012398c7330e611b3e39986ce83031e040c046db8f021b6a3aac7810ea91c963c087728d9b1e0436646d58f021b52007c725001d1bb639286ec8d8f1c94363479f8f421e7a3a9c7a10ea51c0e3d087028dfb1e8437e470f8f661c3a3b3c7b30ecd1ea63e087be8ee31f043b8471f8f821c7a386c7c10e191e163e487848d771f2435d476f8f921dba3b2c7c90ec91c763e4871c8e231f24388479b8f361ea23b6c79b0ed91c6e3cd871a8eb71ebc3ad474f8f5e1d3a3acc7bb0eb11b7e3dc86de8d671ee4359475f8f721d7a33bc7cb0ced1e263e786768f0f1f3433b47858f8e19da25fc789097d1b8e3c384be8dbf1e1425f41818dc6060235dc6df0301003e35d800e8d671acc00746d9834e12c43bc87c10db2402216bc32505ad0b6619282d887470d041d1440986861022806c1b32019400e195900280ff128403f4fe783723f9a7f0c32b1fc13ec628f8fb09f8f06c47e350238d563e427d6c3491f593ebe1a48fae9f6f16b47db4f9d86923e727c7c3251f1d3e961a48fa49efb0cfc7be4f87868a3e1a7abc3451ead3e6e2508f9a9e8b12547a2421f865e087a1fac4a507e90d961a2836488ef)) (q (ReplayFast.packedGroup 6 0x1240e9502b9f0640ac124502d8c661962579caf302ad40ae2d5847aa04b00f403b5011822e0a423a9c7530ef93ff61188f8e9ff703bc1234fb5823e11427cbc69d2055363e6c7840b0d0611ea735c34b069211e26c7c40b08f2113c1d68f4a96371ddc2584b19875a052c23e4b17803a042a587c3a5161d2c4e0a3819e961f19e433e8b0b88fa063c37a4b0181a60562579c6db0e451f0e3198f9f0f861962572c04101451b6624486d892db063c23e48a788163d8a452c6750cb111a6296813d8d6e1cda066c13d019a25b209ed08916362b94066813c87c3027c85d40cd87c206d458980cd114e22945808b0b013e08a67358175205a038209ecb1912da04f47cb8b1a827b25b409e818708d22bca09ec22907c225b41fc8b0f1616229c452813d014202645798d8f08d308a41f08b190362416c39487a90e5e1c9434e83f9161e15bc5808b0b20221bd458b848308d1363e0618ffa9a4f12941f9819f06ea3ff209ecb1904520f8458983f9161e15bc58080cd114e22947358175204a363c1f9813d027e032c1ba802d007a349a58ccb19212a25b47da8b0f07c206d458980cd114e22945858b01013e3eec0ba902d807a01c48664fb587ee08a2589cb1316153e668488338962712641f04ae5860a2bca56dc03d202a00b2513c03d202a01d21f0cb0b15b62c6c8708a2715e606940668f9901220c0c82d872f0db60f8458c86af0cd242d431f90bd15c90f865798a2716263e64181809115b62c6c35590e1034a08a41fb8b0f01760f8486a8485162e0e9437a867d21693e665798a2706062b6c58d90e1144e2bcc0d280cd20b61cbc3928f9916321abc33483cd216a18c431e902c9f334384513822907ee2c045878f99090a41ea7ccc22907ee2c3c5808af3144e069482d872f0db643841ac83c9074a432256dcb0b144e2bcc0d2907f0e5e1b6c183848915b602440ae4adb944e2bcc0d2907f0e4e066c06690e109120c1c58982291b1e3e6458783f71632088456d80b32186082476b4f99944e2bcc0d2907f0e5e1c94580848921c23e647da50e1a1c22c2a872c30321a9438e369872b0671438624b8b0b144e2bcc0d28b1b20fe1cbc36d83070902122c864cb17218f04e40ab509587fa08a2589cb1312da422611483fd16323e5e3578f9696272c6c589896ca0f72c5c1d28fb586b20f22589ca2715e6069483f872f0e4a1dfc191822907fa0fe4244900d16322c045878b0b1f6a15bc7cc80ad07da0dc45898359205e2c5c24583c6a05f1c9409c8633030210dc2354fa19a5607946ed4f978452033445388a507f22c045878b0b0ade164c29a853b01563e5a4e0cf43073508a611489c120f6027c58549c1944e27041818af29f2f125c33449c1819a4374765422984522c2a21ec457022612cc21e87670ef508a6579896d1f4227040d8822905de2b9431f90c7205e2c62114c22913822bcc3558f97212a02444b681b1019a229c4528d73015a02c458783f10af60fcc1d3866b160217542e190888453270457986ab1f2e4254048896d0362432411450df86ea0fca86ec2051c3d436e3578668a12b2c2c0668f97217627027cbcfa11382127458549c192da2c6c57981af0d3e0c144e080911cb235cc56d80b1161e0fc47cb8483212a2c2a4e0cb1b15e625b40d789c11f4143666a281e719dd3e864b68a2703463e8458d90d916321abc5798303216a3e5a86cc96d144e024c0d18af306061aa48368d730e5e05fc36d81529f4325b451380931f422bca86bc7710ef1435679e815921a71b6c39750d18162033a867c49707a142ee335842d07a13e864b681a320fe1cbc36d86cd060e42ec0678fa115b602c42438b0f161641d458b50a1a1420d5a7d5c09b1f55433609e813f0059432e0cf828d043d43063ce85889faf05047eb4fcb8ace02bc3bb877d03361b2c3cf8fcb2182033a864c6af019a2b6c72c82ef15ca18fc33450c78d5e0334863866893831aac4e050c7890212747cb8305163543162fa86948b4f169c34a50c38ad20852860c2090b11270618283371f2e270479ac72f0efe12ca4e0c0cd09023cd4812848303062c5c4e08457162642fe205847b0d06113a812c0cd0902120c81281748d9f02bc2b386cea17b04dc1788158a0ff0c1c83f50bb815e033a85cc68b043d42de244869d096141661839058a16b033424084850cd218f458b50b3826e18d416c50b18d3e42be79e90ad8cb242ae3d48728a1530d641ce50a7a0220e9406180bf08f2104c01650a58c7a41a60a19068a14706cc7cb5041a08216221f0c139026e2c5c572863d07c10f8e1cf83e294f71aa453d50a18dda1cfa364c19b0d91427619a9091a07e04c2832cf49052d41762448fc6a0b306942448f5ca08f192423f4fc7834e0ff40498fc7208e1df40bf86cb019d4156205847ea0a317ac08a84409ebb0ff47cb4e59815e35ce79e9061019d29ee83686dda08616221f0c3a5029a11f2069c6dd0f8903361758a7b1eba0f8458580cd062a2bcc0d9905b0e5e1b346b98e5912da3e24069806713813e2610782031c9139665728221013e2b6c0fc8dad9c9235be1078d6e9ae735cc24e86af114e22942538dad15ca088404f8adb03f235c66b8820f1ca535ce57981b3093a1abc45388a51f2e35cc6d6c96d04460fe42b88b01161e164c29d8535015641943314d7395ca) (ReplayFast.packedGroup 6 0x32c4c14c7b807231ec1ef845b198531ee66991c50b3213c41ab873b0f361cd43af83df0b6a16dc8dc8ccb19a2193c63d8171198646ec0718457080d46ee128810b008246ea8e4c1710641471666984f106ae1cec3cd84a3094232f41a58fb71896166c20f8cc3199647148dc85b4a38b116c1ef4bb787be19fc251868d0942330c312845b08ae2eda80fc113035a115c34e901f095d470e1068c7aa38301547e151af82e6199287cc4a3094a43e235cc6b90e75288e51184851611467e8db842ea1f301541c68382977f031c11146d789a61062236c5a304990f7e1ef8cc2886f006c05143dfa38210a48e291c1093243e4240919f177e19fc3468c8f2392334c8d7862509e218cc8e1869d08aa264440f834f0272069c39d879b239616dc186841f197a10dc21a81570dae1dbc35d878507be11b28e5c4a30942100c2cd8cbd1f6e312a8e4c42b2381470e25291c2a1f343e48e2ccb70d2219fc2c991c5238f0fdc4fb51c5894a27c287cd1c10cfe128c34684970856330c31290f8a387115450051af8942467c33f868d198618948d751c19996330c8dfc4a7196d46f63d48654a377083c5fb51b98c9a3342898c4a1226146de25184a1232146d6343867f0cc546ce24289f4a3632fdc1078cd0a35f115450351ad8bb2199a504c107131f263c24284891411430e05990c29753128c2508ba509062ea28d5c5d90cc546a62d88662a34f069c8d2d0390961468e3558f91218302cc2b490c0a343412c19c5039a072162a8cfc4a3094a27f48cf8a0307ee32da8cfc6910cfe164a825d04b0e5944960d986ab0c66120c1809125215742ac32b519d872601ea8cdc0f1083146663cd878ea32f0a041645195820e28da8c9c5990b362fcc5f1919186963eda8c7cbed16422f7a32dc69d0cb5441e324814d05cd42be34f8633215d41e602f90789fc30c4c7f04993a20e29224c7c993131d4636358862c8c5f1abc317413d827a14aa8c5c60b03d614b2831c18320c5260e22d8982a313150c2a2856f1f81461e28a9176a30b080c68551838a260e128c0c68508ed45fe358862522fb1a2c2c9517b880e002c1b751798c7a11da8bbc28103bd45d6283907aa2e7175c3325171811a0b9a881c5fd2205336e01a803119b540ce81983568de3071c0e986e78de21b9a8b7cffb0c1d4576279859b038e08cc89ccfbd0dc943560d290d4a14303a42ce8408858b09ec1624ffb8e621eda5a6cb4d090a28e2648c6a5067131de25d823297cb2f9427a84ef192131b600a80230149314e00d80a4987b0d5c612d033080d307e024916297cb0cac1968ffb04d22f94636820118492f96196832b1ff609941288bfd065e00e460f87ad0dda071c0f18bc722722f9260fc32d06563fec134826504a208bc8ae8c3d18a6307c3048c3098a70804629860918ed30f601c8bfd214230f28aec32d00720cac7fd825117fa4574850c1e321414576196832b1ff60994128915d0b2a08bc2db8c3c978f2ff40f181e5178d305e30385b697fb1a4c3408bfd182d45b6282916b8b0214aa8b4c06b0eea14aa8b3cc25040a3242634c5050a551d0e3a183a0987b0cb46348007187945960b680a8a2c700cc1ab86c100d5458639a8356a2bf1b1c036515d86560cb4077824ea2b7044c87e91279ea604b2535d12714d54566025806ca2af134c2ee51558072428685081c69eff00c412c8f7ea293453c87d89f297fb45245fe515380220d928a8c5510741453e21884551d0d45363b08746a29713cc12c81c69307260c22b894c830302cc0c05149865a0cbc7ed51478a7e18928a2d0d302ad450e0f79141824e01b289fc055070d44a6041855107451b5638b86d50259305e197912897fb2ff41028c16a27b0e4401f8364a277041c18f513981b6088a89bc50500960dba7e9c5051fa544d601c8350a26716740748406a26326f424189c2a25f16dc896c79b0dd144ae2cd85b6a253164c1125127a24e0a9415589b2a24f26541538a6ca24b0c043d05123864a18d43c251218d5235ce0d78d7292ef44841fe83f712ed44864bd83f91709169e2d585a6a23f18d432c511d813e06d40ba511b806207bc279825d1ef301b47bc81c69e6f067c07c8f36a2330534324847aa22f1ab42e58628a22b02d405b802ca0c3418419c5113826e18d416b51118bf60a62887c69d090612c2868c1b107f24342886c5eb022a09fa859c30f03f242ca885cf49005a08ec14a510997320fdc5c3510787ee293a829c1a70272121482984aea20b157432d5103823e114a4c9c48313253e5e3198f96a20306b409849e7a1fe2e3c22d89e6a1ff115422b89eca1fb179430750fb88b63a1a07cc0f901ea067a87cca0d08aa281287bc40b089543d64fd848913152d2631a8633169143ce0d583010d3e0acc19a50f1865605040cf50df818615bc86f50ef82820b9a876c143075611f2875c6a70aba18cc2418658a1d315ec06283f2a1cf04fc83bc0bf20ed438616c90c91e79416e0d981f905de18dc09d905b05b2432638f872888d311a41ab46fd8ace0bbc0fc82110df61bf40cd872d042a05ec83550c18dfe08527ebc3151fad42f60d9905aa17718dc84d50a58922429285ac1411fc142561ac8497211515263c290c08a8f151c26085489e9b3d3406750918076028a844c40b089d40ae3698128848f40ac0a38246a0f7))) (q (q (ReplayFast.packedGroup 6 0x32341b3839317b60d542138cb719413096219859d01d23092650c4e700720d5c39a873f0ebe1b1c65e8bd3178a318e219913297b7139c1aa842718c6116c65b8bdb193f1e4439e834e97b7139c0028fd30a522f6c2c081f317a1318e1aa842706ce148464f4b8f98723234213800705022f7c5c784e7000a2f9c01c81f119412e3e1aa8367191a14842138007050210945c78bdf09ce00147db8cd318ba319c62c8039086615341ab87350d6a1d041b78009074611842158c6299a732345ef860b09ce001401c81f108d12f7e663820518652e3e34685210cfe18b42738b8f198e318401c81f1196a2f7c1a94b8f8d2219fc25184a50a42164c669860b171e44242198cb299a71a4433f85210b26128c62e8c6718b610cc2c08b8c993315342af4c8d991610ac64c8c8c993f47641cc4c99894e321a5f0c20517c12f6e0f98bda98270fdc50a4c0d8dbe152c8eb4c0b84e20b4a5efc7370d6e45b2213cc1106aa109c6068c070946129461c8bdf084647546078c0b086632645c04c0d884e0d54002867f0d1a1484273803918722f7c6068c0f084a189464f90f8981b0cfc21983570e6a1ad43af8cd30dbe16642ce8c1b180209b48ee442786aa0d9c290842707252e9e01180150145109e1aa867f0d1a14846068c13084e189464f841b1efe2e9a7dbd1d507253dfe2198c0e998710cc2308b8a981b129c6064c9f983618146084c9987aa30325ffc35901490d565ff91e903e613a425184a106aa47b41a58fb7084a108c6688c9f199609648aa43558a4230e48c78bff23d200c4274800506860d5464f8599193230247e186df0dca31ec7bf825f1986334426691e09f87152c8eb8fc3192d326625184a516420d5464f8599068630e48c784e9000a306464c86df0f1644c264cc54b0a9a475c605435586860d542168cca86ab2ffc8f481f309d2001425184a506aa1cdc35b9131164232948b58c98a2632ffc8f481f309d2001460c916b1819332e25184a51995301614082ca97ff301425284a3164230641028bfea25b036c7f5c16d15c93f0e2a88c2a9987096412e8cd123ca0a0479d4ca18c1611a2602cc09187247648c7400589fe141c282800523d24704650400589fe141c2828fc31812330c66880050a4230e48c7825718093f0e28284a3094a2c84650cca11d0f08146154cc3a39a018c00282510a0a141c27f867f09461a3425285211d0e479431681271986182c4f68c9f0b463f0c590839906b227e27e1c1990d1a302414b8fc3003a092a743c5050a0e13fc2908c39231e32847438c9f000e0a04604820d18093a1e29085070a0a001427f825f23c1334625184a523dd330e12e80058a0a141c0028cc298f707cc0e34525a25a071a002c5070a0a1a34290867f000a189464f86050a4a3a1c66845258c0a12d425d9016800b14142838005084a47b2291c5cb06410016216842b19a2001425a84bb097231ec1398ca1007245548f385230a4a1cd439c80cd0ebe1e5c2e5855f2262120c22b8404800b141c28291f123da47940f88c39231e12d425d915519a247547f5842d193e47ac3d387ad0ebe1bb40e38005081211842148c7aa3e3141c28291e51986182c25a84bb084a108c64f8cd1202f00e480b51ef988a2c8460051ed894612946078b21193547ae25a84bb182d47a625184a5179e2c845e051e7896a0d5a8f0c5b11872463c33f868d04a209748f28c0518120a048f04c058082128c2528b2107023f0c602801b00aa05b485480a8a3cb128c2528c571642300a7bfc1f31efd463e25184a5231d478e7a886be859f09e416751e18c4a0b2a8efc16d237147760208687032603bc62582e702da042a7bcc0491ef1476e22a845b1375476606d8ff6a3af128425280890779475625084a507823eba8e9c6052211333e66a8ccf0ca632028e8c2b3239f04b481f8334996332c42308cbea39b141c2828cc2a39719342da4ca189461294283850519414716011810aa387094418c51bf81de042a11ac0e904692f5e1ea8bd6a377141c02481ed03a130e61078203187146e61378320a363154436f519b83661aac19c8f95201945ee1e5849ea1ff12145284e87894643e41ac8e86a1f743ec303860518c143ee664860b18d543e625190ff171d3fae25184a50a0e14146058b21192d334e25e84b922f5334625184a50a0e1414665cc071642320a232c1e70a59118e23284631fe5330e25184a518222c8464e4cbd83e6456265bc03d195b014c03d4ca198322c846524c9f8946129460d8b21194d323e25184a123352e9e2518b8f06b22e9a63dc4a3094a141c2828c131642327a632c4612141312e2d180ef04da09321efc3df23612ede00a8fea87bf0f7c661498387ee2e321efc3df08ae312c39a875f00822edc4c1810b02da31ea4c1c98303321a3413682730ba6319414a87ae976f260c2128cbd01c603bc5db4c7ba3863342625cc4b191e0d3c2768cd0989710b44c14bf787863eba5ebc04d0a1a0db25dbcc4b0b3a101a4c1ccc3130631ec64783df0cfe1a343128bf7078a32824c1cc7b191e260c661868d0cfe18945db8bd7195a0f7c5fb83bf194346fc6654bf7894643ea5ebd0f919420f7c5eb8ccb083632f42198bf707aa32da5fbc4a3094a2ed622d8bb497af11842118cbc930719fc3468cc30c4a2f5c5fb83df033a128c0c58cb701c2) (ReplayFast.packedGroup 6 0x46c03052d9822604445934615a5561852798d2d91e62033416087faa5b3225447882bb100d057617f92d921a60572982c45516ed4c0e5b083f716b92d2e09c813716954c062ea9160a5ff13b48b152fd810e02140cf5203a406256a97dc04301454be602c83849e5b097479652f782be02a27f0c2391fc2063414a52f586960d1421752f38022006c05452858bb24a12978c11f0b5a0a62977c40d1ffd4bb62418b089ec3121409c8f60a5d70d2c88c8938a5d31da439752e787ee279295bc48f256d4b9640382af11594b8e2ec8664a5c319f43459146a5bf1d5439752dd8a1e150a96dc01f07094b660d282ff06694b5e0d883f909654b5618c8668a24f04442f39126a5a70acc06652918bb24a427aac6930d0a1a443458fff1eaa06ec96352d1852a0a4c08d8fa6a4cf1a742449266a59f125c33152cd8d0a1a2c12292c7a58e0a628b7c2c121e616cc8b752cb881a113a964c18d00fd4b1e0c682e8a58b0dc422552c388220e9423b52c18082042a95fc1b903760a4a933c1a1095e1dec3bc86d31eb6499c09652bd8d0a19f418b8664a227143c2a04af3a2260bec09b8af2a5770dc432b516d8aee45b295cc019004e02a28e7c2b3239d4ade20891f8a56b053418f52b385d619a27a9cf5323b9473e0d591ce8b8f1a14345840d0b8e16ba8e7c2ff239d4ac61378664a55f1034956c44f089604741c252ab86960d1c22545ad83760d2c2d684dea55308f414a52a78552489a337c67d0d16170416386288c2b3d2c22846118c2a19bc3084657881a112a0abc40d1ec5034e31981390cae034c0ab52a5860a0b043d052a389320f42949c7b10f5216cc9495127a24e183a950c2391ed14a7e08f8298a53b045421f529b8cfa1a2c3125299a00a12c294bc6a315a54a5622b8ac8a5271954339860e8cb71ea432d51e1836a4782916c489060e48b2948c49b0ccd4a061fb81ad25014a3e11c8fe0a51b063414c5049834e0bdc8244f3585fa3cd2945c5e508814a2635384b2a50f04440965285862e199a3bac04b0eea31a2941c45b16b14a063538583096549fe1ad85db09f915f61b8857ca4fb176c1af84fca4f703dc0cf527989020f1a93bc45b0d4604c47a9860ea4eb00e401a8d94a4e7047c14b52718072071a937c031006a3392936c3150cd149ae018803919f949a60d29173860e1e82580c7710e5105e609c8b012059056e0ad817702b904ce342867d22e504be0998179025d499e0be81569f53122485b8fa902b91b6634e86d8a4cb1b0402f857b23e12ee650584571771498e4f18b4f05822df2930c499079d25764b183f712b9497e16189dca4bb016c0ef525b934e2a741538a84a13b06ac84e5239810e48e27b5cf6b053149660288452a4af15745bf525588ae2e32929c14d05d11b0602f8fa680df1b04037523780b648da928c55d157546ee28391bb0cdb19b4295524f866a3fec309524d85b60932925c45b17314926245840b085d491e369812ca48b107422552438d3216cc30752418026006c03d523f80a6014414c523d8d4606b422d84b2886f004421b523b9e860e5291cc163014548ae020922aa46f0a1c0ef4f3583663cd291ac08702c602a2910c013244148ce22c8f7ca46304b40be8152a45f125c24d80a6a45b40347ca92109e6b1aac79a92108eeb1dd4035522b82da042c01180a2a45303e420c52278bce184a912c38f00aa460a911c3c31f49160e3be879f0b05488600d8076a43f166c7ee521d80aa0e1290dcad5060a2a7290cc13d06ad485e550830f141d272e19e89ca90b3063c42c446989ce11a28adc45922b50f8624e83e0982f139460b51cb89d6472a8aec25922b93e5e2418f96a20b1a6c8824e59835e396236cc2f50db11f2619787c8a3cf03dc8f34817834e205a7dbc4851f6d31ee2748c7aa123036c848462f865618ba90ac03706ad06061948180a0af125c82b505d861e41727aec1b11eb9484e181906ca2eb07b48ba4cdb8072336a889c2fb222543b624990eca0ff069483f50b7834e42da834c49320d10b8e32382e2a4231aac199520f81763fc27a2c4a11e8930562138c14a41b06ec905c31b24130c84903c14105d1481602183c12089480e1fc8ab0a40313c41ab4229836a08a28ffc3a9017e0fba7dac5fd1f6947f628785110d290b160f18253058944f627c913c9eaf13e47ab51fb891e47ea3a9c5e704f90f96258875307c947ee20591f9828611ea8fbc68b0d0a16bc7ff51f580ba0e0a8f9c553077947c628b8384a3df01640cf51ed87fa2dea1f3c0b30ad20f9a8f5c1b5016e067a8f3c193032247962d3824ca3c3129405d819ea3bb06ac0964817890a12ba40ac815102e137a8e6c601229e116c4f94f7f88aa3dfa496c4571259463e1188260a2db15cc26f516b8d0a1bd2872c1a70d5643923e0c6ab0f81458633e86850cc544c635686249627128458950f9836a027c7dd4fd38ba618aa7dbc1391f6d3f0e0d381569f6f069c0ac4f7f8d4643f2669c7830e62408a65ec4a1149a12245cb4ca186b201ea5d2c4a3094212145d24c8d8946295a5c7c42d171d2f6e24189fa971f0d5419f8005191a139c61c8425171e2f6c5fa8cc71976312401c859d19421b7c8b04ca18a9615348eb8caa97b72e3c2128c39191a139c1aa8bdb17c62fcc2ce80e9086630f601c8c3c97b72e3c290842506aa)) (q (ReplayFast.packedGroup 6 0x41245328dfd0d16163c9c585710ada0944063904323560a5c3d78ce9271a373475691a51a2d46ae345938b24ca076c7da89e71ae335c49ca5043a35641242c78429073937f6342867d04e64ac2679d39f1c01146667981f303ca37f20edc51903b540ee82193549a4b375c0f28d248b131a9c81d8588a74f2a4c55682a915014e965498aad0582267294ad295135211544d1529588b64a522c1c6a70b0612c29d1c2051c2546ae342867d235535be1028d6ea73f4e1466b5389841635da541c99f152a0a9c54152e395722a541548a82a0934e7c8248133018e1a2c9c492e304a24e8c1078cd8a74746946d982091abd4e869d081ef03c633da9d0cd1d03ca374a9cfd04902664e249ce868b02664b8e9bf92e2a73b361c1018e14a70b083c9c2539b9a9e079c67850498d0a19f482485cd2561335e1078cd6a70b07949c253999be207946a3539787ee2ac29cace53040636aa824c13327121a2c9ca90489c034e5c70081e51aad4e5e0f981e719ed4e56532826305320b429a9caa507ee2aaa9a4c3031431410e8219348a5c729949714d539aa641aa9a8c1b3034e283a973d2e713d5487e9a98b7aa2a3181490f4d53a0864d4268dc08322a133ce67981e71aa5171e5598457133d17163f7845710c904ce2e281331a3617642e34dd1933e2ae41608a949a371a1434586930d223f341ce4cf58f361cec89a41338bb204cc2e3c67d0d0a10a433141338b8a19f409986850b8e33d433245c7826617142e38cf58b9a444c1ce45c7862e04cc2e2867d0d1633d428785410c52098c9b6935f25e64ae41ca82250af63f442e3931899eb0e742e24ce99ba233a40f881e319e933a66748d1a9ba307bc0f981e51ba14e4627484ef09ea3bc29c0c5191f4d4d9e28c821b1f4d33a60f38ce8a57b00cc7ee41338b8a0d6c33e86850bae198c112857b01ba4e2406a813306264af427085c5018e1a2c9b5853d072a4d9c98c826f24e61ebc9c0938399f2081468e538184a24c1499953678d261a4400d801d00ba4bcc0cf8491029d4cce6e982051b654c160f29382a5df166c2dc52e3852e1eba6ecc5990b7133ae6ec8d2903ce33aa6ecc1e503e637623a5c74b074146960f2938096971f044e94a2b8a4e18422e2d36d0b8923e668b81e51b99171651588f9062e4d7c95c8b4b0bae17125a5ca2b0d0a1a2c34986911f9a44c433e86850cc610a4515856f0d0a1a2c34986911f9a23e418b92f301220bac189867d0cc612045a791f126be13f40d98fef217a1cbc24692ef260a2d2a47cc8f911ee1a1433e8665026617162e28ffea0931a149994b3d85e24d9a515c0910d0a19f42b0868b044a15ec51585cd0c524af4332866322620a6c98792e305d61204290848d234a2d3c198872f0db6264c7db9049167946969c886a723494e463e08b56945708942bd86850cfa1764332866305d628aa948caad08aa2a9a515c48125221a2c5158b4ea67b4cf49c85393969e0af44f1533d83de4cf29c8cdcb03ca34529c7c2d104c64a7a9c3c5731f3a4c5a86cd38721b14cf60f18cee96fb4cf45be538d955a116c4ce538b8b9a44c29c4c21b04494e1e0f981e51bdd335e1028cd6a70b08146ae51858406396a672d18519c94e0e0248f7a9ae308146b8538180924df29bfc67d0d164d129bec4ef1ef700c47bd81c6a6f738cc1008eba80df1e34019806ea6f308047695377809601246f3537589de071a7dcc4ed1f714dce1028dc2a6e3081467c536f840a38229b6c6850cfa4b3e2ec92cea6d7175c27e4a2f945e28ec17b8b30a0731a9c81c504b8d52412c83653698336430a517c30305de28ba9b3c13721a94b8e342867d06264b8a6c6ced3041e36329b2c20f1d69410635381ad20814d8e6c882031c4d1846352861106714d8617b8b32946b0c0c1778a34a6bf005c01280a8a63f4c7c5ac53338cfa4b8a515d30f14561cbc3bf86ab1fde4cf4999531f88b6274a515d30f14561a9479e531da63e4c729aec139090a3f0a9a7d34f16ad4d6e1ea88fca6b313d460f53579082121449953558d520ce29a9c3f716e94c7e98f92e585824b929a8c6a90b114a4618b86850cfa4a429a7c3f716a14d363539040a69706cc35584b31f2a42f29a4c6a90b094d1e2e68626a68b17343145343874a0fba9a0c6a90b0a410c835533f812e02747a44fe197060fdc5c94a65830a06540704a2ba61e299414d8a2b1fc228dc85e4a2b94560c0c85e4a6586620ce43548a64a67b116c4f1533b88b62622532c30314c94ce61a38345072928ae51582a713214cde0d581a513212d2e36d8a5d1696056299ad089093d4cce2589313a6262eba98ed31d103d15f628b857ca6631d4c0be82d6a65f1234331532d87f22d42308cffb0c21074e02681d29f0b1a6422d8f84a6573a7c3028ea2a6533a6c78c86071e294c9e0d984b2a64b05ac0db53238bce0aa492743e58d3a0f92918c1a124614c8636d815aa5771a2c95d916ca1331a1433e9098a5df1a2c22592ab25dd4c7e97282a90ffd4c7647882a71179493634986910d160a640cf924d0d261a44079927aa63712145af4bb985e628ba501cbb908b6115450153198a2e0e2298bc0bb07dd4c562428b6ca6270fdc5d0524f8d4a493a05bc0b700c14c46207844ea61f06cc0d381ad130d4c36581848315f94c2e7da89e6a613145c1c05307816e) (q (ReplayFast.packedGroup 6 0x137aa19c26b1ed150c62898380a84f052ca13542f881611e2a16c48b161d50ae32084df076211f20aec2b302b950a6289913e86f715dc1bd83f2a7b719f433d93daa84f051c01654258ade4b728b5c18d032a45ac23f5423889a112c0ca868b07e550860da8fbaa15b42b419a541fa1a60cd24b6c3ed07de1a144b65047829a411a320c6410c8a137aa0ec56f0de9506e05d83f28beb14442fa84de8e8b1d6c3a2541982da48123a6c7590e99505e3588592a82b1ac49f0541380aa0e3403d5411808a46fa1f5c3eb25f1503e04480a4a81b1d8439d834ea81705bc5725409810a022437a540780d61b1c3ae540581e200b2a01c4f5183f079460f42338b3a08ca1d1c54d0745500635384b0a7ff25d41fc8b74a7fb16f42e4916ca7f70cb42f98694a7eb017c9fa53f9862e19aa9fbc5390a66137a797c017004a02920f0cf2f03c14fd628f8384a7e7132c26185448b53169c12445a58b52169434a53f18a2a077a79fcf3f05b116864f1897500ce2a8a2cfc75b0e71068e2d0859f0d2905660d1830f01260562961c64125854fbe31f82e8a7db0c1479e53eb8a7e164a9f4c0ff020a030281bc0b3206d3186183935c98bf318462f819ea7cf044c16086ab03663d6619c872b0da647723c0c72b0e5e1d9c3bf928b25ae31a47ac87808bdf17bc2f684dea7cb19d432a503f857a40fa830c1af20c14f8e2f284590c254f862f88624a7bf1ab42e5853f25c2164a9eec5f127b70dc47df819507e54f6629f918ca77306bc0339061a0c2034281fc067220240fc811528b8226116494551af8a6e46ba737c6a71cdd46be29e80aa9faf1ab43314f4586e243a2737c1b107fa12ca233c2c12045110e2b483290e561cbc393876703021e14233843e81eb483c221805501ea349e01e807a888703d405d856f0dea483c25281b501c243e422184a50ade4f7435793da88871a3c28d84431cde3e740cf93d91e89110e34186af0986164c2a28617235e198a07ac0bb241e0d1c2b786f5094a1abc0da90df06e20dcc2c9853b071e14fc11086c101c243e404a809b1fae4f6c9ee80f509a6135c2ff8f491a4d03d62ef83671cde3e740cf8f45021a03d420085a51bfa110c2ff828b2772374447c53dd8d5e1eec34a863d1f394f6e344816f02da19a2974ce6504b23aba221c85510a60bbc42a8865217a4ba422153b982424edc2f993b8a7b3111c02e8386a7af17c422853d587024c249e9c51b0d294f460dc821ea17342e414c438380b20e0a9e5c73d22694f1e0d78610a78b0d241a283c6a7834e9c1f64ffb9ff60cca96dc4d125b54ebe9d78ae7060a2c0a9d7c2fd06162d6a03cc079009e01541f9512187f644829d3c38700b21bd29bfc05500f128ae15f8a2aa1570c0434f90ab21e54dae2e592e3893619aa965c6850cf2164a95bc5350a7602aa7b5c11f1f6a3d8c3608f6aa1c31764335506b8b9644c2380c5390a6602aa10ac2ef03f21aa42b38701042a05ec0bf90e08e031c040cd871f0e4e0b640bb906aa553430485e5273971e0f7a36ec6a90dba0cca8d3c6a7234d2dc6353869d16e149662fa92caa40317dc95446578bea195a8c4c033240131ee0188c7aa1db190495b50cb8bfa49ca360c51f0d8142d632290eca14f0c5485a4f37821201d26fec3471e6d373625291889b1f39ac6c74b2d865e432a2ebce6b214d103602a92588267175c6fe86930d0a1a44345937f02663f342a341339bfa4dfc2eb81330d1649049d6840d007e01ec02980550f9618543d7937f13ce3d92206c1330bae3734206924107a20f2c2488b1f23e5103609985d7275a37346fe937f0d162c7c8f88dd11c1e279c955844b081a4dac7ff93ae963f15ec2b78224855b4b8c58f82ad16c52c7e15282bf16590ab61568b1ea07340e4944536da74e2c769b682ad057e2c729b6cb2b054a2d6293fcb93090a293a2ebc1330bae0e441a28dfd26fe01c4345936d0f5e4afc9b38293047a4f0493f8ffea783089493f93c6a6db37342eb81331bfa4db41c6937f0d0a19f434585d90cc6106c22591491c1d175e6fe937f0bae4db46e8514f83c6377a2ebd36d0bad1e669e28bae8baf37f46e6813326fe01c4325825126ce453c2eb87992795175e9bf86850cfa1a2c2c7838f2226175c7b286632292107c225479989c635fc2c087990abe2d842a793b51b651e663cc873d226a4dba8a7cead1d1e374c8a791ab226a079c39a8eb50d6a0e3c7be8e949ba337449e893c116c54f4615f82c313a94f3e74f81e71b9535fe6bf82091c194f2e6c282091c254ebe11293cb275d4f3635184ae8f2b157c3ac8794a797368c9ce858127614f260a1911ca78f1a2c3d787b9257e0a4c11e8fd09c1f383c6c053c588b627da9e1c3b5011d4f0615e89f8a77f005400e807aa77b081471d53bba76e4ee6496881ca76f116c22a8814a08b359c9b14dad8a1e13e42a14da39ade36b41018da29ad30f0c8224b61841e08146b446f78dee1caa546ca8d14252d0e5b08b4305e2296a9dac1e723552a3654682f11529359e1068d66a767154c1da53b1841e08146ba53af922624447e85185a30a36ba6b3c20f040a359a978d2f11ec54eb600b801f00f54eae1fb8902a3e301548f853a986e23ed29cac131207e0cc29c5c05327014ac60c6847aa4cb080c70f51ab89ea4552821d397156d373606d81338266) (ReplayFast.packedGroup 6 0x8bc0e4827b10a221f62f9829290c70504170485d80420d1400c83470c4246723efc34506923b7c1a38edb08721f7c7ef483390c61f7e1ea8ee28fb70d141a483ca88774ce421d88af09ba1f6c41984c72672133c2a187db10ba202c03387df044221f40e58dbf040a37e2419c83310ba22560f28df6906707cc42e47dba67221743ed939a88774ce442e883308761f6c0f88d4e8fb70d2469f83471a764ce426384cf0a86511c9ad8d4288770d1c69d93390696440c4808d4b08761f6c68b82c7086a202c482887983561a947cc4833a6720d1c1a5910312021f6c4198879058e10d440589050356044c3528f5890f34ce4419885d068e0d2474b8e9311f2403ca4c8f7511f920ce0f7885c900f120c80f47dba672225c0de885c8f4709748d546e18d0619e431446d98d5a4d120e9c50d03a51a664609103126110e61a38349262d10d621a94b911e910d634c8439086a20cc240848329451a661a283490db21f6c34c83cb11b91b661fe83f911da511c4704439886a20cca5a869d02f221e4a5780910d3210e43ed4699886a52c4419446b8a7e0e4a21cc0af03623d34258443588d610d44788699115a05e443c832906920d2c0d38489087212bc3bb877f0f12448ca4d446b82f221e41a383490ac215a41f688e08873116c4034435912a05e443c83290d3a069c244949d11ca1b6447481390c66231481788d90f463af447085690f1210d421c86e108d53af61a2834706924c5c1c983ed0fb6148429f856111da0ff42c548c5a93a23940bc887906523d840898806912b05e443c8347069202bc05992610fb51b6646e8345068e0d241a59047091611dc7358685031e0fd447086d90ba610ba36cc8c505f612240a8864b068e0d2444a831d0db23af41ea8ec2a88f0d1c1a49496a4c34c5c4704179a972498447a8179297e5284476949911c20d1c1a4831f0aba3afc76283d51d9505e6a5f94b924c223d4a5088ed0d3620cc0158021004e0d1400c83490696411c4748487288e15741e5809102f2068440354bfa4c252e447a830f1065528611094a0a94f20fca538846a97b0adc15d886ca9770fdc2c454b991ba52de1a28349092e0f1a930d261294152d624c88dca4c323741a28349013e4982a59c48f292952c604f88dca95f0d141a483cf11b9248e22d84571246527448e517b868a0d248bd511f8aba447aa4fc4d9098e0d141a5949f085d52b67f69338a95700ac1a28019069610bc2e9810aa95320ac881883aa94f121449c54a588ae1fb29a6c565269920fe2448483107d22b61a3834b0bce1794456910311c9528646e8349068a52841e354a3a92a23a2a50c499004e0d1400c834901460f2aa4fc1070bb952762f892aaa93315eca4c549b918a18cc82388e8a9330d1c1a480c507e9525e2b783eca92b050c735549384724a4a81fc457207d524629f9414a91f0b0c15f89e0a5430b1c950548d88b626d22cfc59f07fd522e9168a10a913284c9168abaa90f08e4169548587ee2a9294cc1a7090a4a62a41c2f3223d47c604683bca2e715bc8f84a7f85660a8453f4d8f8916363a32dc48922e60c1c32d8728855f116c08882af220152063b3928aa8ff0aec53652f18bfa4bc2a3ec25d04b63b52a3dc27305a551e62f99116a8ef1ab431653e587e24f928abc4c322ad2b061fc8ac0a8eb4a7c07dc0fb1ec501fe248807ea62317c498854738d1619f431645c98b7a172426f5471865e02f4046819ea8df267c22d8ab8a8db05b4960546b8712132c1de546984de042aa33c5f3053151961a3837702ae137aa31c45b134d27fe1fc89fea8c315bc98c545f8be218b2a2ec0bb2839516e2f8844e998b04e4662545996420e52a2bc1a7090a12c2932c1ef17a1362e9328d8aa8ab1dbc0bf846aa8a750d49f0529f8bfa4a7aa28c371283545660939158a7cb4f9459044718aaa11c41dd54018a7217ba815d02b0e5541b6178906ca1af15bc1be83f2998b069c242940121ae11aa618c5cb0cc51d56662820518610f8e26684c50a89033e397875507f6159405883e301620fec39786cd019e02441e650c589464312a27c2d31ed1051e0a3841308f1513610c8fa6889311241c4544b817616341b88a65072a0f0498b5405807a50128e3d1c713e151260c682e4a2431a7c09c848721a91ece058912085eb17dc14b8299047a0b4a151c2f505451b2615f902281a3072c05785670f661b240684fcb8d4e39bc1fe8fcaa88f237446d802c901f203c406802ca1c7438c96989f8a1c70ad416089b6825f04bc0d590e2846703a4119544581d24572a21c2011aed2d1e18282ef168d497e15f925e9417282c15e8b6ea883087c112543f857a2832a1ec4cb098615023a5c3d50e9550ee26884c90a814f967b18f42a6633ed436090caa4f70cb408b927b252717cc14a423b84760a4289bc4f90a260e2c2a24f538d4a044c7a993e296c32d8471982031b291e0622d872b0f621d9c36982c103663e54351928b02264f8c7bf903f220213940258780999b128c252838b286130d6647842e8f4310cc89b47118e2230d23a5c74b2269149627985251bb11c461028ccc8dbb1a7c2ae93e50db91c2e34f82b50f421cac94987288813166420442a3854608c431a85b30e221c2c8c747118e221c7499854398d8203149fa4f959cde3e549aa54378be2112aa1ac5cf0b7e))))) (q (q (q (ReplayFast.packedGroup 6 0x1dec91e84af0902041c1e7883f208e39ac23b896d105e063434188392246114c1ec928b107505e61a3834b0c1e440c193810705da20ec08981792201183e97281ad05da041c0968111105510e6176817980c610ea007c00f020e211a007c3490696003c09c81371272411c46a400f85da20840d6893d0d46003c24084af0f061cc43bb8821030224f40d68439111a119c0bc443986521aec05780b30871003e00792f483030d1c1a5811302221a62007c00f0302225c9e289188303003c49e86a3104206b42d882ed108e060424084af0ef61ec430741818e1205e444681810f6a183e30782c310e1060635181ad05da0d1c1a4834b0efe205c49c8e6b08ee25b409a818d0d06249c0c08453022624c2307c6a305da0d1c1a5860e8e131a8c0d682ed068e0d2c16087090c1f183c7bf85e70d311c2617687b50f6e1dfc3988817066a4bac17888d4879f0d1c1a585e50bce52a2007c42b020e003a193c2c10869003e17683490696003c13682751cf239b4244883f05f2411c41742ed80560d1400c834706920d2c1e7870922064aaca4e868308ee10bc176810b0bb209d413994a7064e4c74740870d860a10d2193c709293a208422d893c85db0f3c384949d020e527c384949d068e0d2c88183cf09b200ac1a2824b085e429c2d88ae3068e0d2c384844d079e4aac3458349032a0fd4409868308ee04342ef949d22060c9c40f88bd126a033446881ad027608c413e87170e2606043868889231e0bb40bc4327868e0d2c384844d079e4aac3458349032a0fd4409868308ee04342ef910308b61a8c3ff88190ff6200c193863704621d4c38987150e1a1e1c8c7856905da05e43fa44398fd210e44934709879e0d141a5842f0b621c2422b886d2956172c2e9949510421fec3dc8435224a0ac43f84709879e0d2c1a2842f0b62136426384d5099e205422d892f2956172c2e994951262228449484830e110f3e1e787db1036115c405481b90ba0f3c3ed8457103652b421c88130aca0fdc2408345068e22441c98521234d21761e787db10ba21b622a8457103d204e491881290bb0d141a3846a8fc70c1c89043cf8fc60d141a3839510ba0f3c0138f7090bb21740a8949d11b121761a383cf004e0d143f1909107291f8ea4e88c510151f6e21a83cf02de1f6c49883cf092e4ae23edc83b0fb6135426784c709b220540d583cf012212041a28347060e1f8c480891d10ba3ea23edc4d9098e1354267881508b624ba1e7c7db079e00ac0108027003221b21e7c3cf293a22d40158021004e006446c88af101d236646c845b09321fb246cc499108522d61a392ab06920d2c226818d0d0611fc0a888b522f5231622d890491830fdc2b28582916b00ac0108027003222d424b880e916b527424b88af88b6245a456cf5b0e5242f244cc6db26b91f7e36d87de8e131c2421a48978932126c48c4891805600840138019294a1264436c457101d034603380d090bb0fdc1c9853f12551f8e1a3834910ba4c5c3f1485d9eba511c4954851864640bc397907e906700ac01080270032203a403c69f06651f7e0d290c68f73115c40c470989b2131c26a84cf102a24a4498863321550f3e1a283490796243212ac09321a9070e09c914520fd06fe0c98694801f003c0df81c3053616c41a3834b04e61fec35181ad224e456c44891031141070e41981bf837e094c12a834b0e121ee41e781c304021f7c3828e4c8fbf0d2471f43cf804e0d1400c83490fbe0f3c44c47df82da0f1c05447b98876009c3dc8ed11e52083c8968da68f73080472747098876009c13a81070386082c38490911b4d1c260838709087600841a587051e6e036c6d247098876009c1a490911b351c1601c84f50e11070e01c84f506920d2c76787b91d8106fe1a28806801f0d140df81c3001e1c143ef88079d1613d401c88508fbf09cc066949d0b96228445494ab0ff6525440388a28e0b4bd4007c34b08561f7c0e1843b06760d1426783470692003c76d8edf1dce3bac27985b70f4e3ef411982791fce377c717850d2361003e27a803906961f7c0e1843b06760d14267834706921c1476d8edf1dce3bac07485b70f4e1eb47de823304f23f9c6ef800f1c5d1c161a587df06ae1cd439f8fbd0e091f7e2ce859b1e4d1c160e1843b0676133c1a3834906963f747848f271dfa03a411982791fce37ec72a800f809a020c00741c38386095c0e282590fbe2174128802b00321c1242ec1c5038606fc1a2834b10a220cc2174851868a0d241a58e8b1d4a3a5c3848ea89067070c12b81c504b21f7c21d885d18151f7e1a2834906963ae47678ed51d8210ac3dcced10e1340cc632470582e2042a0dfc253037e10ec11184dd81b635c20dfc1bf09ba08bca4c8179054a1c1445a81e3068e0d246f48de507aa37b2382c29b10fa1ee226ec021099e077c13c8705106608cc9e58708837f1c1421d81bf09ba1f7c8ec8d7089bb214443641bf837e09e413d84dd1bf621b42e9884c8fbf0d2c6fa84f5046644e4938470588761f7c7f64255868a225a0dfc34504aa06fc26e827910661c1444bce2f040a3ba2419c34b1c9a0814792470589e2166c38241bf906609542cd81be8e0b1c1411941bf868a453c0df8fdc906709542cd886d10a220cc278912f24e120ce1a2834706923b6c76f8ddf201e526441948518536) (ReplayFast.packedGroup 6 0x87c0ca82210c1e1dca40dd3ef06312066110801f002e01d23b9c01f002e0fe448388fb00ea1dca40ac6af0b251dce46f86ab037606e43b9929f05220a6448d829b0bbe17cc81189210e5611543d886130a4242a23b9c8df116620443b9872b0da6019c157892110271ac49f545898b1220540a988131e5e368a409c9110c1e241c2b281b911b6204c6d181b30536036c0bc852121b120560a9860f120e0fdc488481383724cf4407c0db1b45200e402845711c51fee05890608b13162411647e987f2428a2c4c15301724f4434285890872203c40187fb0ea6027c3f490448ea723ac355893b119e0c7c420904509121d4a3fdc153100610e440987fb063e054c05c93d10ac2183c0dc8d670aba036c4798925108a33ac1fb852120951fee0a980b9013e06d424980e10ff60f42401c2eb1005204e05c93d10d0a205440988039006124c9e4481588721fa418f48138372376c0f28d2b01b64d8a407c5890872054c05c93d10d0a19f40998491101e19a41e8809f0631203e2c4849102a602e49e8813308721a1433e86690632027c0da80e10ff7007c00b8ca08fe306ec903458982a61fec2c4809f004a135c30783bd0fe11f7e0d994ba8b13054c05c93d10ac2200c2c4880f1026205449990bd0fbe1cba40ac1a502a602e49e885612682149c2b081a52682148453d81530c1e0fdc48f8921215e4a6c2e589249027054c307883710820fdc851480f901e024401284d702a6183c1de84810799203e0a980b927a21584307881326ae1aa40d98d5307ee129c41b9053123d16260a9860f11be23ac41888e707ee12140d385888ff7054c3fd880e9027204c420893302724392409c1530c1e42f4851872f07ee1b6c41b8fb7123d1fee04f88030122009426b860f077a1fec1e38481092e204a3fdc09f1006036c05c93d10d1606ec26481b909a20d642a18ce919d646e4099906b06320b2c3fd93ee901f054c01284d70c1e0ef41e683cb0902125c24c83591006368c9a7820f101d204e40788eb0aba23ca407c80f108224ec8908932901f1aa42ae8845126e202e09c90d490070bac3f987ff10620bdc46147ff85de0c0c41647fb837606e40c6818f21711fb60dd8183030e1fb417447f591e60be446147f383760b84810818f0fdb1a149e847b5837606e433d867d0532065410f476583c64e7235dc2bd2771183e062857b27a1054e43f887b02a61aec43b860f1fde1c5e24090668c1f1fcc38b860f0eca00a400b845b08ae221c44085f128d2445a38bc60f093a1c5a307c7b51106183c249871782a61c5a3dac88b0906222c31988770d3e1aec3da8f3d0e521ea439787250c1e1d94857855d110a1fb43fa8875062221cc9068fd50d0a221c9f5887a8feb222c319860f02a6426c1cf87f189320f323f6c60f0eca19e43f4c1072419183e412888b0c1e21da3edc439063d054e35d8877115a1ee441280910f6a1aec7db8883087221d409b81528f73027c11147b5836621da3c3c1b31aa51d9611181b90d761e1c1028ddb208a036c3b28d2a8f0f1aec82282230d7606e46da80db19f61d960f288488d7721dc177830505fa21d444586bb10e51d4e0488b3c8e2f419c43d47138a7e3f22386c69b0aba1952385c69b223d1b3e6ee81e51a59183e83f872f0db6183a21cc14d0871183e1838489034e183c6308fc310ea220c09a84388d7706ec18990028ce70e9458545e78aea087a2f1c527099d0086010862b0be60b222f0c00f0e023f322eec1a109122bca121c24305d11566351922689b313d498244d5801e172c34191af2261133e0d983f70aca05e219dc457067511ae4df855d1385119628384e908c910ee00786430c8e4fda21cc1bb0c920ba21a4c4890cb10d1e06280bb04450d169ed8fc882f31aa48d0402b83620ff436740218d62451a00cc6ab0055003e35d8021003201ec0bc80db001e0d141a3846b068e05e41a49317068a0d241e5891312120fdc6d144358d5a4d1a1a5c69d095d0bb60bb8f3e8303149c927412b83564d52013c69d060a4034814902c801f009c00794b7122d009e00794b710660bb4013843b068e0d2c226810d2556177c031800f035a04ac2d885d90e2649da015ccd3264d009e013800f296e2432013c00f030200ac0108027003252dc40743278d46205a0c0c439064e10d408982ed10f104ae0d682ed068a0d2c21d842f00c61204095901d2799043e66b8ce4801f003c08788a9127a20840c082ed086a1a940d582fd23a1131e0d88fca821f003c21a8f31021e03343fd81ab254a1cbc3bf82ed201a120c91688a32966209a087c00f086a3cc438684c709b21774176810f103e43cc397877f099e210ca59893509064032267c02b00320544085433b82264772087c69f05da043c19d8ffb24850cee26c84c709aa133c1a3834b0bca179c40a91030ffd043e2d9869f05da0cec1a290f3035645bc39587270e1619cc2f085e30bce1b4c387871d0ab23ee48ee826102fa043c10284bf05b21c1c11b47138e2652f442647138e12207c15c87fa8e130adc16180cc8da3028c82246bb85da10ea34cc4891fdd0f3e15f922c82f30bb47f6843a801f003c1e781788c1f0bec80443cf85da122434e81a7095e1e0c398907f086905e60bc81070fd905e60bc8107108505e60d6800f0d3a0bb41a38349069605e436886d30eca)) (q (ReplayFast.packedGroup 6 0x5cc1b385190952236c40983350e56203448a948112151f860dc8ce903760b4494f801f09a20e241cd470383721c0c679809f11ed1c2e17c870a8bc70afc2f147dd8c7a4cba3ecc1b31f291d4e2f687528faf483409b4243828a090a3eac2c729251f4e35593268893146c22447d18186435a11dc11704751f163558b708f73122c96140c1801e084c0a980c081a7121c06945d78916175a3bec03913951dce9c3941a82bb06ac0ae4753899a4aba186c30d24cd1c8e2b292808e4306847c24703899213442a2801f11ee027c87c8a65070a4f5c6b8880908ae23fa368c2051a09196613782ca893b14fc290813705d6127485e872b0e4e1ec40cd865903661aac09b82eb037606e440689151ba2116c99193e311624a7c485465982a606ec0dc809f21f235c432c8921103a24b481b929f039622ea32cc15309b606ec26484d70372134422d93b710224a7c81b81cb0ff9127629f88db013e23bc40283e188b635c20a0c13702da368a07ac15301ea07e440081bb214e232424e809f20ce231a07ac1530426088c09b80f5062e06f409b82eb02a6224c954889a826f054c1098137028207e41f0882104450f861f0885e828320040a08659013e411409bc141037604dc80188010da2027c38182ef11911c0e40081410da2027c46d46d182a60f8409b81bb200623240fc86d087c3050409b83e110011b466b393888cb306ec09b900311910d2605d86f485db06ec0dc81110226213c94f886480571a9c0154217a17a1bfc10b41c38b960b4a0acc4851f3d05060a08025002e056410286d1037604dc80187dc82b306ec09b900302a607e44168303118505060dd81372006056446187ff028206ec09b90031042214a0acc1c305ee05640a98213044a208442a90bd20b61c9c433819b21862184826885e838705640a987f1037604dc8018153099206e426888310ffe42f482d8c231b6a1c9c41e819b0c7a208c86181e303ce1f4441b8e071c4a33ec907838f1b99056601280170146359c9c490448283005c01280a3037604dc80187ff208904de0a982130446056409b81410fce054c1a4865903f2070c1764659891220b21a4c4891061070e3f38159026e19641a481410fea070a1a4c1590fea4d7c82242ed82b205043fa87e71c4e15743a941c382a642f4393819b0e3a430c82688cb216620da0acc1530fea056410987b9208905660a981c303f21fd48228e2702b23cba0e1c1411192054c0a088c30fce1a7c09b84810fea4114048809f0fae39643f983f91196423446341378282054c109813703860bb46b387b911910bb609b87f5208a05bc76b41c3826e1fd40a981f91c4e054c109822302b31fd40a981f90fce359c06d809f0ee61f4442f413782821fd43f38153004a005c09b8831105a07e40ac8d670146036c3b987d11045056631a869f29060bb4858413782821fd43f381530692230c0fc81372166388c39187210e3a1b6c38187bd02b21c2c3ec88eb0f8a070a1a4c7e702a641fc393819b0e3a42cc1a4820502a61f9c83f87270e3a42cc39786db02821fd43e9877d02b51f4e0a087f50fb91f163fa801728ba35a4822434982821fd40a98e232186232c71381410fce009400b855d1ace233c0518d6928b9070e86188de82831fd43f381bb08720b843ea81410fa60d2445c8829034a121c0e1434983760b840a084390fce0d2432cc48910310d260dd82e102820d2404881530fa61f9c34f8135204218c43fa81b921aa196441181cb0fc1196685881ab0fd50d263e987e70d3e06ec17090210c62050421c87f51ace0d248588659034a1f144118731054a201a1a4c69f217a1ca43d483491033120c41e47d38faa22ac3fa81b90fa6054c0e588548feb1f9c0dd8305061e1fd443188308fcf06ec47987e705de0c0c469886310891f9e40c87e702a621bc40f81cb117e1f5446981f910431f4467d80db2089207e0dc87d29033054c1098bbe902706cc0d688049003054c10982228fe7234c24188cc8fe3084c11247e5834a42c23f0c2051b691f760a981b9208a376c71380db03f234ac0f288528fab06ec0dc902105c21a0c94647d39b6a08146ed47d1837207946da477d905a024c3eb477382a60be40fc8cfa8c1f136c0dd84c909ae06e4268929f0b120b1c9dd4589837606e494f84db0992135c268887d2775061e2ec93f882a7054c0c387730c1e16241fc87d28c1f183c110886107ee21a23b9c18702a61dcc3e9822101724f4442a88690ac219f434281b30efa214c17790a31aa612046b7855d10be036c04f886f20924b523bec4390fe61fc443382eb1046121485147738ee6061c42a47738efa054c0c387728f6b031c11647738b1202c435582ef0ee51df60c381530efa0bac3f988528efb054c0c3858901621aac3b9cf891ae516263078860830f1ed43b981530b12061c0dc8571043e02b435586bb1b461df404887f305d635ca3becda3012235cc1778800830f054c2c487730f6a183c6d18091030e237c86886cb0efa201491e88d70a7e23ba0c3c1b9044215c410f819d030e063c1978a2721b11ed60a9858904421f742b887b48ee7054c2c4857104421dcc3ee87b5902620640dc82210fb21f9415f90230e561ec42b887d10faa148467485930f6a0b423eac6ab037606e49f1845b0fc24a9c94f87d48ee706e40a985890ae2) (ReplayFast.packedGroup 6 0x1e040a888c5119e22f446b88cb119223740d6811308ae128435582b3239e296479a82fd07f248444a98a4727be297411085e50886287a465c781117a128446b811308ae233c24086870cfe1764987866705d623744659211248e1caa46ed31b1479235e8d9898a9197128415e8ab5090a284a3c0c4a10f02232c46a88d7057a234a465c7811196237446fd0e316c6275415d8ae891bb1204343867f1861232e24088de8f03041c3c0815111ba232c06693df15ed237646e84a1037a234a471cc7904be3322470ccab08c232ea46ec4810d0e19fc6188781037a2ae23c0c781094647343518151090212842528ab515622acc4cf88d30bca044c0d688df14e22a5417e8f352422480c221822114d11e060a888e1020e06cc25191cd0d46128425281bd20462c1c5848b05136e1794089878108862372470c4810942235c46f81bd15d1237e343867f2509237656c822112d5235e5af848316c9234e55d84831569231e15f8a1282a3234c0a888c50942231c45e8485034e2eac4fa845725121e0c398921316bd234e25088d311ae2ec43e288d511ba041c46548dd9752044c22b84a1094a23745d18b6507ee0acc79a48dd835a120c18591d116bd235e46b8bde91b712048da48d984b2312246bc4810d0e19fc2518c31229123565ed89f491a7128446288c71316323446784810d0e19fc22b8a3d25664d2a468c4572081233e25088cd919a297c2418a58919b12142448bac919712849768b0c9193128451148c787ee296c2428baa918b12842528b9f090a2952461c01118a522fe2cc859b191246dc62148bd974a323245dc4970b962a1a45cc68b0cfa15dc2b988b78ba218a245acbb9147522ce13894328baf17ac94e45c98286175c1b085c8916336c41018e5e915f17343568f66915b004c7f445d18ba2170426f48aba5e21b047da48a9970e116c4f248a39146280422a89fc9147115c5da48a19702115c4f2489b892e452244bc0ef28d91ae6278864d0d720d4a449c24f0496098c88347cd8c0a0d3c39d87370f361adc3e6489188160e1a447c5f10c51223608991d091171f7433d887090db121c4364889802e217a443c05d23dd221629e853709bd220e353906e9103172c43fc6ad0fb921ee0498d7290f31e0c3988466804314fc0104877818600b243ac303214521ce24b866a90e3102c844848d25912196432911690db04e48188b0124d1219683585cb22c23f02431c6c107e24fd242ec3fd0362409a42cc4f900860f041c58364909b18cc1b7836b0a120f5433b8771203519161e08fa51f5e1914902848f084647e2268c4d109921512424c01710a9211e26885150a26018401648458a7210ec320814e90870b7c18e4531810e4bda297c09701c112d629884b50a5d145e28b93d28b9312640a185d7074a02841e4400f801e1722420c00f280120fe0079452907b003ca02483b801e50d241cc00f2855190600786408beb003c2fa4837801e509a419c00f27d120c60078faa905f003c8664701801e1c022f7c00f0bdd20b600790649057003c9fe4829801e4ada413c00f27ed2096007933e9043003c95d481f801e45b240ec00f1ea9206600791f68453003c1144813801e4452408c00f221520260079006900f003c7e84805801e2b6a3e3c00f0f8d200e0078ffe8fff003c7a347fd801e3f12055c00f01551fd60078f488fd7003c42c47e7801e3d2a016c00f0059137e00784de8fc306f4389d1db0199136e26d84c909ae13449dd4703874a0d220cdc6b10e2505069d588fa81eb08141078d5c802f20040a0801701ea16240a981b90ffa06f499981cb111d05066b88091002e03d40a98213026e06ec112814106320c8421c819b27de1c0c09a87e1117220a43b2c48521c9066e0a98213037606e426887e6802f054c1098223026e005c06d826f03724e84102819b03ca07bc999419b837233e40f18ce6802f066c00f81b9002e1fac087807b0ffe1d94102820f1aca078c6ae47658eca1fd23ffc1b903764a7c0a98213026e09c4168949104491fd60dc849c8fd706e40f29385093b37141018d628337054c1098225093a04dc1758153003e13444098d710c1e200c3fa81cb054a1f8419882d10e561c9c29f871503360e1c8869037241e246a24ec49d0fd609bc09b449d803e06e400b849d01eb054c10980f504451ff63ff87fd056e223a3ffc2ab053e1fda3fac7fd08ae22da07ac15304261fd411280f505a51fd60078153042604dc11284db037613240dc82c905a60c6419085f31eaa0a640cc862e8fe7121c85747f183564e523f5c017003e06e424ecce9093a01d23f3c29125a2063434182e88fc3054c0dc81cb054a4cca381c153037222ac40281cb05564cca1f0c75907fd05061f0809f002e007c0a0909700f50f8607a814101b60f8228cd29f05a10f8640683e1122903d607a8141003e005c03d85190a7e1ac409b85930d0a4a6c13887d68a33005c00f807b0a7e127606d81b9093a07c40f18d610406370a24ec1b9093a080c6d981e71c2512766af81e71b0906fe0c881be828306e4381849d0282027c6794335837606e4a3341418e0612740a086b11f9204dc0a981bb004a135c0dc83b91c02164c9cf868502c605cc174907d11b6232482d890e828306e4381849d19d20a6c09b82eb028206d40dd82d1253e1f847dd920f21f2))) (q (q (ReplayFast.packedGroup 6 0x236e0f181d2919f4644003842e918b0b3c610820518cd1eae289838887470b3c47087ab18ae064c0ce81990316317c1d18c030d1a0a5c33f88c50c5210940038c5d187e10cc47c914d2265231616787ab032606740cc818b1202317a3d5c3a30f562314167868d03320a5c46d9117163a233a46dc4a113d2120c4f748cf89464a42462c2cf0d1a066414b867f0946279c31491170ba6128c250930d0542115c59347ab874630444708c9d059e1a340cc829703c61eac664825d09e645544628c8a8f9b0b3c0ce81990316064c62f87ab885a001c3c0cc8b189213d412991548daf1b5c15b82b113a51b5e4ce82b315250e8e35c90010d1a0b3c88b87cd020a1ae48008cad07451ae627b88ce87470b3c0c9819d0332062c1d18c5f02a2120433f868d094218a488b85d3085a1f3498683d102da096c63c43a3859e129c62d8bd1024e49944ce42cf859e0e8c25184a51642153e7438ca487470b3c0e486d7074649cc221c62105a50e8e16781510946129459083a306b2110c1ca42578d72320412b8c50888712040a883a306b210bc16780f10dae00f47fb810b0813027c84b43a38dae0b3c33f84a30d1a1eac20486251872110c4f38c39059e1eac24086870cfe238c5fa816d0745110e24086870cfe128c25080cd261a2bec57e866708aa12145fa816d1441102616787ab0dae128446d930d0886129425082cf05023cec269851522ee006c1de88f1084610242a7444391e2108c16787ab11b6128c25084430f0223742198483171523c616787ab11b623c43008151090210bc61a91b70b2a24143e6890718a2095c640816d07a1241e279825918860d3c39d879b2396313a482c2cf0f56236c36b84a12619233e24084c5119d23c616787ab090240041f188cf89f230d23d5c1c924e613dc31090008daf1eac139826f0dad232628a85428f5709bc3d5848111921a1c0c984a104e6041c132898f05ca2d3446788f11992322c6248cf50b7123c6251845714c60bc45b548cf820e1204464815106b21f323d5c481119231e413982651902310427985b90f561cf41a788dd18dd1b5e24088cf199d1ade25184a1094a006c00e86918dae0ef21d1c6630f990b3e34882cf074610b4645469191e21a441ef83a30c422402167c3a30d220f7c31088f10946279c1a683a30d220f7c31088f10942129416793f30d6e32ac92083bc859f241427a834f0e6a3d4435a83a30d220f7c3108c11084a23ec0f28273059e074a482c8f10d220f7c47083a30c423274480c4a313cd238625184a528611ade1cf83a3191613d41a787350e821094470912918650206040802c8d230e8c2748b8f03ce0014480834f0e6e1adc295857f0d220674a204901874623c44808601085a2e3c0f384a32522322a480c521085a30e45c784a108ca23a43c8873d226a2fac0b687cd0b9623fe87f8b9491d30f7c23287910e7a44d44748c6e91fb120c50b48f182a20d6424083c711e205441ac84810946128425283d1073a0e4c044805528d523ee5ea8bc117a623e62198f7c91eb128c479c7e1252923c60a8835909020f440a883a304e618841ac84810d0e19fc1e391d722ae302c33448ef890230d42ca8cc909e2322a3e6ccbd090a120c52946b984b2097c620454f8946128465a8cb3198632a2204c40907aa129c6554409894212945c184a711c10e8e3e681510902153c1d18ca7199a23ba1d1c54f0cfe1a1c24086630f9a054427986b911e20d646668ca50846193464d8c9d0b3223cc2da87a70e821d7c47a8c9708c200361d1800d081123d68ea8c2b04122fb2478c151090223bc64146b98a9e1f340a88481069a1ae43268ca511df23c447546b989e60d3c39d879b069a153c3e684810b7210bc0a88481236e31144758c8f11de0f422dcc4f304b24bba2a7c8c511ea23e419f8481085e30d420091b70b2a153c2868c19180e300401c82590d71153e27988fb069e324c62182590b721e9c36f854f184d23ee27987350e761b7c3cd85b904b223942a78c1c91f3231419f84811836335464a850d1f720d3c39a8c350b2a23e247ac8c5067e120461a859511ea3ee43268c1b192a14341a7873511f31b7c2a78c3a91eb12044628c350b2a10bc20084a319aa324c66388e50ca200e412c8c7f1fba09bc8ed48c58cfe1a1c240866302a20d644628423197e331c21988f511b923160a883590cfe1a1c2408663118a332421188dd198210cc47ac483094612845c548c582a20d64250864d11ba108c5cb88e123aa231246ec15106b2128c47a88dd140923d60a8835908ae27ba479c4a308aa2e42475c151090223aa478c3d1186a23be26991d691d733341e348e5894612846279191197d1f361ef8c1503ce231427484810d0e19fc47287cd1902198c8ef47cd87be13a460a88c503ce23940a884810d221a1c33f868d094a198c8ef8c7f0f9a31bc1ac859318e618948e98c788f9b19343e68c7891cb0bac24088e50d0e19fc24082eb0cce054425088eb06b20f04211820d19622e5a475c8eb11db083466a48eb84be4554474c20d192522d645a8a5291cf32048958c4091cb194466748dd88ae2e42278c4f1202d22360d5888c91b302cc2b4821691af311c2198c44919f19343288c7e919707bc03648c98d0e19fc8d648c5987222f65f08bf88f03330412c8c468887236466441518942) (ReplayFast.packedGroup 6 0x109c128806d0e2205c41d1825700161af40ff8c4480170014213825100da1c4421481510576066433f868d07be189461c835503920b3413c829922ea225c7a88beb0efa13fa002c2cf084e095c1288005188e225c61c8bf2800b11a425b86f9059e0014073842700da1c440b8800a81cf01b438883df0f4210a45e6400b8df212dc47c82cf08d2001415d825704a201b438883a30852310c8c38c06800b00e41a887350ebe23e421984270576095c128806d0e2205c41d187170b32101c005836f000a0f7c0738bc5230e23ea073c43300720d4439a875f0b32101c005836f000a0f7c1b580e7080a1cec3b6879b0e7e1b1c47c84f5084e0bac15d825704a2180c0918747230e2ef4284860111e914261b7850b0a1201b42da474786de142c284806d1776116c2dac5b50c661a743c2884d1635180e21984a3131a01a479c83f90c064a6238bc1510576095c6288bdd18361e848c383de8df31ad439a9135084e095c128806d0e2210a4621889718722faa35bd1e9179e1af41ef860508c913fe61c8bfa896f095c62480ef084e01b4388817104a24b045fa820f198d11a623482cf02a2109c12b825100da1c440b8803d021646fc21480e318a2311c621859909e630f2234c2cf02a2109c12b825100da1c442528171007a46fc2148c51188e312462188d7086600e491291c119a20f7c27f81e70c0a11a2213c151084e23b4640442784be095c62080ef04a201b43888c3917d205bc96042cf80da107c38842bb8576319c15d82051841095e11782cf04ad0e8e0088b16869f01b42148710859f08bc036871102e20944343819305d20c6212bc15104ad0aee0a8825d04a730ec1028cd482a301b4215871080db0664251868d059e01b425b83a302a249cc0e4829704a6231415082b705762cbc22b87cc84a70544216806d24e60f7c1678253276a3152129c2cf0d1a0664036815124e6072414b842d07460f7c0f587cd0c16033413a88e882a30e8c0a8848109460d3c2138253085e0d644f3825d1991094e1a7842704a6094461c82cf236e03c4730946d17c5109e1a782cf09021be4635842f04b21ada1a7c2cf00da0f7c87d8481069e1be46358c55186a1654278434f87460b3c03683df21f6033408384e9000a12040cc84a30e2e30d447784cd0b2a48044f3834f2316109c80981de869f01b41ef84e90f221e3c39e879b069e305c64a471787460544250835911fd1c16577848315e91be60a8835900da0b3c0ce81990cfe128c0c581930d1a18b42cec9e718bd12de37c82cf0d1a066403684b724e6072414b83df09d2001461c842d084a001c5f38c5518ba30fc19e834f0e0a167439a8c0d18b11be6167868d033201b425b927303920a5c1ef81e7000a0e8c21680070f02182c37c80cd04a6310c01c84688df312dc25085d9141112de38b84b70902128c250874704ba094c37c8c508e8f01b41ef871703e212dc34682cf0cfe189c27484a122aa325430380cd020e26442428a068e2f12dc03683df09d20b3c62a8c6b069e1cec3cd8717187e09642cd90fb0b6d1c5e240919e8df3464421746b984d2225a35bd1b7187d12de0a8835900da1a34167867f0c4e0f7c87d89ec874701b4167867f0d1a18b2040c48909062892036c2cf02a20664251868d094a0e8c1ac88c5096e020459092250d7a0a5c02386b90d6e109438b806d007244d439a8fbd0e8e2f4c5e286f923d11d1e0f791410f9901b66458ccb179a078c093803100d91c5e35f86c71f7a1cfc89a8ccb1886322437cc27b04a608ca379c10715c91ade04086bd090205441d18359085e1adc47546b98902128c25088ce810312dc462815107460d6416784810332128c34684a1193a320c04080470d7246442178007052e00e489a80530e7e2f3c36391428d7312dc0a883a306b2320c46282cf03321a3414a8716810312dc46280810d72094c62246b98102094425b88c504b631c40ffcc2b112e080c5f64081896e05441d1835919061d1c46286b9059e12040cc84a30d1a12843798c450376464421780071896168c14b82d5226a46ac28a873503de137c37c8fa7179e152c109803d185602040ff46f3896e05441d183591906231416781990d1a08bc14a86f28e8f12dc462815107460d6416781990d1a007407786bd052a320c38bcc4504a61bce8d581e303de302481a8bce8d7b128c25287aa896f12dc0a883a306b249e225bc4b7191e134c8eb81510e2e0e8a25bcbdf0d720e8c240815106b210bc46284b7059e1af40dc851503321a3437982950b46137c0778367072a06e40a883590902014c01e802d075e0f1a379c3a3090205441ac842f118a12dc35e8007206a1bcc6448c4717a6094c0f791aa8de71bcc6218bcd18c6049c02581ef0062457c3b146f3807244d439a873f0ebe1b1c6318bc5024e012c46546bd82a20d6416781990d1a0a5c6078c07000e44d46128c00896f12040a88359085e0d9c16781990d1a072414b8007096e3df435e88f911ae322413d81e303a61bcc39e834f09da32fa35ec48102a20d6421782cf0d1a06640e48297000e322c624827b0d7a0d3c39a8f5111b51af60a883590d7a322a25bc481085e1ad439a84b719160d3c35ec4ed198d12de35a87350e8e1d84167868d0332072414b800706ce1af446b8c43188e0d3c1a884b71e9d1af63a486bd04f6)) (q (ReplayFast.packedGroup 6 0x247632384de8cc319841aa45f78bf617dc26f491b840a342223ec83708f924660218bfe922f084c0a985790aea245641d929a922715541aa4121833e431409049118c32187c1aa490f80460482055c137015623fa486ca4105ee2cda485c7e723e910d634184349213021c0514907a8122c82482c089077202a42658fad03c124062fe811f0a9e20420f0c1c917fa067c3fa81e091ff173447dc6ad0cc923d60ef882f0fea067a478ca6f06162aba0aec6ab02b923be27688ed8b3e1e32475c6830cf2189a470c8eb11c228ea475c3050606294a004c3ff0eae1ad43a080090dbd23a6527830316ad239e90b8303060a28723a2c74507fd2396090819e87c31cdc1ea83e091c717bc1df48e1861e2d6a273c4e7243104f6273813d24292376024850722d1236e417819e91af037406a819e919f13a42778dae91971ab4462c0ab0cc5148e2e985228ec319043b048bf8a9e00b245ed48d0199225e41b847a8ca7194c3288f22910f0974326852490f31f9c226484d812e00b2422c5f508951a3e34786810c5120162f892ac8fd720ec12b46e39e32096473b419188521b8c06f87eb0322101c34086890656036c1c8913d085a198c37c911d145e411237cd13b063511d600e801f003614cc422419189f20e440c887eb100a014c02794408323064437180db0fd6006c89e83cd0df212dc23a87608df31b8c06d859109f20e4440286830a221be427f861b1b4621346b8486590ca36641018e3c90cb08141078d6a909b271c253939d1c2208246c148058b1e4b723b0c555077907de23a83bc83970a940e581f68e9f4cb44b746e3872201f2230c32b08760d52006c4eb0a9a0d0423085990dc612fc3a7876100191ff6106820b1b550eb641b83ad011d1fae01f839100f51f861d684788f9f2bfc1fb8af88f9b12242418a4c8f7705240a2802c8f5b10a41e6407989f20e44a12803f00f11e8626292f28f1f0bbc9a54781891e1faa3bec81301c11d8e90490208e9321e491e46f7836a11a20fbc1f70dee408a03cd41b00f11d1e55589592836521238bc1a708b64f3409c90048e23102c24591188df313e41c885448ddf030410f46bd80b6015c0cf46b780a201c402784048d2b037c0cf468d82be067a343c03d06d919fe0628ff08c5f495c5bd4603833e20bc1b645e98bfa047c7b59475005a204c0a4819e800b00144434517800a145a2f0c00510c916d600285e08b5300142d445a7800a51c22d2c00524f5167600291e48a9f001497e452d800a16920d1c0050345142e00293d483c300140f04509800a40f227fc00527f5131600291ea897b00148fe44b7800a3f32252c0050c5d128e00285a6894300146fe4469800a43c207cc00501f110ce0028804884f00145964407800a4052202c0050f9d100e00287ba87bf00147f243dd800a3f021dfc0050ff90e860028f5e86df00147c6436d800a0f72075c00501d50dae00286ee86ab001434a419f800a067a1a7c1a505e2507c80542bb800a169491442578bde18a2129c03b1eed08d61ea804b0333501c1ff4193800a221c1c2406d89ca16dc8cc852c800b30e445e8005007601b438880db04ae3dda004c4bd09760e84004836c82a3100c2f4843e8247298422d898c81972e841fc8980801713342628542800b0014005834f1799002e0028bd5019601b4388834d02a22f74304841f000a2f745e9859900150016065815103de001403687110246049c8d58193085232520c9c0cb03de00148d5806d0e2213cc88d81ff009610a46654123819607bc002806d0e2246ac2148c8a81972f7c09180cb0325002e5e680390015064e002806d0e22064c2d884f3069e2f3401c835123561cd439d8fbd0f36107c5e985991bb2002c0cc826f04ca2f2c5e282f90469066630084a30fc1064e036871108562f72065c4a30332001409180cb03261c4a0ccc1230196064c03687110852099425181990d1a129416894590531067626285408327064c129819d0b3616640368711083e09946234253832609cc129419d8c020d3c00292bd006213cc15d41938c0200140c9862100620d3c12984f3033a22fc15dc5b70f5a1bb40e381e520e6332a0cec6010c42094c2798031000a0d447ee873b0b3616643cd85bb0c96067415d820d11c90aee63a91b71881067603691c90e21064e33f868d02a21892065c06d0e2219fc34680cb120210ac31240cb8326032c03684a30f82062e5a9845713a5032e048819d0946062c065419386aa0aec0368711033a062c252819306de0f541b58beb17de03841df93fe86df01b43888bf1059e321a1b5c06d0e22128425282cf17ee32121aac4a3094a2282167c3c51ead064e01981231202188430080050946128427a83510e761e6c0c98bfb232616da0c9c03306a21cec3cd873f0d8e13d409189010c42180415d804b059e0d54036871102de064a1aac00509460b9622b8afa83270014343819304de09941728a2f11cd0b3e25289e500da01a41fc8b4a81970384065897908ae251215dc8e10a9d095e00d940a83ff00c40f28f78824701b43888bc9000a128c252842b0852048c62a91ab03ca51646014123833a066433f84a30316064c34686290b39039e1ce89e6801700145e68fdd17b9001623484b7000a109c128806d0e2210a40b883a302a2002c5ee8bcd0d6e13cc64f400b800a) (q (ReplayFast.packedGroup 6 0x4e8455686091aa1143627a80391a7a2d2c67b850d009a34749d0936d155a2a4c13c82b50de12e7e92087f512592d8e06d8d0a91df088426893f30156031c102820d01b649ac5b188ef039214548008fdb0d82420c5fe84f70236483c00880470036015c2c788d7173e386471a8ba31c120a2425b81f714592e8e0f7825d26f92e7e05588ef03922ff411090831fb6046c9f984d1040a036c106926b16c61454360920f0022006c02b88d70b1e011c06392ff03de4c2c5cf8289096e07dc7108a2d83922ff45318a2d24692e7e9858f6491df0814106857f01562bbc06d926b16c6031c5cf80d501ba23bc8b38db71c3246945b5c251008205b41b648ef8a26031c477835316e20f4c39f8db523061b1c023806b03de2dac6d94b9f840a08342bf80ab27e613441108aef01b649ac5b180c7241e035406e8b9f1b6e46940f28aad1526299c55286a5056a43041994b9f840a031c4778b7117fa36e45c783d51b763e9404483bd05a202744128b13260e00b25b8c04916e12e3e1028db92666012c0f792fe96e3079497f4b6395de088426893f3015615fc0638cfd178633ec06a80dd06a61cd439b86b50eb20ffc1e98b630a2a40047ed86c1210613dc08d8cff00361af453183d51a022d9691183bd03ee3dcc95a4b63a7e62d8c289838116ca2dae1c082d305a2098c5824b65a6e2432c9b64b6399ce33fc5eb8d012446341c2538d0495df02ac06d822115de39247728d4704023b2c5b180470092420c6f84b6389ea351c063916303de3a845a5c26f05a52bbe05580db044213449f980c7115608142778e2d15de1b04579cc1f1b792bbe102820d1c3e38b461784ef0156036c45580dd0b22163c06a8221018e483c71c804b22c607bc0f28e0d1b7a3c1428a8fdb21060a242a788d714c64bcc1aa81f7145b0b7c1e38661063d22ae1028d028f5b081467e42f5840a33fa091c0db0157048c29f885b0a7214cc2c8858f04420bd451682f51156048c29f885b0156062429c85330b1e2bba17ac1230a7e14e44558af30f5a0bd2455c1230a7e216c0558189284222ac2f9861b138e2bea579c1230a7e216c0559063031229942999183070213142f888aa85eb02ac08788650096483c091853f10b6062453285390a6616442c7822127ae0bd45168aef8c360f744558761036a022c0704a2d945a2bea17acd7116c2043c06383cb16ee115c17a4a45854e213a455c5390a6616442c789210b6a28bc26dc60f208902ae09180ab0a7e015469340ab824614fc42d85390a6616442c78221241e0644455861b1242136c920876109fe0b24137904501562b6a26dcd710796136c7da8a3793c6115c5bb48ab8322048c29f8539044214cc2c8858f15f628dc455485b802e216a51cc0eb005928de9d68a2d938e13fc2aa8b4a91570f2c9c98aa28f5b1eb47c3460f95de28e451682f914890bd601980690d8e1cfc89a428b8bfa22ac1b78f6a82470a2c3ae8d7120c6062453285910b1e088451b85350a762d8c0919137050b3ed45a641239ae20b4c30783950d820bd426f8af30d0617f414282e922920f4424b849902452bce1b7892d08060d54822855507962bca5b1c221051635c43ae933116bf2d1c94a4b5d872a2d361ac9148968f2bec586c1ef021d28de6b889e7161a4c2c2fe82d30d82099414c4935832244dc03c44db80c614845518add169e072c591428b8eba088484780d701be16442c78d71168e14d429d807100e60e3c1c88fb52292136c1e583d1092e12645a682d30246248411c8683051617dc81083af1269048e18f904515de28dc22a8122969b0cb45a583af0aaa00b43fa823b048640448f3819e96970cb426f85f709464b425a3cd7109a249044f3930b1ec620f602a883c8ebb1ebc1688afa80070f541ff87570eba1d04363800300d12ac61ea88ee94d32a5455891a314d12cf60f78d509677083c6cf4b3788461132599cb2f1d0a082c6c34b2f841a083c6bd4b2d80322a4a593ca6f163b2a4c5528a6705fa4aa258dc99d08ae2a9a58bce850412381a586cd712662279a584d3f5070247d48884b05a53e4fd47da4b01932a266c15a89a895f74e7410782051ac917fe28885fe94730bbc1828a3895e72d1c59982f916c92bbe181830f05ee2cea56dcadb16b60be45984ae38d5e199256dc30505de2d023a5c0830aa21d2a151c9fb139e0a8c4e445958b2a4af256cc55709bd272e19089cb063d2ad6207844c94f7266c22b8a9894c706d40b1809b098a23d2530cf830c9129363238643110924d6841802d126a090a520c359249128be2998461077e0c7a513c6a10c2524761748643123914c60208530944b02d44044a238c92106250bc68b0cfa18a207dc0fb1ed12486195835506de2482504c5570be92816080802c93fb190c174498f8d06263a4e5c26305d120c604a8830931f155c2fb498da49627aa324c64924a525e62a780a8847f025c04f802d063e051411f496f8ad620ec970490f8036243a49ec005071124ee174831e92730ea437a49378d7a076249ac68305ba0a62330c65f0cc124ce2fb835492630c6c1228762925f0c7c0998318925b0a5c14c826305a524ae9488a9329162aba494d29b28e6174416449278d5a13fa1efc3df03bd24961448354924706dc1688287033d08fe11f82e89243190c26f40278906009a48fc3f916b9) (ReplayFast.packedGroup 6 0x73c0e4908317fa1af41ac8530839f0f3c055920f0c8a02ac06d80870afe031c3ca81cf11de1d340f281f68e9b379c6f583e387aa0ffc3a68d1a83ef031c2bf80ab0006021c06d83cf0f2a073c4779377006201ac35f86b507c607dc77d84a708523bfa0fbc1f71efa3c1c22a835915710f8e6f382351bd5073e04380ab0006036c1e7879526ee00c42c8858f018e3bdc9cc8df11c9232e478b806b04020f8c35f8ecb039e1ad429688f91e1d1e563ca8d468e971d2c75d47579a8e34f469b88931a811d1627a9163274207945a586fa8e7306fc01893770e7201ac363873f226a3b7477084a51bc11ce60e081e51bc2379c6f5864787aa23b20dfccf71a7a12946a0404d9dca3bdc9cc8df11a8e13d40269162810f021c0df85ff84421b020dfc08703922ff40dc80030156483c1108fdb2106004400d801d00b6015c2ff858f0b22037446b81bf03720f0448241bf8a7614d4055898f037e2484320815f029d17fe04382210006423c1ca45f585860af452144718372031c4c781bf145a33ec70c8e1b15623872224c095063d0f8e00b835910bd073e29d853509be155c41486470891021e106820500060f8c89b920f015608842bf80c70bea073c238808702a6212400b92a910c111c63228db51c36129470e408781560f8ca0c800304420f8c89b920f040a17d40e7857f018e021c5fe8c2d094a30a2043c0ab0b22163c001853b0a6a11c4055800307c6035406e85350a7616442c78683131e155c26f808702da048602183590151021e00d8023010e04820e7c0c71b7a46940f28359039d17d6106820500060f8c89b8391015615fc06388ab19fe339c67d84a52832340225cc7e7097110e604881531092005c43581f90d4a217c429809f094e10e4411880b10cd157e00180ab0b22163c29d85350abe11c625b892108e1157e341898f0aae17d494a86591b91038e1e18531011214ec29a876101c512e63fa85fe88e320a4224c16d063d009606e801b004a02542a7831f089220a425b43e3841a13bc10283e3044202ac2bf80c708e236dc70c80db24d633f48d281e50092094403586bf0d863d443ad879707fe0f4c0e7809f012e0c64190864b0abe12e42a58e2b20f6488c1de827914c24462238c20507c602ac2bf80c7007244d439f87370e721bb43ac879707fe0f4c3a28b7117fa1d5c04489351b7e129c2388dc0926b08341028b711b6a2d2c5c74757841a08146da84ef0afe36ec2a6855f0c9636fc2538dc102e60c84128937503de46e4999474587c6031c2bf8003226a1cdc3ac83ff07a61ce43cb873f0dda00e41068205015613441e7838f178633ec68284a71a0e05cc3a2808908e30f0c23883b7096e11cc05b4745840a083467d84ef0afe34042a6855f0c960c84128937503c646e49c143cf81560f3c00144d181b6339a252cbd707aa1d1205bc0dd016d0f8601c83e106a50f8e0558341818e036c1a088aa879f036c1ca4341840a13bc5798e2c839f2a5455c82b514d1038e06e84b7016f235c0028448800702ac2bf83e309a208840e780431eae44dc16784f9126a027c1e085452002200c2888003094a1e5404b80c711de2bbc1e780b7005a038c1a08caf1bd6235c0f2814514ce07e4545434180624ddc1a080830d661afc3ab806b07fe07941ea8de695df20b49b68dd31d2a07dc74c48ef8062371471e8e4303ca08d23cacb6319ee34f40fb8d40894b3c6c9cc8e4914ce28440fc8489151612945574003839e13e480080ab059e44dc9078f570782027c49a82210afe031c00143cf904a0b42001c20509de154401887431b7a36e46dd804b0a9a0f54001823516a22e1c52484e108b60f3a3a1c205234a079458e45519a0633fc6838d010a9a0f54524848909c1143616182bd16b107de2a881f689c31e541ff41fb86420c7c131864883ef020c1ea874317ad073e577822109a24fcc055857f018e23bc28681cf039214548008fdb0d82420c5fe84e109ee483c00880470036016c02b858f11ae07ec14484b703ee28b49bd874b8e96080471e8e4311270f543c6c59f22691d2e7138ebf0e963b120fdc0c703f63a3c77981ef04ba3dea0fdc2210d82031c0fd916303de1bc670a82011d0907ee90781c917fa15fc0638a63226a458c39b81ef0eb23a541ff83d516ca3a620e7c50d11de02ac06380d501ba07ec289854509c2073c37891671c663784100930516d63aea378c5130a8a13840638b4b183e1bea0e7c1fb0a26151427080c711de143403193a1155a2a4c0e78de11d1e0ad498241cf8442018c9d08a670a26151427080c7039e432c3788386839f4db45408dd3039e458a378c04722c507ee05580c711de14340188aef04424fcc1f1920f26ee1bc43c68edd1c66378419f81e514ce01ac55281fb03f21afc1ea86b315163d4477080e303a602241de8279112619223c6c4f516961bec0f291628df737141008dda8423371410881e50df6299c9b48aa48de34ddc018806327422ab40358a930d7e1b1c7a8873f0de23b746f08e8f0552074a378c4f50f1914364778aef044213449f980ab0afe031c5b182010a1a072428a908f20021b048418bfd1a6e34ac27b920f1a7a006c02d805701ba067c53191350e6e1d641ff83d516ca3502286c0ab11de2d8c10081231a6e34ac5a580ab16c60804695850d0a26151427b8d5b1a3a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf2c0268d9511263672026c20b07260132041c0c7040a083c04183970332364c6cb8cdd03e6053a0ccccdb041e08149c8810f1aea038e0f987748107083c10280df01ae020c4328b611aea00e428284e703e2079c57d8d5d016f421c02981d9050e132c0cf808d077202ae1de847307a1020e6d1820f040a031c1e5808316c20f846b64083841e08346c48dd1169635f2026cb7515ba2d3c55183db07b2079c10b4025811a20dc1de40038b1e02ac041804d10b2000c11080250a7e02442bf80c701b606641e980e3016e0cb41958bfd22ce2f940f284d9189a2a041188a8a816f031c2bf80ab000614cc29c802504420134360808310b21ac406d853f10b606641e980e3037e1a0c2aa86411f3a027c51780b6837f14fc35884ff096e0f742f893a11636271c75641998a7e216c04488590d8214e429986b101220e043b085f1033206fc25b846104022ff48b38c7d09b205b48e14123840234aa041c04d000614e4299853f015651748c1838125b6020c7ab809f0ea6209c401855701ba1a2423a81928107163c0018221009a517436080250156031c06e8083039214fc29983810be2460c0c984b708ea058c05b40838156000c06e8221009a517429f9183244a1b04012853317b22d8c0df8193040211d40b18d2a809b009400182210a7214cc29f86b10156031c90781230b1e020c044825d10b61d8427f8fdb037e01340e4cbfd2806459a026c0ab0006009402681230b1e14fc041825d0a660224907853910b61d8411086b109fe3f6c0df80c70122066410083dd27422a945338a93016615a410b8aa328060f0c21c41bf9a6e2f641d083dd1ab64e843d18d1c833330dc7198d0b1b8a08441ee84d904b63852041c0ab01ba163c06a8025009a048c00182210a7e1ac42bf80c710b607240218f57013e025c0cc81bf11de1d340f28a6703f22a2c230843b0105066629986b103310726001853f10b602ac06e858f01aa00940268123044214cc358857f018e072410082bb1fb6420c2f984ff0022006c02d874b145a078215dc57f004a013409180c70e71072671e8e331a16390c27a864683333f6c84181e108ea13fa026d20f004a000c11085390a6614fc35880ab018e3bdc65c80db0b1e351c025885b009a022412e87611dca0b3c27f83dd09ea4e645408ea115260a747bd404d804a000c29f80ab0442036c2c781f710b6037406a8cb90a7214cc358804d1eae027c51786830107155c420404d9972031c0268fdb21061af42f984ff0022006c02d8a2c804b000c11080ab018e081401281c910b20cf406d82bb10b2081406d926b0d8215fc063808307a60d046db87ad03ca01240cc43418b3e0d4a19ec221039202ac01288590d820d020e4c02500060884299853f015651741c092db0b1e020c34485570ea6209a041c0dd0a7e14cc1c085f123064894360820d040a031c00284b708ea058c67d87431b69009600182210a7214cc055920f004a020c04481b903923f6c3b08bfd0be612da167c6b11fb6163c27f40838156000c29f802504ba081409180c701060aee5fe8bc316e2459a041c0c70156000c29f920f0246009412e8221011214e429982bb0b1e216c3b083a107ba020c3a18b8e8577088429f825d0112081429c853319fa13442c7885b0ec20f749b881e3029d09761e08f56804b0814091820d000614e4299853f0d6202ac2bf80c701aa08842c780dd04ba00947ed908309fe004400d805b0d7a11d404f816306ca11c470f425d97fa30a461684a5185d020e27782051b6e4dbc71a825d2609009604180ab04420814091920f09de000c29f857f018e009415d87431b6e0b3c6df84a71b810aee06382bb1eae0b3c04f8550857734c467684a51a5d009610280c70049020e1108123241e000c29f857f018e081489a87370eb2020c1ff814f057607946dc83d51b750aee89a87370eb20ffc0e7cd0107aa33fa0a7cb27010f09448d54083840a009645587431b79000e0e785ff0006073c1c79137010e15fc063814f010600920a7c3d306e2038c0a783ff0eb21cdc89a8de11dd2079494a40e39a8e1e3469b4025839e00941cf836701c6054c09b8849002e21841f382eb25be42f2071c0c70006021c0e79137071e009405580e30576053c19e84399dd2129c776433da80637e42538dfe8577351c6a884a71aa9009600181cf071e44dc04380c7004a020e5fe916728062f62012c0c70006021c0e79137071e02ac041814f004a0f1c24082bb04020cf442484391fdd0cf60638087039e44dc0418025016e02ac04e8097067a031c0018087039e0e3c2af80470e89157e05580dd01aa28e2012c0c70156000c04381cf226e020ca2e80b711120104012433d8abe3ba205bc2bb04021beca018eba804b037429a9235127a16442c7853b0a6a48d405b88d7124200943f342bb9c66500c6e2414f9dca4e649ac8df0810702ac0018087039e44dc1c780dd0b22163c06a8d471a6e35046a8833d007244d439a87410c8a027c04b809d16c6080404191291a5610e422f8a39008e00741bc80050d660aec0a78d4d05b603a468746458006073c1c780871aa2351c89b8d37226a129c6aa87350e8235042c7945d0a7614d40558b63040244a4695843908be05cc24f92f30cc2197c5048388879f4de472941f79c92080476541cf815603741108003079e) (ReplayFast.packedGroup 6 0x1af40358a6312f21afc36186c7125e3ef43a0875b0f260b540a682db22c60ffc29584b523e639cc76e83d726a21a8c25d85031dea0f1411b91291dfe03942314039800600dc06d80090002164c2b5920f0afe031c01c80830096013419f84711e3d013621d8d468097031c5b1833f1cb500e6001803701b6002400085930442037406a856d0ad6483c2bf80c7072e216c01c833f2722013434980c71e3e3bc41008ed90096076c9c0811b00361af4531892f029a0f8c8f98f0a8097012c700916280734e4402680c71aae34dc2828757040202247d291f31a56027c04e8039125e33dc0a681e0809b031c5b180e31cb5002600180010b26088401b80dd01aa036c2b686930d0a15fc00482f5277a01340ed938102360044023801b0d7a06e427180c7040a083401881f31c3601ac97f823f14c61b0c714864b240a1e5c64c8e36809b000c01b8009277a036c17a857f018e138c102803104ba36e2004c003006e036c00085930442037406a856d0ad61a4c907857f018e01340ed93810236006c35e808109c6141419f81b90d26031c1e988ab14c624bc0a691f3001102062bf80030442483c00085930ad600dc06d804d0d2603749c086bd003600440ed811b037203542b6868b018e246c1b2820509de00c41f080b314c648d4041892f078a390416d814d0786395c2a683d5046a4b4427081bd04e20202059c1b90d26031c102803107c238c41a08a6307aa24bc720814d23e50136063804d09c614140598083067e031c4558009840a0022059c04d0a0a031c19f87ad016600e601c80b681670814268404d818e0d949b9804d010608142528e4081070f047d2404da6e6246c063820516e238c201bc865000600dc026857f018e096c8c2404d90ca15fc0018037018e080a01bc86500060884000859301064e2c34580370c5a02cc6bb82011b2209bc02640b38d1618b41059045009a09c4312404d8d1618b406b80df0d0a0b24026831b12621d8c141924c809b1a2c83540378006020c8c282210002164c9c5857f006e233c6b181e718d21e2c7a881d304f21d7201bc003044200042c9938b006e082c822868b169602ca01bc083000608840008593271615fc0268f011b32379c76e80370279013604180030afe4e448c28b610a0a013430085290f221cf493a83508107020c432413d8a0e02da041c003044200042c9938b0d1615fc04186010c5a073c09e40838106000c11080010b264e2c2b6856b0d0a1a2c0268d67169600fc57d87af05524b443e5835b09be08f4498404d8afe000c110920f0002164c349804c839f09bc6b340838006088400085930d16483c2bf906b010504f610284ef041e35d46ae85050a52079c3c58f5103a609e416440b783ce139a041c69302664e2c34582d3010602ce01f8afb0f5e432c3e58b4d1ae100069078003044215fc33d86790d021abc358813d01b60b3c00080b31a7a3c04063803109d207cc12e8de703720cf446b80b7072e010c71e823f04023afa05bc0b7154a299c549820111b102ce0008e95055234f47808e9503ea0374063803109d209746f380b3008638f41008ebf047e235c49b828d0fea0ba422440b39a7a3c040fa83971dba0f9c05b8aa514ce2a4c28082010166085a000c0c7000210e41ec833f018e3c7c72d82011db2073c238c3e31e150f6619f804b1e3e3ad472d803103de080403586bf1ea20e6c9b68aa514ce2a4c13c83db07b2074c10b4439818e10e4063833f1cb608048ef8ed888730e5c9c8804b01c63ad40f78f7b155a0ad615a8a928003031c6a38d0b1aae10e41008d2b00024e0c0e7843b87c63502000c4e903e231a43c587930d6a1bb40b692050642350412883d50002071a21ccd570a0a34dc21c8d0b0402477c69544399aae34741f3c03903e2139a19fc4e901c50b3e001813d01b61ac435786810cf2483c110857f059e0bd419f8043018e0814277820d006238ec70d825d03e636e40dc823f11ae0f9c19e8e0a847f031c0b19235064208fc12880471ef50f9e0dc80dd11ae0cac49b433f85ea0e5c10280b703e638ea167c57f0006088490786af027a036c06382cf23be0f9a0e7c043078248d47d288d709ae0d4a004c33f1a02073c2a6800887cf0f4c1f0c20509de08340718e2487a708141068cfa878708142778e411cba395c2a683d50c9a13821b2c2051c8d0d4e0c689cb012a026c15d433d850e0b42167c0c7059d0aa6424801710d64afc154884e865720946e842cf840a13bc19580e31c2607bc167432b840a4e0c68481f1059f0e6c05b40e38062038a15dc7f505a10a16018825c816f2a945338a93016e2aba09ec0030afe031c09e8285230a219412dc25b021d0a1609e80030afe031c4328203821e0814277820f1aea07cc101425d83da237212dc4e924de038a108c2691275080e10280310eea35d20fcc26f033341141059442827b04f401f86b103f206643ae41f98d5e19e40e4904515b643bc47041d993422b0c1608a9683931ac433d885b0eba32b45cf41bf86b237420ccc2851ae1053e0f89294827b15fc0018221241e1a04358804c816f430c37f8336809b031c041804d10ca4e4493a918501c63392026c08301be035c432927527224614282804d16c204f490c81f103ce361c05b8d62827b2d84101813d03e2079c57d80b71b8901360638da3230a)) (q (ReplayFast.packedGroup 6 0xfca35bcab707fa256a359ca5b07ee2952344c2c115a508f611e93a48d03296c2938a5c8cdb1a0c0044661968a2d0c2938a8c8cbf51947da465b960e044c4db44618d621182323c01b0d6d16ae181887a8a5f4b6c48540b5816a14ba2b4c2c10ad109262d582488323069c7c5407980f206420a5c14b0fc119161c794288bff046498845e9800220022e8c48710a116b618286dc8b3f15943ef456d860609522b5c1a70cb515a622c8f528abf11649f3455183da46ea114c1370451153695f88108a570fc436045298a520fe45d0845b13e114a64a3845b1301148e48f89708a1b0b0c4b945059ed2075c2d644638002200423140ab81560f2a280c3cb077a13d624583d0898b3e0426244ef857a26d2273cdd10005138e15f82bd1401138636b8a6e89af4afc41642a3854627e2007c8e3001e1a3a268c0f7033d132629986b1108222da262c9d5054a272225dc48916fd12d611b9020894b1a7c85644758fce113a239c2f1168111c60da848f02e9118e4018ad8889306b44ea443ba7ea144c86583808873121438b43ff8e020f721f3c04122c9092616e824887c702341db43e18a76137a1ecc095013600b21ebc3210dee0c6a1eac1a506710f1631f8ae28787041c1694103836a035c038807311b503f607e810300590e5e9cd81f311290d4e0da809f01c10d462128f6286831cac369833a867f0cfc0f881ef1a510cfe74181f31a210cf63528332865715ac2b6883a861b206c19042f59b92344a167c04d0cae00b41d784de85533aac0f98d16851707bc0f18cf0850b4c0484c880284bb1ac42c7861b08c1096e046802c848b1ac429f82418b2608fe2b6896e847b14344e982bf13d908de1208245059108d63e68a53090a2e5a110caaf0912284210bc13702ea00f441742118bee0022105c18d011e1fd2101c08d027908061778303146107e61608305135507d6a04838883cf0cb43fa802d033e03dc14c41e18ffa36320edca11133a2abc1868a6e839307cc7584189813e06d40c48a6520c603842628a248327092c905414f9596115c4d5413d880e239205bc39b261502ce4128a6480731c2401c82b10572277a01cc0390199017601f9412809b046455a403985860afc4d94003a9122a52000c0390006088402686b10b2615b42b580db00021b042bf805d029e00e42bf80030002088436080db009a1ac42c9856d00ba1a142b5813d026e031c70080b311ce43bc4b78ada816702cc27480b6829f04dc30080e307a6048c0f684b50f163d448ba8279125104f609b800f0cc9017601c8003009a1ac42c9856d0ad63f2402e804b0002064c001804d0d62164c2b68fc900ba00e406e80db009600040a7816303c2000c02686b10b2600e400080db01ba01747e4856d029e058c09e41938392064c0b181e68327064c0ed831a83cf000c000804b0072017402686b11f92164c2b5856d0392078619081db8c4a09c4a3941c98d0a07240b981cf8b963f5a0e4c0430d0a24bc0c99235078a148c7eb41938d0a037446b800505d20e240dd811f1251053e1ce8192827b000c02686b10b2604cc110804b00021b0449785230d62189c27e82c9259a2072091c20d040a389205bc0b30df60a14695408182da0844190405d8d021a4c2c9404d80060134169825105a209e401c80db044200043608081016e017405986fb22ea3d443728c7a816f09bc0414081809a0b4413c822100021b042bf8081016e138c02e80e301cb07b4283866d22e9038e102820d1b690176001804d05a60b4401c804b04420004360938f125a063402e94610b2619e435783531396027c44440b78102000c02682d304a2088400086c1018e46949b940818006013416982d1053600e406d804b0442000436083d305d64e3c496810d00ba51842c986970cf21abc1a98849002e171484e87ee809b000c01c80db04420004360857f018e33a405b804d0f5e432c94a8080809b4e0c0269332816f000c01c822100021b0402580b705521ebc1958296816f000c01c80db04420004360857f018e4e0c9d184e3050a4cca059ce5b04023b62041c1231a1501360268eb481033cac6fc8d51009b13a414240398002000c02686b11f92164c0408003009a180401c822100021b042bf80c71c02461408784b50f221b1404180490939020e018806a810315b42b586b104421b0406f805522e64c64039945f29220204264813725e209c416440818d2617442f48928809b00e402681f905a5013601c800304420004360875d2196461457d814f1ae1012e33d917c8073000c01c868b0cfa1a14349856b0ada15bc0268a651ace020402594730c4a09c4164833512dd012e532868b0095020653280010006142c42d883f0095013601c856f0ada1a4c33e868b0006088400086c101be45cc02a80732632359c02694730c4a09c4164828b099217a2026c75d023e012a01cc0030b2619ec358803914ca359c025c22100021b04496875c808f42a4a3740398006164c0008d6700720e3401f81c88073359c00185930d621abc33c867b04420004360875d1ae224b40c6811f22920f4424c8037863e0c8411c82e880130a5ca4382988003000c110857f241e00042c9856d006e036c06a80dd001200e47808d3d1c7a328c77b86930ac2031c01884e903e6080412e8ebf1bce06e40ed938104f20044023801b00b6) (ReplayFast.packedGroup 6 0x151c45e87591d550bb6176938c845300e4005c13d142e1b84270800b18da08b4358862909fe17b42f8824b1cc208a2005c00b01e73dbc73f400b95ee18ac00084c300161a3c73080dd01aa03cc125824d146e432c7da8863220e3e721dac4f91f0d0cd658b8d7a865f494455b42ed867e0bf498f42cf837a22f2112c81f07d9088e1fe896480f301e4101c32f01f3202c111407981f24eb4920807905a2080c2fe811f1f6a20f4227420380f20b4c137807901f201f406d89e703c101e607c807d0002037c06b93bf24824eb411285f3058e080c2e586ad2262002c3ee8079023e3ed441e945a80f3191420c8079085e126c3434203844a0b1c07c807d01be035c9df9241275a080c1eb818d0865096e9518686844b0b24137820381f201f40eec0db0279040e8cd8b4e81f303e408182250002088c0ee8203181604f2101c001044615c45db803b0182080a112c10328f608940818621045a035c12d8917043d096e116807300e2037c06b825b0eea0b2212dc5d3020507763108619072600fc27d807503ba17042d1873683bb01d40298bb701822004403821e8207040c169802103b908a632d8796840f00ec8ec86ee8407476410f82228207040c111820305a2040c5db88ad100200f47fb82650fea030485c42038206200412281dc83cf03042f341dd845a040e07c829b0002035c06f807100e6040c175820303ba0b4c16481e7045208948748207033e0a1c141821f0bce096c34293b306360c6424a8fd684b7192412183b50d0a506a114c0d701be01c403981030406077416982c905360bac0f385f301b608a412d91310722433a114c2db0451096e06d9097063908a6114824385d2090c12d42418be204cc35684d506a908a652684cc840f20dc1f1420382060bac03980d701b60a6c0ee82d30592079c10185f300e601c406f80d701b644c41c883cb1036180a101c20b07ad079e03181b90376005c42a87ef253e0bb42e287f083bb09bc08141999b42083c78f4103826e01cc03880df01ae036c00080f9044a43a4081882f01d600b4047819905921dd484b84710bce0ed20ccc107020504f66b3819882071f8407c800101b60894874829b00c6040c168813d0cd6107c24b8f6303ba368a09ec10301ae037c075807300e204dc016800101b6037c06b82d1044a04f40f3808e827b02342d3828305c2136a081c1370206135447f410381f2036c06b80df00e201cc0818001044a0b1c101813701d600b4874813d0be24f5c87b818d2785080e2658fe70bcd04f606d80d701be01c403982c7026e03ac016813d03cf052426d4103826e0d641c983cb0a7a14dc167810283bb198498186a30d522eba081c137058e03ac101802c81f303e40f387df0c3e0e3c08190850459040e400861f048208aa07cc1e70fbe187c30c838f00aa036c06b80df00e6200c1648207023e3d8c19a819f01f2040c016876102921d140ee873d0c76210c26d420790060b2406b80db0fbe079c1c78055102208a4405820727a22444081865d050e13ba40dc889041508a621582289023035c40180df0d0d202e000822490071f7c2e981e68fbf0e3c0f3917f0fbe08b23fec94708ae25fa3efc1e7071e133494d87df0592249c8bf80d7044a1f5c3fe8103050e087a3fec7df0fc3037c06b868685b70a0c16d819e8fbf079c1c7917f045a079c1638f43071e4a6c8bf80d728811d860118761033d1e5e4b58ae9136e2c1c81f8a7089df000411283d7023e13ba330d149260604bc8e342078af64c620f3c79705a2017402a8225045a036c06b80df00e6081c3ef83cb043e084c0a9868b0cc2079c08f85a68fbf081c3cb8225045a01cc06f80d701b60b4402e8055050e084c0a980eb005a169c1e4841f09a1081e3cb8225045a035c16982d100aa081c132929f09df198410f420796961e5c112821302a608b403980df01ae036c168838f00aa0a6c10d8287033e040c075802d011a05241a484ef040d198658f9318840f362c3308da1040e391a277c063238e13bc22d9312801308e4a2480088f9b000484282228f970e9c26f47ad87f2228a3cbc05500023fd23cacaab154a0fdc596416b88b61ce41fe89fe814b00ec45680a4815302a4487897882c705ac0b1819e89a34f9436040f381e613423c9c86b0fde0b0442a478d946a24323bac1b9050e180a3b1c997053a266a15ac2b514dd0ade15b8a7e8eb726fc22b8b108ea71d4c3ad476185320524236475d8aa60ed2172c2e513691d6e4db82bd15d11d660668a6f0a4e2bfa1ddc55307750ac615b82b1053e2712313c6ad0c4d1d5e4eb83f713b91bde3158a170ded1d4e15b82b113a9154e2a989128e9b154c2bb89148e9725541fe8a788e8b4f5c1bb883e8e8729cc1fb8a788daf017403c44efa606471c355812e89c3138436b84ef15cd00e601c8b010e860b049694743a8fe2a7a3a0c9270591197632e84cc8e7b13fc1ef473992960fdc4a44737a47e0b2239ac94707fa27da333c6ad0ccd1c5e19689328bbb26745088aaf0bba2a2a37fc5f30a991a2637f89a70d122a7237fd25f1415130e26584c30a8517de36e8a02871317ec2fe85f7074e0e2237dd43f16e51bde1c7941a899b1a0c33c8624833b13340ce45ef8bde16ba376c307166113162628a8289e3166c27846dd87ee228a361c95d15820ff44ae46bf903e))) (q (q (ReplayFast.packedGroup 6 0x53a158c55d08563acc2538ea0839b0ff41fb893f133e26841d381cc854b1a3c50b800b0a6e14fc29e8521001e0a943f78995134e266c35582fd036609344d583bf1176267a152ca17001614fc290800f054a29e45368457099e29d49ee8a72854b003c15286ad0c520aae2f888bb0b8d0a9650b86e1001614fc00787d7035a115c1558a9d24362b5456390230e5e1dfc36d82a50562443c55b8a4115990ac6361904303120d6450c924926ba2b32152c53f05490aae50b86e10a420aa453d8aa1061615749ee8a9707ee23047cb8489153647ec50742a98a7e1f1429082fd099e09340a78ac5054b5144116424da0461cb43cf87290f52157407b903b094e2292114c3591d15003e005800f04520aa46748017051618ac7e794730be6249c07c93d903aa0864116824d03c203742d2839b073a0f64210920509a108a60078f6504520a2e158828b13660a944d8428b857a0aac56f427f83de1b42114c5f3001e002c7b2828b037214dc29f853d0eaa08b47f18229077e0e845268b3d063607bc1e94229942e1b84493828b037203e40ea8219049a078406e85a507b24b0208ac5bd022a0efa0e6c81f069104961fe83f10e71003e0058229001e049431594731f9e33a411680f9043206f40e689b3054a26c449389c3060a0cfc126d20b051a0f5a0e6c2bd05562b7c22b835115d90496007800b0a422f1c09285b1037a07344df89b30d5206cc2e589c308d60c1419b93410e5219d48de41cd857a0aac56f845701f62bb2092c521001e002c3708a17037a04944df89b3054a06cc4d88927138611ac1828337049a4d02092c2bd055604945788adf08ae249c5768af52752229c2ae8aeb0e0a2302007c00b0452003c2d881bd039a26fc4d9827d0b96270a13ed0230e521ea418285ad094e44120e6c00f0b96003c005822108ae06b40078bc7037a002c290853707c603ec226815785da4e8207dc53d0b12432c9988f6901f63d8c282846d0aea29341d04115900e03e2007c1c1001618ac29b853d142e1b840de860102ae192c35689270c52177c2f8827d0ff21fdc4d989b11376003c8118115039909f635686290be2177c3708a17124e192c3008457113a227c5768ae10fd6408c08881cd8a961cac38a827f04fa07940e68d1f0b76166c7ec4157801618ac29f8521037a055c4df89b3138611ac0d9836f2045093615a872c82af002c315853f045a03e405c86e10fae002c315853f0a421a3c50b81bd035a115c1f185ff02ae3474125820f06420f5c66c811d07b1055e07c853703ca055c226824d274208346e3444d9e8649749eb424d81720f5c92e821e82af17fc07c80b9023e055c7b483d7049a0b9c877836b20c50f8e3ad8aed162a408c2ae836f860a1cb481d82b58f3e19d407b84a7216108a69ec853f0be627046744221885a0e72035c0b901f1002e0058481044208a49c6806b019a265435181ad095e1e0c398846714d901ae1108039044208a49c6806b056a097a114c221037a22f4114436d88b625f2172c2fd1fdd0b3e1189078844313841108f64857300044b44221801612041108b1b133a17c40d69117155e23c4035862b0c5214843588a9303a22aaa110c00b090201ac3158521037a26d417285f1035a18a435886ad15ce4ebc57f8b0303a3157481d8675094901ae215800b80d6002c110870913da0ae44da400b801601ac0e88f6513ce4e34674829f884a08c67b18f430896113428e925c83a301ac00584f70a8a144c0e8822980723d920e8c547271a22f4167930b053e0ae459541939a3207946e7406b89c208a4035857f0d62064c68b82a91d56267427481ad03a215440edc21301f1064e8c685f1163606f4172406b8452138430081931a2e0aa4755899d155606b403581d10d5a1e5411681db21f22a8a0e8cfcf28e618b427f85f115022a9c96c86d5221901ae01884650092141c3c587911ea21b140e884c700d5064e1148fcf09c2002c2d88193163629bc55585f128ee2abc549855d224a15ac55491fb1421064e1148fcf001633a40de82e50be251dc2df85ff045a03e49d78219067e0f5c08f819284531384005861d0c2e3d9411480010a6620041678b1b14de20ec2ff836f08da2a2c7b48a810462399c2538e62859f00040de89b512d2019c68c84a71a2908a627b85430a2a0b3c11482eda70608140f28db2859f13dc2a185131eca2c6c2129436845313dc2a18515274103de2ae8586801708a47b2800b01ee08a416782b5a71a3ab49c6820f1b0248ac00085471d363aac2c08aaa845303dc01c4221856a2ab207bc4e11eca13843708fd701ee08a41768969136a2c0c033822085db06f4114cb1b0be208a431440f78dc23f5c270800b000203dc1728b0315fe1574759930d23f60c82110cd1f1a32193468e40f789c206f400086e11fae2c6c5578aab0aba3acc241822123f62aa2079c9ab134e26844cd855d036615949a0400b81e6002c24a80f3001611c2079c0390017002c27080f7045a1ac431485f105ca03ca125cd11041a347207bc6e10d1e285c730822d0d6213fc25185a9049603dc17342298d6208b2005c0010016151c01c83e305da097a005c00b0452027c04e868f01ba03541b643359d020834759422989c21b8433393af0669002e005822908e2125645e80f288e3097c0de938c84bf39fc12f8eae87c7) (ReplayFast.packedGroup 6 0x336056800f252a4e3400380f128de17641288359092e041c9248985019a2692078c00f015a03cc9c6800704a226ac2ae946f06b246ac74740ad801e03cc94a938d000e116c056812701e251bc2ec825106b2125c083924914362b3c24291ab1a6903c61288ad70aba041c50d84891aaa46ac2148d36815b116c00780f3252a4e3400380ad28de17641288359092e041c9248a1b159e033624291ab1d1902b6a1d943d15ae15740564047801e011c9c640ad84a246ac74784f901e1003e0038fd3000e0334056800f163617c436c89c7020e4a847b4822f0bb902b64d38457158e17c436c8ad524b62a7490d92a1114e3da419b8a8f16922b34117872702763db2007c007001e0aac36c400f801e494406680ad133e049c44480fa815b494435b8d47024e267a007c521000e053c00789ab06b215741ca822906ce26843a883f70aca02b40bd858306a612244c2400f829e03340d68457024e001c1ac80f7072a129c0078258829f0334003814f04be26ac82e81071309097e1fe812701ef0d6407b40fb800e09446a3904301f60e2c8d58d36849b122c33940f784a203da066c0071fa6001c29080cd133a06b458d8aab0be21a9c36c8aaf15260906182824c819b1ed412080cd0716256c0038ab70b8e217c2f8943701f61b6487b841b272e234c74e40cd8482001c1ca8ab70b8e17c406686d9065d09061ac8007029e094412089a7045226841fb82208483001c0a78457035a001c1288221094e12b411485d3020e1a3c12c8869158e2864120924915aa2b34187935d153a434c19942598ba61a3c08383f710c22af450a824124922b1455f855d061e42bc54b4229872a003ea2585c5001d08868d58e88829f258c49f81ad08ae257c2f885d3020e0d6436c9249129e259c4b0830f09121574857895681f722e4a0d40cd86e24e5c750400f91720d241ba83a90017042450240078016001c0078039029d002e00780390015013674f81f31a29002e06680fb000e003c00581c5044208a41fc81bd0e2601344dc42299d4208147064221800206f44a041c580024a5449f804d0d4626841fc80b11d4208341078d731335033607d800f019a06f44d44197884608c20bfc35928dd03ee007803901f6001c0a7c0011d5a08341078e7f2456360207dc00f0072116c07d800f037a033207dc00701f6003c00088f30016116c08a404d8002200486f856f06e20fcc0268395017e0d740164115822a259207dc0fb041a3a8208ac3f9158651bc1b8909e81f7000473e8ea1245635fa012c483221e21743bb817f0ede40c2003c00f007203ec08a800b000e42a44db40079eca003ca1e80fb022a001c0058713045a053c3fb8025136d053e23589c3274208c420589bd0906107c7594115801e03ec06680070e12116c7b2402586b2512c24b802703120f1c04b809d074600946c783bc81f706f400340f188460e2c422406f81aa0daa013c359219d001e0078039001e002c07c8007019a265453687490abe1d0c7a28a74800f009c007806f15a6269c54e86a305fa0cf4003872b01f61c3c2d8888d04c22b1c1178f6880df009c0e2822d018e345c00580f1133e01bc11440f1801e009c11680f9022a1a9c005800701f616c41a881ad0d4e456c54c86110a4242a45594007835a071407d85b122b6001c07841158d4e02e454f8f3520460fdc3978ab915861dfc1a990751436205c56740fb84be4ba435c8e0e81e33994212842d1d4a3a2ca069132804f009c00780470015009e00780f10072009a078c0cd08b62652013c00f252a002c01380f11f461444289844b08420e52078c00b001e009ca37849706b219ac21780f128da433a079d46315a5009e80c802715a62b5c185855d1d0a3adc12c8e690d722bea013c45b134e26ac2d9855d1d6d003e007800b044218aa007c00f0016148429e853f0a6e03cc3aa80fb022a212c4ca8a79035a053c30b8027077e158441587432071009e290853d0a7e053c53c899510961d5429b8a7d0aba1c8c5398a6d163e009c1d0864114ed053e53c89950dc2285c5358a6d124e13fc53e855d060a009c3918fef14ee29cc2408b0f14e1045607d80f30eaa002c29b853f0a7a148400781cd0be64afc0a7811504fa269c4cd89ab05fa0b949a5848907fa267c0cb898484fb0acc54e8aa1061615743918ed3152a2a5c11690f90641053e00780fb039a03cc005853f0dc2285c493814e839b0adc3b1414fa8fa0bac3eb8321029e269c4cd934b07fa267c0cbc189127d053e1598a9d1542157479640fb9eca03ce005853f001e053c079899514d6115c0938a7527523ed43a1838b01ef46ac69940f38a6e14fc29e852101e6187407d87ef134e266c17e90bd0e5a1e7c3f585cb0b7e26ac0e680f681f70adc159832d01f629ea079c53f0a421b8450b8197134e266c14e82fd217a265c394892709fe1ea44d580f321d6267ca1689a4832f14fc15b8127056629ec54e93a91f6a2a5c1c583f71a661e8c6a4414f801614fc00782a5029e29e42e58a7d0aba46ac2168e8e829f0a942e582a50b62002c29f800f029e269c4cd827d1355053e152861d0c2e16c400585370a7e14f40078457029e21a454e8ad5158e20ec8928acd0c8242240c681970aa641520a7c2a50b621484007800b029e0ac455084cf158a21bc0d6853d10420aa20a7ca7b04fa)) (q (ReplayFast.packedGroup 6 0x2bea007c033000e09b40078f69015a174c21680e6801f02b4007803319d2001c7a185d3085a10941cc829c80d30f4c0414033815a18ac034800f067e02dc0038277047200cc8ca86090c16098205bc0ad0c561ebc019406980d202b4674800e80d300cc056862b0406001c3d7822d01f2086c10c81d500d2037405b80b5837209a402080eb1ed2241c01640ad800e003c01980ad016a033427b8ff901c64e82066c4f70a8214447fc826b05261eba05ac033001e03349d080b501c7038c0f483d2816b0334056943b033a00cc00387af045a432c134810905260a440c284b9016a4522066c007001e00cc0568b0d2876080c0668277008203bc3d7822d01f2075414680dd117d03367fc84f92876151c0038269008204047f187af01f207547b4802d120e0e52056c0070ba6285c05480ad01f2001c034827701de010450b8033040608b406e80f127e21af44e3815f019903c60ea828d0a9e1bfa066c2ed27e20d6497940ad80d200cc00780070ba6005c3708a17015202060b6810104d21454056804101f208b40408097005a017c0ea8395138d02060b6853125e6020449381de815b13e49028423056e150a054c0f901f608b2034c00f161a00ca032c5d3000d01262ae89fa806700cc0078049067e083407940498066003c674804900ca03cc57d816d04fa0e744f689eb0a4e4e8a024c033006f3f4c0034033806e02a4125800f0de200cc27b8ff9008f07940714033800e041c00380a904ee03bc01b824b015a1bc49b7803309da2ccc020854728760674032800f04060d5c39f86c700920ad41138ae5086e0304044804704be087c86586850ffd012612586f126de00cc5998531014e235c0638069072a01244fc91cd01c6111c11840a9800e003c1018afb02da040401b82ab008209a413a85472876067403293830152033415a82271fd610dc044804708623da47a293f127420bd47dc803306ae1cec3b6845d02d64cf2023ca03024a011a066c007040605b4080826907ce14c405392f30112235c1ca8513019a064c99e841f093e45ac8e340cd872a077c268831f1ed2288a054c0f9045a02e4099821f05da0e5428a8f6901ed00de0328007006e02b42e98203015203c406686f081e309dc0778a1716660104054853702f603c4176830b0472183c742417b81de2ccc02082e50a62059c07c822d05da02e421340ad88520cd42538ea1041a39f2054c8ff0d061b6201bc03715f605b402080a9000e09d4134860100ca003c1288101015a033475b8e6909e23a3a01bcafb02da02a400382750dc2003c27c8429032614542a18359056214c401b40cd93d615744f740a9800e09d450b86e1062e1b6449385f115f6010445d80a880cb003c06680f300ca083419f4065801e033407980071fa633a422d825104ea09a457d817b03820a94102806482f705b4674845b000e0c4c026827d073a129c2568a51167e0d3c94140cd8482003c06684f708560aa2066c00f04820aac003845b019a05ec11481c0856b025c15a422985560404084943b0a8e08a415ac02d072a0de402f83750bee4cf20e0c7990aba2eca0bdc00f04820aac0ce854702f607041ca417b801e09040bd82ab89f210a4154cff90325090600385d3056a0aac154845708b6003c0038109020e0334317830f0be2492411a8241066a08b409b8b2f083e025c23a430f972215745c64241800e003c22d82ab056a0334154862f04d22bec0808109142e1b842908457035a1f1411480f9010203040c6821f2526211c2268240856b0aac154800f000e285c22d8109020e040406682b504ee0c2e17682390c1e081470342ed81f2030491d821e85cb04dc57d80a70a6203e440980dd11ae087c213925c856b0404083810904d202b615a853d142e1b8457d8017015a107c6b482b78aae0ada056c0ad078d0ade2f78884856b1b8457d853101010aae37082a9001e080c00382b7056a09dc29b810708520aac19a8239094e183c73e42b789f2148422b81ad0a86144c25e84230d2e50dc120cb53172209045c642b5800e09a415482b1252606340838036856314dc00780070557041c1ac84290326077c9798afa8553001c36c86ad0b9a1a0c2f885f3150e19940b88109092e02a457d4193a67a129c0c940a98406029c06e80a880cb33e47098e091c2e380c0329150854b108c1ac829d8462279a13ec423240a08c4268839b13cd09860f78d5884bf08c420f8afb04b302241e34229845a025c57d41c18382010409e41c1800e09dc077866b083e001c13b866b11360de47b186390ffd05ee003854728760e5428981c102f63d0c1348f688383080c00380f702f708b40a7c0f9026603ee05c821e81ef1b0402f8b211f660fc41168afb011203740758109005903ce75a81f31a3903c611680d381f202e41a940cd9a3a01940e080cc815b0d64217839507a20224016837906ea02b434884111109033675b82511d1e03347ee873b0b3616643cd8e691d4e16ec134841f1d0a194419a40cd9a3a3adc8c48e8e815b134c1d5841915f635a42174047872a4cf42958b20801f011c0079295271a001c05689a9019a1824069946f0bb209441ac8497020e49244c289a5090a46ac77740d3935218240799295271a26ac07880d328dd03c6a1d943d09ee197c3d740d386b21a9c0839249130a26940d3830f01a5) (q (ReplayFast.packedGroup 6 0xcce3d088c2865f17a42e4430f8132439a13bc5f904ed05fe247817e86171a7c9f640bd817a087a17dc8010002240a17ac801000221a2176d46f09cd0b960dc88f4856f190c25a41f9857e07e215ac491115d06960d285d08563121456742ab8af60aa612782a586ea097a14fc82f02e90a7600991c4852f2e9c960429183260a52145c393073a01547fa427fa6524cac304860b1e4109f62be844a84ef0ddc225426d9496115c4c4423187e21b04118426b8402207c37a426182d20584203425f84020fca127c02d040224e2125c2390cda40820c2c1670309090656b8489143508c61f783ed01864e020f2c8b503ca1bb416a82fb116908a65ab8b9b060e293a110cb9b07ee2e22105c5670f11080605f887683eb3ccc5bd40d1835203420f4c7f50531079e0f98d2283cb11cc5ad41dfa8a229520e6c14308f107261329196825f019c09741c5a1d23d0c01b412589c62d9c1618124838308049b08a3c837f0fe452441578a9e2b9205bc157016d02be4fc89af13aa262c35280af0b55067635887cc832f1ac4000880108c216720c9c1950415061607f815f000a00b20bfc41323f105ee24488fc82d7170c2ea84de82af055c15e850c82af250c15f894c824b138c4eb4059870e50c402c83a70de9045614581cd14d503de9d3943081e74d946c240b5a7ea02d2078c56f0002502457240e792b20fe4552406186f20182041ca1709ee4b72040c41f07a1019687480f880670274426400f883e516a003c083000e3f4c0418033001e001c0328f6501f602046b840658106019450b80330151019603280828103174c0dc86e1142e0202066c16d014d02d6865838123ea146c14b4083801e35c405a800f0eaa001c7b2808301aa0374066804301ce06e407c87af047a086c0eb81d5073624045908349281223d490240e7800e003c05a8f650106033402180d50eaa03e43d78213219608ec0a98dd1012e0f0441284d7005a0fc433d868300c20d6428540cd873a08f205ac033016a13e48898ff9015102d60078d710066151c0078755000e094404180c701aa03741ca80fb016a03346a88df909b23ba2066c2051b7e469468240b59e86017c7f180b4810700cc11640378af6039a019c033001e35c2019c083006e00ca041c0330d62000440080070a6614e4264858f09a6174c37084ff010500ce0078d710066003c078403381e600cc00380f904320004400800f0eaa3d9407d87af264a07541ce8043247224040cf80cd0fe903ce01980f9043215c40008801001e1d542c8853b0a6a3d943d780f701f64c940798043226e48e433f819f051e1fd425b892110520c7c04c92031e2e081472240f38002001c019800f01f64c9407c80f31ec903ee1e7820d040a388207bc00f1eca09fc59e40f38f5e075410c85710eaa02d41ca4033801e00cc078c23d1ec9039e062821e816f24fc4b282c112ad00ce0078f65037e0e7400780071eca163c01980b71ae1038e2408fee816f010c07c87af04761bba023c359014d00ce29a858f001e3d941ca80f90f5e432c7d9821e801f00cc05b9295168e003c02380b70066279c94a8ce9073a000448c80cd80360e6ca308906816f02dc0cb8033008e33a405b817f271902de0198047019a2d1c05b40cd808e00cc00780cd032e00040038ce9015a4e32066c0cd0406003c0008801000e0104071933103aa24040b381b681c70334118841f008e00cc0078001000e3d0c1cc938d0816041c3d7938303920db44f4848513110336023803319d202de1ce938c808f00cc0668b5f016e13dc007800110021644101858f034600cc06689e70a6a137c02380e316ba2c843609409018a0fc42a9828f0809038e7a193f1072a006c48c4047816e13dc007800110021644101858f034600cc06689e70a6a137c94a80072742011c3d780e304d60a440ca85e701f1011e01980cd252a4e8405b8007008e4e0a066c0cd016e00cc0038afb027a22cc3d740cd816e0a7c07c800f0002163c003821f010a1bca023c275008d02de05b8033001e0004003820301ce03344f387af2616432c02f80f0819b003c01980b701ce03340008007015a0e541bc820300021ebc078c801020e04240db8900819b14d42c78001000e02b4066839481cf02dc07380330479039e007858f0b22080c05b803300022004003853b0a6a039c26f84a304ee041c29d8001100214d426f80f11052190c18f40f18b1e164400088010e2e1eba073c0b70066039c2aa90931ba1039e0078203016e00cc25b80e70bfa1eba073cb0d252902de57d800f0b1e080c0198001000e02dc9c689e727060db407390cb1f6a047c21d943928121012073c945020e10dc57293f128124cf41fc89e4816f03c457d800f0b1e164410180330002200400382510a7614d426f84a30a5a09dc0838feb014e02241ac839509a2039c05b40f180664fcc00780070002163c57d80ad072a132c0668379100209440808107021200b4053825f01cf055c110811508b60712066c107086e07d457240b7820e3fac21b81f4815b0d6408380a68067001c2e980328107000404182770202041c084824f12120b9a041c001020e3fac05383af08c500ce007862b0a7e1ac450b86e109fe271c00385d3001e285c37080070002200431584c90d1e1ac427f8101020e042401981e701f100ce00083df086e) (ReplayFast.packedGroup 6 0x20bc5678a1b0c6e0bc4836872b0e4e1d9c38e82d7045e3da414a8ac90bbe17ec0898785210e159456190e906ce4a54220406d8582036c0dd80010d1201b42ae8ad7004e2ae2036c1bb00e601c40a787af01be035c150819f023e0a3414782430fea000434482c101b6023c01c829b05de0a440368ad7042e05dc18b8148842f4a547f7417780021a2406d80df0902085c0a4c2b1086a0ecc561406d80021a2435481ab05de3cf439487a90e561d9c39382c10f5e037c06b82a1033e047c16a803904a2020c32586350e1a0c8c03686f91db1023e047814915222a2416089988293090c01c80010d121ebc150829b04721eec0cf928f051e192414882e905c20e7c31882eb0622052411d8a9f15422a6c0bb8a0e84770b0499b8ad7159e286c2ae840e8293266c4d589a5130a157424387e4811f090c1508293147200e43d7823900021a240a4928f011e0b84324839f05d60c4411d82f9057e4cdc5068991140e15743f942f993be27844c389db02ef1a840bb423b857a0b0c2fa8b7316da1a6c0bbc55d090e1f0a0a7c1bb048600e43d7829b00e201cc11d802d05e605dc0a7829385260af41618b388527274415f89cc829f05dc14d81bb0f5e053c86580010d120c9414986a10a4e0b0c15f948f13b218d42f282f90f0a1e742ae858485f30afc16185650ace049401b89ac852705dc0a781bb0df606ec6e88177052606ec07c82f900021a242ae807305361ebc01c823b04860aac09284358aca0fdc3c34293800206ec34480f90aba05dc14d87af219600e411d824300e6277c5b48293055604942b283a111a10a4e0dd8dd082ef06ec3d7803900e60a6c11d8071048600b4179814f02ee2b5c1498a9085e710d407c429393522a7c0d5829b0f5e432c00086890d3600e4128863505e63cf439587270e521d9c3d4855d0e1a0c8c0368293268101b634d806d0ac6140c8914323959226a408985990b2e4a5421f417780e60a6c0dd87af007208ec0388243005a053c0bb8aa105361ebc8658a990bca00e4000868901f21574191843515120be40fc4435817a08e43458685258d0c8e00082938ac202a20fcc6350d42448c3ce87bd0b0a181c32a4177800206ec34486a105361ebc01c814f21960b044d589a30bca07e405483230d161584149822f0472266431a91230cee1c9c38f830b02ee0b5a121c0170f25053e0dd814f007106ee14d80710106080c0dd846d022a04cc21a814e837706ec14d8083000251cc05441bb8536020c235829b010606ec7e98242884f00043ab424381b611c20ddc073037601c406f80d70536169401680f903ae036c9b380830292109c0478243123a173c475443585361ab4236873d086a0452238c31b027911b62f9947683770a6c0dc81bb002e1fbc42a887d148911ae7e9811488cb03bc0dd877d02d246fa231c2792889117614d8006889b144c1c58542889738141028e7a852f01bc14b44498be6189a223c0d70d2900ee01d923924420364284444585a64a3c16843e38c7e49b20bac4f9119104fe0ba813f07c510ee475866287270d642b7837107260fb432b853b0a6a1f2a123cf832232091a02cc0011002164427c838b0a2614b426f8553088a0e1c02c915287ff0004400861b07fe118418d40818002020220fc2bd06710ebe21d8776863f466c5ab425b8d4e4a5a0f7c1ef0739020e041838f244a19141be8d268253043409441dd81b62bea041c08301b601e457d40838106374404181dd063e137414d85c7142e506c407800104b50c7e7da84c483bb020c6e880830ba60772150c32d0f5d096e8e382bd260507763a98a95133e0acc53840838406077407c821302a600f403c80df01ae03ac12d80830dae036c000827504d20f440b88497083e122c18f83cb054247c417486830dc2112c57d86891b461b746b842a18002130c1d780710059096e36b80df01ae036c101825a81071b5c06b80db000243a41f991ff211e143c2b9808300e601c403c844709ee444c2e9868b09ae112401680170fde213c42582a107a2383c92285c4889300a441d444781ae0fcc03980df00e21a4c00086f7287628e221dc76f2175020e03c80d707e600040418546884b06cc22444218fb604da20cc6e90f3616dc89585991ce9104e9ed93dd0aee20842b9853d107d104603e8006881f121c8584405a67629421f3c98317010f3e1e7878c87c704dc40443df86064c0a1ebcdd5260a34821e9c5f122610f3e1fb83cf14660bbc51f43cf85ee0c0c59a43bf8a2e0e1a158c2b114350ef657d81f106c90ede0dc805f00590eae1028e4a87432d9c1fb8b6e8733086c49241e783ce3b22184c5cb10e50bf617e830914750dde00083768703135447d4379a0f2087c01b930886ef3eec90f436f8406067a0edc1db02a5058e101816286db080c4bc436b864e3f82035c06b01c10d969d8918486af0d9478f42a9a62a290a040c08100420b4a084c829259503c61028d788103041c13783570a7e0b441968079072a0994080810906d606dc078811f1ec6055c04040f18a762004154843701e21eaa154c3d1083e20641548b210dde03e21b5c0a702790d5e03c839c85130cb43ae83b7051202f21a9d0ed10710d46011840f08e90d3e18290b0867f0fe4539410b82c2042a19ec011003a0a920f7c7ab0729013602681ef03e2351219ac3730d7d))))) (q (q (q (ReplayFast.packedGroup 6 0x1821c2c56f0ce507c600c8a9e83c74f3c0f181f11bdd080e4a98a5507f6296a0fec20303f90e0e10191e084c3080c1304059840601621bcc20307fd01be101806e86d3080c1df42db84060b6a1aac203073105661018158832f080c0cb435184060eea0abc20302ad0cfe10189228667080c35e432d84060cca172c20305c90ca610188d6800b080c0024325840616d2191c2030b39068e10181a2861f080c25b42fd8406128217cc20308650bc6101840685df080c1ee40eb840603aa170c20306a90b661fe934a85af04e43b242c384061abc31e84bc857f422420592b08573080c00088011ee6100c0b542ab8126293a154c0bf1011042e101810a854b487c00093fe8343068494342a38406163c0cb422f845e513a150c2a3136d0a7e2bd8575110a487a14bc5f12111044e08986ab08ae473a01dc20300750a5683c85ff076d0a4e1e0940e852313e4226428f85fa2b9c1818a20851b15bc07b9496848b1c0c1d2918084170ca41054243a3c6074a11dc001000e14fc03e42338d520f52029c053196e01b47fa421f8d62421210bc001134d01d6036807484130fdc91e41fd812a057c3fa88d68117022c10083b883f306ac20f41d78bd20e4a00ac01506a1054600f81508377080c323419f80da42a20ccc06d2895064e02b944c831b020c03e40a38082028c0b382030d190616101829682ef0cb43ba402587fa00920acc0410309055e0da883082a30044152414f8406055a07bc51301ed04c624782fb214a41a41d2832f17361a140e68147029e1a743818401081604c44bd8b8d07ea06c41b3843d13d5053e247812912ee41a41d28685028e3d04098c105040104a60c480d7007e3d04342906881e72be43e783f9057102d65bf848316f100fe03c803e81574b3c166403f829e02d401f806d0106036c10180ab2482000490f83d1023a17c43159245070a132c28040ab81b602d401f814f000201b490f84470be2020c036924101e6114c2068385099602aa079c3d1083a18aa05ac14f00da03cc05a8fb481e701b4041806301b6000488492e7269e1ebc35181ab06721cac3698129022204c4925938d0a4e03ca094ca811652178c592403f80da053c01f8151029e04a402e8450825301b40a785f9243a00042f891090d164b9c063812905861d1a0a8c11d00f504a6000806d029e17e490e92e7269e06ac2f891090d46018c19c872b0da604a459b414f80da00049a7800100da053c97382bd26a5053e036800125ce4d3c0d583e70226018c81590228293173c29e862a82770eac791410d8fce4952085c3dd000d03b683c803707060de2071c22d01f215c410f40df858e17cc400832d01be29bc26a85e081bf0b1c53e82c712aa265453688010536037c2418a7714de229c1228a7514f2115c3ec40df92aa212c8cd87c108ae1d2c19f8a6f14ea0e4c538408f81da042a046c26908c901ce101852c80e3001c036c07901b62bec036810d05860234039807101ae037c06d81bb029e023c01c80010d121ebc150829b01c617d409d81491ec617f408f84010a9a1efc5b68637198904ee0dd806d021a0b0c09d808d00020e820a4c1bb011a01b408682c316d204340dd806d01c617d40d080db0586000409d8125011a1a2422b934d1ba215740138b7281c706ec071413b80da0434161808d00e601c406b80df01b606ec0a7808f26ce090c15083f328a208c428f8b69027620bc17290771ba104ee1cf82c300021a242fa81a10d4e115c6e88f4105522db41d784ae821b023403680db03760004344808313be149c07c810d1e8a276422a8e511b520824795410d800206ec041806d0d1202344ef80db084e149c0cc408d837601b415f82bd011a2644071c0db212e3742046c06d057e06ec15e807300e2035c06f829b05421ebc00086890072090c06d814f011e1aa4192906d0e5e1c9c392808d005a1fd42a68b130bbe17ec50390870c6e1e142b28a0101c60fc2046c00103761a24039807101ae037c06d814f011e41b439787250e4e0bc403682bf057a090c354808d140e0eb46e8408d8e3a0c943d786371f1e08bc046819301c70e7c0ac408d8f5e0a8414d819f052a02342ef82310f0a1594092406d80e601c406b80df01b606ec0a7808f048600e400086890f5e0a8414d806d1336038c4d185fd1ed2047c2a6822f033e1efc09a882f134a261431b82f120da432416b40e3800206ec344806d1352266c039807101ae037c06d814f011e090c3d782a10862179407c81d701c600b43fa82e5162626144d2906d0e5e1dfc94a832681c7266c17789a9021a261407189ab0aba07e42b289a1061e3742071c039062e4a54071829e821b008c4cd906d0e4e04344d082ab1ba104364d486a1064a15943c28dd10c6e0eb44d2406d837601b4039807101ae037c06d814f011e00e408682f7020e283a086c1ad029e00040dd868900da2a7c350885700e601c406b80df01b6023c1928243007209443d78279029204343fa811f03262a641cf84590bca37441d683a915362a5c09d86370aca3fcc33b87890e3e1dc43b482d905ae11bc945815103fa08cc1b483db0e0e15242ad84be829301b40dd824300e201cc06f80d70542067c4178a0f106e2a6c21c8a9e80db01cc03880d701be036c0dd814f011e0c9412180010d121ebc14d82c10d5201b409a818d106e) (ReplayFast.packedGroup 6 0x429c00083bb078900964f183ab13aa1aac0128001128e408c397877f035e4b5c4f8856f102a2754811872f0efe00044a386ab035e4b5c4f8919b0e561ec44f1808b0b62066c4fc826721fa27ca045c80d004a278c4ea81af23361204811872f0efe00044a386ab25ae27c487a88d5011602047b2408b82863e6c86f835d06b64b2c23e835302fe0ec40458334835f2754811872f0efe278c35580250002251c0d781cb229208fc13384b1068a14a2133c80d09022354453840b04ee446413382a106b6176c217423f839600944ea880d047e1f042408285004a205211fc6af00023f2429441cb901a278c11f86b10b2600961a089d50d56267c0008947101a27e46e886c90e561cbc3d8877f13c614d429d802513e20fe496b87c12292120413386af0395099e46a82e521e9072e29d85350a4220a446282b90b62177c306402593aa267c000894713f21b2439587b11ba2148440685350a760d3c01293c72336099c2d88481118900964fc899f0a4227548a480251e8a0b444e489af000e018c0e5434f93f21abc13393db2291099e4ea880d07b6466c2f2848121ea23544f9814304cd0d0629f89e285bb0a1440a41f783ee083486e407b8a6a0f8203bc38b075900be0178cdb085200c401a8ce119be129c671402f80ee01b4017807b0ade15ec113407b80da200419e807480ef00bc03b8083017601ec00f805505b901ee017807a80ef0d04061807686834dfc400818d05b90c8ea0d803e85e300040448fea81b307d4a4b93fe8037006c00880d901b648e417842e58c8247ea170d38d01f50b761f7874d07e50af601f8976844b0e9c112407580ea01ea157c03725f10a4e0c680068413014c003416182c205a41b7420393aa27dc4a387b313e105d6831847a82430b8416e83228183117c7ce40ad8e820b4a054c10702ea04841ac8043015a03741b6800107220e2c27c80071e0a03e405481532226195c337890e815b02b40ba404782ea011c10181750722010c07c80c102c608b429a8007246e038a101c175004624620fcc0430525077e2e3800283533b2c3268ec682eb1b5c003810702ea13e497d8437010a038c80082c727e105d600081751b5a02a20c3cf511f7a31dc83d40f581ea12720a4c51f00be0b9209fcf1b0c9e3c72095c7ad1b4500e614d80390b960454000812a822b0a6c116813f022a020c0034115862e00e42e5829b0892045209fd36b007104ae24d86ad0cc610ec4008701045900e624d8187007103460da80ff026e0f6409f40b18d5a172c26a8662804b47349d48b7c8033006405880d10002254c4c581a9004a295c22c8a1300ce4204369872b192228f2068c02514ae006406884591315034600c860114261a0452d80b1004a295c2f28a270f6e1cc451e80b10256262a058ca3d118e0062012ca47003200944a98a3d13160b0422d84670e921f6439583f914b61ec452a80b11452156429080d081630dc47f88195016103460128953147a00644c5874907f229541b884670e561b4c1578063073502c62fe8fbe804b000401280b10cfa514435940b19426009400086b328a21a1400c898b08b606b452d86a101624f342408a3d041246a451540b1931600643c1873108ce28f2012c0190002296c350898b247a1e0c39881f9142500660588a5b0d4e262c50980190f4a1cc40fc4019804a297405881490032262c22b8a57148e080c41a80d10be20a6c52d86a70b16148483583930f8228f2012c0250032262c523845714ae02c452d85610aca077a101c53d0b9e0d6c27e40d188261aca012ca130162254c4c581490536019c0128203147900964c580670162296c1fe8a5d0032115c52b85f1148e06b441a93a9258a28a4200840b01a2296450f80250af60e6452f40199316284c15e895302920a6c0588a3d148e01b400c86b314ba20d41a0861f0c420e6c1ba8373072e3e9c7a18231107615541aa43418162052414d8a3d00321acc523919b057a254c52e88350682295c2f893a927ba4f6c31282c9026614f41c943418162052414d8a3d14b60d0409542bd82920a6c0588a5b0fb228f20a4c0b114b6262c15e8a29147a0a9c095872f0efe0524737834e829328f44c580b114b60af451482a702561cbc3bf8a47035a1a9c52e883508ae295c2f88149222e0e4c25886b310424f721c9c481119a0afc20582770c810af60588a5b057a0ff41a7ca4700e2254a15eca3d069e262c00c82bd14250d3e4c581ad0162296c52e845714ae291c7da8f63114e4ea4a3c83670802296452a86b314be23343198565221e0f94a2a8776816302c452a8a5d0336291a058c00112a602c41fc8a3d0d56284c35d898a8407254c52d86a914aa080c3fd42638aba0d3a104c1ab05824d54397877f08b6082425788cd0abe291c52a8a5706e2102ca1141f983f228f2051cb2100be0e4a028c2630a31013e9108051204a013c05143e39e2e3c4c6a18f0d1e3200c444343dda55a113c0ca941c87b71a8c30942678c8211ec20a88388387099c0e143d58722001a1dfc6d7000d06fe0df89508777126c11686af07c6312a1dcc153044d0ede06a81568427036c00341538426054c403405180a240921d7c6790d5e482a1d6c513100a50c21d5c29b1ba213142f993d885df301410d82ee87434b2c7b943998d5a13541704393805a105c44b406183aa)) (q (ReplayFast.packedGroup 6 0x964008977074a25b400f84c106be0f24012868520d211dc21b8890804b0e947a093c1031e50ba00fc3a5028e1ee41358361078d00460128005090200e41d28b0f0f721c0c122896d028e1a1420583690022007c135835f078d00e600082210912041c4c940258c7a120400285d91ee600e4099870325ce4d3c01282c120461cac36992cf0cf60afc19d83e6807318f44008977161e1ee41269057103d00960998703056a4422002c0250072022c31e89e3169e001415982a724c62bdc0498b22800b009401c84a7000a278c0008a47169e2dec119872b0da60cec0d08b77114e2c8a057c40b02e9024e09989268117001425d8a46800b0a9401c80052836120401281430d0a05fc05d80930766000447b83830116046c8fc840123f6129c5918b770bae1dac39880af16fe0cdc5a740af822a408c5a7400589020a9401280390176024c25484a711ee0012049c6f50d0a41f2002c00116f606d40a1800506ce0a941c183b307620fa4049808b20f22ddc0bf81170c622c8c3e490510bd62b743b4820a81170f640454093870602ec08c8157011706d417c942080730094152848103ea00e431e856f16163dcc1d8880102d60b0c16e4039854a07d44008025095212ac253848116fe122400c808b16ee00e414d8b4f06721cac369829b005616848404039854a20040fa808b0ade03fc082820104be5074049837f0071024e89f80068117050c3e8840b08f200e61d98808804b02d425484a716f2121400c808b03ea00e45518b4f12ea04bc012408b854a02ec0da8001022a3d9403c80e102da03ea030c06101162a7c0a48ab900c2022c1208ad7143603240a68ace811702bc045825b15a6018450d81a7012612041588ab90e2241c456183f7252a12cc05c87828127022c56980611436033c1118092819f022c12d8ad300c2286c0d380b90f06220c25783f7271a4a540248ac281731cc49098a9e815f2ae40308a1b15220bdc0458ad3034e125c54f90bd015e1cbc4b28725155a01b41ac80b9212a2b0c1fb856508ba05e205cc06114362b3c15882d7217602441cf83c8815f022c56980611436069c7ae90bd09020ac455c80c715a6033c11590751585022e0458ab8812721d454f408b800225940308a1b0126022c56782d7153d022e000896500c2286c049808b15864344365872d0d5e18f4248866905d642f454f408b800225940308a1b01262a7c07c82d720ea2b3a030c86b00c22b4c000896501160fe455c8aad1586437c2b780af15ae205407c8109061e14ec0b940af80c22b4c000896501160fe45618aad15722a7c0d9830b0e5e075c197877f252a2b3c241834a81170184569800112ca0f0c54f81b301162b5c18583050e5e428c3668ab909062b3c003832f02a901862bf822d153e02bc0308ad7060a4d2c9c68409157101860578a9f0116045407c807905a60b440f887c101720c5c9c692950902034408f806082f32a7c0f88179271a14840cf40af80022b4c1fb8aad15862ae403690f881172a7c0be822d015e1e3c9a58a9105d6022a057c0f902fa259454f800700c61aac01c938d252a1fec057417d800204540f88071271905560318f93158504b63bd87790da63d6c096817d02a905ce0e2867f07120fc2064c00112ca1f8c18390a31fde0fe40648aad158606940eb8ac8829b00044b2814d15ae0c1c8518fef07f22ab4561856f074a0fb41b89294829b00044b284910c7a436c1c282eb0fd22b0a0a4cad315ae2a7c50d8307048241644b28fef21460bb49c6929507ee066456140af9e8a2b0a024c0bb00da0dc4338858d072a4814532402b804a27dc05789fb13aa1094015801921ea416483f8307128e1ca43d489e300da1c2c13190eb000e273c31889f5029a07ec173402b815e203401581af036a012446a81050f020522024c1af036a012401589d5004a27dc2cf89f101760522024c02513ee02bc024414981c201b44f1402b804a27dc05789fb0aba10944ea802513ee00ac4f891c70aca06046a9402b812210944ea80af13f600944fb880d029226bc0158947036a026c04a80bb060a1bf418589cf0e5211a43d487f521d627d48838649062205cc1234149818a15ec01b81af036a026c04a8149283506be012822c830302bc18289fa815f02bc4f140fd8be221c2057c1cb035e00944fb89d501fa251c39a8215015e0064181809305b2080c7a2914881fb072c0d7802513ee275435480fd0032484c397877f0302452411791c728ae222c4fa4181839627e407e801913aa00944fb92130e5e1dfc1818425035e0c9c7f7934b13ea12048e3823711be060411789f28303275401289f701fa006418181cb13f217940c0899e846f18f4406813316160cf41d9800a845f01b4a288f4506e21a2c8b0857304fa106c1ca421593aa009401c894713ee072c4fc86a11f221f6439391490e3a417c4fa92e305d60c5c18a89b7139e3ff47c7822f139106be2ec81ae81fb27540e589f9101a06bc0998215036a01b47dd833d012a03f210ac02513ee27c42f1899e8397172c0e589cf101a0e0418981ae839f08dc4fe41cb901a072c24d84d50e660c5c0d741cb8b9620341c081cb05aa0c620e5c87f13ea18dc40684d5039e12041c082eb00321ab401289f713aa08547e390a3135e251c8e3813321d200dc27f8f42835f26dc0de899e8117) (ReplayFast.packedGroup 6 0x18c2e985cf0b7e1afc01f83d1001a06f457b405d81b6021c041805d28e60c8c6d1408783ba01b411e400d901e351c043834d001a083469140878292021c066814d03ed01be037816f03ed03364558d4680df084c6d1404f800a027c008806e807b00f406d8147009d03060918ed8817302e407c40a5879a106c1e5408f854a006e0fb816f03ee006c003408d80023fac12c80cc8037006c6d1407d84e6055a03dc00110020b7203bc0710102001a02dc53f043d015e0038055800201f2029c055009b00f403a402f80a6124c0a1802f217e47ec20586830296041429790f6805f014c27a834d009a00040178141025101364f390ed216a200411688270099014e24983a5039a108c1e4403b8076001a00ec01d0bfe0e1a026c57f282e45fc17d832a808b00147f7403588be05ec2428a1c80630c4c056402f801a05240268031085a10a401a802f035100d62148031085a00bc7664031885210b43358aae805f194c09f400d829201340068031085a00bc01a83bf025d00d63008034805f00bc216826f03921b8c537403182de0524026800d0062014c1c6804480a70524026800d005e3d94216842908460f8a018c391000e00c402d805702c209bc1d14031805e0e446a1803107aa057c8c3842327e23c6473b84631e190116029839a806b00d413f402f885a011401783bf04fd01160178601169500d627c9000805f08242118053008a00bc030803501fe01dc1cd85151e0a1f1c0b04077a86e2c6a01ac045041209bc211802f03720a7443c8b1b06b2171a017c209005e0184022826f00f60a7428f842d03720a541ad808e805f147c02f8045041209bc0dc81691f4e20cc0bb8f42801b01340a4800d006a01dc302842d02de00bc0974077885a04ea01ac02f06ad00360a4800d085a3c62006c149009a01dc04684230b6200bc78a8ded1cee3c5c37184e50a0e10a478683430b363c4c326800d0b72149478187a7006a1d7c36f8d9f2142152c1e080c0811b09bc0778f1728da2cea03bc149009a16c4052802f811a0944137827504d202a436b802f1bda3d946a18f191cee00c413d915d01d2108c786402f8dae034406f91370c02108c03b802f09e610640e340df81be34546778d0d1a72337c13d803503a61b9c8a540df81be00c427981c70dd61b140908dcb22b2378a090c4f3038e1ba438d879b0dd61b14090812722b20b14738412189e644ac73140df8c12372c68a8e631d2200c48a584f30dca07fc35a923281a31b5c7518d491be6112c018827b01a2180489b8ef904864562068c12702d60342046c3bf011a186c5a5408d82561b5c02280df011a05ca06fc15f008a108c27c8801169604840b3816d02e20b2494f80df01fe1b8c3778b1b0a7e089a026c149009a07da0b6c26f169605b430d8045044e1bbc01181e9059105ce1648a65053105b630d825d064a0c72026c04d02da1b5c0b98b4b0242186c095826f05920a640ca8a6501c5059e0af86850b1e16bc1dc41218c36188c095826f0dae0114077808d02ce0484113821d00f6058414182c882e701345a5816d009a3c1428a81b904de057c27c819303920584047c045011e10a448e88cb063905b60268079009a05b40f3816f8256368a0b6c2eb03ed01361df804d00a6078a0b5c0e908463c420b3c58f0b2204820a4ce2d040a3b92095c26f02ad02967b2862b04fe3c540a48dec80f709a4a08407180e2059c0af84f7000216442c78801034605ac03d8007071e0294112812a8037006c129412b976e03e41038afb0f5e02dc7da812b1ae10296052815f000e059c0b682ad166609d40a6416d82d6057c003838f02ce3ed41d591491ec902960af8007000202920b5c00102be10420b3c15f047601c60af816700e208b20b3c29302bf09cc221415d8a26000407c82af01c5030e06182a882af00840c2415584220b4204cc22d1002126c04c40eb831e060c075411185660574253923081a309ec0c38718804f08b454e8155143203440138ad5060e1a62013c0d102aa28649a490bd1fde4d2c39584850da62b34440868901a2009c051c2d31ec9009e0308ab702aa28642428acd02ae18f458c80d1042e0bd409985d900221c0c0368359022219ac0138a87150a0274412892d01460e520abc1551432120406883031fdd055655b84091555034610b845b00c20344003806d155503465558155158e0a6c811872f156e01e417a8359031203440cf8a1915aa1884183924911322b320aac29b20461cac369833b042d054600088010c3611820a6c03d00ea09841d140f1841e03c20a4c1eb00c1051e0dd8074825f18ac030411b87be1aca08cc00113190446160811123b9045e10d8117061a0c6411682df0b220de41aa82ca822f0a0412482ef1fb5045606d80f38042001a073c35901c3122c84540d1892e02c204cc5cb1ee61c041d04021820e008404c82d3033a08b204cc16d02de041c09b815f008244740688095065a1fd41644021820e0b2404c8021045902660b68137008207f2010c10705a61884070802101ce021404c8089283a0a92073c10705a601040b3815f02da04dc07f82c90c3620243fa833305460a62070c16d03ed033e07381bd01e503261ca80a9073502e62b886ee805314fc0c640158052005205ac01d02a1024e1b587d281174ecc144403b81b600ea01cc3a50461))) (q (q (ReplayFast.packedGroup 6 0x145a5803e800b00fc00781570006005c00e8025003e001407c803f001a14f4526810b056e054a00fc01d000601bc0008019000a007c0cf811a804b009400e803f058e03e400181c5000a01b401f82c704a2005c00780d50c020034063807d01923d0c67586cf0bce3e8405484eb110a16541eb4025803a0034034401f807e0b1c0e280f8803b09bc01f400380de0004001801d20862a8c42f801f09022aec0588061005600fc54a82d30abe04cca288ab2803f01bc00e8aa30002410c01f829b152a466c02485c6803b0074007803f00fa04ac439401d801e000c0008027012201bc50e8aa107ee0b5c0028ac501ce2b42001c01d0c96000c01a84810002009c0378421003e1224609401f803e0d7c070401d8c9600745514003800a000c07c401d800200fc14d806f208601240ef400380de000401383f7261e192c0078091007e0a6c00688e700060094290839b073a0074902833107e21cbc9908c1280070004013806f07ee1a6c325800f012200fc14d80032336283c54b9053006e00e454d40258c96239c9878001004e00fc14d81d114f6012454b401d94f60dc454b4019801a0062008c00d073a0012007c011001e00fa008c13d00220c8200cc06903e60302008c13d007e00441378318802b0d94302803a80230034831803f00de000431f801101f201ac22287ed11f600c434585790aea073c26f913109f2433c14f40118c7e0034831803f03860ba2002c001002200fc14d806f0002001415292e7269e06ac35493550e561cbc369877f0db60fdc00c8221002a292400e88a11702205c2af8b831102442200ec06f054a000400c8221002a292401f934f0536003400e88a92212466c049840b00fe418c027806e803b01bc15280010032088400e86ad0002125c2e5805d27c10076000806f269e4b9c1528091013e292416b830302222e0c15a87ce80330004037803f269e0504152829b001a0094524922d115222842ff801914ca04740194019a8b60a5c200886d1705005600680d2800b001401f8015001f09bc09e4005801a0054a108019007e0a3c16982c90be603e41f8801d14ca00141d390e9163e216c05d80ed06f60df42ff9259001e093c26f836307a1003e0068a65001d00160378001169e0014022862f1dae4cd451b401d86122204356829d06a100660069421007e0c8418c863f163e02b200ac85b007e0a6c0378015013e026c04a800502062df403d8a36802b1a9c00a8b4f14760064242801d16a9006600c803f13a628ec9878091053604b42574019969e025c04e931f010e062a00ac091007e0a6c03790230e5e1b6c00a800500320c0c0ad4015807e025c04e809101760a6c00a8063074a1c0c342801d23360234872813508fe037417e401d8e0601bc24084a720e224bc07d4015807e0a6c041808d2336120411a801528364c0484c881e802b025c04e803f05362624811872b0da6005419d8a4a802b02ec01f837b06fa00b400e80150cf61a0c2fe80aa811b025c04e8405010e09b2041c097013a00fc14d90230e5e1b6c39586d3012201bc18182d713d2044457e80832336116c22b8b951716021e2f880150c2a0df40194083807e120411a826f21c101ee1db85f106fa1852036c06f00020f3a031c0bb268500d601a817b15a1011e09281d8807703c4458402f805e0004917402f805e0e8401d8001100200bc7b987010cd6018c02382d280c700bc046866a8077018c017803b0cd5018e000880102123dcc017c07100f500960068188802308b45ab802500222e4c4f5802f149e49fc0318b9b16f60b5c4748fef0232115c2e58b8d07a6024402ec00d14ca4f5c14883d0805f01bc00681b505f606241bb809500220a940ac8772804b00445c98025173600bc006806f13d62d5c0318499036a0ddc0b2830500d900be5bd897b004a2e6c34e848100222e4c24c8a4f027215b45ab4025892e2dea008cb57005e00441828b9a802300bc1758011004a123431e873317321d244f5402f802200949a590a3090200bc02e8b9b16f60e948bc840b171a115c4f5405d805e00440d886ab1e7a1cbc3bf8025216e293c0988b7a805f00440d886ab1e7a1cbc366877f004a4d2c5c290d1012201745cd90b7149e00bc5bd405d802200949a580c700ba417c04c89e680bb00440d886ab1e7a1cbc3668b8505564342008c97b16ae01740088b9a80bb25ec4f5806f00ba020c0838afe810727ac037805d02860bec0068189060201b60da89eb00de003417d82a506ee01141c1809b012a0432008c06f05f6123431e808316ae01b41758733047a0c7c002801102522bfc17f8a4e80db2d5c041806f05f63fbc022801102522bfc0368a4e810727ac08c845701fa2e32036c9eb035a1aac79e872f0db61cac369863d091a01bc0068111022602440578b8c804b031c8f6848b0049018e527848702721a7c02e830700de09544bd405d83561a7c32582291e7a1cbc36d8a4f00ba12240ad405d812206ac34f864b04523cf4397877f149e1c840c88b9908ae2e3402e8b93052e01b403181f5001a2992036c2bd14ca25da031c1ab0d3e192c1148f3d0e5e1dfc527872103222e6422b8b8d0be201745c983a52112102c8b5405d8db63182029c04103fa1fd41b6403f800e003603c80530106021c315842b0106021c315805d01ae01b49d680db010e) (ReplayFast.packedGroup 5 0x4600880170002001c017858f063605441694017800e09bc008c0070002004430d80170592010401091bf00a5005e02081010171004600382d305a200441798041004e0122008c00705a600bc13282d105364a7c4f3802103ca349449540098b1e186c164829901de065a000c19d2596001c00480430502007c1ce8001204200bc56d8069018207cc1704001850e4b2c025801b005e024417580f90112058c0fd87cd139608d434b82f1026a507403690d5000100260218007003e012c1ce829b005e0b4c004801101f201444968571017a279c00b8397014224aa004c00705a6010c13c801f27224b2c025839d005e00242bf8adb018233ac9c6807480870b440034025960a2c2200fc0f30086001c031801f010a1f3403586b1004900ce01983f9008d01d603480e51bad01860878011000d016601d86051ae1014e14e8060809b004c14640498faa092a011c58f00b1005600a8d70802701342c8801306b2013a009c013009a066c2b780b50016237c9ed91490145004e026805300ea1abc33c819b0ade004c01180bf009250741b8917107660704466849f22923b42029c0530336041c46f819b05a601d459940538ade02d4a048053209d01d62b780b500fe01d403b800680ff01342b780b500261abc0058105064101de026819b04de0b3413786af064205a418d808705b60eba026c56f033602d4046804c80df09bc07c807f006d01362b785930336013489b949700de04f2026c56f0b2602d40268076812701c4040408d969601340034089832a0864496405b8ae2087c02d8379011e0b1c0e2401180420042043c1db0185000600081be81070004067407f8002045a03ec00101b101ee0ed825680df00040fc406d80021d3a035c00101c5018e00092fa80c3076c0f4405d80021042029c1db1011013e000828a8093076c12f400b83b6002a022c001029d00fe00080ca807300049014035800225f2019c001016d00c600087fc805b0004291402783b60aea012c001067d007e0008908803b076c320401983b6209a00bc1db0fe9004600080a6801f0004116400d800206da002c0011301000e4bf8001800206d4006806b022a0006002803f05a2003c00b813700020b4c00680b3065203ac01980f903aa035413290b88003003c01f800505a60b4400b80dd00064bcc07c80a90002151c09b800d0082014c1b68089023e0fc40f74003802e000c00c800f003a0ca407c8017026e00fc00282d105a601bc000801100da046c11c82e3028a00cc0ea927d02a900460078b1f06924814008401d81f2005c09b803f000a0b44001800f00de00340008825050e33ac01b811a802f)) (q (ReplayFast.packedGroup 4 0x401180a4800b019400286b11f92186c299856f001a0fac035400d87ba03da003c56f000e0d1c1f940078ade1ac40018fc900020f2c1d3801900e60b3c0ae40058d62000c7e480710a72223c03d83a70099000e0158011001a000c00380050ba650542e380670061001e003807900c10016015845b28de019c00240118006001c0ce82d2801b003435880030f990036003800980022d2c0f040038036001c2908009076a004c29f838b007e00ac01682d10ad23ed45ce83f90005002600d8007001a0054008807d011e218ca0e87d1032a02fc005800905a50056003815f001a0134040808e8023024c003400d80220034000813d021e0d9400a80130ade3f24a0b8aa3168e07b407c80f521d23ec41d7827100b200d200ac00d0036000400a8b47007100560088001027a03e410f8c0b0036000407c821f002a00fa008c011011e005c0008007027a14fc32c401780220004003813d01f21644045808f0a7614d400e805b061e35c42fe914880230004003813d01f200dc0e2828701f203140b0806e800f001c006c01b00020154009800d00521b5c0388d710076004457d8609007d00460408054801b01e402a8013003600041de8038800300f4000800d000e057c0408001001a14fc00380a905a50036008800700023c14010800d0089) (q (ReplayFast.packedGroup 2 0x13c002853f0006006c009800100e20d64040803315f5001e00283590005001602b800505a2001c132800500124c2c0008d7080130014012800b253e279c004400b800e000c431805f0752002a003c00505a60172002c19d000204f411d826f000a020c00d40058d623f240038065001a0b3c002400d8006) (ReplayFast.packedGroup 0 0x78005000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31344 : (runProg 6 (evenMask 217) (s31344,get4 s31344 0) p31344).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5902 := (m.poolC false [24] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 53] [30] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [20, 40, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h18 h22 h36 h38 h48 h74 h76 h82 h84 h85 h86 h88 h96 h104 h106 h108 h118
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u42 := (R u106 Z2136 106)
  have u112 := (R u48 Z2454 48)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s31344 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4074 u76 76),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u22 (R u18 Z1081 18) 22),(R Z5034 u76 76),(R u22 (R u18 Z1081 18) 22),(R u22 (R u18 Z1081 18) 22)⟩,⟨Z2083,Z6244,Z2083,Z2083⟩,⟨Z3071,(R Z7395 u118 118),Z3071,Z3071⟩⟩,⟨⟨Z194,Z4346,Z194,Z194⟩,⟨Z1369,(R (R Z5237 u36 36) u84 84),Z1369,Z1369⟩,⟨Z2348,Z6532,Z2348,Z2348⟩,⟨(R u127 Z3252 127),Z7639,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u106 (R u74 Z495 74) 106),(R Z4568 u36 36),(R u106 (R u74 Z495 74) 106),(R u106 (R u74 Z495 74) 106)⟩,⟨Z1513,(R Z5549 u36 36),Z1513,Z1513⟩,⟨(R u49 Z2595 49),(R Z6785 u85 85),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3538,(R Z7794 u118 118),Z3538,Z3538⟩⟩,⟨⟨(R (R u15 Z741 15) u47 47),(R Z4874 u38 38),(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨Z1812,(R Z5762 u36 36),Z1812,Z1812⟩,⟨Z2871,(R Z6977 u108 108),Z2871,Z2871⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4120 u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u88 Z1218 88),(R Z5105 u36 36),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u106 Z2170 106),(R Z6304 u85 85),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z3112,(R (R Z7439 u85 85) u108 108),Z3112,Z3112⟩⟩,⟨⟨Z291,Z4400,Z291,Z291⟩,⟨Z1397,(R (R Z5267 u84 84) u96 96),Z1397,Z1397⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6592,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3269 63),(R (R Z7671 u104 104) u118 118),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R Z562 u76 76),Z4642,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R (R Z1552 u86 86) u96 96),(R Z5606 u96 96),(R (R Z1552 u86 86) u96 96),(R (R Z1552 u86 86) u96 96)⟩,⟨Z2647,Z6829,Z2647,Z2647⟩,⟨Z3594,(R Z7831 u104 104),Z3594,Z3594⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z4929 u76 76) u84 84),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1894 u38 38),(R Z5794 u38 38),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2943 113),(R Z7019 u104 104),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3830⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z4178,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨Z1268,(R Z5145 u96 96),Z1268,Z1268⟩,⟨(R Z2214 u47 47),Z6408,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u127 Z3162 127),(R Z7465 u85 85),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z343 79),Z4468,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1413,(R Z5289 u84 84),Z1413,Z1413⟩,⟨(R u113 Z2525 113),Z6672,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3352,(R Z7707 u108 108),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z647 79),(R Z4737 u76 76),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5671 u36 36),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2695 u84 84),(R Z6861 u118 118),(R Z2695 u84 84),(R Z2695 u84 84)⟩,Z3642⟩,⟨⟨(R u22 (R u18 Z877 18) 22),(R Z4977 u76 76),(R u22 (R u18 Z877 18) 22),(R u22 (R u18 Z877 18) 22)⟩,⟨Z1957,Z5968,Z1957,Z1957⟩,⟨Z2995,(R Z7303 u85 85),Z2995,Z2995⟩,Z3875⟩⟩,⟨⟨⟨Z139,(R Z4222 u84 84),Z139,Z139⟩,⟨(R Z1311 u10 10),Z5181,(R Z1311 u10 10),(R Z1311 u10 10)⟩,⟨Z2300,(R Z6476 u108 108),Z2300,Z2300⟩,⟨Z3219,Z7567,Z3219,Z3219⟩⟩,⟨⟨(R Z401 u104 104),(R Z4524 u96 96),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R Z1494 u85 85),Z5515,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2541,(R Z6726 u108 108),Z2541,Z2541⟩,⟨Z3462,(R Z7746 u118 118),Z3462,Z3462⟩⟩,⟨⟨(R u74 Z703 74),(R Z4779 u84 84),(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u106 Z1756 106),(R (R Z5722 u38 38) u96 96),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨Z2806,Z6929,Z2806,Z2806⟩,Z3703⟩,⟨⟨Z969,(R (R Z5011 u76 76) u96 96),Z969,Z969⟩,⟨(R Z1999 u47 47),(R Z6044 u85 85),(R Z1999 u47 47),(R Z1999 u47 47)⟩,⟨(R u63 Z3019 63),(R Z7360 u118 118),(R u63 Z3019 63),(R u63 Z3019 63)⟩,Z4026⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4082 u36 36) u76 76),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u22 Z1086 22),(R Z5050 u76 76),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨(R Z2108 u42 42),Z6260,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z3087,(R Z7424 u85 85),Z3087,Z3087⟩⟩,⟨⟨(R u65 Z227 65),Z4364,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1376,(R (R Z5247 u84 84) u96 96),Z1376,Z1376⟩,⟨(R u48 Z2364 48),Z6548,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u127 Z3256 127),(R Z7645 u104 104),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u106 (R u74 Z505 74) 106),(R Z4592 u38 38),(R u106 (R u74 Z505 74) 106),(R u106 (R u74 Z505 74) 106)⟩,⟨(R u22 Z1517 22),(R Z5554 u38 38),(R u22 Z1517 22),(R u22 Z1517 22)⟩,⟨(R u49 Z2606 49),(R Z6790 u85 85),(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3560,(R Z7811 u108 108),Z3560,Z3560⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4911 u36 36) u76 76),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1817,(R Z5767 u36 36),Z1817,Z1817⟩,⟨(R Z2883 u24 24),Z6983,(R Z2883 u24 24),(R Z2883 u24 24)⟩,Z3771⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4138,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),(R Z5118 u38 38),(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨(R u106 (R u74 Z2180 74) 106),(R Z6314 u85 85),(R u106 (R u74 Z2180 74) 106),(R u106 (R u74 Z2180 74) 106)⟩,⟨(R Z3120 u108 108),(R Z7444 u85 85),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R Z298 u86 86),Z4420,(R Z298 u86 86),(R Z298 u86 86)⟩,⟨Z1401,(R (R Z5272 u36 36) u84 84),Z1401,Z1401⟩,⟨(R u48 Z2468 48),(R Z6604 u104 104),(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨(R u63 Z3273 63),(R Z7678 u108 108),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R Z586 u10 10),Z4676,(R Z586 u10 10),(R Z586 u10 10)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5614 u36 36),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2668 u36 36),Z6836,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3615,(R (R Z7844 u108 108) u118 118),Z3615,Z3615⟩⟩,⟨⟨(R u15 Z763 15),(R (R Z4935 u76 76) u84 84),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1901,(R Z5806 u38 38),Z1901,Z1901⟩,⟨(R u113 Z2955 113),(R Z7028 u108 108),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3847⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4194 u84 84),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1283,(R Z5149 u36 36),Z1283,Z1283⟩,⟨Z2235,(R Z6432 u108 108),Z2235,Z2235⟩,⟨(R u127 Z3166 127),(R (R (R Z7472 u85 85) u104 104) u118 118),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z357,(R Z4478 u38 38),Z357,Z357⟩,⟨(R (R (R Z1441 u76 76) u84 84) u96 96),(R Z5301 u84 84),(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R (R Z1441 u76 76) u84 84) u96 96)⟩,⟨(R u113 Z2529 113),(R Z6688 u108 108),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3392,(R Z7715 u104 104),Z3392,Z3392⟩⟩,⟨⟨(R u79 Z658 79),(R Z4743 u76 76),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5699,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2699 u84 84),(R Z6868 u104 104),(R Z2699 u84 84),(R Z2699 u84 84)⟩,Z3651⟩,⟨⟨Z917,(R (R Z4982 u38 38) u76 76),Z917,Z917⟩,⟨(R Z1972 u104 104),Z5984,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z3002,Z7333,Z3002,Z3002⟩,Z3881⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4242 u84 84),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u74 Z1320 74),(R (R Z5213 u38 38) u84 84),(R u74 Z1320 74),(R u74 Z1320 74)⟩,⟨(R Z2316 u47 47),Z6490,(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨(R Z3227 u118 118),(R Z7576 u118 118),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4536 u96 96),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1499 u85 85),(R (R Z5533 u38 38) u96 96),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u49 (R u18 Z2545 18) 49),Z6767,(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,⟨Z3493,(R (R Z7761 u108 108) u118 118),Z3493,Z3493⟩⟩,⟨⟨(R u74 Z709 74),(R Z4816 u36 36),(R u74 Z709 74),(R u74 Z709 74)⟩,⟨Z1782,(R Z5741 u96 96),Z1782,Z1782⟩,⟨(R u63 Z2826 63),(R Z6936 u85 85),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3722⟩,⟨⟨Z978,(R (R Z5016 u36 36) u76 76),Z978,Z978⟩,⟨Z2015,Z6060,Z2015,Z2015⟩,⟨(R u63 Z3030 63),(R Z7372 u108 108),(R u63 Z3030 63),(R u63 Z3030 63)⟩,Z4048⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4090 u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R u22 Z1100 22) u24 24),(R (R Z5063 u36 36) u84 84),(R (R u22 Z1100 22) u24 24),(R (R u22 Z1100 22) u24 24)⟩,⟨(R u106 Z2115 106),(R Z6276 u108 108),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z3095,(R Z7430 u85 85),Z3095,Z3095⟩⟩,⟨⟨Z247,Z4372,Z247,Z247⟩,⟨Z1388,(R Z5256 u84 84),Z1388,Z1388⟩,⟨Z2382,(R Z6562 u118 118),Z2382,Z2382⟩,⟨(R u127 Z3260 127),(R Z7653 u104 104),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4610 u38 38),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1532,Z5574,Z1532,Z1532⟩,⟨(R u113 Z2622 113),Z6818,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3572,(R Z7822 u104 104),Z3572,Z3572⟩⟩,⟨⟨(R u79 Z749 79),(R Z4919 u76 76),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1860,(R Z5778 u36 36),Z1860,Z1860⟩,⟨(R u88 Z2903 88),(R Z6990 u118 118),(R u88 Z2903 88),(R u88 Z2903 88)⟩,Z3799⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),(R Z4146 u96 96),(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨Z1236,(R Z5129 u38 38),Z1236,Z1236⟩,⟨Z2189,(R (R Z6330 u85 85) u108 108),Z2189,Z2189⟩,⟨Z3124,(R Z7450 u85 85),Z3124,Z3124⟩⟩,⟨⟨(R u15 Z309 15),(R Z4434 u38 38),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1405,(R (R Z5277 u38 38) u84 84),Z1405,Z1405⟩,⟨(R u48 (R Z2478 u47 47) 48),(R Z6624 u118 118),(R u48 (R Z2478 u47 47) 48),(R u48 (R Z2478 u47 47) 48)⟩,⟨(R u127 Z3295 127),Z7682,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z590,Z4692,Z590,Z590⟩,⟨(R Z1627 u24 24),(R (R Z5653 u36 36) u96 96),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R Z2673 u36 36),Z6840,(R Z2673 u36 36),(R Z2673 u36 36)⟩,Z3619⟩,⟨⟨(R u48 (R u15 Z767 15) 48),(R Z4966 u76 76),(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨Z1911,(R Z5815 u38 38),Z1911,Z1911⟩,⟨Z2965,(R Z7036 u118 118),Z2965,Z2965⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4204 u84 84),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1288,(R Z5155 u36 36),Z1288,Z1288⟩,⟨(R Z2240 u108 108),Z6448,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3196,(R (R Z7480 u85 85) u108 108),Z3196,Z3196⟩⟩,⟨⟨(R Z378 u24 24),Z4508,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),(R Z5306 u84 84),(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨(R u113 Z2533 113),(R Z6704 u118 118),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3432,(R Z7723 u108 108),Z3432,Z3432⟩⟩,⟨⟨Z671,(R Z4758 u36 36),Z671,Z671⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R Z5709 u36 36) u96 96),(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨(R u49 Z2719 49),(R (R Z6876 u108 108) u118 118),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3680⟩,⟨⟨(R Z940 u17 17),(R Z5000 u76 76),(R Z940 u17 17),(R Z940 u17 17)⟩,⟨(R (R Z1976 u104 104) u118 118),(R Z6004 u104 104),(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨Z3006,Z7340,Z3006,Z3006⟩,(R Z3974 u76 76)⟩⟩,⟨⟨⟨Z174,(R Z4252 u84 84),Z174,Z174⟩,⟨Z1327,(R (R Z5226 u38 38) u84 84),Z1327,Z1327⟩,⟨Z2329,Z6500,Z2329,Z2329⟩,⟨(R u63 Z3234 63),(R Z7598 u104 104),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),(R Z4548 u96 96),(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨Z1503,(R Z5539 u96 96),Z1503,Z1503⟩,⟨(R u49 Z2549 49),(R Z6774 u108 108),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3500,(R Z7766 u118 118),Z3500,Z3500⟩⟩,⟨⟨(R u74 Z716 74),(R (R Z4850 u38 38) u96 96),(R u74 Z716 74),(R u74 Z716 74)⟩,⟨Z1796,(R Z5751 u96 96),Z1796,Z1796⟩,⟨(R u127 Z2841 127),(R (R Z6941 u85 85) u108 108),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3735⟩,⟨⟨(R u18 Z985 18),(R (R Z5021 u38 38) u76 76),(R u18 Z985 18),(R u18 Z985 18)⟩,⟨(R Z2027 u104 104),(R Z6076 u104 104),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u127 Z3050 127),(R (R Z7381 u104 104) u118 118),(R u127 Z3050 127),(R u127 Z3050 127)⟩,(R (R Z4056 u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4104 u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u88 Z1161 88),(R Z5070 u84 84),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2135,(R Z6288 u118 118),Z2135,Z2135⟩,⟨Z3101,(R Z7434 u85 85),Z3101,Z3101⟩⟩,⟨⟨Z282,(R Z4388 u38 38),Z282,Z282⟩,⟨Z1393,(R (R Z5262 u84 84) u96 96),Z1393,Z1393⟩,⟨(R u106 Z2392 106),(R Z6576 u104 104),(R u106 Z2392 106),(R u106 Z2392 106)⟩,⟨(R u63 Z3265 63),(R Z7665 u118 118),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4620 u38 38),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R (R Z1547 u86 86) u96 96),Z5584,(R (R Z1547 u86 86) u96 96),(R (R Z1547 u86 86) u96 96)⟩,⟨(R u113 Z2633 113),Z6825,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3581,(R (R Z7826 u104 104) u108 108),Z3581,Z3581⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4925 u76 76) u84 84),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1868 u108 108),(R Z5786 u36 36),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u49 Z2920 49),(R Z7007 u118 118),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3816⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z4160,(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨Z1262,Z5137,Z1262,Z1262⟩,⟨Z2199,(R (R Z6344 u85 85) u118 118),Z2199,Z2199⟩,⟨(R u127 Z3151 127),(R (R Z7454 u85 85) u104 104),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z334 79),Z4450,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1409,(R (R Z5283 u38 38) u84 84),Z1409,Z1409⟩,⟨(R u49 Z2514 49),(R (R Z6646 u104 104) u118 118),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3324,(R Z7692 u108 108),Z3324,Z3324⟩⟩,⟨⟨(R u15 Z622 15),Z4708,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1631 u24 24),(R Z5661 u96 96),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2684,(R Z6849 u104 104),Z2684,Z2684⟩,Z3635⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4971 u76 76),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1920,Z5860,Z1920,Z1920⟩,⟨(R Z2990 u42 42),(R Z7298 u85 85),(R Z2990 u42 42),(R Z2990 u42 42)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4212 u84 84) u96 96),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u18 Z1297 18),(R Z5160 u38 38),(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨Z2252,Z6464,Z2252,Z2252⟩,⟨Z3201,(R (R Z7484 u85 85) u118 118),Z3201,Z3201⟩⟩,⟨⟨Z390,(R (R Z4516 u36 36) u96 96),Z390,Z390⟩,⟨Z1471,(R Z5422 u38 38),Z1471,Z1471⟩,⟨(R u113 Z2537 113),Z6719,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3452,(R Z7730 u118 118),Z3452,Z3452⟩⟩,⟨⟨Z695,(R (R Z4774 u36 36) u84 84),Z695,Z695⟩,⟨(R u106 Z1749 106),(R (R Z5715 u36 36) u96 96),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u22 Z2762 22),Z6882,(R u22 Z2762 22),(R u22 Z2762 22)⟩,Z3690⟩,⟨⟨(R Z964 u84 84),(R (R Z5006 u76 76) u96 96),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1983,(R Z6022 u118 118),Z1983,Z1983⟩,⟨(R u106 Z3010 106),Z7350,(R u106 Z3010 106),(R u106 Z3010 106)⟩,(R Z4006 u96 96)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4328 u96 96),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1341,(R Z5232 u84 84),Z1341,Z1341⟩,⟨Z2343,(R Z6516 u108 108),Z2343,Z2343⟩,⟨(R u127 Z3248 127),(R Z7623 u108 108),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4556 u36 36) u38 38),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u22 Z1509 22),(R Z5543 u36 36),(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u113 Z2570 113),(R Z6781 u85 85),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3517,(R Z7781 u104 104),Z3517,Z3517⟩⟩,⟨⟨(R u15 Z727 15),(R Z4862 u36 36),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1800,(R (R Z5756 u36 36) u38 38),Z1800,Z1800⟩,⟨(R u127 Z2850 127),(R Z6945 u85 85),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3759⟩,⟨⟨(R u22 Z1025 22),(R (R Z5027 u38 38) u76 76),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨(R u48 Z2039 48),(R Z6096 u118 118),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u127 Z3061 127),(R (R Z7390 u108 108) u118 118),(R u127 Z3061 127),(R u127 Z3061 127)⟩,(R Z4067 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4076 u76 76),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u22 (R u18 Z1082 18) 22),(R Z5044 u76 76),(R u22 (R u18 Z1082 18) 22),(R u22 (R u18 Z1082 18) 22)⟩,⟨Z2095,Z6248,Z2095,Z2095⟩,⟨Z3083,(R Z7411 u85 85),Z3083,Z3083⟩⟩,⟨⟨(R u1 Z213 1),Z4350,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1370,(R (R Z5238 u38 38) u84 84),Z1370,Z1370⟩,⟨(R u48 Z2351 48),Z6536,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u127 Z3253 127),Z7640,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u74 Z502 74),(R Z4578 u36 36),(R u74 Z502 74),(R u74 Z502 74)⟩,⟨(R u22 Z1514 22),(R Z5550 u36 36),(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R u49 Z2596 49),(R (R Z6786 u85 85) u104 104),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3540,(R (R Z7798 u104 104) u108 108),Z3540,Z3540⟩⟩,⟨⟨(R u79 Z742 79),Z4892,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1813,(R Z5763 u36 36),Z1813,Z1813⟩,⟨Z2880,Z6978,Z2880,Z2880⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4122 u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R Z5106 u38 38),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96)⟩,⟨(R u106 (R u74 Z2171 74) 106),(R Z6306 u85 85),(R u106 (R u74 Z2171 74) 106),(R u106 (R u74 Z2171 74) 106)⟩,⟨Z3115,(R Z7440 u85 85),Z3115,Z3115⟩⟩,⟨⟨(R Z294 u86 86),Z4404,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1398,(R (R (R Z5268 u36 36) u38 38) u84 84),Z1398,Z1398⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6593 u118 118),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 (R u48 Z3270 48) 63),(R Z7672 u104 104),(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩,⟨⟨Z583,Z4644,Z583,Z583⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5608 u36 36) u38 38),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2654,(R Z6832 u104 104),Z2654,Z2654⟩,⟨Z3595,(R (R Z7832 u104 104) u118 118),Z3595,Z3595⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4931 u76 76) u84 84),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1896 u38 38),(R Z5795 u38 38),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2947 113),(R (R Z7020 u104 104) u118 118),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3831⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4184,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1273,(R Z5146 u96 96),Z1273,Z1273⟩,⟨(R Z2215 u47 47),Z6412,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u127 Z3163 127),(R (R Z7466 u85 85) u118 118),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4470 u96 96),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1414,(R Z5290 u84 84),Z1414,Z1414⟩,⟨(R u113 Z2526 113),(R Z6680 u108 108),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3353,Z7708,Z3353,Z3353⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4740 u76 76) u96 96),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5677 u38 38),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2696 u84 84),(R (R Z6864 u104 104) u108 108),(R Z2696 u84 84),(R Z2696 u84 84)⟩,Z3644⟩,⟨⟨(R u22 (R u18 Z881 18) 22),(R Z4978 u76 76),(R u22 (R u18 Z881 18) 22),(R u22 (R u18 Z881 18) 22)⟩,⟨Z1959,(R Z5970 u85 85),Z1959,Z1959⟩,⟨(R u106 Z2997 106),(R Z7304 u85 85),(R u106 Z2997 106),(R u106 Z2997 106)⟩,Z3878⟩⟩,⟨⟨⟨Z141,(R Z4224 u84 84),Z141,Z141⟩,⟨Z1315,Z5182,Z1315,Z1315⟩,⟨Z2303,Z6480,Z2303,Z2303⟩,⟨(R Z3224 u118 118),(R Z7571 u104 104),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨Z406,(R Z4530 u96 96),Z406,Z406⟩,⟨(R Z1495 u85 85),Z5519,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u49 Z2542 49),Z6727,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3465,(R (R Z7749 u104 104) u108 108),Z3465,Z3465⟩⟩,⟨⟨Z705,(R Z4781 u84 84),Z705,Z705⟩,⟨Z1757,(R (R Z5723 u38 38) u96 96),Z1757,Z1757⟩,⟨(R u63 Z2811 63),(R Z6930 u118 118),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3706⟩,⟨⟨(R u18 Z972 18),(R (R (R Z5012 u36 36) u38 38) u76 76),(R u18 Z972 18),(R u18 Z972 18)⟩,⟨(R Z2001 u47 47),Z6052,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u63 Z3023 63),(R Z7363 u104 104),(R u63 Z3023 63),(R u63 Z3023 63)⟩,Z4028⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4084 u36 36) u76 76),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u22 (R u18 Z1093 18) 22),(R Z5054 u76 76),(R u22 (R u18 Z1093 18) 22),(R u22 (R u18 Z1093 18) 22)⟩,⟨(R u106 Z2110 106),Z6264,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z3091,(R Z7425 u85 85),Z3091,Z3091⟩⟩,⟨⟨(R u65 Z233 65),Z4366,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1377,(R (R Z5248 u36 36) u84 84),Z1377,Z1377⟩,⟨(R u106 Z2379 106),(R Z6552 u108 108),(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨(R u127 Z3257 127),(R Z7647 u108 108),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R (R u74 Z506 74) u76 76),(R Z4598 u38 38),(R (R u74 Z506 74) u76 76),(R (R u74 Z506 74) u76 76)⟩,⟨(R u22 Z1518 22),(R Z5557 u38 38),(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨(R u49 Z2608 49),(R (R Z6791 u85 85) u118 118),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3563,(R Z7815 u118 118),Z3563,Z3563⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4912 u38 38) u76 76),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1847,(R Z5774 u36 36),Z1847,Z1847⟩,⟨(R Z2884 u24 24),(R Z6985 u104 104),(R Z2884 u24 24),(R Z2884 u24 24)⟩,Z3793⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4140,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u96 96),Z5125,(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R u88 (R Z1233 u84 84) 88) u96 96)⟩,⟨(R u106 (R u74 Z2181 74) 106),(R Z6316 u85 85),(R u106 (R u74 Z2181 74) 106),(R u106 (R u74 Z2181 74) 106)⟩,⟨(R Z3121 u108 108),(R Z7445 u85 85),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R Z299 u86 86),(R Z4426 u96 96),(R Z299 u86 86),(R Z299 u86 86)⟩,⟨Z1402,(R (R Z5274 u36 36) u84 84),Z1402,Z1402⟩,⟨(R u48 Z2469 48),(R Z6612 u108 108),(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨(R u63 (R u48 Z3274 48) 63),(R Z7679 u108 108),(R u63 (R u48 Z3274 48) 63),(R u63 (R u48 Z3274 48) 63)⟩⟩,⟨⟨(R Z587 u10 10),Z4684,(R Z587 u10 10),(R Z587 u10 10)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5615 u36 36),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2670 u36 36),(R Z6837 u118 118),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3616,(R (R Z7846 u108 108) u118 118),Z3616,Z3616⟩⟩,⟨⟨(R u15 Z764 15),(R (R Z4936 u76 76) u84 84),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1905,(R Z5808 u38 38),Z1905,Z1905⟩,⟨(R u113 Z2956 113),(R (R Z7029 u108 108) u118 118),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3848⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4198 u84 84),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1285,(R Z5151 u36 36),Z1285,Z1285⟩,⟨(R Z2236 u108 108),Z6440,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3177,(R (R Z7473 u85 85) u104 104),Z3177,Z3177⟩⟩,⟨⟨Z366,Z4482,Z366,Z366⟩,⟨(R (R Z1442 u84 84) u96 96),(R Z5302 u84 84),(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨(R u113 Z2530 113),Z6692,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3395,(R (R Z7716 u104 104) u118 118),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z659 79),(R Z4748 u76 76),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5700,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2700,(R Z6869 u108 108),Z2700,Z2700⟩,Z3661⟩,⟨⟨Z922,(R Z4989 u76 76),Z922,Z922⟩,⟨(R (R Z1973 u104 104) u118 118),Z5988,(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R u106 Z3003 106),(R Z7336 u104 104),(R u106 Z3003 106),(R u106 Z3003 106)⟩,Z3882⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z4246 u84 84),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1321,(R Z5222 u84 84),Z1321,Z1321⟩,⟨(R Z2318 u47 47),Z6492,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R Z3228 u118 118),Z7577,(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),(R Z4542 u96 96),(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨Z1500,(R Z5534 u96 96),Z1500,Z1500⟩,⟨(R u49 Z2546 49),Z6768,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3495,(R Z7762 u108 108),Z3495,Z3495⟩⟩,⟨⟨Z711,(R Z4817 u38 38),Z711,Z711⟩,⟨(R Z1787 u36 36),(R Z5742 u96 96),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u127 Z2834 127),(R Z6937 u85 85),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3724⟩,⟨⟨Z979,(R (R Z5018 u36 36) u76 76),Z979,Z979⟩,⟨Z2016,Z6064,Z2016,Z2016⟩,⟨(R u63 Z3037 63),(R Z7375 u118 118),(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R Z4050 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4092 u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1129,(R (R Z5064 u38 38) u84 84),Z1129,Z1129⟩,⟨(R u106 Z2116 106),Z6280,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨Z3096,(R Z7431 u85 85),Z3096,Z3096⟩⟩,⟨⟨(R u22 Z261 22),(R Z4378 u96 96),(R u22 Z261 22),(R u22 Z261 22)⟩,⟨Z1389,(R (R (R Z5258 u36 36) u84 84) u96 96),Z1389,Z1389⟩,⟨Z2383,(R Z6564 u118 118),Z2383,Z2383⟩,⟨(R u127 Z3261 127),(R Z7655 u108 108),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4612 u38 38),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1533,Z5575,Z1533,Z1533⟩,⟨(R u113 Z2623 113),Z6819,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3574,(R (R Z7823 u104 104) u108 108),Z3574,Z3574⟩⟩,⟨⟨(R u79 Z750 79),(R Z4920 u76 76),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R (R Z1865 u104 104) u108 108),(R Z5780 u36 36),(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨(R (R Z2906 u104 104) u118 118),Z6992,(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩,Z3800⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4148 u96 96),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1259 u17 17),Z5130,(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨Z2191,(R (R Z6332 u85 85) u108 108),Z2191,Z2191⟩,⟨(R u63 Z3127 63),(R (R Z7451 u85 85) u118 118),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z320 15),Z4438,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1406,(R (R Z5279 u38 38) u84 84),Z1406,Z1406⟩,⟨(R u48 (R Z2479 u47 47) 48),(R Z6632 u104 104),(R u48 (R Z2479 u47 47) 48),(R u48 (R Z2479 u47 47) 48)⟩,⟨Z3317,(R Z7683 u118 118),Z3317,Z3317⟩⟩,⟨⟨(R Z591 u10 10),Z4698,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R Z1628 u24 24),(R (R Z5654 u38 38) u96 96),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2678,(R Z6841 u104 104),Z2678,Z2678⟩,Z3620⟩,⟨⟨(R u48 (R u15 Z768 15) 48),(R (R Z4968 u76 76) u96 96),(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨Z1912,(R Z5816 u38 38),Z1912,Z1912⟩,⟨Z2978,(R Z7295 u85 85),Z2978,Z2978⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4206 u84 84),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u18 Z1290 18),(R Z5156 u36 36),(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨Z2241,Z6450,Z2241,Z2241⟩,⟨Z3197,(R (R (R Z7481 u85 85) u108 108) u118 118),Z3197,Z3197⟩⟩,⟨⟨(R Z379 u24 24),Z4510,(R Z379 u24 24),(R Z379 u24 24)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u96 96),(R Z5310 u84 84),(R (R (R Z1446 u76 76) u84 84) u96 96),(R (R (R Z1446 u76 76) u84 84) u96 96)⟩,⟨(R u113 Z2534 113),Z6708,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3434,(R (R Z7725 u108 108) u118 118),Z3434,Z3434⟩⟩,⟨⟨(R Z692 u10 10),(R Z4759 u38 38),(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z5711 u36 36) u96 96),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u113 Z2738 113),Z6878,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3684⟩,⟨⟨(R Z941 u17 17),(R (R (R Z5002 u36 36) u76 76) u96 96),(R Z941 u17 17),(R Z941 u17 17)⟩,⟨Z1977,Z6008,Z1977,Z1977⟩,⟨(R u106 Z3007 106),(R Z7341 u118 118),(R u106 Z3007 106),(R u106 Z3007 106)⟩,(R Z3982 u84 84)⟩⟩,⟨⟨⟨Z180,Z4314,Z180,Z180⟩,⟨(R u74 Z1330 74),(R Z5227 u84 84),(R u74 Z1330 74),(R u74 Z1330 74)⟩,⟨Z2330,(R Z6508 u104 104),Z2330,Z2330⟩,⟨(R u63 Z3237 63),(R Z7603 u118 118),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4550 u96 96),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1504,(R Z5540 u96 96),Z1504,Z1504⟩,⟨(R u49 (R u18 Z2550 18) 49),Z6775,(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,⟨Z3505,(R Z7768 u118 118),Z3505,Z3505⟩⟩,⟨⟨Z717,(R Z4857 u96 96),Z717,Z717⟩,⟨Z1797,(R Z5752 u96 96),Z1797,Z1797⟩,⟨(R u127 Z2846 127),(R Z6942 u85 85),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3739⟩,⟨⟨(R u18 Z986 18),(R (R Z5023 u38 38) u76 76),(R u18 Z986 18),(R u18 Z986 18)⟩,⟨(R Z2028 u104 104),Z6080,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u127 Z3051 127),(R Z7382 u104 104),(R u127 Z3051 127),(R u127 Z3051 127)⟩,(R Z4062 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4112 u76 76),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u88 Z1162 88),(R Z5071 u84 84),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u106 Z2167 106),Z6292,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨Z3106,(R Z7435 u85 85),Z3106,Z3106⟩⟩,⟨⟨Z284,Z4390,Z284,Z284⟩,⟨Z1394,(R (R Z5263 u84 84) u96 96),Z1394,Z1394⟩,⟨(R u106 Z2393 106),Z6580,(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R u63 Z3266 63),(R (R Z7668 u104 104) u108 108),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z555 79),Z4626,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R (R Z1548 u86 86) u96 96),Z5586,(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨(R u113 Z2634 113),Z6826,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3585,(R (R Z7828 u104 104) u118 118),Z3585,Z3585⟩⟩,⟨⟨(R u79 Z754 79),(R (R (R Z4926 u76 76) u84 84) u96 96),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R Z1869 u104 104) u108 108),(R Z5787 u36 36),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨(R u49 Z2921 49),(R Z7011 u108 108),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4168,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1264,(R (R Z5138 u36 36) u96 96),Z1264,Z1264⟩,⟨Z2204,(R Z6348 u85 85),Z2204,Z2204⟩,⟨(R u127 Z3152 127),(R Z7458 u85 85),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z335 79),Z4462,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1410,(R (R Z5284 u38 38) u84 84),Z1410,Z1410⟩,⟨(R u49 Z2515 49),(R Z6656 u108 108),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3327,(R Z7695 u118 118),Z3327,Z3327⟩⟩,⟨⟨(R u15 Z634 15),Z4726,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1659,(R Z5662 u96 96),Z1659,Z1659⟩,⟨Z2685,(R Z6851 u108 108),Z2685,Z2685⟩,Z3637⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4973 u76 76),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1922,Z5890,Z1922,Z1922⟩,⟨(R Z2991 u42 42),(R Z7299 u85 85),(R Z2991 u42 42),(R Z2991 u42 42)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4214 u36 36) u84 84),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u18 Z1299 18),(R Z5162 u38 38),(R u18 Z1299 18),(R u18 Z1299 18)⟩,⟨(R u48 Z2261 48),(R Z6468 u104 104),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3203,(R (R Z7486 u85 85) u118 118),Z3203,Z3203⟩⟩,⟨⟨(R u88 Z391 88),(R (R Z4518 u38 38) u96 96),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1479,Z5429,Z1479,Z1479⟩,⟨(R u113 Z2538 113),Z6721,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3456,(R Z7736 u108 108),Z3456,Z3456⟩⟩,⟨⟨(R Z696 u10 10),(R (R Z4775 u38 38) u84 84),(R Z696 u10 10),(R Z696 u10 10)⟩,⟨(R u106 Z1752 106),(R (R Z5716 u36 36) u96 96),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u22 Z2766 22),(R Z6883 u118 118),(R u22 Z2766 22),(R u22 Z2766 22)⟩,Z3691⟩,⟨⟨(R Z965 u84 84),(R (R Z5007 u76 76) u96 96),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1984,(R Z6024 u118 118),Z1984,Z1984⟩,⟨(R u106 Z3011 106),(R Z7351 u118 118),(R u106 Z3011 106),(R u106 Z3011 106)⟩,(R Z4008 u96 96)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R Z4330 u36 36),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1343,(R Z5233 u84 84),Z1343,Z1343⟩,⟨Z2344,Z6524,Z2344,Z2344⟩,⟨(R u127 Z3249 127),(R Z7632 u118 118),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4558 u36 36),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1510,(R Z5545 u36 36),Z1510,Z1510⟩,⟨(R u113 Z2575 113),(R Z6782 u85 85),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3527,(R (R Z7789 u108 108) u118 118),Z3527,Z3527⟩⟩,⟨⟨(R u15 Z728 15),(R Z4865 u36 36),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1808,(R (R Z5758 u36 36) u38 38),Z1808,Z1808⟩,⟨(R u127 Z2852 127),Z6971,(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3760⟩,⟨⟨(R u22 Z1026 22),(R (R Z5028 u38 38) u76 76),(R u22 Z1026 22),(R u22 Z1026 22)⟩,⟨Z2040,Z6100,Z2040,Z2040⟩,⟨(R u127 Z3062 127),(R Z7391 u108 108),(R u127 Z3062 127),(R u127 Z3062 127)⟩,(R Z4068 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4078 u76 76) u96 96),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u22 (R u18 Z1083 18) 22),(R Z5046 u76 76),(R u22 (R u18 Z1083 18) 22),(R u22 (R u18 Z1083 18) 22)⟩,⟨(R Z2104 u42 42),Z6252,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z3085,(R Z7422 u85 85),Z3085,Z3085⟩⟩,⟨⟨(R u65 Z221 65),Z4358,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1371,(R Z5244 u84 84),Z1371,Z1371⟩,⟨(R u48 Z2352 48),Z6540,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u127 Z3254 127),(R Z7641 u118 118),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u106 (R u74 Z503 74) 106),(R Z4584 u36 36),(R u106 (R u74 Z503 74) 106),(R u106 (R u74 Z503 74) 106)⟩,⟨(R u22 Z1515 22),(R Z5551 u38 38),(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R u49 Z2597 49),(R (R Z6788 u85 85) u108 108),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3553,(R (R Z7801 u104 104) u118 118),Z3553,Z3553⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4904 u76 76) u84 84),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1814,(R Z5765 u36 36),Z1814,Z1814⟩,⟨(R Z2881 u24 24),Z6979,(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4130,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),Z5110,(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96)⟩,⟨(R u106 (R u74 Z2172 74) 106),(R Z6310 u85 85),(R u106 (R u74 Z2172 74) 106),(R u106 (R u74 Z2172 74) 106)⟩,⟨(R Z3118 u108 108),(R Z7441 u85 85),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R Z296 u86 86),Z4414,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1399,(R (R Z5269 u36 36) u84 84),Z1399,Z1399⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6596 u118 118),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3271 63),(R Z7673 u108 108),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z584,Z4646,Z584,Z584⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5609 u36 36),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2656,(R Z6834 u108 108),Z2656,Z2656⟩,⟨Z3613,(R (R Z7835 u108 108) u118 118),Z3613,Z3613⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z4932 u76 76) u84 84),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1899,(R Z5802 u38 38),Z1899,Z1899⟩,⟨(R u113 Z2952 113),(R Z7022 u108 108),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3832⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z4186,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨Z1274,(R Z5147 u96 96),Z1274,Z1274⟩,⟨Z2229,Z6416,Z2229,Z2229⟩,⟨(R u127 Z3164 127),(R (R (R Z7469 u85 85) u104 104) u108 108),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4472 u96 96),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1418,(R Z5291 u84 84),Z1418,Z1418⟩,⟨(R u113 Z2527 113),(R (R Z6682 u108 108) u118 118),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3357,(R Z7710 u118 118),Z3357,Z3357⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4741 u36 36) u76 76),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5678 u38 38),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2697 u84 84),(R Z6866 u104 104),(R Z2697 u84 84),(R Z2697 u84 84)⟩,Z3645⟩,⟨⟨(R u22 (R u18 Z882 18) 22),(R (R Z4980 u76 76) u96 96),(R u22 (R u18 Z882 18) 22),(R u22 (R u18 Z882 18) 22)⟩,⟨Z1968,Z5980,Z1968,Z1968⟩,⟨Z2998,(R (R Z7305 u85 85) u118 118),Z2998,Z2998⟩,Z3879⟩⟩,⟨⟨⟨Z155,(R Z4230 u84 84),Z155,Z155⟩,⟨(R u74 Z1317 74),Z5190,(R u74 Z1317 74),(R u74 Z1317 74)⟩,⟨Z2304,Z6484,Z2304,Z2304⟩,⟨(R Z3225 u118 118),(R Z7573 u108 108),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u1 Z420 1),(R Z4532 u96 96),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1496,Z5530,Z1496,Z1496⟩,⟨(R u49 Z2543 49),(R Z6729 u118 118),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3488,(R (R Z7752 u104 104) u118 118),Z3488,Z3488⟩⟩,⟨⟨Z706,(R Z4782 u84 84),Z706,Z706⟩,⟨Z1761,(R (R Z5724 u38 38) u96 96),Z1761,Z1761⟩,⟨(R u63 Z2814 63),(R Z6934 u85 85),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3716⟩,⟨⟨(R u18 Z973 18),(R (R Z5013 u36 36) u76 76),(R u18 Z973 18),(R u18 Z973 18)⟩,⟨(R Z2002 u47 47),Z6054,(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u63 Z3024 63),(R Z7365 u108 108),(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z4042⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4086 u38 38) u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u22 (R u18 Z1094 18) 22),(R Z5056 u76 76),(R u22 (R u18 Z1094 18) 22),(R u22 (R u18 Z1094 18) 22)⟩,⟨(R u106 Z2112 106),(R Z6268 u104 104),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨Z3093,(R (R Z7427 u85 85) u104 104),Z3093,Z3093⟩⟩,⟨⟨(R u65 Z238 65),Z4368,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1381,(R (R Z5249 u38 38) u84 84),Z1381,Z1381⟩,⟨(R u106 Z2380 106),Z6556,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u127 Z3258 127),Z7648,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z512,(R Z4600 u38 38),Z512,Z512⟩,⟨Z1519,(R Z5558 u38 38),Z1519,Z1519⟩,⟨(R u49 Z2610 49),(R Z6811 u104 104),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3564,(R (R Z7818 u104 104) u108 108),Z3564,Z3564⟩⟩,⟨⟨(R u79 Z747 79),(R Z4915 u76 76),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1848,(R Z5776 u36 36),Z1848,Z1848⟩,⟨(R Z2885 u24 24),(R Z6987 u108 108),(R Z2885 u24 24),(R Z2885 u24 24)⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4142,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R Z5127 u96 96),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96)⟩,⟨(R u106 (R u74 Z2182 74) 106),(R Z6318 u85 85),(R u106 (R u74 Z2182 74) 106),(R u106 (R u74 Z2182 74) 106)⟩,⟨(R Z3122 u108 108),(R (R Z7446 u85 85) u104 104),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨Z300,(R Z4428 u96 96),Z300,Z300⟩,⟨Z1403,(R (R Z5275 u36 36) u84 84),Z1403,Z1403⟩,⟨(R u48 Z2471 48),Z6620,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨(R u127 Z3291 127),(R (R Z7680 u108 108) u118 118),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R Z588 u10 10),Z4686,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5623 u38 38),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2671 u36 36),Z6838,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3617,(R (R Z7848 u108 108) u118 118),Z3617,Z3617⟩⟩,⟨⟨(R u48 (R u15 Z765 15) 48),(R (R Z4955 u76 76) u96 96),(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨Z1906,(R Z5810 u38 38),Z1906,Z1906⟩,⟨(R u113 Z2958 113),(R Z7032 u118 118),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3849⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4200 u84 84),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1286,(R Z5152 u36 36),Z1286,Z1286⟩,⟨(R Z2237 u108 108),(R Z6442 u118 118),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3194,(R (R Z7474 u85 85) u108 108),Z3194,Z3194⟩⟩,⟨⟨(R Z374 u24 24),Z4494,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R (R Z1443 u76 76) u96 96),(R Z5304 u84 84),(R (R Z1443 u76 76) u96 96),(R (R Z1443 u76 76) u96 96)⟩,⟨(R u113 Z2531 113),(R Z6696 u118 118),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3397,(R Z7717 u104 104),Z3397,Z3397⟩⟩,⟨⟨(R u79 Z660 79),(R Z4749 u76 76),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1712,Z5701,Z1712,Z1712⟩,⟨(R u49 Z2706 49),(R Z6872 u118 118),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3663⟩,⟨⟨Z926,(R (R Z4991 u76 76) u96 96),Z926,Z926⟩,⟨(R (R Z1974 u104 104) u118 118),Z5992,(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨Z3004,(R Z7338 u108 108),Z3004,Z3004⟩,Z3883⟩⟩,⟨⟨⟨(R Z165 u36 36),(R Z4248 u84 84),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R u74 Z1324 74),(R (R Z5224 u84 84) u96 96),(R u74 Z1324 74),(R u74 Z1324 74)⟩,⟨(R Z2319 u47 47),Z6494,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R Z3229 u118 118),(R Z7583 u108 108),(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),(R Z4544 u96 96),(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨Z1501,(R Z5536 u96 96),Z1501,Z1501⟩,⟨(R u49 Z2547 49),Z6769,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3496,(R Z7764 u118 118),Z3496,Z3496⟩⟩,⟨⟨(R u74 Z714 74),Z4824,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R Z1788 u36 36),(R Z5745 u96 96),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u127 Z2837 127),(R Z6938 u85 85),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3729⟩,⟨⟨Z980,(R (R Z5019 u36 36) u76 76),Z980,Z980⟩,⟨(R Z2024 u104 104),Z6068,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u127 Z3045 127),(R (R Z7378 u104 104) u108 108),(R u127 Z3045 127),(R u127 Z3045 127)⟩,(R Z4052 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4098 u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1153 u24 24),(R Z5065 u84 84),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2121,Z6284,Z2121,Z2121⟩,⟨Z3097,(R (R Z7432 u85 85) u118 118),Z3097,Z3097⟩⟩,⟨⟨Z275,(R Z4380 u96 96),Z275,Z275⟩,⟨Z1390,(R (R (R Z5259 u38 38) u84 84) u96 96),Z1390,Z1390⟩,⟨Z2384,Z6568,Z2384,Z2384⟩,⟨(R u127 Z3263 127),(R Z7658 u118 118),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4614 u38 38),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1536,Z5576,Z1536,Z1536⟩,⟨(R u113 Z2624 113),(R Z6822 u104 104),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3575,(R (R Z7824 u104 104) u108 108),Z3575,Z3575⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4923 u76 76) u84 84),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R Z1866 u104 104) u108 108),(R Z5781 u36 36),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨Z2912,(R Z6999 u118 118),Z2912,Z2912⟩,Z3811⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),(R Z4154 u38 38),(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨(R Z1260 u17 17),Z5135,(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨Z2192,(R Z6336 u85 85),Z2192,Z2192⟩,⟨(R u63 Z3128 63),(R Z7452 u85 85),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z328 79),Z4440,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1407,(R (R Z5280 u38 38) u84 84),Z1407,Z1407⟩,⟨(R u49 Z2509 49),(R (R Z6636 u104 104) u108 108),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3318,(R Z7685 u118 118),Z3318,Z3318⟩⟩,⟨⟨Z618,Z4704,Z618,Z618⟩,⟨Z1629,(R Z5655 u96 96),Z1629,Z1629⟩,⟨Z2679,Z6844,Z2679,Z2679⟩,Z3632⟩,⟨⟨(R u79 Z786 79),(R (R Z4969 u36 36) u76 76),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1918,Z5826,Z1918,Z1918⟩,⟨(R Z2986 u42 42),(R Z7296 u85 85),(R Z2986 u42 42),(R Z2986 u42 42)⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4210 u84 84) u96 96),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1292,(R Z5157 u38 38),Z1292,Z1292⟩,⟨(R u48 Z2248 48),Z6456,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3199,(R (R Z7482 u85 85) u108 108),Z3199,Z3199⟩⟩,⟨⟨(R u88 Z382 88),Z4512,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1447,(R Z5311 u84 84),Z1447,Z1447⟩,⟨(R u113 Z2535 113),(R Z6712 u118 118),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3437,(R Z7726 u108 108),Z3437,Z3437⟩⟩,⟨⟨(R Z693 u10 10),(R Z4770 u84 84),(R Z693 u10 10),(R Z693 u10 10)⟩,⟨(R (R Z1736 u36 36) u42 42),(R (R Z5712 u36 36) u96 96),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u113 Z2743 113),(R Z6879 u118 118),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3686⟩,⟨⟨Z960,(R (R (R Z5003 u38 38) u76 76) u96 96),Z960,Z960⟩,⟨Z1978,(R Z6012 u108 108),Z1978,Z1978⟩,⟨(R u106 Z3008 106),Z7343,(R u106 Z3008 106),(R u106 Z3008 106)⟩,Z3998⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4322,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u74 Z1333 74),(R Z5229 u84 84),(R u74 Z1333 74),(R u74 Z1333 74)⟩,⟨Z2341,Z6512,Z2341,Z2341⟩,⟨(R u63 Z3238 63),(R Z7612 u104 104),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4552 u96 96),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1507,(R Z5541 u96 96),Z1507,Z1507⟩,⟨(R u49 (R u18 Z2551 18) 49),Z6776,(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,⟨Z3506,(R Z7774 u118 118),Z3506,Z3506⟩⟩,⟨⟨Z721,(R (R Z4859 u36 36) u38 38),Z721,Z721⟩,⟨Z1798,(R (R Z5753 u36 36) u38 38),Z1798,Z1798⟩,⟨(R u127 Z2847 127),(R Z6943 u85 85),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3756⟩,⟨⟨Z990,(R (R Z5024 u38 38) u76 76),Z990,Z990⟩,⟨Z2029,(R Z6084 u108 108),Z2029,Z2029⟩,⟨(R u127 Z3056 127),(R Z7383 u108 108),(R u127 Z3056 127),(R u127 Z3056 127)⟩,(R Z4064 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4114 u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u88 Z1165 88),(R Z5072 u84 84),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R u106 Z2168 106),(R Z6300 u85 85),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨Z3108,(R Z7436 u85 85),Z3108,Z3108⟩⟩,⟨⟨Z286,Z4398,Z286,Z286⟩,⟨Z1395,(R (R Z5265 u84 84) u96 96),Z1395,Z1395⟩,⟨Z2394,(R Z6584 u108 108),Z2394,Z2394⟩,⟨(R u63 (R u48 Z3267 48) 63),(R Z7669 u104 104),(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩,⟨⟨(R u79 Z556 79),Z4628,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1549 u96 96),(R (R Z5598 u36 36) u96 96),(R Z1549 u96 96),(R Z1549 u96 96)⟩,⟨(R u113 Z2635 113),(R Z6827 u118 118),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3589,(R Z7829 u104 104),Z3589,Z3589⟩⟩,⟨⟨(R u79 Z755 79),(R (R (R Z4927 u36 36) u76 76) u84 84),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R (R Z1870 u104 104) u108 108),(R Z5790 u38 38),(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨(R u49 Z2932 49),(R Z7014 u118 118),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3826⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z4170,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z1265,(R (R Z5139 u38 38) u96 96),Z1265,Z1265⟩,⟨(R Z2211 u47 47),Z6402,(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨(R u127 Z3153 127),(R (R Z7459 u85 85) u118 118),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z340 79),Z4464,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1411,(R Z5286 u84 84),Z1411,Z1411⟩,⟨(R u49 Z2518 49),Z6664,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3328,Z7701,Z3328,Z3328⟩⟩,⟨⟨(R u79 Z645 79),Z4732,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5667 u36 36),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2687,(R Z6854 u118 118),Z2687,Z2687⟩,Z3639⟩,⟨⟨(R u22 (R u18 Z875 18) 22),(R Z4974 u76 76),(R u22 (R u18 Z875 18) 22),(R u22 (R u18 Z875 18) 22)⟩,⟨Z1923,Z5902,Z1923,Z1923⟩,⟨Z2992,(R (R Z7300 u85 85) u104 104),Z2992,Z2992⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4216 u36 36) u84 84),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u18 Z1303 18),(R Z5163 u38 38),(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨(R (R Z2266 u36 36) u42 42),Z6472,(R (R Z2266 u36 36) u42 42),(R (R Z2266 u36 36) u42 42)⟩,⟨Z3210,(R Z7487 u85 85),Z3210,Z3210⟩⟩,⟨⟨(R u88 Z393 88),(R (R Z4520 u38 38) u96 96),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1480,(R (R Z5464 u36 36) u38 38),Z1480,Z1480⟩,⟨(R u113 Z2539 113),Z6722,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3458,(R Z7739 u118 118),Z3458,Z3458⟩⟩,⟨⟨(R Z697 u10 10),(R Z4776 u84 84),(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u106 Z1753 106),(R (R Z5717 u38 38) u96 96),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u22 Z2768 22),(R Z6917 u85 85),(R u22 Z2768 22),(R u22 Z2768 22)⟩,Z3696⟩,⟨⟨(R Z966 u84 84),(R (R Z5009 u76 76) u96 96),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1990,Z6028,Z1990,Z1990⟩,⟨Z3013,Z7352,Z3013,Z3013⟩,(R Z4010 u36 36)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R Z4332 u36 36),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1364,(R Z5234 u84 84),Z1364,Z1364⟩,⟨Z2345,(R Z6526 u118 118),Z2345,Z2345⟩,⟨(R u127 Z3250 127),(R Z7636 u104 104),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u74 Z491 74),(R Z4560 u36 36),(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R u22 Z1511 22),(R Z5546 u36 36),(R u22 Z1511 22),(R u22 Z1511 22)⟩,⟨(R (R Z2593 u82 82) u118 118),(R Z6783 u85 85),(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3531,(R Z7790 u108 108),Z3531,Z3531⟩⟩,⟨⟨(R u15 Z731 15),(R Z4866 u36 36),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1809,(R (R Z5759 u36 36) u38 38),Z1809,Z1809⟩,⟨Z2855,Z6973,Z2855,Z2855⟩,Z3761⟩,⟨⟨(R u22 Z1032 22),(R Z5030 u76 76),(R u22 Z1032 22),(R u22 Z1032 22)⟩,⟨(R u48 Z2050 48),(R Z6234 u85 85),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u127 Z3063 127),Z7392,(R u127 Z3063 127),(R u127 Z3063 127)⟩,(R Z4070 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4080 u76 76) u96 96),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u22 Z1084 22),(R Z5049 u76 76),(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨(R Z2107 u42 42),Z6256,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3086,(R Z7423 u85 85),Z3086,Z3086⟩⟩,⟨⟨(R u65 Z225 65),Z4362,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1375,(R Z5245 u84 84),Z1375,Z1375⟩,⟨Z2358,(R Z6544 u104 104),Z2358,Z2358⟩,⟨(R u127 Z3255 127),Z7642,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u106 (R u74 Z504 74) 106),(R Z4590 u38 38),(R u106 (R u74 Z504 74) 106),(R u106 (R u74 Z504 74) 106)⟩,⟨Z1516,(R Z5553 u38 38),Z1516,Z1516⟩,⟨(R u49 Z2598 49),(R Z6789 u85 85),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3559,(R (R Z7810 u108 108) u118 118),Z3559,Z3559⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4910 u76 76) u96 96),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1815,(R Z5766 u36 36),Z1815,Z1815⟩,⟨(R Z2882 u24 24),(R Z6980 u118 118),(R Z2882 u24 24),(R Z2882 u24 24)⟩,Z3769⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4136,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),Z5113,(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R u106 Z2179 106),(R Z6312 u85 85),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨Z3119,(R (R Z7442 u85 85) u118 118),Z3119,Z3119⟩⟩,⟨⟨(R Z297 u86 86),Z4416,(R Z297 u86 86),(R Z297 u86 86)⟩,⟨Z1400,(R (R Z5271 u36 36) u84 84),Z1400,Z1400⟩,⟨(R u48 Z2465 48),Z6600,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨(R u63 (R u48 Z3272 48) 63),(R Z7676 u118 118),(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩,⟨⟨Z585,Z4648,Z585,Z585⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5611 u36 36),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2665,Z6835,Z2665,Z2665⟩,⟨Z3614,(R Z7836 u108 108),Z3614,Z3614⟩⟩,⟨⟨(R u48 (R u15 Z762 15) 48),(R (R Z4934 u76 76) u84 84),(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨Z1900,(R Z5805 u38 38),Z1900,Z1900⟩,⟨(R u113 Z2953 113),(R Z7027 u108 108),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3842⟩⟩,⟨⟨⟨Z88,Z4188,Z88,Z88⟩,⟨Z1282,(R (R Z5148 u36 36) u38 38),Z1282,Z1282⟩,⟨Z2230,Z6428,Z2230,Z2230⟩,⟨(R u127 Z3165 127),(R (R Z7471 u85 85) u104 104),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z353,(R Z4474 u36 36),Z353,Z353⟩,⟨Z1424,(R Z5300 u84 84),Z1424,Z1424⟩,⟨(R u113 Z2528 113),(R (R Z6684 u108 108) u118 118),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3359,(R Z7714 u104 104),Z3359,Z3359⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4742 u38 38) u76 76),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5679 u38 38),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2698 u84 84),(R (R Z6867 u104 104) u118 118),(R Z2698 u84 84),(R Z2698 u84 84)⟩,Z3647⟩,⟨⟨(R u18 (R Z888 u17 17) 18),(R (R Z4981 u36 36) u76 76),(R u18 (R Z888 u17 17) 18),(R u18 (R Z888 u17 17) 18)⟩,⟨(R (R Z1971 u104 104) u118 118),Z5982,(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u106 Z3001 106),Z7332,(R u106 Z3001 106),(R u106 Z3001 106)⟩,Z3880⟩⟩,⟨⟨⟨Z158,(R Z4234 u84 84),Z158,Z158⟩,⟨Z1318,(R (R Z5212 u36 36) u84 84),Z1318,Z1318⟩,⟨Z2314,(R Z6488 u118 118),Z2314,Z2314⟩,⟨Z3226,Z7574,Z3226,Z3226⟩⟩,⟨⟨(R u1 Z424 1),(R Z4534 u96 96),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R Z1497 u85 85),(R (R Z5532 u36 36) u96 96),(R Z1497 u85 85),(R Z1497 u85 85)⟩,⟨(R u49 Z2544 49),(R Z6764 u85 85),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3489,(R Z7754 u108 108),Z3489,Z3489⟩⟩,⟨⟨(R u74 Z708 74),(R Z4783 u84 84),(R u74 Z708 74),(R u74 Z708 74)⟩,⟨Z1765,(R Z5730 u96 96),Z1765,Z1765⟩,⟨(R u63 Z2815 63),(R Z6935 u85 85),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3719⟩,⟨⟨(R u18 Z974 18),(R (R Z5015 u36 36) u76 76),(R u18 Z974 18),(R u18 Z974 18)⟩,⟨(R Z2003 u47 47),Z6056,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u63 Z3025 63),(R Z7368 u118 118),(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z4046⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),(R (R Z4088 u38 38) u76 76),(R (R u1 Z18 1) u17 17),(R (R u1 Z18 1) u17 17)⟩,⟨(R u22 (R u18 Z1095 18) 22),(R (R Z5062 u84 84) u96 96),(R u22 (R u18 Z1095 18) 22),(R u22 (R u18 Z1095 18) 22)⟩,⟨(R u106 Z2113 106),Z6272,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨Z3094,(R (R Z7429 u85 85) u108 108),Z3094,Z3094⟩⟩,⟨⟨(R Z244 u85 85),Z4370,(R Z244 u85 85),(R Z244 u85 85)⟩,⟨Z1387,(R Z5255 u84 84),Z1387,Z1387⟩,⟨(R u106 Z2381 106),Z6560,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R u127 Z3259 127),(R Z7650 u118 118),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z513 15),(R Z4602 u38 38),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u22 Z1520 22),Z5564,(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u113 Z2621 113),(R Z6816 u118 118),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3566,(R (R Z7821 u104 104) u118 118),Z3566,Z3566⟩⟩,⟨⟨(R u79 Z748 79),(R Z4916 u76 76),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1854,(R Z5777 u36 36),Z1854,Z1854⟩,⟨(R u88 Z2892 88),Z6988,(R u88 Z2892 88),(R u88 Z2892 88)⟩,Z3797⟩⟩,⟨⟨⟨Z35,Z4144,Z35,Z35⟩,⟨Z1235,(R Z5128 u36 36),Z1235,Z1235⟩,⟨(R (R u106 Z2183 106) u108 108),(R (R Z6322 u85 85) u104 104),(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,⟨(R Z3123 u108 108),(R (R Z7448 u85 85) u108 108),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4432 u36 36),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1404,(R (R Z5276 u36 36) u84 84),Z1404,Z1404⟩,⟨(R u48 (R Z2477 u47 47) 48),(R Z6622 u118 118),(R u48 (R Z2477 u47 47) 48),(R u48 (R Z2477 u47 47) 48)⟩,⟨(R u127 Z3292 127),(R Z7681 u108 108),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R Z589 u10 10),Z4688,(R Z589 u10 10),(R Z589 u10 10)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5641,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2672 u36 36),Z6839,(R Z2672 u36 36),(R Z2672 u36 36)⟩,Z3618⟩,⟨⟨(R u15 Z766 15),(R (R Z4957 u38 38) u76 76),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1907,(R Z5814 u38 38),Z1907,Z1907⟩,⟨Z2961,(R Z7034 u118 118),Z2961,Z2961⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4202 u84 84),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1287,(R Z5154 u36 36),Z1287,Z1287⟩,⟨(R Z2238 u108 108),(R Z6444 u118 118),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3195,(R (R Z7479 u85 85) u108 108),Z3195,Z3195⟩⟩,⟨⟨(R Z377 u24 24),Z4502,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨(R (R Z1444 u76 76) u84 84),(R Z5305 u84 84),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R u113 Z2532 113),Z6700,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3399,(R Z7718 u108 108),Z3399,Z3399⟩⟩,⟨⟨Z669,(R Z4751 u84 84),Z669,Z669⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z5708 u36 36) u38 38) u96 96),(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨(R u49 Z2707 49),(R Z6875 u108 108),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3665⟩,⟨⟨Z934,(R (R Z4993 u38 38) u76 76),Z934,Z934⟩,⟨(R Z1975 u118 118),Z5996,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u106 Z3005 106),Z7339,(R u106 Z3005 106),(R u106 Z3005 106)⟩,Z3885⟩⟩,⟨⟨⟨(R Z167 u36 36),(R Z4250 u84 84),(R Z167 u36 36),(R Z167 u36 36)⟩,⟨(R u74 Z1326 74),(R (R Z5225 u36 36) u84 84),(R u74 Z1326 74),(R u74 Z1326 74)⟩,⟨(R Z2321 u47 47),Z6496,(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨(R u63 Z3233 63),Z7587,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u74 (R u65 Z440 65) 74),(R Z4546 u96 96),(R u74 (R u65 Z440 65) 74),(R u74 (R u65 Z440 65) 74)⟩,⟨(R u22 Z1502 22),(R Z5537 u96 96),(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R u49 (R u18 Z2548 18) 49),(R Z6772 u104 104),(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,⟨Z3498,Z7765,Z3498,Z3498⟩⟩,⟨⟨(R u74 Z715 74),(R (R Z4849 u36 36) u96 96),(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R Z1789 u36 36),(R Z5750 u96 96),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u127 Z2840 127),(R (R Z6939 u85 85) u104 104),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3733⟩,⟨⟨(R u18 Z984 18),(R (R Z5020 u36 36) u76 76),(R u18 Z984 18),(R u18 Z984 18)⟩,⟨(R Z2025 u104 104),Z6072,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u127 Z3049 127),(R Z7380 u104 104),(R u127 Z3049 127),(R u127 Z3049 127)⟩,(R (R Z4054 u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4100 u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1154 u24 24),(R Z5068 u84 84),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2122,(R Z6286 u118 118),Z2122,Z2122⟩,⟨Z3099,(R Z7433 u85 85),Z3099,Z3099⟩⟩,⟨⟨Z277,(R Z4384 u36 36),Z277,Z277⟩,⟨Z1392,(R (R Z5260 u84 84) u96 96),Z1392,Z1392⟩,⟨(R u106 Z2391 106),Z6572,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3264,(R Z7662 u108 108),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z550 79),(R Z4616 u38 38),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1545,Z5579,Z1545,Z1545⟩,⟨(R u113 Z2632 113),(R Z6824 u108 108),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3578,(R (R (R Z7825 u104 104) u108 108) u118 118),Z3578,Z3578⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4924 u76 76) u84 84),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1867 u104 104),(R Z5782 u36 36),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u49 Z2914 49),Z7006,(R u49 Z2914 49),(R u49 Z2914 49)⟩,Z3813⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4158,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1261 u17 17),Z5136,(R Z1261 u17 17),(R Z1261 u17 17)⟩,⟨Z2193,(R (R Z6342 u85 85) u118 118),Z2193,Z2193⟩,⟨(R u63 Z3140 63),(R Z7453 u85 85),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z331 79),Z4446,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1408,(R (R Z5282 u38 38) u84 84),Z1408,Z1408⟩,⟨(R u49 Z2511 49),(R Z6644 u104 104),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3320,(R Z7687 u118 118),Z3320,Z3320⟩⟩,⟨⟨(R u15 Z621 15),Z4706,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1630 u24 24),(R Z5660 u96 96),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2681,(R Z6846 u118 118),Z2681,Z2681⟩,Z3633⟩,⟨⟨(R (R (R Z810 u76 76) u96 96) u112 112),(R (R Z4970 u38 38) u76 76),(R (R (R Z810 u76 76) u96 96) u112 112),(R (R (R Z810 u76 76) u96 96) u112 112)⟩,⟨Z1919,Z5855,Z1919,Z1919⟩,⟨(R Z2989 u42 42),(R Z7297 u85 85),(R Z2989 u42 42),(R Z2989 u42 42)⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4211 u84 84) u96 96),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u18 Z1293 18),(R Z5159 u38 38),(R u18 Z1293 18),(R u18 Z1293 18)⟩,⟨(R u48 Z2249 48),Z6460,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3200,(R Z7483 u85 85),Z3200,Z3200⟩⟩,⟨⟨(R u88 Z385 88),(R (R Z4514 u36 36) u96 96),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1470,(R Z5312 u84 84),Z1470,Z1470⟩,⟨(R u113 Z2536 113),(R Z6716 u85 85),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3451,(R Z7728 u118 118),Z3451,Z3451⟩⟩,⟨⟨(R Z694 u10 10),(R (R Z4773 u84 84) u96 96),(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R (R Z1737 u38 38) u42 42),(R (R Z5714 u36 36) u96 96),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R (R Z2750 u85 85) u118 118),(R Z6881 u118 118),(R (R Z2750 u85 85) u118 118),(R (R Z2750 u85 85) u118 118)⟩,Z3689⟩,⟨⟨Z961,(R (R Z5004 u76 76) u96 96),Z961,Z961⟩,⟨Z1981,Z6020,Z1981,Z1981⟩,⟨Z3009,(R Z7348 u108 108),Z3009,Z3009⟩,Z4002⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4326 u96 96),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R Z1336 u82 82),(R Z5230 u84 84),(R Z1336 u82 82),(R Z1336 u82 82)⟩,⟨Z2342,(R Z6514 u108 108),Z2342,Z2342⟩,⟨(R u63 (R Z3247 u47 47) 63),(R (R Z7613 u104 104) u108 108),(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4554 u36 36) u38 38),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u22 Z1508 22),(R (R Z5542 u36 36) u38 38),(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R u113 Z2569 113),(R Z6777 u118 118),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3510,(R (R Z7780 u104 104) u118 118),Z3510,Z3510⟩⟩,⟨⟨(R u15 Z726 15),(R Z4860 u36 36),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1799,(R (R Z5755 u36 36) u38 38),Z1799,Z1799⟩,⟨(R u127 Z2849 127),(R (R Z6944 u85 85) u118 118),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3758⟩,⟨⟨(R Z995 u24 24),(R (R Z5026 u38 38) u76 76),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R u48 Z2038 48),Z6092,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u127 Z3057 127),(R Z7389 u108 108),(R u127 Z3057 127),(R u127 Z3057 127)⟩,(R Z4066 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4116 u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1181 u85 85),(R Z5093 u38 38),(R Z1181 u85 85),(R Z1181 u85 85)⟩,⟨(R u106 (R u74 Z2169 74) 106),(R Z6302 u85 85),(R u106 (R u74 Z2169 74) 106),(R u106 (R u74 Z2169 74) 106)⟩,⟨Z3110,(R (R Z7437 u85 85) u104 104),Z3110,Z3110⟩⟩,⟨⟨Z288,Z4399,Z288,Z288⟩,⟨Z1396,(R (R Z5266 u84 84) u96 96),Z1396,Z1396⟩,⟨(R Z2398 u112 112),Z6588,(R Z2398 u112 112),(R Z2398 u112 112)⟩,⟨(R u63 Z3268 63),(R Z7670 u104 104),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z557 79),Z4630,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R (R Z1550 u86 86) u96 96),(R (R Z5599 u38 38) u96 96),(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R u113 Z2636 113),Z6828,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3591,(R (R Z7830 u104 104) u118 118),Z3591,Z3591⟩⟩,⟨⟨(R u79 Z757 79),(R (R (R Z4928 u38 38) u76 76) u84 84),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1871,(R Z5791 u38 38),Z1871,Z1871⟩,⟨(R u113 Z2940 113),(R (R Z7017 u104 104) u108 108),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4172,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1267,(R Z5140 u96 96),Z1267,Z1267⟩,⟨(R Z2212 u47 47),Z6404,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u127 Z3154 127),(R (R Z7463 u85 85) u108 108),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z341 79),Z4466,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1412,(R Z5287 u84 84),Z1412,Z1412⟩,⟨(R u49 (R Z2524 u17 17) 49),(R Z6668 u118 118),(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨Z3351,(R Z7703 u118 118),Z3351,Z3351⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4734 u76 76) u84 84),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5670 u36 36),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2690,(R Z6858 u108 108),Z2690,Z2690⟩,Z3641⟩,⟨⟨(R u22 (R u18 Z876 18) 22),(R Z4976 u76 76),(R u22 (R u18 Z876 18) 22),(R u22 (R u18 Z876 18) 22)⟩,⟨Z1955,Z5942,Z1955,Z1955⟩,⟨(R u106 Z2994 106),(R (R Z7302 u85 85) u108 108),(R u106 Z2994 106),(R u106 Z2994 106)⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4218 u38 38) u84 84),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u18 Z1306 18),(R Z5164 u38 38),(R u18 Z1306 18),(R u18 Z1306 18)⟩,⟨Z2295,(R Z6474 u108 108),Z2295,Z2295⟩,⟨Z3213,(R (R Z7488 u85 85) u118 118),Z3213,Z3213⟩⟩,⟨⟨(R u88 Z396 88),(R Z4522 u96 96),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1483,(R Z5510 u96 96),Z1483,Z1483⟩,⟨(R u113 Z2540 113),(R Z6724 u104 104),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3460,(R Z7743 u108 108),Z3460,Z3460⟩⟩,⟨⟨(R u74 Z702 74),(R Z4778 u84 84),(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u106 Z1755 106),(R (R Z5720 u38 38) u96 96),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R Z2774 u38 38),Z6920,(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3697⟩,⟨⟨(R Z967 u84 84),(R (R Z5010 u76 76) u96 96),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1993,Z6040,Z1993,Z1993⟩,⟨Z3018,(R Z7357 u108 108),Z3018,Z3018⟩,(R Z4012 u36 36)⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R Z4334 u38 38),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1366,(R (R Z5236 u84 84) u96 96),Z1366,Z1366⟩,⟨Z2347,(R Z6528 u118 118),Z2347,Z2347⟩,⟨(R u127 Z3251 127),(R Z7638 u108 108),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u106 (R u74 Z492 74) 106),(R Z4566 u36 36),(R u106 (R u74 Z492 74) 106),(R u106 (R u74 Z492 74) 106)⟩,⟨Z1512,(R Z5548 u36 36),Z1512,Z1512⟩,⟨Z2594,(R Z6784 u85 85),Z2594,Z2594⟩,⟨Z3536,(R Z7792 u118 118),Z3536,Z3536⟩⟩,⟨⟨(R u15 Z732 15),(R Z4870 u38 38),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1810,(R (R Z5760 u36 36) u38 38),Z1810,Z1810⟩,⟨Z2859,(R Z6975 u104 104),Z2859,Z2859⟩,Z3762⟩,⟨⟨(R Z1049 u17 17),(R Z5033 u76 76),(R Z1049 u17 17),(R Z1049 u17 17)⟩,⟨(R (R Z2053 u36 36) u38 38),(R Z6236 u85 85),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨Z3068,(R Z7393 u118 118),Z3068,Z3068⟩,(R Z4072 u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31344 ok31344)
