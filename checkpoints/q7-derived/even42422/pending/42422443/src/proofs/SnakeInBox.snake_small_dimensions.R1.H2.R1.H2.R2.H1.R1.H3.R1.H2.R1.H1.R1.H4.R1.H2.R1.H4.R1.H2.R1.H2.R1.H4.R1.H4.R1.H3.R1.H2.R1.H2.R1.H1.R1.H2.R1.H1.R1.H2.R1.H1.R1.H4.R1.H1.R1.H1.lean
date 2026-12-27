import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1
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
private def s26059 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 95668451147822) (lf 90117) (lf 90117)) (node (lf 102815948431499) (lf 8855256906177794457646) (lf 102815948431499) (lf 102815948431499)) (node (lf 134704470319301) (lf 12348325900) (lf 134704470319301) (lf 134704470319301)) (node (lf 16846315707) (lf 107764488110128) (lf 16846315707) (lf 16846315707))) (node (node (lf 1171471) (lf 7822203192758487072784) (lf 1171471) (lf 1171471)) (node (lf 62125695639569) (lf 105013292859412) (lf 62125695639569) (lf 62125695639569)) (node (lf 121510733455517) (lf 801722100888141844) (lf 121510733455517) (lf 121510733455517)) (node (lf 3252619) (lf 9003001997752602951730) (lf 3252619) (lf 3252619))) (node (node (lf 14429905047) (lf 1135023662652096536) (lf 14429905047) (lf 14429905047)) (node (lf 138001394393259) (lf 120959097700444) (lf 138001394393259) (lf 138001394393259)) (node (lf 8121032807) (lf 118757188763668) (lf 8121032807) (lf 8121032807)) (node (lf 3162443) (lf 118760409989188) (lf 3162443) (lf 3162443))) (node (node (lf 1318945) (lf 9297942731852075089960) (lf 1318945) (lf 1318945)) (node (lf 7047012421) (lf 7248150536) (lf 7047012421) (lf 7047012421)) (node (lf 68727597867123) (lf 891820483057057828) (lf 68727597867123) (lf 68727597867123)) (lf 756683904920084496))) (node (node (node (lf 1597587) (lf 1080981571400237142) (lf 1597587) (lf 1597587)) (node (lf 33538124898317) (lf 1080959575597514798) (lf 33538124898317) (lf 33538124898317)) (node (lf 9002984002601856041108) (lf 118758664650764) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 141304224719037) (lf 945863679390810160) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 13892968591) (lf 9150539902853831098384) (lf 13892968591) (lf 13892968591)) (node (lf 4094058517) (lf 860285396503117862) (lf 4094058517) (lf 4094058517)) (node (lf 1585337444088922204) (lf 801722100888240148) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 3473689) (lf 990900782021443654) (lf 3473689) (lf 3473689))) (node (node (lf 12550643867) (lf 6715389547731715719196) (lf 12550643867) (lf 12550643867)) (node (lf 68723570860061) (lf 6979420168) (lf 68723570860061) (lf 68723570860061)) (node (lf 68727060930661) (lf 91266713174052) (lf 68727060930661) (lf 68727060930661)) (node (lf 3359067) (lf 1098987168515031110) (lf 3359067) (lf 3359067))) (node (node (lf 1368227) (lf 1080956277062631464) (lf 1368227) (lf 1368227)) (node (lf 1810629) (lf 12348915720) (lf 1810629) (lf 1810629)) (node (lf 1135043461982863588) (lf 120960775323684) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 117660831105048))) (node (node (node (lf 4765048839) (lf 6198808649475800924176) (lf 4765048839) (lf 4765048839)) (node (lf 12617883818) (lf 8855392031758801862734) (lf 12617883818) (lf 12617883818)) (node (lf 136903762043093) (lf 97863514603532) (lf 136903762043093) (lf 136903762043093)) (node (lf 2105595) (lf 120960775323696) (lf 2105595) (lf 2105595))) (node (node (lf 12013707411) (lf 927827290380009496) (lf 12013707411) (lf 12013707411)) (node (lf 1396146124410372118) (lf 108864469516336) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 1892547) (lf 972875385979420692) (lf 1892547) (lf 1892547)) (node (lf 3227943) (lf 134152767570024) (lf 3227943) (lf 3227943))) (node (node (lf 121506572230805) (lf 7822257242551085383708) (lf 121506572230805) (lf 121506572230805)) (node (lf 138551150198940) (lf 91262015537160) (lf 138551150198940) (lf 138551150198940)) (node (lf 16175194287) (lf 14495907876) (lf 16175194287) (lf 16175194287)) (node (lf 3178857) (lf 14496399464) (lf 3178857) (lf 3178857))) (node (node (lf 6715398561535624495238) (lf 7822239236948668891180) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 16107815056) (lf 1098986069003108360) (lf 16107815056) (lf 16107815056)) (node (lf 16577880279) (lf 1098969576328527910) (lf 16577880279) (lf 16577880279)) (lf 1134996726765027356))) (node (node (node (lf 1812045835) (lf 756683908678221840) (lf 1812045835) (lf 1812045835)) (node (lf 1071961176664227982) (lf 107764957872136) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 9224371956933029609626) (lf 107759119400972) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8658067553) (lf 846774593728774194) (lf 8658067553) (lf 8658067553))) (node (node (lf 117108525670533) (lf 94564442800152) (lf 117108525670533) (lf 117108525670533)) (node (lf 16644513974) (lf 882810542942093372) (lf 16644513974) (lf 16644513974)) (node (lf 7852564549) (lf 846758100785922068) (lf 7852564549) (lf 7852564549)) (node (lf 3391803) (lf 1098997068951617596) (lf 3391803) (lf 3391803))) (node (node (lf 188431) (lf 6715389554328785485864) (lf 188431) (lf 188431)) (node (lf 1663171) (lf 91266444738568) (lf 1663171) (lf 1663171)) (node (lf 13577380161132188991536) (lf 107764488110116) (lf 13577380161132188991536) (lf 13577380161132188991536)) (lf 3277173)) (node (node (lf 10920688686960707141640) (lf 954857685445673004) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 51132995624981) (lf 7248609288) (lf 51132995624981) (lf 51132995624981)) (node (lf 136905641107641) (lf 972880885014036522) (lf 136905641107641) (lf 136905641107641)) (lf 819749701120606252)))) (node (node (node (node (lf 1138821) (lf 1135014320159031342) (lf 1138821) (lf 1138821)) (node (lf 8633913991695816810658) (lf 9297996778346138517550) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 134705007239381) (lf 14495809548) (lf 134705007239381) (lf 134705007239381)) (node (lf 9298289549712696230074) (lf 120958627840048) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 5301739535) (lf 8855220860888101011472) (lf 5301739535) (lf 5301739535)) (node (lf 3959873587) (lf 118760074805268) (lf 3959873587) (lf 3959873587)) (node (lf 16980353237) (lf 891794094777729044) (lf 16980353237) (lf 16980353237)) (node (lf 3318163) (lf 882808893406216252) (lf 3318163) (lf 3318163))) (node (node (lf 1261025489527685140) (lf 131948912312344) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 9224227824150620029098) (lf 134153237332076) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 108807751488355205487820840) (lf 990873289130475540) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3342667) (lf 107759388131396) (lf 3342667) (lf 3342667))) (node (node (lf 2214797329) (lf 837761896110571560) (lf 2214797329) (lf 2214797329)) (node (lf 180326886834184) (lf 891810587452260360) (lf 180326886834184) (lf 180326886834184)) (node (lf 8389599349) (lf 1098986069003108388) (lf 8389599349) (lf 8389599349)) (lf 878297594512916496))) (node (node (node (lf 1409359877) (lf 138551552344160) (lf 1409359877) (lf 1409359877)) (node (lf 26941055082509) (lf 9298239972726016966702) (lf 26941055082509) (lf 26941055082509)) (node (lf 12618104422856248573974) (lf 12348424204) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 1153060609606975676) (lf 107759387836464) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 82208726765350394861289480) (lf 981863890047156240) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 7852154901) (lf 105014501376038) (lf 7852154901) (lf 7852154901)) (node (lf 876645) (lf 891794094777827348) (lf 876645) (lf 876645)) (node (lf 3490077) (lf 111063023321162) (lf 3490077) (lf 3490077))) (node (node (lf 12550627467) (lf 8043555121041219354652) (lf 12550627467) (lf 12550627467)) (node (lf 4094009373) (lf 747678904554258440) (lf 4094009373) (lf 4094009373)) (node (lf 13429734148749317144620) (lf 846770192460890148) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3318163) (lf 111057923014730) (lf 3318163) (lf 3318163))) (node (node (lf 88255274378863047984037892) (lf 9298239969427482083368) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12322920488879339913230) (lf 909830483788398600) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 1135043461982748884) (lf 120953259130916) (lf 1135043461982748884) (lf 1135043461982748884)) (lf 136352529055768))) (node (node (node (lf 13355901063) (lf 8043483056850111528976) (lf 13355901063) (lf 13355901063)) (node (lf 25841409253391) (lf 8855419056655101018196) (lf 25841409253391) (lf 25841409253391)) (node (lf 16644776150) (lf 107764488110092) (lf 16644776150) (lf 16644776150)) (node (lf 2105535) (lf 120953259130928) (lf 2105535) (lf 2105535))) (node (node (lf 14161436819) (lf 1080949679992307736) (lf 14161436819) (lf 14161436819)) (node (lf 101717107957911) (lf 12818645040) (lf 101717107957911) (lf 101717107957911)) (node (lf 1925283) (lf 9002812830075578630164) (lf 1925283) (lf 1925283)) (node (lf 3244331) (lf 882808888037507132) (lf 3244331) (lf 3244331))) (node (node (lf 121508719763613) (lf 7896161312436369653788) (lf 121508719763613) (lf 121508719763613)) (node (lf 1564847) (lf 12348325896) (lf 1564847) (lf 1564847)) (node (lf 16040911023) (lf 134148203610148) (lf 16040911023) (lf 16040911023)) (node (lf 3178861) (lf 1098999263142936668) (lf 3178861) (lf 3178861))) (node (node (lf 8486322024707295297670) (lf 8855256905078282829868) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 133605092925651) (lf 1098987168514752520) (lf 133605092925651) (lf 133605092925651)) (node (lf 16577650871) (lf 846767996390572070) (lf 16577650871) (lf 16577650871)) (lf 878297596123529256))) (node (node (node (lf 11476787339) (lf 6420241635954756255760) (lf 11476787339) (lf 11476787339)) (node (lf 26941189365777) (lf 12818645000) (lf 26941189365777) (lf 26941189365777)) (node (lf 68725987057755) (lf 108858631045132) (lf 68725987057755) (lf 68725987057755)) (node (lf 1056889) (lf 882803390479368242) (lf 1056889) (lf 1056889))) (node (node (lf 954848892909928580) (lf 927837185984806936) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1531963) (lf 945863686705791044) (lf 1531963) (lf 1531963)) (node (lf 16376438980) (lf 972885281584218132) (lf 16376438980) (lf 16376438980)) (node (lf 3408193) (lf 103361341620284) (lf 3408193) (lf 3408193))) (node (node (lf 1319055) (lf 7895981175048344272936) (lf 1319055) (lf 1319055)) (node (lf 15369674949) (lf 93465468026888) (lf 15369674949) (lf 15369674949)) (node (lf 7718199347) (lf 12348882980) (lf 7718199347) (lf 7718199347)) (lf 3449251)) (node (node (lf 12349415590) (lf 963864884700430380) (lf 12349415590) (lf 12349415590)) (node (lf 64327672045637) (lf 81367081844748) (lf 64327672045637) (lf 64327672045637)) (node (lf 1121531563521802424) (lf 891806191956049962) (lf 1121531563521802424) (lf 1121531563521802424)) (lf 927836092177694764)))) (node (node (node (node (lf 1138823) (lf 1080971125435793466) (lf 1138823) (lf 1138823)) (node (lf 1417261) (lf 8855392014166615818286) (lf 1417261) (lf 1417261)) (node (lf 134704738771093) (lf 134148203511820) (lf 134704738771093) (lf 134704738771093)) (node (lf 68727329235005) (lf 882808885621522480) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 9731956875) (lf 819734303461523472) (lf 9731956875) (lf 9731956875)) (node (lf 102816619585683) (lf 12818186276) (lf 102816619585683) (lf 102816619585683)) (node (lf 1135028616763703452) (lf 81370840072212) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 3293453) (lf 1098981675520393276) (lf 3293453) (lf 3293453))) (node (node (lf 1269787) (lf 6420223628153316507676) (lf 1269787) (lf 1269787)) (node (lf 1548349) (lf 3221323784) (lf 1548349) (lf 1548349)) (node (lf 7181262891) (lf 91262686642212) (lf 7181262891) (lf 7181262891)) (node (lf 3490127) (lf 909835983359918150) (lf 3490127) (lf 3490127))) (node (node (lf 6509830161) (lf 954855486422417448) (lf 6509830161) (lf 6509830161)) (node (lf 12175328519691862294538) (lf 1098976173398310920) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 112434676557187077582389332) (lf 1098987168514752548) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (lf 107212852920344))) (node (node (node (lf 4630618117) (lf 756683904919994384) (lf 4630618117) (lf 4630618117)) (node (lf 59926672416781) (lf 963870382258569270) (lf 59926672416781) (lf 59926672416781)) (node (lf 135804250415303) (lf 111055640854540) (lf 135804250415303) (lf 135804250415303)) (node (lf 1153060609204125884) (lf 108858631045168) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 10035244966473436872712) (lf 1116971880478933008) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 7852040213) (lf 882810541734133802) (lf 7852040213) (lf 7852040213)) (node (lf 106994141370981130044981282) (lf 990873288056373268) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3178789) (lf 120960776077404) (lf 3178789) (lf 3178789))) (node (node (lf 33537050976269) (lf 9297933718055750565916) (lf 33537050976269) (lf 33537050976269)) (node (lf 8389107757) (lf 846758097832804360) (lf 8389107757) (lf 8389107757)) (node (lf 1957999) (lf 93465736462372) (lf 1957999) (lf 1957999)) (node (lf 3473761) (lf 118761349513298) (lf 3473761) (lf 3473761))) (node (node (lf 88859811120682653817520134) (lf 7822203208151649861676) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 16040714439) (lf 103361072824328) (lf 16040714439) (lf 16040714439)) (node (lf 8121147479) (lf 134148204068900) (lf 8121147479) (lf 8121147479)) (lf 878297595318222876))) (node (node (node (lf 1140924423) (lf 6346436645261274316816) (lf 1140924423) (lf 1140924423)) (node (lf 11142328842320922066958) (lf 1080981565830070358) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 67626206978123) (lf 12348882956) (lf 67626206978123) (lf 67626206978123)) (node (lf 2023663) (lf 134148204068912) (lf 2023663) (lf 2023663))) (node (node (lf 1677893651) (lf 954855485616750616) (lf 1677893651) (lf 1677893651)) (node (lf 100617327796375) (lf 891817741525762098) (lf 100617327796375) (lf 100617327796375)) (node (lf 1876069) (lf 990893083024130068) (lf 1876069) (lf 1876069)) (node (lf 3506479) (lf 891816087292264508) (lf 3506479) (lf 3506479))) (node (node (lf 8117414157133615939732) (lf 963856088607408156) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1441222253529661472) (lf 14495809544) (lf 1441222253529661472) (lf 1441222253529661472)) (node (lf 62129856913457) (lf 891810587452260388) (lf 62129856913457) (lf 62129856913457)) (lf 3342701)) (node (node (lf 57727112241189) (lf 8043618180232095678508) (lf 57727112241189) (lf 57727112241189)) (node (lf 133605092909203) (lf 990907372917112840) (lf 133605092909203) (lf 133605092909203)) (node (lf 1693419988264583272) (lf 1098969576328986662) (lf 1693419988264583272) (lf 1693419988264583272)) (lf 107213658783784))) (node (node (node (lf 909820593553129611) (lf 7895981161854204739600) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 7583703087) (lf 105014769303564) (lf 7583703087) (lf 7583703087)) (node (lf 68725987057749) (lf 14496366604) (lf 68725987057749) (lf 68725987057749)) (node (lf 17249050873) (lf 9002902918560800620594) (lf 17249050873) (lf 17249050873))) (node (node (lf 3691192343) (lf 1080959575597105176) (lf 3691192343) (lf 3691192343)) (node (lf 11584825526706189451290) (lf 909835989198389318) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 6912794663) (lf 891794097059708948) (lf 6912794663) (lf 6912794663)) (node (lf 3522881) (lf 972886384317087812) (lf 3522881) (lf 3522881))) (node (node (lf 1269903) (lf 9150359772062875484200) (lf 1269903) (lf 1269903)) (node (lf 5839118407) (lf 103358119936008) (lf 5839118407) (lf 5839118407)) (node (lf 16443662515) (lf 891816085010481188) (lf 16443662515) (lf 16443662515)) (lf 3219847)) (node (node (lf 1507497) (lf 8855419034664868462636) (lf 1507497) (lf 1507497)) (node (lf 12544308438262509879316) (lf 118757188075532) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 8389615707) (lf 846774590507466800) (lf 8389615707) (lf 8389615707)) (lf 963877534184423468)))) (node (node (node (node (lf 1204363) (lf 116554675683363) (lf 1204363) (lf 1204363)) (node (lf 59926672416811) (lf 9298122879135705120814) (lf 59926672416811) (lf 59926672416811)) (node (lf 134704470204565) (lf 93461709930508) (lf 134704470204565) (lf 134704470204565)) (node (lf 139105067245789) (lf 103361341259824) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 11745222795) (lf 9297996761853464100880) (lf 11745222795) (lf 11745222795)) (node (lf 1089971177395601554) (lf 14497079332) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 778319) (lf 6936723450620822208532) (lf 778319) (lf 778319)) (node (lf 3178773) (lf 990899682509815876) (lf 3178773) (lf 3178773))) (node (node (lf 3959644171) (lf 8855193845887406506012) (lf 3959644171) (lf 3959644171)) (node (lf 8389107771) (lf 107756703023112) (lf 8389107771) (lf 8389107771)) (node (lf 16846250155) (lf 909818389160312868) (lf 16846250155) (lf 16846250155)) (node (lf 3424597) (lf 118760544239686) (lf 3424597) (lf 3424597))) (node (node (lf 303139) (lf 9150548923247225389096) (lf 303139) (lf 303139)) (node (lf 14698504331) (lf 111063023042568) (lf 14698504331) (lf 14698504331)) (node (lf 139104933028069) (lf 1098989367538040868) (lf 139104933028069) (lf 139104933028069)) (lf 95668450738200))) (node (node (node (lf 13221666949) (lf 79171279847440) (lf 13221666949) (lf 13221666949)) (node (lf 59927477723149) (lf 8855392020763685584954) (lf 59927477723149) (lf 59927477723149)) (node (lf 8191327264458147414166) (lf 7248150540) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1007735) (lf 1098989367538040880) (lf 1007735) (lf 1007735))) (node (node (lf 5570207763) (lf 9298275985030361579536) (lf 5570207763) (lf 5570207763)) (node (lf 1387172460931350548) (lf 105014769844266) (lf 1387172460931350548) (lf 1387172460931350548)) (node (lf 1876163) (lf 828760197903564820) (lf 1876163) (lf 1876163)) (node (lf 3309861) (lf 120958627938396) (lf 3309861) (lf 3309861))) (node (node (lf 85835946946058649289785356) (lf 8043564128240474112028) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 139100906021021) (lf 118757188075528) (lf 139100906021021) (lf 139100906021021)) (node (lf 7449731119) (lf 107756703318052) (lf 7449731119) (lf 7449731119)) (node (lf 3162467) (lf 1098993765584797778) (lf 3162467) (lf 3162467))) (node (node (lf 100616656707719) (lf 8855220876281263800364) (lf 100616656707719) (lf 100616656707719)) (node (lf 1974479) (lf 118760409694216) (lf 1974479) (lf 1974479)) (node (lf 16712130803) (lf 891803990382477350) (lf 16712130803) (lf 16712130803)) (lf 954848888547205148))) (node (node (node (lf 1677860873) (lf 7600815242275805528080) (lf 1677860873) (lf 1677860873)) (node (lf 131403384938639) (lf 1135039055815114848) (lf 131403384938639) (lf 131403384938639)) (node (lf 138003407855771) (lf 103361072824332) (lf 138003407855771) (lf 138003407855771)) (node (lf 9445859000902036996286) (lf 7231970451485188653106) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 5704458261) (lf 1134999473395925016) (lf 5704458261) (lf 5704458261)) (node (lf 9076653869361651826838) (lf 105015306715186) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 7047258149) (lf 7231970434992514236436) (lf 7047258149) (lf 7047258149)) (node (lf 3424567) (lf 945859282820808764) (lf 3424567) (lf 3424567))) (node (node (lf 270359) (lf 1116978477548699676) (lf 270359) (lf 270359)) (node (lf 614467) (lf 91262686642184) (lf 614467) (lf 614467)) (node (lf 13577380161132323242088) (lf 97863514603556) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3457393)) (node (node (lf 26940786647049) (lf 9297996777246626889772) (lf 26940786647049) (lf 26940786647049)) (node (lf 8929206034056095482002) (lf 14496399368) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 136905775554745) (lf 93465468076074) (lf 136905775554745) (lf 136905775554745)) (lf 1116985074618228776))) (node (node (node (lf 9887652990688889487364) (lf 9150359758868735950864) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 3288702993) (lf 111063492804620) (lf 3288702993) (lf 3288702993)) (node (lf 12839366271999406669852) (lf 120953527566348) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 3162371) (lf 990910677223440434) (lf 3162371) (lf 3162371))) (node (node (lf 12282159251) (lf 102261024309272) (lf 12282159251) (lf 12282159251)) (node (lf 103916399648939) (lf 111063493083210) (lf 103916399648939) (lf 103916399648939)) (node (lf 16577781927) (lf 9002920916466635718676) (lf 16577781927) (lf 16577781927)) (node (lf 3260741) (lf 909834883848290372) (lf 3260741) (lf 3260741))) (node (node (lf 1564823) (lf 7822203205952626606120) (lf 1564823) (lf 1564823)) (node (lf 963883583311200390) (lf 115454224236552) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16846315699) (lf 990895278289027108) (lf 16846315699) (lf 16846315699)) (lf 3359103)) (node (node (lf 90068884532266470469812234) (lf 1135001672419639340) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 119311307530437) (lf 91262015537164) (lf 119311307530437) (lf 119311307530437)) (node (lf 16980599019) (lf 97863514603568) (lf 16980599019) (lf 16980599019)) (lf 1080958479508570156))))) (node (node (node (node (node (lf 286739) (lf 95663954616366) (lf 286739) (lf 286739)) (node (lf 129205167038635) (lf 837765194645454894) (lf 129205167038635) (lf 129205167038635)) (node (lf 117112149942421) (lf 103358119837708) (lf 117112149942421) (lf 117112149942421)) (node (lf 16846250203) (lf 108863999754288) (lf 16846250203) (lf 16846250203))) (node (node (lf 1140973579) (lf 7895990169053459496976) (lf 1140973579) (lf 1140973579)) (node (lf 7583703057) (lf 860278798225293332) (lf 7583703057) (lf 7583703057)) (node (lf 16980353243) (lf 101165002162196) (lf 16980353243) (lf 16980353243)) (node (lf 3260675) (lf 97863783481394) (lf 3260675) (lf 3260675))) (node (node (lf 963870385950048390) (lf 117654187327512) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 102816351084699) (lf 120959097733212) (lf 102816351084699) (lf 102816351084699)) (node (lf 8121098345) (lf 118757188796436) (lf 8121098345) (lf 8121098345)) (node (lf 3244363) (lf 118760410021956) (lf 3244363) (lf 3244363))) (node (node (lf 2214830105) (lf 819747497601056808) (lf 2214830105) (lf 2214830105)) (node (lf 4765294601) (lf 134148203610120) (lf 4765294601) (lf 4765294601)) (node (lf 8389566579) (lf 118760409694244) (lf 8389566579) (lf 8389566579)) (lf 878294295977984016))) (node (node (node (lf 7158066364012550996100) (lf 1117012567442522202) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 59927477723179) (lf 1116988373153349678) (lf 59927477723179) (lf 59927477723179)) (node (lf 9003002017000365523092) (lf 93465468026892) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 141304224522429) (lf 118760409694256) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 7600842263877932630150) (lf 9298113855443775946768) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 7852236851) (lf 105015709843494) (lf 7852236851) (lf 7852236851)) (node (lf 12987084341976450695200) (lf 101165002260500) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3490073) (lf 108864000032838) (lf 3490073) (lf 3490073))) (node (node (lf 14698127515) (lf 6862963500321660567580) (lf 14698127515) (lf 14698127515)) (node (lf 499757) (lf 7247855624) (lf 499757) (lf 499757)) (node (lf 68727060930605) (lf 1098969576328445988) (lf 68727060930605) (lf 68727060930605)) (node (lf 3178845) (lf 118760812642378) (lf 3178845) (lf 3178845))) (node (node (lf 1400995) (lf 1116985074618466344) (lf 1400995) (lf 1400995)) (node (lf 14765605060) (lf 134152767569928) (lf 14765605060) (lf 14765605060)) (node (lf 1135043461982863572) (lf 14496366628) (lf 1135043461982863572) (lf 1135043461982863572)) (lf 119859854393368))) (node (node (node (lf 11208351879) (lf 6346382602065745772560) (lf 11208351879) (lf 11208351879)) (node (lf 1540269) (lf 9298113889528636407886) (lf 1540269) (lf 1540269)) (node (lf 14564376788) (lf 97863783038988) (lf 14564376788) (lf 14564376788)) (node (lf 2105591) (lf 14496366640) (lf 2105591) (lf 2105591))) (node (node (lf 14161191059) (lf 954848888546885656) (lf 14161191059) (lf 14161191059)) (node (lf 1396180759362289686) (lf 111063492804656) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 1892515) (lf 8117369114535909539860) (lf 1892515) (lf 1892515)) (node (lf 3309863) (lf 134152767570028) (lf 3309863) (lf 3309863))) (node (node (lf 121508719730843) (lf 837755299040804892) (lf 121508719730843) (lf 121508719730843)) (node (lf 138551150084252) (lf 93461307228168) (lf 138551150084252) (lf 138551150084252)) (node (lf 16040943823) (lf 120952453464100) (lf 16040943823) (lf 16040943823)) (node (lf 3211625) (lf 134154915053672) (lf 3211625) (lf 3211625))) (node (node (lf 8486322024707362447522) (lf 7896026213243641315372) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1728595) (lf 118760543928328) (lf 1728595) (lf 1728595)) (node (lf 16577880247) (lf 6936777503711955402790) (lf 16577880247) (lf 16577880247)) (lf 1135014318951071772))) (node (node (node (lf 2885787659) (lf 8855193839290336739344) (lf 2885787659) (lf 2885787659)) (node (lf 8781505959233624260750) (lf 108864469516296) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 9224371956382669815962) (lf 107759387836428) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1056893) (lf 9002857882564526833714) (lf 1056893) (lf 1056893))) (node (node (lf 85771907383428) (lf 1080958476085461016) (lf 85771907383428) (lf 85771907383428)) (node (lf 136351858475176) (lf 118760075132988) (lf 136351858475176) (lf 136351858475176)) (node (lf 7852564517) (lf 846758101054357524) (lf 7852564517) (lf 7852564517)) (node (lf 3440955) (lf 990895279094595644) (lf 3440955) (lf 3440955))) (node (node (lf 10551960966120767406094) (lf 6862963506918730334248) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 1728707) (lf 91266713174024) (lf 1728707) (lf 1728707)) (node (lf 17181843694) (lf 108863999754276) (lf 17181843694) (lf 17181843694)) (lf 3252619)) (node (node (lf 10920940892388331929608) (lf 8855392013067104190508) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 64327135158341) (lf 134148204068872) (lf 64327135158341) (lf 64327135158341)) (node (lf 141303956054201) (lf 846770195413827626) (lf 141303956054201) (lf 141303956054201)) (lf 878301994438541356)))) (node (node (node (node (lf 1204357) (lf 107214598307894) (lf 1204357) (lf 1204357)) (node (lf 8633859947400709554314) (lf 927837187193028654) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 121510599237781) (lf 120952453365772) (lf 121510599237781) (lf 121510599237781)) (node (lf 2072701) (lf 12348882992) (lf 2072701) (lf 2072701))) (node (node (lf 5301723147) (lf 9150368766067990708240) (lf 5301723147) (lf 5301723147)) (node (lf 3959840787) (lf 105013293416468) (lf 3959840787) (lf 3959840787)) (node (lf 14832803997) (lf 909808493555646484) (lf 14832803997) (lf 14832803997)) (node (lf 3326211) (lf 990895284463304764) (lf 3326211) (lf 3326211))) (node (node (lf 1261021641035644936) (lf 136347495694360) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 9224227824150620029082) (lf 81365202731016) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1925227) (lf 81371109064724) (lf 1925227) (lf 1925227)) (node (lf 3359055) (lf 1098986069003403332) (lf 3359055) (lf 3359055))) (node (node (lf 270361) (lf 8855274917277769089064) (lf 270361) (lf 270361)) (node (lf 1663051) (lf 118759201587208) (lf 1663051) (lf 1663051)) (node (lf 8121131093) (lf 118760543928356) (lf 8121131093) (lf 8121131093)) (lf 837759150552727568))) (node (node (node (lf 2483101701) (lf 1135039060579942512) (lf 2483101701) (lf 2483101701)) (node (lf 59926672416805) (lf 9298276001523035996206) (lf 59926672416805) (lf 59926672416805)) (node (lf 119311441748167) (lf 103358119936012) (lf 119311441748167) (lf 119311441748167)) (node (lf 9445872513900345000124) (lf 1098986069003108400) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 10035172900632860393480) (lf 8855419019271705673744) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 4093943829) (lf 105014501408806) (lf 4093943829) (lf 4093943829)) (node (lf 827427) (lf 909808493555744788) (lf 827427) (lf 827427)) (node (lf 3522845) (lf 1098989372101787722) (lf 3522845) (lf 3522845))) (node (node (lf 14698111115) (lf 774704904257503260) (lf 14698111115) (lf 14698111115)) (node (lf 8389107757) (lf 81367081844744) (lf 8389107757) (lf 8389107757)) (node (lf 13429788193594314407980) (lf 891806189405683748) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3375457) (lf 1098989367538286666) (lf 3375457) (lf 3375457))) (node (node (lf 1368103) (lf 9298275998224501112872) (lf 1368103) (lf 1368103)) (node (lf 13893198023) (lf 945859281344233480) (lf 13893198023) (lf 13893198023)) (node (lf 2023543) (lf 120953527566372) (lf 2023543) (lf 2023543)) (lf 138551552344088))) (node (node (node (lf 13356032135) (lf 702640713149677584) (lf 13356032135) (lf 13356032135)) (node (lf 61026049810471) (lf 1080980466318442580) (lf 61026049810471) (lf 61026049810471)) (node (lf 16644776148) (lf 108863999754252) (lf 16644776148) (lf 16644776148)) (node (lf 2056439) (lf 120953527566384) (lf 2056439) (lf 2056439))) (node (node (lf 7748434236364146507923) (lf 1134992876326060056) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135802102669491) (lf 12818677808) (lf 135802102669491) (lf 135802102669491)) (node (lf 1990851) (lf 846777894948012052) (lf 1990851) (lf 1990851)) (node (lf 3309867) (lf 9002893916859104002108) (lf 3309867) (lf 3309867))) (node (node (lf 121508719730837) (lf 954848889352650780) (lf 121508719730837) (lf 121508719730837)) (node (lf 175925887369248) (lf 103358119837704) (lf 175925887369248) (lf 175925887369248)) (node (lf 16040714415) (lf 101167015542820) (lf 16040714415) (lf 16040714415)) (node (lf 3244397) (lf 134148204101736) (lf 3244397) (lf 3244397))) (node (node (lf 1384489) (lf 9150404810258172526636) (lf 1384489) (lf 1384489)) (node (lf 118211795902611) (lf 118760812396552) (lf 118211795902611) (lf 118211795902611)) (node (lf 2039929) (lf 846767996659007526) (lf 2039929) (lf 2039929)) (lf 878301994170105896))) (node (node (node (lf 13624270987) (lf 6715389541134645952528) (lf 13624270987) (lf 13624270987)) (node (lf 3288719401) (lf 12818677768) (lf 3288719401) (lf 3288719401)) (node (lf 53332555816989) (lf 108858899480588) (lf 53332555816989) (lf 53332555816989)) (node (lf 8657969249) (lf 9002893911361545863218) (lf 8657969249) (lf 8657969249))) (node (node (lf 116558702747780) (lf 954858784151683096) (lf 116558702747780) (lf 116558702747780)) (node (lf 33539064487979) (lf 107764958167108) (lf 33539064487979) (lf 33539064487979)) (node (lf 1892455) (lf 882786897804951572) (lf 1892455) (lf 1892455)) (node (lf 3440961) (lf 1098981670956892220) (lf 3440961) (lf 3440961))) (node (node (lf 1564833) (lf 8043555127638289121320) (lf 1564833) (lf 1564833)) (node (lf 15369543813) (lf 93465736462344) (lf 15369543813) (lf 15369543813)) (node (lf 16577896691) (lf 12348915748) (lf 16577896691) (lf 16577896691)) (lf 3506553)) (node (node (lf 1384614) (lf 8855401020266358947884) (lf 1384614) (lf 1384614)) (node (lf 51132995510293) (lf 801722100888010764) (lf 51132995510293) (lf 51132995510293)) (node (lf 1153058410315055288) (lf 118758665191466) (lf 1153058410315055288) (lf 1153058410315055288)) (lf 927848737165393964)))) (node (node (node (node (lf 1204359) (lf 1135014320964337722) (lf 1204359) (lf 1204359)) (node (lf 26941055131685) (lf 9298113871936450363438) (lf 26941055131685) (lf 26941055131685)) (node (lf 134705007206597) (lf 91262686642188) (lf 134705007206597) (lf 134705007206597)) (node (lf 68726792364093) (lf 118759872757808) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 9731956871) (lf 8855256889685120040976) (lf 9731956871) (lf 9731956871)) (node (lf 133603213631667) (lf 107764957872164) (lf 133603213631667) (lf 133603213631667)) (node (lf 794719) (lf 81371108507668) (lf 794719) (lf 794719)) (node (lf 3326221) (lf 891820490707484740) (lf 3326221) (lf 3326221))) (node (node (lf 3959660571) (lf 6862945485923151052828) (lf 3959660571) (lf 3959660571)) (node (lf 499771) (lf 97859890413576) (lf 499771) (lf 499771)) (node (lf 16040943819) (lf 101166210138148) (lf 16040943819) (lf 16040943819)) (node (lf 3227987) (lf 972892981521170502) (lf 3227987) (lf 3227987))) (node (node (lf 794657) (lf 8855392010868080934952) (lf 794657) (lf 794657)) (node (lf 14698537163) (lf 103366441533448) (lf 14698537163) (lf 14698537163)) (node (lf 139104933028083) (lf 118760812396580) (lf 139104933028083) (lf 139104933028083)) (lf 107213658325016))) (node (node (node (lf 2483200005) (lf 774698303697911824) (lf 2483200005) (lf 2483200005)) (node (lf 33538124849165) (lf 8855401025763917086774) (lf 33538124849165) (lf 33538124849165)) (node (lf 119311441649815) (lf 14495907852) (lf 119311441649815) (lf 119311441649815)) (node (lf 1056891) (lf 108858899480624) (lf 1056891) (lf 1056891))) (node (node (lf 10035244966473436856328) (lf 1134986279256850448) (lf 10035244966473436856328) (lf 10035244966473436856328)) (node (lf 1387141673934684180) (lf 891817740988891178) (lf 1387141673934684180) (lf 1387141673934684180)) (node (lf 1892581) (lf 81370840170516) (lf 1892581) (lf 1892581)) (node (lf 3195173) (lf 14497022056) (lf 3195173) (lf 3195173))) (node (node (lf 51129237020685) (lf 7600842270470639566876) (lf 51129237020685) (lf 51129237020685)) (node (lf 8389107741) (lf 882786895388639240) (lf 8389107741) (lf 8389107741)) (node (lf 7584211051) (lf 97859890708516) (lf 7584211051) (lf 7584211051)) (node (lf 3490145) (lf 1098997070428012626) (lf 3490145) (lf 3490145))) (node (node (lf 100617059377319) (lf 7895990184446622285868) (lf 100617059377319) (lf 100617059377319)) (node (lf 13893165199) (lf 103361341259784) (lf 13893165199) (lf 13893165199)) (node (lf 8121147447) (lf 134148204101668) (lf 8121147447) (lf 8121147447)) (lf 837759151358033948))) (node (node (node (lf 13745036271621) (lf 6420223621556246741008) (lf 13745036271621) (lf 13745036271621)) (node (lf 96218744414351) (lf 1080983764853325914) (lf 96218744414351) (lf 96218744414351)) (node (lf 51133398212635) (lf 12348915724) (lf 51133398212635) (lf 51133398212635)) (node (lf 2023615) (lf 134148204101680) (lf 2023615) (lf 2023615))) (node (node (lf 1946361877) (lf 92365419511832) (lf 1946361877) (lf 1946361877)) (node (lf 135801968418983) (lf 909832140035276850) (lf 135801968418983) (lf 135801968418983)) (node (lf 7315726437) (lf 101165002719252) (lf 7315726437) (lf 7315726437)) (node (lf 3178801) (lf 891816087560699964) (lf 3178801) (lf 3178801))) (node (node (lf 990895282853224602) (lf 981870487116922908) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 175930450772000) (lf 6979616776) (lf 175930450772000) (lf 175930450772000)) (node (lf 70926084186217) (lf 909824986230177828) (lf 70926084186217) (lf 70926084186217)) (lf 3285391)) (node (node (lf 26940786663433) (lf 837764095133827116) (lf 26940786663433) (lf 26940786663433)) (node (lf 8929206034056162730178) (lf 1098993765584617480) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 1693423836756623464) (lf 101166478655530) (lf 1693423836756623464) (lf 1693423836756623464)) (lf 1080971124227833896))) (node (node (node (lf 24740152582149) (lf 8043555114444149587984) (lf 24740152582149) (lf 24740152582149)) (node (lf 62125695688721) (lf 12818186252) (lf 62125695688721) (lf 62125695688721)) (node (lf 53332555767837) (lf 14496399372) (lf 53332555767837) (lf 53332555767837)) (node (lf 17249050865) (lf 909824988243640370) (lf 17249050865) (lf 17249050865))) (node (node (lf 5838675991) (lf 1116988373152940056) (lf 5838675991) (lf 5838675991)) (node (lf 11585104750433446281258) (lf 108864469794886) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 16040911047) (lf 9002902902068126203924) (lf 16040911047) (lf 16040911047)) (node (lf 3547567) (lf 8117459212916736180292) (lf 3547567) (lf 3547567))) (node (node (lf 1564827) (lf 9297933724652820332584) (lf 1564827) (lf 1564827)) (node (lf 6912860231) (lf 107756703318024) (lf 6912860231) (lf 6912860231)) (node (lf 16577880275) (lf 909830483788398628) (lf 16577880275) (lf 16577880275)) (lf 3391869)) (node (node (lf 1400875) (lf 9298140892434703007788) (lf 1400875) (lf 1400875)) (node (lf 12544308434414017740820) (lf 81370839941132) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 8389615675) (lf 882803388063301680) (lf 8389615675) (lf 8389615675)) (lf 981879287706239020)))) (node (node (node (node (lf 1335435) (lf 116554675683395) (lf 1335435) (lf 1335435)) (node (lf 33538124898341) (lf 981880382721572910) (lf 33538124898341) (lf 33538124898341)) (node (lf 9003002018649834406084) (lf 101166478606348) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 139105067245757) (lf 1098981670956531760) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 13892706443) (lf 927820694518611984) (lf 13892706443) (lf 13892706443)) (node (lf 1089973376418857106) (lf 12818645028) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1827035) (lf 747678908983590932) (lf 1827035) (lf 1827035)) (node (lf 3277077) (lf 107764488405060) (lf 3277077) (lf 3277077))) (node (node (lf 6107389979) (lf 9150341751067296202780) (lf 6107389979) (lf 6107389979)) (node (lf 4094124077) (lf 108856348868616) (lf 4094124077) (lf 4094124077)) (node (lf 15772246187) (lf 118758396182564) (lf 15772246187) (lf 15772246187)) (node (lf 3359063) (lf 1098997069622706246) (lf 3359063) (lf 3359063))) (node (node (lf 319523) (lf 981877084186689576) (lf 319523) (lf 319523)) (node (lf 8634058124478159274122) (lf 14497021960) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 139104933028053) (lf 118761349333028) (lf 139104933028053) (lf 139104933028053)) (lf 107214597963800))) (node (node (node (lf 13154549893) (lf 1080943082922508304) (lf 13154549893) (lf 13154549893)) (node (lf 12617883818) (lf 9298113878533520130106) (lf 12617883818) (lf 12617883818)) (node (lf 9076798002144061571222) (lf 134148203610124) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1007727) (lf 990907372917112880) (lf 1007727) (lf 1007727))) (node (node (lf 5570453523) (lf 756690501989793816) (lf 5570453523) (lf 5570453523)) (node (lf 1499191) (lf 105015306240048) (lf 1499191) (lf 1499191)) (node (lf 1876131) (lf 6936777493816350752788) (lf 1876131) (lf 1876131)) (node (lf 3326245) (lf 120958627971164) (lf 3326245) (lf 3326245))) (node (node (lf 85837127663781805736280084) (lf 783712103512260636) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 139100905906333) (lf 990873288056143880) (lf 139100905906333) (lf 139100905906333)) (node (lf 16175194347) (lf 108856349163556) (lf 16175194347) (lf 16175194347)) (node (lf 3228003) (lf 120960775422044) (lf 3228003) (lf 3228003))) (node (node (lf 127005875314855) (lf 9150368781461153497132) (lf 127005875314855) (lf 127005875314855)) (node (lf 1695889) (lf 990899676335603720) (lf 1695889) (lf 1695889)) (node (lf 16712130791) (lf 990883183661023270) (lf 16712130791) (lf 16712130791)) (lf 107212853477404))) (node (node (node (lf 2751602697) (lf 7822176171160722800656) (lf 2751602697) (lf 2751602697)) (node (lf 855780147877691534) (lf 105013292728328) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 9224371956933029675210) (lf 103361341259788) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2105473) (lf 972880885550907442) (lf 2105473) (lf 2105473))) (node (node (lf 5704491029) (lf 783720896249823256) (lf 5704491029) (lf 5704491029)) (node (lf 9076653868811560468630) (lf 14497079480) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7852630117) (lf 7453331363877431509012) (lf 7852630117) (lf 7852630117)) (node (lf 3506487) (lf 990910677894529084) (lf 3506487) (lf 3506487))) (node (node (lf 270351) (lf 9150666010240467468316) (lf 270351) (lf 270351)) (node (lf 680003) (lf 101166210138120) (lf 680003) (lf 680003)) (node (lf 13577312605488510992432) (lf 97863783039012) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 3482023)) (node (node (lf 57727649128485) (lf 927836087681400876) (lf 57727649128485) (lf 57727649128485)) (node (lf 1744981) (lf 134154915053576) (lf 1744981) (lf 1744981)) (node (lf 136905775325369) (lf 93465736511530) (lf 136905775325369) (lf 136905775325369)) (lf 1134999476013858856))) (node (node (node (lf 9887652997286160605194) (lf 9297933711458680799248) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 7583703085) (lf 14497079308) (lf 7583703085) (lf 7583703085)) (node (lf 12839492372788973043740) (lf 7248609292) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 3195139) (lf 118759202029618) (lf 3195139) (lf 3195139))) (node (node (lf 14429642899) (lf 954876376337989656) (lf 14429642899) (lf 14429642899)) (node (lf 103916399648923) (lf 115461539561554) (lf 103916399648923) (lf 103916399648923)) (node (lf 15503777959) (lf 972892978165727252) (lf 15503777959) (lf 15503777959)) (node (lf 3293509) (lf 972892981386952772) (lf 3293509) (lf 3293509))) (node (node (lf 1564815) (lf 783718700582027304) (lf 1564815) (lf 1564815)) (node (lf 1035941177349128326) (lf 14495907848) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16309182643) (lf 103361072824356) (lf 16309182643) (lf 16309182643)) (lf 3383707)) (node (node (lf 102816082665643) (lf 9150666019036560490540) (lf 102816082665643) (lf 102816082665643)) (node (lf 134704738771155) (lf 93461307228172) (lf 134704738771155) (lf 134704738771155)) (node (lf 16980599003) (lf 97863783039024) (lf 16980599003) (lf 16980599003)) (lf 1080971124496269356))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 107214061436974) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 102816082649227) (lf 8855274920576303972398) (lf 102816082649227) (lf 102816082649227)) (node (lf 134704470319253) (lf 107756703219724) (lf 134704470319253) (lf 134704470319253)) (node (lf 16846250171) (lf 111063023042608) (lf 16846250171) (lf 16846250171))) (node (node (lf 1140973575) (lf 8043564121643404345360) (lf 1140973575) (lf 1140973575)) (node (lf 91882494582086001678942224) (lf 105013292957716) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 14832853149) (lf 846758097832935444) (lf 14832853149) (lf 14832853149)) (node (lf 3285391) (lf 1098976173398753330) (lf 3285391) (lf 3285391))) (node (node (lf 10330320810210796666888) (lf 119853210615832) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 138001260109995) (lf 12818677864) (lf 138001260109995) (lf 138001260109995)) (node (lf 7584161833) (lf 1098997066267262996) (lf 7584161833) (lf 7584161833)) (node (lf 3260747) (lf 1098997069488488516) (lf 3260747) (lf 3260747))) (node (node (lf 270365) (lf 7822257249148155150376) (lf 270365) (lf 270365)) (node (lf 7047012361) (lf 101167015542792) (lf 7047012361) (lf 7047012361)) (node (lf 68727597867109) (lf 107759119400996) (lf 68727597867109) (lf 68727597867109)) (lf 774708755769425936))) (node (node (node (lf 1089541) (lf 131954482479200) (lf 1089541) (lf 1089541)) (node (lf 59926403964941) (lf 1135002771931267118) (lf 59926403964941) (lf 59926403964941)) (node (lf 9003002018649834291348) (lf 93465736462348) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 139104664395965) (lf 990899676335603760) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1187857) (lf 963849491537641488) (lf 1187857) (lf 1187857)) (node (lf 3422855189) (lf 860290894061338662) (lf 3422855189) (lf 3422855189)) (node (lf 12987084341976450695200) (lf 846758097833033748) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3522841) (lf 108864000065606) (lf 3522841) (lf 3522841))) (node (node (lf 12550627475) (lf 7822194192156302082076) (lf 12550627475) (lf 12550627475)) (node (lf 499741) (lf 134148203315208) (lf 499741) (lf 499741)) (node (lf 13429788193594314408036) (lf 93461709930532) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3244381) (lf 1098997069891141706) (lf 3244381) (lf 3244381))) (node (node (lf 1466531) (lf 1134999473396383784) (lf 1466531) (lf 1466531)) (node (lf 1695823) (lf 882808885621522440) (lf 1695823) (lf 1695823)) (node (lf 1117027414004498644) (lf 14496399396) (lf 1117027414004498644) (lf 1117027414004498644)) (lf 13087014936))) (node (node (node (lf 13355835527) (lf 6420169578360718196752) (lf 13355835527) (lf 13355835527)) (node (lf 1433647) (lf 1080977167783559246) (lf 1433647) (lf 1433647)) (node (lf 136354006221012) (lf 1098976173398310924) (lf 136354006221012) (lf 136354006221012)) (node (lf 2105583) (lf 14496399408) (lf 2105583) (lf 2105583))) (node (node (lf 12013723795) (lf 981870486713761816) (lf 12013723795) (lf 12013723795)) (node (lf 1396180759362191382) (lf 14497079344) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 1990891) (lf 801722104512135188) (lf 1990891) (lf 1990891)) (node (lf 3424553) (lf 7305793462074738245692) (lf 3424553) (lf 3424553))) (node (node (lf 103914654638229) (lf 8855274910680699322396) (lf 103914654638229) (lf 103914654638229)) (node (lf 1564859) (lf 3221520392) (lf 1564859) (lf 1564859)) (node (lf 16040943791) (lf 6979715108) (lf 16040943791) (lf 16040943791)) (node (lf 3228009) (lf 134154915053676) (lf 3228009) (lf 3228009))) (node (node (lf 8486285992611741450374) (lf 8043600165833586163756) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 102158438020455122562727954) (lf 990900775847247880) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16577781975) (lf 9002812839971183280166) (lf 16577781975) (lf 16577781975)) (lf 774711505823563816))) (node (node (node (lf 5033271307) (lf 9150341744470226436112) (lf 5033271307) (lf 5033271307)) (node (lf 26941189365801) (lf 111063492804616) (lf 26941189365801) (lf 26941189365801)) (node (lf 1810525) (lf 118760543928332) (lf 1810525) (lf 1810525)) (node (lf 8658034801) (lf 7305793456577180106802) (lf 8658034801) (lf 8658034801))) (node (node (lf 116558702747794) (lf 1116987273641295896) (lf 116558702747794) (lf 116558702747794)) (node (lf 136351858475176) (lf 891820491177246788) (lf 136351858475176) (lf 136351858475176)) (node (lf 6778560549) (lf 9002857866071852417044) (lf 6778560549) (lf 6778560549)) (node (lf 3350935) (lf 990895279363031100) (lf 3350935) (lf 3350935))) (node (node (lf 1319067) (lf 7600833269868454576168) (lf 1319067) (lf 1319067)) (node (lf 1613893) (lf 1098969576328445960) (lf 1613893) (lf 1613893)) (node (lf 7852679251) (lf 14497021988) (lf 7852679251) (lf 7852679251)) (lf 3375481)) (node (node (lf 10920940892388331913224) (lf 9150539918246993887276) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 46734814781461) (lf 134148204101640) (lf 46734814781461) (lf 46734814781461)) (node (lf 1153058410315284696) (lf 846770195682263082) (lf 1153058410315284696) (lf 1153058410315284696)) (lf 837764099630121004)))) (node (node (node (node (lf 1335429) (lf 1135007172595253302) (lf 1335429) (lf 1335429)) (node (lf 8633913990596238000266) (lf 9298086850338686091310) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 134704738771141) (lf 6979616780) (lf 134704738771141) (lf 134704738771141)) (node (lf 68727329366109) (lf 12348915760) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 5301723143) (lf 9297942718657935556624) (lf 5301723143) (lf 5301723143)) (node (lf 7718002739) (lf 105013293449236) (lf 7718002739) (lf 7718002739)) (node (lf 139103053717661) (lf 118757188206612) (lf 139103053717661) (lf 139103053717661)) (node (lf 3178765) (lf 103366441893948) (lf 3178765) (lf 3178765))) (node (node (lf 1261025489527685128) (lf 138546787385368) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 9224227824150619963546) (lf 2416017416) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7315742795) (lf 1098959680724336660) (lf 7315742795) (lf 7315742795)) (node (lf 3440975) (lf 1098986069003436100) (lf 3440975) (lf 3440975))) (node (node (lf 6509830169) (lf 9150422822457658785832) (lf 6509830169) (lf 6509830169)) (node (lf 58829979639883) (lf 97863514603528) (lf 58829979639883) (lf 58829979639883)) (node (lf 8389566565) (lf 108858631045156) (lf 8389566565) (lf 8389566565)) (lf 107212048171024))) (node (node (node (lf 1409392645) (lf 1135043458626453624) (lf 1409392645) (lf 1409392645)) (node (lf 33538393350157) (lf 837769592691966006) (lf 33538393350157) (lf 33538393350157)) (node (lf 135804250415315) (lf 107756703318028) (lf 135804250415315) (lf 135804250415315)) (node (lf 1153060609606779068) (lf 909835981346619440) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 10035244958226898321416) (lf 9298140877041540218896) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 7852236837) (lf 1098983323579875366) (lf 7852236837) (lf 7852236837)) (node (lf 876647) (lf 945837291111579668) (lf 876647) (lf 876647)) (node (lf 3359007) (lf 990907379091210322) (lf 3359007) (lf 3359007))) (node (node (lf 14698373275) (lf 8855211860285916020764) (lf 14698373275) (lf 14698373275)) (node (lf 8389107741) (lf 801722100888010760) (lf 8389107741) (lf 8389107741)) (node (lf 13429788191944845590572) (lf 118758664650788) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3408225) (lf 1098989367538319434) (lf 3408225) (lf 3408225))) (node (node (lf 30239724216359) (lf 6715398563727063498796) (lf 30239724216359) (lf 30239724216359)) (node (lf 16040714443) (lf 118759872757768) (lf 16040714443) (lf 16040714443)) (node (lf 8121147507) (lf 1098999263142838308) (lf 8121147507) (lf 8121147507)) (lf 774708756574732316))) (node (node (node (lf 891803995751956615) (lf 8855139796094808195088) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 11142328842871013457934) (lf 1135023662652194900) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 1794139) (lf 14497021964) (lf 1794139) (lf 1794139)) (node (lf 2056431) (lf 1098999263142838320) (lf 2056431) (lf 2056431))) (node (node (lf 1220629) (lf 774711497837576216) (lf 1220629) (lf 1220629)) (node (lf 101717107859607) (lf 134153237332016) (lf 101717107859607) (lf 101717107859607)) (node (lf 1597603) (lf 882806691967041556) (lf 1597603) (lf 1597603)) (node (lf 3326251) (lf 972886383780216892) (lf 3326251) (lf 3326251))) (node (node (lf 846764701413228692) (lf 8855392004271011168284) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 175930450870320) (lf 107756703219720) (lf 175930450870320) (lf 175930450870320)) (node (lf 8855513644349823500462) (lf 846774590507466788) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3260781)) (node (node (lf 26940786663461) (lf 9297978762848117375020) (lf 26940786663461) (lf 26940786663461)) (node (lf 133605361361107) (lf 111057922768904) (lf 133605361361107) (lf 133605361361107)) (node (lf 66528440393833) (lf 972888581327110182) (lf 66528440393833) (lf 66528440393833)) (lf 963877533915988008))) (node (node (node (lf 11476885643) (lf 6862963493724590800912) (lf 11476885643) (lf 11476885643)) (node (lf 62125695688745) (lf 134153237331976) (lf 62125695688745) (lf 62125695688745)) (node (lf 51133398294557) (lf 111057654333452) (lf 51133398294557) (lf 51133398294557)) (node (lf 1056881) (lf 972886383109128242) (lf 1056881) (lf 1056881))) (node (node (lf 1237015) (lf 981880382318559256) (lf 1237015) (lf 1237015)) (node (lf 32439015923739) (lf 107764958199876) (lf 32439015923739) (lf 32439015923739)) (node (lf 7047274567) (lf 9002893894868871446548) (lf 7047274567) (lf 7047274567)) (node (lf 3473729) (lf 1098981670956924988) (lf 3473729) (lf 3473729))) (node (node (lf 1826977) (lf 774711501327269928) (lf 1826977) (lf 1826977)) (node (lf 1026937276495052932) (lf 97859890708488) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16846332147) (lf 134152767569956) (lf 16846332147) (lf 16846332147)) (lf 3539321)) (node (node (lf 12349415590) (lf 9298122878036193493036) (lf 12349415590) (lf 12349415590)) (node (lf 64327672045589) (lf 101165002031116) (lf 64327672045589) (lf 64327672045589)) (node (lf 1153058410180837560) (lf 93465736970282) (lf 1153058410180837560) (lf 1153058410180837560)) (lf 954870334929666092)))) (node (node (node (node (lf 1335431) (lf 113262784675918) (lf 1335431) (lf 1335431)) (node (lf 33538393350187) (lf 963865984212058158) (lf 33538393350187) (lf 33538393350187)) (node (lf 121510330671253) (lf 118758396182540) (lf 121510330671253) (lf 121510330671253)) (node (lf 114852675792889672658419772) (lf 990895278289027120) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 11745239183) (lf 837748701971038224) (lf 11745239183) (lf 11745239183)) (node (lf 837769598262853778) (lf 108864469516324) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 778331) (lf 1098959680723779604) (lf 778331) (lf 778331)) (node (lf 3457297) (lf 945863686236028996) (lf 3457297) (lf 3457297))) (node (node (lf 6107144219) (lf 7822176177757792567324) (lf 6107144219) (lf 6107144219)) (node (lf 4094124077) (lf 12348129288) (lf 4094124077) (lf 4094124077)) (node (lf 16040943787) (lf 846767993437601828) (lf 16040943787) (lf 16040943787)) (node (lf 3277139) (lf 990910678565617734) (lf 3277139) (lf 3277139))) (node (node (lf 10805813393) (lf 9150539916047970631720) (lf 10805813393) (lf 10805813393)) (node (lf 15772278987) (lf 107764488110088) (lf 15772278987) (lf 15772278987)) (node (lf 136905641320661) (lf 111057654333476) (lf 136905641320661) (lf 136905641320661)) (lf 94568939094040))) (node (node (node (lf 4630683653) (lf 783705503086870544) (lf 4630683653) (lf 4630683653)) (node (lf 59927477723173) (lf 1080963973644025910) (lf 59927477723173) (lf 59927477723173)) (node (lf 135804116164807) (lf 120952453464076) (lf 135804116164807) (lf 135804116164807)) (node (lf 1056887) (lf 118760812396592) (lf 1056887) (lf 1056887))) (node (node (lf 10738606222) (lf 9150666003643397701648) (lf 10738606222) (lf 10738606222)) (node (lf 1387172460931465252) (lf 118760074985514) (lf 1387172460931465252) (lf 1387172460931465252)) (node (lf 1925349) (lf 81371108605972) (lf 1925349) (lf 1925349)) (node (lf 3227941) (lf 14497022060) (lf 3227941) (lf 3227941))) (node (node (lf 51131384569877) (lf 7822203199355556839452) (lf 51131384569877) (lf 51131384569877)) (node (lf 103916399599773) (lf 891794094777597960) (lf 103916399599773) (lf 103916399599773)) (node (lf 7584211023) (lf 12348424228) (lf 7584211023) (lf 7584211023)) (node (lf 3514795) (lf 990907373722501202) (lf 3514795) (lf 3514795))) (node (node (lf 96218610196615) (lf 8043564137036567134252) (lf 96218610196615) (lf 96218610196615)) (node (lf 131405532717255) (lf 1098981670956531720) (lf 131405532717255) (lf 131405532717255)) (node (lf 7986896951) (lf 846767993437683750) (lf 7986896951) (lf 7986896951)) (lf 878304192388087836))) (node (node (node (lf 1140924421) (lf 6715371526736136437776) (lf 1140924421) (lf 1140924421)) (node (lf 131403384971431) (lf 9298239996915272777818) (lf 131403384971431) (lf 131403384971431)) (node (lf 104576584825608357357961242) (lf 134152767569932) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1958111) (lf 990893085037396018) (lf 1958111) (lf 1958111))) (node (node (lf 46731190542357) (lf 1080956277062172696) (lf 46731190542357) (lf 46731190542357)) (node (lf 7010591510958326464662) (lf 118760075051058) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 7852597349) (lf 101165002752020) (lf 7852597349) (lf 7852597349)) (node (lf 3424565) (lf 972888582803505212) (lf 3424565) (lf 3424565))) (node (node (lf 990895282651873428) (lf 8855419025868775440412) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 565315) (lf 7248052232) (lf 565315) (lf 565315)) (node (lf 62129722695729) (lf 118759201587236) (lf 62129722695729) (lf 62129722695729)) (lf 3375473)) (node (node (lf 57727649128487) (lf 8855274919476792344620) (lf 57727649128487) (lf 57727649128487)) (node (lf 8929188018558074372242) (lf 120960775323656) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1693423836756607080) (lf 846770192460939306) (lf 1693423836756607080) (lf 1693423836756607080)) (lf 1116985074618007587))) (node (node (node (lf 24740957921293) (lf 774698307187736592) (lf 24740957921293) (lf 24740957921293)) (node (lf 3288703017) (lf 105015306240012) (lf 3288703017) (lf 3288703017)) (node (lf 68725987057693) (lf 134154915053580) (lf 68725987057693) (lf 68725987057693)) (node (lf 17249018097) (lf 909824988512075826) (lf 17249018097) (lf 17249018097))) (node (node (lf 3691175955) (lf 1135002771930857496) (lf 3691175955) (lf 3691175955)) (node (lf 11585104750433446281242) (lf 118760813355082) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 16040911015) (lf 972888580119150612) (lf 16040911015) (lf 16040911015)) (node (lf 3178821) (lf 891820485607211076) (lf 3178821) (lf 3178821))) (node (node (lf 1826971) (lf 6715398561528040243240) (lf 1826971) (lf 1826971)) (node (lf 127008023109831) (lf 108856349163528) (lf 127008023109831) (lf 127008023109831)) (node (lf 16577880243) (lf 945859281344233508) (lf 16577880243) (lf 16577880243)) (lf 3416479)) (node (node (lf 32438747504683) (lf 1080958476085887020) (lf 32438747504683) (lf 32438747504683)) (node (lf 12544308438262509764628) (lf 81371108376588) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 8255135803) (lf 909824986230177840) (lf 8255135803) (lf 8255135803)) (lf 94568939520044)))) (node (node (node (node (lf 1597579) (lf 116561319559252) (lf 1597579) (lf 1597579)) (node (lf 24741897609229) (lf 8855419035764380090414) (lf 24741897609229) (lf 24741897609229)) (node (lf 8117540287063797563540) (lf 846770192460890124) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 139105067049149) (lf 891820483057057840) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 11745222791) (lf 954842292282884112) (lf 11745222791) (lf 11745222791)) (node (lf 8929061901273685835922) (lf 12818677796) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1827031) (lf 765693303735009300) (lf 1827031) (lf 1827031)) (node (lf 3375385) (lf 107764488437828) (lf 3375385) (lf 3375385))) (node (node (lf 10537361555) (lf 9297915703657241051164) (lf 10537361555) (lf 10537361555)) (node (lf 4094124061) (lf 14495612936) (lf 4094124061) (lf 4094124061)) (node (lf 1126030764498567338) (lf 990883183660941348) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3424599) (lf 990900776652734534) (lf 3424599) (lf 3424599))) (node (node (lf 352291) (lf 8855419032465845207080) (lf 352291) (lf 352291)) (node (lf 1663173) (lf 120958627840008) (lf 1663173) (lf 1663173)) (node (lf 136905641205973) (lf 115455700910116) (lf 136905641205973) (lf 136905641205973)) (lf 107214866432024))) (node (node (node (lf 2617319431) (lf 1116971880478343184) (lf 2617319431) (lf 2617319431)) (node (lf 12617883818) (lf 1080966172667281466) (lf 12617883818) (lf 12617883818)) (node (lf 9076798002144061472918) (lf 101167015542796) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 974959) (lf 115455700910128) (lf 974959) (lf 974959))) (node (node (lf 10134659219) (lf 774704900767711256) (lf 10134659219) (lf 10134659219)) (node (lf 30239992635415) (lf 103360468844592) (lf 30239992635415) (lf 30239992635415)) (node (lf 1925351) (lf 7231925398996240449556) (lf 1925351) (lf 1925351)) (node (lf 3162407) (lf 1098999267706437724) (lf 3162407) (lf 3162407))) (node (node (lf 85837127663781805736280076) (lf 8855220867485170778140) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 103916332482716) (lf 81370839941128) (lf 103916332482716) (lf 103916332482716)) (node (lf 16175194343) (lf 111055640854564) (lf 16175194343) (lf 16175194343)) (node (lf 3309923) (lf 120960775454812) (lf 3309923) (lf 3309923))) (node (node (lf 100617059360903) (lf 9297942734051098345516) (lf 100617059360903) (lf 100617059360903)) (node (lf 16174932113) (lf 107759119400968) (lf 16174932113) (lf 16174932113)) (node (lf 16712130775) (lf 91266444820518) (lf 16712130775) (lf 16712130775)) (lf 1080971123422527516))) (node (node (node (lf 2751668233) (lf 7895963147455695224848) (lf 2751668233) (lf 2751668233)) (node (lf 1071961176664260774) (lf 12818087944) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 8191345281055680184474) (lf 891820483057057804) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8658067577) (lf 8117414167024857743410) (lf 8658067577) (lf 8658067577))) (node (node (lf 83418980732527781374738436) (lf 819749693805658136) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 136901614297257) (lf 14967046328) (lf 136901614297257) (lf 136901614297257)) (node (lf 7315693637) (lf 972880883537641492) (lf 7315693637) (lf 7315693637)) (node (lf 3522871) (lf 118759873118268) (lf 3522871) (lf 3522871))) (node (node (lf 221207) (lf 9298239962830412316700) (lf 221207) (lf 221207)) (node (lf 1614019) (lf 846767993437601800) (lf 1614019) (lf 1614019)) (node (lf 13577380161132323242032) (lf 1098976173398310948) (lf 13577380161132323242032) (lf 13577380161132323242032)) (lf 3506545)) (node (node (lf 57727112224777) (lf 8855364991469339918380) (lf 57727112224777) (lf 57727112224777)) (node (lf 51132995625029) (lf 120953259130888) (lf 51132995625029) (lf 51132995625029)) (node (lf 141303956283609) (lf 1098971775351783466) (lf 141303956283609) (lf 141303956283609)) (lf 783720904101576748))) (node (node (node (lf 9887652997285959254020) (lf 6715398548333900709904) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 3288670225) (lf 12818645004) (lf 3288670225) (lf 3288670225)) (node (lf 14832853205) (lf 134148204101644) (lf 14832853205) (lf 14832853205)) (node (lf 3219847) (lf 118759202062386) (lf 3219847) (lf 3219847))) (node (node (lf 12282159239) (lf 116554675683352) (lf 12282159239) (lf 12282159239)) (node (lf 138001394393267) (lf 14497079404) (lf 138001394393267) (lf 138001394393267)) (node (lf 1108016365720617126) (lf 945837292588253204) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3342661) (lf 945863680867319876) (lf 3342661) (lf 3342661))) (node (node (lf 1826959) (lf 8855220874082240544808) (lf 1826959) (lf 1826959)) (node (lf 1035945575395639430) (lf 120952453464072) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 9224480056519836713138) (lf 103361341259812) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3506559)) (node (node (lf 96218878664843) (lf 9298239971626505338924) (lf 96218878664843) (lf 96218878664843)) (node (lf 119311307530389) (lf 3221520396) (lf 119311307530389) (lf 119311307530389)) (node (lf 16980598971) (lf 1098976173398310960) (lf 16980598971) (lf 16980598971)) (lf 1135001675037114412))))) (node (node (node (node (node (lf 1106053) (lf 1080971124630487086) (lf 1106053) (lf 1106053)) (node (lf 6862972516324592599178) (lf 9150422825756193669166) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 121510599237829) (lf 108856349065228) (lf 121510599237829) (lf 121510599237829)) (node (lf 16846119099) (lf 14497022000) (lf 16846119099) (lf 16846119099))) (node (node (lf 3154255887) (lf 783705506442493968) (lf 3154255887) (lf 3154255887)) (node (lf 1466419) (lf 882810540257738772) (lf 1466419) (lf 1466419)) (node (lf 139103053766813) (lf 882786895388770324) (lf 139103053766813) (lf 139103053766813)) (node (lf 3293443) (lf 1098976173398786098) (lf 3293443) (lf 3293443))) (node (node (lf 10330320810210796666888) (lf 1135026961187029016) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 7010609527555859234970) (lf 134153237332072) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 8121032745) (lf 990873288862040084) (lf 8121032745) (lf 8121032745)) (node (lf 3293515) (lf 990899677141106756) (lf 3293515) (lf 3293515))) (node (node (lf 6509830173) (lf 8043618178033072422952) (lf 6509830173) (lf 6509830173)) (node (lf 7046995977) (lf 882803388063301640) (lf 7046995977) (lf 7046995977)) (node (lf 68727597867093) (lf 107759387836452) (lf 68727597867093) (lf 68727597867093)) (lf 878296495001272336))) (node (node (node (lf 872488965) (lf 136352529055840) (lf 872488965) (lf 872488965)) (node (lf 33538393350181) (lf 9150666020136072118318) (lf 33538393350181) (lf 33538393350181)) (node (lf 12618104422856248672278) (lf 97859890708492) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1153060609606975708) (lf 107759119401008) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 26939175837705) (lf 8855401004873196158992) (lf 26939175837705) (lf 26939175837705)) (node (lf 7852154917) (lf 909832139229970470) (lf 7852154917) (lf 7852154917)) (node (lf 1585337444088922144) (lf 882786895388868628) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 3391773) (lf 118760813297738) (lf 3391773) (lf 3391773))) (node (node (lf 14698111123) (lf 7895981168451274506268) (lf 14698111123) (lf 14698111123)) (node (lf 1024061) (lf 81366276538376) (lf 1024061) (lf 1024061)) (node (lf 110016824881924623630630956) (lf 101166478606372) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3342685) (lf 990902975675990090) (lf 3342685) (lf 3342685))) (node (node (lf 3020234789) (lf 9150666016837537234984) (lf 3020234789) (lf 3020234789)) (node (lf 12322920488879339945998) (lf 891816085010481160) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1135041812513980628) (lf 134154915053604) (lf 1135041812513980628) (lf 1135041812513980628)) (lf 131954482479128))) (node (node (node (lf 11208417415) (lf 7822122127965194256400) (lf 11208417415) (lf 11208417415)) (node (lf 26941189349415) (lf 981901273442500692) (lf 26941189349415) (lf 26941189349415)) (node (lf 136354006221012) (lf 103366441533452) (lf 136354006221012) (lf 136354006221012)) (node (lf 2105567) (lf 134154915053616) (lf 2105567) (lf 2105567))) (node (node (lf 12013756563) (lf 85768349646872) (lf 12013756563) (lf 12013756563)) (node (lf 101717107957927) (lf 120959097602096) (lf 101717107957927) (lf 101717107957927)) (node (lf 1925315) (lf 801722104780570644) (lf 1925315) (lf 1925315)) (node (lf 3162411) (lf 972885284268572732) (lf 3162411) (lf 3162411))) (node (node (lf 121506840682645) (lf 9297996768450533867548) (lf 121506840682645) (lf 121506840682645)) (node (lf 1564855) (lf 97859890610184) (lf 1564855) (lf 1564855)) (node (lf 16040911055) (lf 7248150564) (lf 16040911055) (lf 16040911055)) (node (lf 3342697) (lf 120953527664732) (lf 3342697) (lf 3342697))) (node (node (lf 8486322021408760414342) (lf 819749696624312364) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 120410953392339) (lf 108858899480584) (lf 120410953392339) (lf 120410953392339)) (node (lf 16577781943) (lf 101166210678822) (lf 16577781943) (lf 16577781943)) (lf 878296496611885096))) (node (node (node (lf 5033517067) (lf 9297915697060171284496) (lf 5033517067) (lf 5033517067)) (node (lf 3288719405) (lf 120959097602056) (lf 3288719405) (lf 3288719405)) (node (lf 53332555817045) (lf 990900775847247884) (lf 53332555817045) (lf 53332555817045)) (node (lf 8658034785) (lf 972885283597484082) (lf 8658034785) (lf 8658034785))) (node (node (lf 116558232961156) (lf 1135001672419213336) (lf 116558232961156) (lf 116558232961156)) (node (lf 16644513960) (lf 909834889686761540) (lf 16644513960) (lf 16644513960)) (node (lf 16443547845) (lf 7305793440084505690132) (lf 16443547845) (lf 16443547845)) (node (lf 3375425) (lf 9003002003250161090620) (lf 3375425) (lf 3375425))) (node (node (lf 1319063) (lf 7822194198753371848744) (lf 1319063) (lf 1319063)) (node (lf 11953940565910645915652) (lf 93461709930504) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7852679219) (lf 120958627840036) (lf 7852679219) (lf 7852679219)) (lf 3424633)) (node (node (lf 12349415590) (lf 9298113870836938735660) (lf 12349415590) (lf 12349415590)) (node (lf 64327135158293) (lf 81366276538380) (lf 64327135158293) (lf 64327135158293)) (node (lf 1153058410315284664) (lf 882798992432857130) (lf 1153058410315284664) (lf 1153058410315284664)) (lf 878304193461829676)))) (node (node (node (node (lf 1597573) (lf 1135014320695902262) (lf 1597573) (lf 1597573)) (node (lf 8633913991695749628042) (lf 954858784957300782) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 119311307415701) (lf 7248052236) (lf 119311307415701) (lf 119311307415701)) (node (lf 68727329366077) (lf 134152767569968) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 5301985295) (lf 7896026197850478526480) (lf 5301985295) (lf 5301985295)) (node (lf 63225878470707) (lf 105014500835364) (lf 63225878470707) (lf 63225878470707)) (node (lf 16980353181) (lf 990873288056274964) (lf 16980353181) (lf 16980353181)) (node (lf 3244301) (lf 103366441926716) (lf 3244301) (lf 3244301))) (node (node (lf 1261025489527668744) (lf 6346436651858344083484) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 9224227823600260169882) (lf 93461307031560) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7315742763) (lf 1098959680724369428) (lf 7315742763) (lf 7315742763)) (node (lf 3457359) (lf 972888583474593862) (lf 3457359) (lf 3457359))) (node (node (lf 270353) (lf 927833888658145320) (lf 270353) (lf 270353)) (node (lf 12175328513094792527882) (lf 97863783038984) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 8389566549) (lf 108858899480612) (lf 8389566549) (lf 8389566549)) (lf 1080971122617221136))) (node (node (node (lf 2483134469) (lf 702640708586242064) (lf 2483134469) (lf 2483134469)) (node (lf 59927477755949) (lf 954863183003811894) (lf 59927477755949) (lf 59927477755949)) (node (lf 119311441748119) (lf 108856349163532) (lf 119311441748119) (lf 119311441748119)) (node (lf 1139548161054572732) (lf 118760543928368) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 10035244966473436872716) (lf 1080943082923098128) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 7852236821) (lf 105014769352746) (lf 7852236821) (lf 7852236821)) (node (lf 942187) (lf 118757188304916) (lf 942187) (lf 942187)) (node (lf 3490079) (lf 1098993770148298834) (lf 3490079) (lf 3490079))) (node (node (lf 1286173) (lf 9150359765465805717532) (lf 1286173) (lf 1286173)) (node (lf 4094009373) (lf 101165002031112) (lf 4094009373) (lf 4094009373)) (node (lf 13429788193594314358828) (lf 93465468026916) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3440993) (lf 990910679370924114) (lf 3440993) (lf 3440993))) (node (node (lf 88859811084653856798556166) (lf 6862972516317008347180) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13893197967) (lf 990895278289027080) (lf 13893197967) (lf 13893197967)) (node (lf 8121147495) (lf 7248609316) (lf 8121147495) (lf 8121147495)) (lf 878296495806578716))) (node (node (node (lf 13745036271623) (lf 9297861653864642740240) (lf 13745036271623) (lf 13745036271623)) (node (lf 11142328842871013425166) (lf 9298239993616737894484) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 51133398278219) (lf 120958627840012) (lf 51133398278219) (lf 51133398278219)) (node (lf 2056383) (lf 7248609328) (lf 2056383) (lf 2056383))) (node (node (lf 15944596496403) (lf 783718697226534936) (lf 15944596496403) (lf 15944596496403)) (node (lf 135802102669479) (lf 882810542271004722) (lf 135802102669479) (lf 135802102669479)) (node (lf 8929278100447367282850) (lf 909828289731313684) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3359023) (lf 8117459208518689669180) (lf 3359023) (lf 3359023))) (node (node (lf 990879889489084564) (lf 9150539909450900865052) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 175930450870304) (lf 108856349065224) (lf 175930450870304) (lf 175930450870304)) (node (lf 1974385) (lf 882803388063301668) (lf 1974385) (lf 1974385)) (lf 3309933)) (node (node (lf 22542605918217) (lf 7822257251347178405932) (lf 22542605918217) (lf 22542605918217)) (node (lf 133605361377491) (lf 118761349333000) (lf 133605361377491) (lf 133605361377491)) (node (lf 1693423836756623476) (lf 118758396723238) (lf 1693423836756623476) (lf 1693423836756623476)) (lf 92365419733032))) (node (node (node (lf 13624500363) (lf 7822194185559232315408) (lf 13624500363) (lf 13624500363)) (node (lf 3288719377) (lf 105014500835340) (lf 3288719377) (lf 3288719377)) (node (lf 68725718605853) (lf 120960775323660) (lf 68725718605853) (lf 68725718605853)) (node (lf 1056865) (lf 891810589734125618) (lf 1056865) (lf 1056865))) (node (node (lf 1677910035) (lf 95663954444312) (lf 1677910035) (lf 1677910035)) (node (lf 67623924949035) (lf 1098986074036666436) (lf 67623924949035) (lf 67623924949035)) (node (lf 7047274535) (lf 972886381095862292) (lf 7047274535) (lf 7047274535)) (node (lf 3506497) (lf 7748524331441874059332) (lf 3506497) (lf 3506497))) (node (node (lf 1269911) (lf 8855211866882985787432) (lf 1269911) (lf 1269911)) (node (lf 1630279) (lf 12348424200) (lf 1630279) (lf 1630279)) (node (lf 16443662547) (lf 882808885621522468) (lf 16443662547) (lf 16443662547)) (lf 3187075)) (node (node (lf 12349415590) (lf 981879283209945132) (lf 12349415590) (lf 12349415590)) (node (lf 64327135043605) (lf 846758097832804364) (lf 64327135043605) (lf 64327135043605)) (node (lf 2056315) (lf 101167015542832) (lf 2056315) (lf 2056315)) (lf 963864889196724268)))) (node (node (node (node (lf 1597575) (lf 1080977173353726030) (lf 1597575) (lf 1597575)) (node (lf 26941055131661) (lf 8855401021365870575662) (lf 26941055131661) (lf 26941055131661)) (node (lf 134705007206549) (lf 91266713174028) (lf 134705007206549) (lf 134705007206549)) (node (lf 114852675792889672658288700) (lf 103361072824368) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 13892722831) (lf 8855274904083629555728) (lf 13892722831) (lf 13892722831)) (node (lf 1089973376620322978) (lf 111063492804644) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 778327) (lf 747678905225494548) (lf 778327) (lf 778327)) (node (lf 3490065) (lf 118760410644548) (lf 3490065) (lf 3490065))) (node (node (lf 3959644179) (lf 756690505747988508) (lf 3959644179) (lf 3959644179)) (node (lf 4094124061) (lf 103358119641096) (lf 4094124061) (lf 4094124061)) (node (lf 16846250187) (lf 882796790993436708) (lf 16846250187) (lf 16846250187)) (node (lf 3391829) (lf 118760544206918) (lf 3391829) (lf 3391829))) (node (node (lf 10805805200) (lf 9298113868637915480104) (lf 10805805200) (lf 10805805200)) (node (lf 13893197963) (lf 108863999754248) (lf 13893197963) (lf 13893197963)) (node (lf 139104664576213) (lf 111057922768932) (lf 139104664576213) (lf 139104664576213)) (lf 107213926793240))) (node (node (node (lf 4630814725) (lf 954842291477086224) (lf 4630814725) (lf 4630814725)) (node (lf 59926403915789) (lf 954865382027067450) (lf 59926403915789) (lf 59926403915789)) (node (lf 9076798002144061571270) (lf 6979715084) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1056879) (lf 111057654333488) (lf 1056879) (lf 1056879))) (node (node (lf 3422724115) (lf 9298239956233342550032) (lf 3422724115) (lf 3422724115)) (node (lf 1387172460931465236) (lf 105014769811498) (lf 1387172460931465236) (lf 1387172460931465236)) (node (lf 1990885) (lf 1098959680723877908) (lf 1990885) (lf 1990885)) (node (lf 3260709) (lf 134154915610740) (lf 3260709) (lf 3260709))) (node (node (lf 51131384569869) (lf 7895990175650529263644) (lf 51131384569869) (lf 51131384569869)) (node (lf 139100906021037) (lf 945837291111350280) (lf 139100906021037) (lf 139100906021037)) (node (lf 7584210991) (lf 103358119936036) (lf 7584210991) (lf 7584210991)) (node (lf 3539297) (lf 115455969525842) (lf 3539297) (lf 3539297))) (node (node (lf 127005338443943) (lf 783720899605282860) (lf 127005338443943) (lf 127005338443943)) (node (lf 8781650092016033906830) (lf 945863679390810120) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7986667575) (lf 882796790993518630) (lf 7986667575) (lf 7986667575)) (lf 954848888546943004))) (node (node (node (lf 22541666230281) (lf 6862945479326081286160) (lf 22541666230281) (lf 22541666230281)) (node (lf 131403384971407) (lf 1117024657037197408) (lf 131403384971407) (lf 131403384971407)) (node (lf 138003407855819) (lf 118759872757772) (lf 138003407855819) (lf 138003407855819)) (node (lf 1958079) (lf 101167015985202) (lf 1958079) (lf 1958079))) (node (node (lf 1677893637) (lf 1116985074618007576) (lf 1677893637) (lf 1677893637)) (node (lf 9076653869361651925142) (lf 105015306682418) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 7047258181) (lf 1098979474081218580) (lf 7047258181) (lf 7047258181)) (node (lf 3359031) (lf 909830485801779260) (lf 3359031) (lf 3359031))) (node (node (lf 990895282853224596) (lf 1080949679992864796) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 581699) (lf 134148203511816) (lf 581699) (lf 581699)) (node (lf 70926084186161) (lf 990889780730806308) (lf 70926084186161) (lf 70926084186161)) (lf 3441009)) (node (node (lf 57727112241161) (lf 9150422824656682041388) (lf 57727112241161) (lf 57727112241161)) (node (lf 8929206032956583854226) (lf 14496366600) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 136905775554777) (lf 882798990016774186) (lf 136905775554777) (lf 136905775554777)) (lf 1116985077504344104))) (node (node (node (lf 9887580933094851559428) (lf 8855211853688846254096) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 26941055115281) (lf 107764957872140) (lf 26941055115281) (lf 26941055115281)) (node (lf 68725718556701) (lf 120953259130892) (lf 68725718556701) (lf 68725718556701)) (node (lf 141304157634800) (lf 9002920932959310135346) (lf 141304157634800) (lf 141304157634800))) (node (node (lf 5838921751) (lf 100062001020952) (lf 5838921751) (lf 5838921751)) (node (lf 11585104750433446215706) (lf 111063493050442) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 16577781959) (lf 909808495569223700) (lf 16577781959) (lf 16577781959)) (node (lf 3227973) (lf 9002902928456405270596) (lf 3227973) (lf 3227973))) (node (node (lf 1237135) (lf 6862972514117985091624) (lf 1237135) (lf 1237135)) (node (lf 1035945575865442498) (lf 111055640854536) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16846315731) (lf 118759872757796) (lf 16846315731) (lf 16846315731)) (lf 3539325)) (node (node (lf 90068884478223274941366282) (lf 1116987273641721900) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 121510599237843) (lf 1098959680723648524) (lf 121510599237843) (lf 121510599237843)) (node (lf 16980599027) (lf 118759201587248) (lf 16980599027) (lf 16980599027)) (lf 107213927219244)))) (node (node (node (node (lf 1335443) (lf 117660831187030) (lf 1335443) (lf 1335443)) (node (lf 59926403964965) (lf 9298140893534214635566) (lf 59926403964965) (lf 59926403964965)) (node (lf 9003002018649834406036) (lf 891806189405683724) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 141304224719069) (lf 909834881834975280) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 13892706439) (lf 8855391997673941401616) (lf 13892706439) (lf 13892706439)) (node (lf 4094058533) (lf 860280998456541222) (lf 4094058533) (lf 4094058533)) (node (lf 1827023) (lf 6936741465019331723284) (lf 1827023) (lf 1827023)) (node (lf 3424537) (lf 1098986073566904388) (lf 3424537) (lf 3424537))) (node (node (lf 10537361547) (lf 6420241642551826022428) (lf 10537361547) (lf 10537361547)) (node (lf 8389107771) (lf 120952453169160) (lf 8389107771) (lf 8389107771)) (node (lf 68727060930667) (lf 91266444738596) (lf 68727060930667) (lf 68727060930667)) (node (lf 3539287) (lf 108858899759174) (lf 3539287) (lf 3539287))) (node (node (lf 417827) (lf 9150566937645734903848) (lf 417827) (lf 417827)) (node (lf 1810635) (lf 12348882952) (lf 1810635) (lf 1810635)) (node (lf 139104664461525) (lf 115455969345572) (lf 139104664461525) (lf 139104664461525)) (lf 117658683621400))) (node (node (node (lf 4764803079) (lf 1134986279256260624) (lf 4764803079) (lf 4764803079)) (node (lf 1417386) (lf 954876377143345230) (lf 1417386) (lf 1417386)) (node (lf 9076798001593970114710) (lf 118759201587212) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 14093889000144529899614) (lf 1098993765584617520) (lf 14093889000144529899614) (lf 14093889000144529899614))) (node (node (lf 10403094675) (lf 783712100156669976) (lf 10403094675) (lf 10403094675)) (node (lf 65424633258023) (lf 107764957872176) (lf 65424633258023) (lf 65424633258023)) (node (lf 1990887) (lf 7305712375291212873748) (lf 1990887) (lf 1990887)) (node (lf 3211559) (lf 12348915816) (lf 3211559) (lf 3211559))) (node (node (lf 103914386186389) (lf 9297942725255005323292) (lf 103914386186389) (lf 103914386186389)) (node (lf 138551150198956) (lf 1098959680723648520) (lf 138551150198956) (lf 138551150198956)) (node (lf 16175194319) (lf 115454224236580) (lf 16175194319) (lf 16175194319)) (node (lf 3342691) (lf 1098999269853921372) (lf 3342691) (lf 3342691))) (node (node (lf 127005875364007) (lf 7600878308063751618604) (lf 127005875364007) (lf 127005875364007)) (node (lf 1974417) (lf 107759387836424) (lf 1974417) (lf 1974417)) (node (lf 16712130743) (lf 91266713255974) (lf 16712130743) (lf 16712130743)) (lf 1116999920441557020))) (node (node (node (lf 1138699) (lf 8043537100045640073232) (lf 1138699) (lf 1138699)) (node (lf 1071961176664260750) (lf 12818186248) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 9224371956933029675162) (lf 118760409694220) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8658067569) (lf 846774593460338738) (lf 8658067569) (lf 8658067569))) (node (node (lf 117108525670547) (lf 954857684640038936) (lf 117108525670547) (lf 117108525670547)) (node (lf 12416630952) (lf 12819300456) (lf 12416630952) (lf 12416630952)) (node (lf 7315693605) (lf 8117414150532183326740) (lf 7315693605) (lf 7315693605)) (node (lf 3359035) (lf 118759873151036) (lf 3359035) (lf 3359035))) (node (node (lf 221199) (lf 6420241649148895789096) (lf 221199) (lf 221199)) (node (lf 1630403) (lf 118758396182536) (lf 1630403) (lf 1630403)) (node (lf 13577380161132323209264) (lf 103366441533476) (lf 13577380161132323209264) (lf 13577380161132323209264)) (lf 3539313)) (node (node (lf 57727649128457) (lf 8043735273822407524396) (lf 57727649128457) (lf 57727649128457)) (node (lf 64327672045651) (lf 1098999263142838280) (lf 64327672045651) (lf 64327672045651)) (node (lf 141303956283577) (lf 6936777505910978658346) (lf 141303956283577) (lf 141303956283577)) (lf 878297596391964716))) (node (node (node (lf 9887652997286160605188) (lf 6862972500923845558288) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 7583703081) (lf 12818677772) (lf 7583703081) (lf 7583703081)) (node (lf 139103053766869) (lf 81367081975828) (lf 139103053766869) (lf 139103053766869)) (node (lf 3227907) (lf 1098997068280528946) (lf 3227907) (lf 3227907))) (node (node (lf 14429642887) (lf 1080980466318344216) (lf 14429642887) (lf 14429642887)) (node (lf 103916399583387) (lf 134154915668084) (lf 103916399583387) (lf 103916399583387)) (node (lf 7584161895) (lf 990910675210174484) (lf 7584161895) (lf 7584161895)) (node (lf 3539273) (lf 990910678431400004) (lf 3539273) (lf 3539273))) (node (node (lf 8191210140627507527822) (lf 9150368779262130241576) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 8486466157489704943750) (lf 6979715080) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 2007157) (lf 1098981670956531748) (lf 2007157) (lf 2007157)) (lf 107212047581200)) (node (node (lf 129204361732267) (lf 9298276000423524368428) (lf 129204361732267) (lf 129204361732267)) (node (lf 121510330785941) (lf 97859890610188) (lf 121510330785941) (lf 121510330785941)) (node (lf 16846315739) (lf 103366441533488) (lf 16846315739) (lf 16846315739)) (lf 1135014320024813612))))))
set_option maxRecDepth 524288 in
private def p26059 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3e827cac3551f290f3624d83cc9f0f0d247c34f75890e3dd212ec34904b9098e1a48262876f127c1db42078346081a105c1a3041508260d1820888b7126c22d439b86c20e6a2d4c1a50b510b661a382d885b70d1c16d43d386c60f4a187c345061d0c261a28308860f0d1418341c78342071a0e1c1a1038507260d081c8841b068c1064295834a0a5214cc1a505310f661b183d8838306840e0437d86be0df221fc49d087d10f624e843c8877127421d42d5868e0b5216bc34705ad0a760d2829c852f069414b429b834a0a6a107c1a3041d0dfe1af837e86f70d7c1bd437786be0dda1bcc35f06f10f5e1b183d6886f127421b4439893a10e2231c49b08c5117e24d845e88bb126c22e4461893611827f2c35f201d3f5e0d18fd6899b13347f24f93893a3e4a0abc1a502ad3e6e1a38f9aa03f042480ec72f0d3f1da434f501b9a9218346a15019818603a2362c7690d891b663b486d8a02f010c0bf50158a82158a809c1210299404632c825902fd403e02584fb06fd403604e80990045402e249866f094540266588e15026230d2803c66f08e6035459d8fbd2005401680283e707c633a2802ccfb07de3bea1eac36307a9400e0c28317022604ea800c3ef07ce3bf27ffc47316763ff60c38ffb8e6e04ec355c6f30d553fe60c98fea9fef17f418444a78926129a7fac53d0a76133a7f9c72f0ecf1da43b34b3b8926061c23984a296173fcc59d8135026e2c2a59dcb3b02622c7a7f9cb31162e04cc5d74ff18c86192c31343d58af60f527f7c6730c510f5606483d49fdb19cc7cc8fe3099d3fae249866f09463e8c1a84fe986c2146c2674fe79216268c02b88b09fcb130400b81c686170d1418546cd8a1e018c25881f70e7e1b943664fe389f213d432c4fe1845e08e45fe4fdf86c6030c1ea4fdd8bfa0c2a7ccc6731f311d561b183d48d9f157c3aa86ce849f021c1274fd9832a0ce42478fd8861b0d141864fdb868a17f41864fd98242054a7ebc51b00de08327eac65d0b12185a130c34904c1088e1118c25183a086462d4c259e9e08546124223983230ac1118c389fa7097478bc5490a8a133a0fcc19d00c607e2778cf171e020e1477846c7844a1b1a78bc38707063c5a7e8c3ad07353f3e1a2856d0ae20c3a7b8c03117bf13741b346c789ba143c1aa819d00c600c40fc86c706cd1bee39486fa97a3189439dc4090b451b265e88bdf07c62eea360c4bd097e182234ac4b5096e18222dac4fb1ee1044606d813a81eb064433584930a6e021c174872b0e621dec3ad86ad0d9e1de434a87591f9a093c05780b10aba157c0f984ef007a018c013850f09a607e436586c90e521d8c343873b0d82001425881b101ea16d40b1863f022217bc1864fcd8a6e09cc043824c9f970cac1a84fc98cc60d3a252c4930cd612927e3cfbb0ce21962033c06703ed3c3627184df1e193f166c384db1b113f0e1af804501420dfa7e0c2c71ee13efe3bd86ce9f7b1cb4353c7750d4d3eee2fc85f7099d3ee6289854c838b06840e24f7183423dc27d5c5fb090e18b2136c53704da157a1e6c5ff079a117a7d1c6ef0e671cd43994fa183260d4a7cec5f502360bd27ccc53b0cb13e5e24d83450c0e196275bc59b0c55055e2bd80c9053105560aa816502ad1d2e2588fab0a591a067598b9b1aca07747dc8f9d1d4e134475a850d1f3206a435a86810e963adc7cb85269d6f3e8475a8fa31d6e18341d08eb08bdb17f432c45e98bda190c2f44fb9805635927dbc6730c4d3e767ce8fb5873a3a5a7d9c6f50d693ec60ee81a89f5f18342964fad8d021d2c2944fab8e921dbc39c4fa98aaa14a27d3c50d0a513e9628782250a511bde37b86f58ec61d2a363c6f50d8d3e8e2738fa19f3a3a5a7cfce971d663e761c38b9a9f37172408082d68deb1dbc37a4f99846e31327cbc5551c0d1c06380876f0d613e56270803507de0d9a7c9c5c9020210ea7c8c18702c6128c356877b0e551a6e3a9869a9f1f1c043b7868c9f1b1a8c39a876a9f1710440724f8982d2059c130865105b13e1e2a082609f0b03c42d982c50ba61b5c3bd876481d717ec22f40e581d6002c072452f8a5e08ac1148b228a5f2c341188b548a5714bc254852a9f073dfc0714f818a1a14b27bfc0bf017a05fa12fc34904bd18c624f854b076d18be31786410c613d960d28f648eab1dec3aa47438ede1c0238ac76f0d8d1a1634287148cfb19f43a147718e061d8c38947078a5a1c043b787488d7f1dc435f425b8692096a344c6890e0d3df6207836c8d7b1dbc35e436d86ba0db27bdc7311ef31d6c34a4f7781f603fc01140f981fa03e40114f758bf6048c22f4f73810e09bc0584f718096071a2d4c0c10531168e2d484b70b453dbe7b68c19046e376a7b6c22b0452084c6124f6b97fa351c1128d249ed336946a0823118113d9e6d98d49046230424e9c237045630ea4e8c323062627444e98467139d3d96060857105313d8e0b3816f02a53d860b4817102a53abe1f483dd1d5d2f0e1c0838717853d7e16382e0835306640d44f57834212fc14981c88f1f3d5c403826f0f1d3d7669b82a71be13d6e138828310fd3d6669a82ad1c1d3d5e13882830f113d56021804702fd3d4e138828311153d467a88f53004e00ac5f34f539ea22c9c0178b0a9ea300a4016803316193d3e111822f046a34927a6c193069d) (q (ReplayFast.packedGroup 6 0x446a88ec59b0681446e16f8aa2a23317cc3575117863203dc2db828905863f2488ac6d70dcd40f6336818f050640f21e8c4bf06f60f42889c1a3034209721e8c3d1087d444633a8562a0d715e483550958046403484a510f8b2e167c78b510d84be09840ff81b7099d41b6047906ca217190c3288562a21306540a95107825a181c22f5105831a016483b5103a0520d4a880c5f305e943fe19b8fdaa1fb171c16d50fb8cde43e60c884a6a1ef16dc07b82c4a1eb03cc2d884269c6338c41c18e26a1e7393c5f081d91b5d43c623a8996a1df43bc8788d6903b2382a878c1df03ba34d2877cb6f173e076c5a450ed894e439c36e8736a1d70fec21f50e987760dea873c0f10b660b12872d0e5046e08c46a250e5986e08ac60650e3a1c630a41158c00a1c708dc1188d34a1c3314c1148d6aa1bf36bc727822918f5437639a8daf044e393a86dc5031341436639784a693e704d409b8bf0925324a44f9846b126124a6234847512513da67b490d9046e08ac61950d99c8a08a463950d7820210fa465c469119543560c6810ca1a716c42e750d181e203cc4e150cb81e2432a867c2311b5543361e38436a197199c828c18d20a143262378390a18f062c862c3271f91413e1a2812102fd0b46090830c823f016483c411d9eae0b4204dc48b209e04740114071823e026c03850c39a6e30ac10e8dd4a13303dc84c5025828a3dfa0fac1f5062a17d408d902521830bdc370c6e10dd142fe0c99024a0ab120c82a50bd891e18b285dc33b04853f760908fdca17315c42d24fcd831e3f343368fbf0dce0d4a3bbc11508da04421ccc399025a1ddc18650b7813a06f41305033832240ca855d0ab024e0a5285ac03d036142762a5909ca167016408650ab82ae42ac14b50b18a320832857c0d3030604ea36dc6a30db542b61538b82a15715e422f470f8e1e1cc208ec11d01be053a854c2891f39429e14482f4a14311c40c690a0a14b030414a50a3820210f2850d0231f233e4430b43d987b2108a84fc36306c2117284ec0a104c1426e0868161016142662db82c287330e640958460a0b3004c071470da0b21c3284bc47d0c6d42560fe825ea12703c4084509189f6012c1be508f83f63e660508f98a11b01e4845c6930df91c0e2a583c08cf71c0c33d5089835607ba09ec3290279421e34f86eb06a541d60c380d520ea2cea842c41906d9420e06080e6a10312d426285a48eef082c103851b0eed1df605d877c827b0d4409e907f8d521bba83ec71b0e56129a82fc11320bd41ee08e811f0045417e190905ea0f303c408642d185a20a6283bc4a720eb407408750738d261d42838c1f51ba941be2e08658a0db14e41d3506b8aea1962126c539049941a63359048a073048481c50678a32083a832c66120450a06398873f1ef21cac7df8281010e14dc136824f03ae02c2831c1fb047903d613980f4a07307ec81c90618c9a0c3282fc5f305ed4176273836ca0b71cf437450598e3a10a282bc059016141562fd902f824640ba829c19100b24146253901d0219413e070814ea09b06ac0f5504b84b609842a2820ca063016481880b2a09341148125047869e3ebc08650458dde1ccc2535043811e0ea2820c3710b6e03dc2144feb85063faa81fc08907520e142af503d86a240a4057503b812a40e60fd825e8eef04b423046ab8d561dda610cc21046e37aa81bc20f047d40d60f9823ea06702c4818cf790e62129a817c39308c10e5e7d9852c80e30e5c038463787261586096860708c1156e2b086370ab540b60c2902b8cda0d42814c6970ddd409e04a825ea04b19bc1a850118b3e189a807c13319653fb639f855e9fc314d41b883a89fa71bc43af4fd18eba129a7d7c6a30ddd1d76399875c9f33152c12f4f918e7a1cb27c4d00f1ee73dec0584eb783ae3512612c6fb0d151b1e7068dd31c021b1c6144bdf881603923bec6830d1518fe0b1863e8ef730dc72782251bb11de62a0825c8eeb03242bd829a81d3001c00980e881eb0d1407a477383423fb23b7c34920211b360ce86cc8ed30d847e8476389263e423b0c3491fa51d6e1168c248947199c251475989b63eba3a9c5f91f311cd611a8fe08a230d545ef40678a22019a394c16b1f111c463388eb683ef06740fb46f3831e3dca0d8c19b036106be0cd81ae871f0d641c7436786aa0d9a1d3c499074d1bc637986f08dbb1bcc36e46a58de61a920b1c73502c51aa639a86a88dcb1cd438846978e6a1a5a351c7350d45001637280048d771b9435d46938dca1a4a341c7290d051a4639486908e7f1d6c3ac470f8eb61c3a38cc7690e311b563b486d48e3b1da438e473d8eea1dca38bc7750e2d1b863ba86e08d5f1dec35746878ef61a1a390c77b0e411c6e3bd871a8e171dec38546df8ef61b7a36bc77b0dad1ce63a987608e4b1d8c39247038ec61c0a347c7630d1d12c63b784b0892f1dbc24b463f8efa18fa357c7790c7d12c639c84b08d5b1cfc258468b8e7a12c20b1c6af02c51a1e3568162800b1a2c00246838d0e001233fc683000919ee33f80048cf319ec00244978cf2001222ac49508a9109e24b84268853125c21443a989320ea21c8c35907210f161ad83c4a047124c25144a189261282810c19320153fde1a28ff681d7126c0754fe983463fa27eec3451fb93f0627d8fc0a01f06442524fa18cde) (ReplayFast.packedGroup 6 0x4f28bcc5230cbe1572294c27b2059114e1c7850d074a114c29451778c8a193431351758ce217928b9c187027545c613d828310e943d633390d2a0fb199c0c6907d21e929ae05c8a6aa2df15c4559516d8ae2168287fc1fb21fd45ae0098298a2d3166c1a15167858e0a5a8b2c4ed0e95458e0a580e48963067426984b0a2c304248afcfaf069d295652a895ca24718342c84a5594aa11ac52c4fb1825e01f2323c0c101c505f601784d90452076c0d4416d8c8e19542b1817d02da127c89141af89de00f40eb81ae929f13647d848a189b206a2345c94f00ea2282342c4430bc919fe0c9866f06a63e8c81044538a9e0f021e2c0892065000e227835909d61c1434486850d16000c1e240bb86b2457405d867e88a3114c228863ea2bb113c2b4515b8ae24566060829a958715c4561508b844a2a0c84585108cff1a1433f51579fe6174a8aac2251505454e80f9022a2a306348a7c1090d3e43628a0c00b096e0db289ec4e7081a447a02fc22500bd44d6037851b073502362b8829a8117022c0468496a2630be419f4a5b806e296a486c039120f103c07348c5918a24344828475120d2436235846f12190936047824ca24702d41e04fad9f5a0d4a890c75d0abd446e288908b15953fb6336834c9f5b3fb43764f57832619bc2f88469064e431478cd05b0c2d2f4616382de960b181c096830c96031434532c4dd14c92bee18982a91f3907a60d081e88947124c23885870946232e7f985ce918b231446588c68bdb19cc2f647718ee213aa57bc2c71eae0a62579caf3054e0aa45934af3965a0ac45a34af185f20b1c14a4ae585f2083256cc4bf038d2b4e0ef8d4895a30e941c74acb80ca01e2564c44b158e19d432c4ac7889616f42214ac385f20a6a1c7c0650a1a0e3a560c50f044a07e255cc3851e312ade16381c68d7f13bc85a46798d7e19e2559c2c705312abe2e490d68e0f01942868707071d2ab6017802b16312a9e1a381cb05bd2a560e681a8950319a41a78a7d94da173a53cc5e117a115a605d8569078929d6287852c94e717842d14a718cd2173c1a98a6d8de21db23a6c7390e9929ae22783c494d31af40d74a678a1e14a2532c3670dee14a252dca5b0351298e1a283471541298600c829494bb0d141a390a494b72a9c35c46cf846e06a202fc50f0eb100ce02f913d006513ae032844f072100ce01984eb00be446c56886cf07022b3a367ca5b00662aec5308a5d09d61364367839d03522b6456986b50aaa14347d64a5b806629740178a748efb3ecc29440338d9e00cc52e84eb09b2017c88d8a5b14c206a43be86b515821bd454a850f0a1a2acc89a8af094c313ac52e81db03ba297a3bec4eb14b61b3c0198a5d09b206a435886b90d6a1d0c34886f50efa2a54287850d14f20e14531477d94b61b3c3be803314ba13ac26c8a73073a0e845618a61158d298e35a86f50d721a4435887430efa0e841ce86cf0066297427584d914ce2994530cf810a1a2ab252dca7f0d9e1df40198a5d09d6136456581db03521ae4348839d15f2019403c80a714d51b3e367805f04223ea452e8229043a2aba3bec4eb00be446c3be8a8115c91df6275805f2236298c53046cf80be08447d48a5d14e2087c52d403394ba00ac01b8025054e00cc530912314d907d613381f489d72c1453e8a5d14d200ac26f823715721b3c57b806509d61ac435c86b50e861a4437a839100fa14b42378b0107422a0457544eb9572297411b84df00be446c579803f00560d5c0cc8179068e194c1a481a90396070c8908adf097e13ac56b82a7054a2c1c5459131087a450457d85690ef91b3e55c8a5d14fa08dc26f8a69005644d455b824f159206a2127c0630d621ae435a87150d221bd40fb80790a5214b429b80a70cbe1b3c1274ab98a1e143455b913515ed297602f911b14b929e6538913514f12a56269805f0aaa14a4108821904623ea45384a5d95362a541c28a5c8d971b2c3488a829503017c88d838707062bca52dcacb00be08447d48213157100ce0198a8114b5453620c80e6a29713141074a6387020e1c5314b0396120fa45814fa9868a0d1c1a482091f52081a572cae5070a29828a4c26f12bd2b260ec8ac88cfb19f428451478176125a8a2cf8d0211450e25f81c2a283030c2028754a27f001c00980e6a2430d141a383490382070c0099120a27b0d141a3834922770a5c14a84bf0026072289cc06300f144de25e81c8a26b0d141a4912d8a3601bc10744b18a1e12c2540c02b00522a02890c4bf0539447634186b8a2370d1c1a490c989f6012c0e44fa9897a00440e44aad80ca432403e4aab8b96112a552c06515492aa6032807c954f1bec1b34aa58d721a4403e4a8f819215ec14e45278dea149a02fc05f151d2a8e2698fa8954315c414b4a9fa0e601f2541c06300f929be00c80e680bf446c0e5912115420a9414f82a715062a945568aab15462aa426c8a9f14de00bc0d4805f0d1f1a3c35a4a9f868a4474072405f868a0d240978a6f00fa017c0318065153e2a9c28d820e954744b455151338072448a898c347225f1784170512d868e0b82147c28f096144ae359867d0d6a1bd426c822b0aaa14a42568508a25310ac7ef5127880a449606180e6a247139c8425121868a0d1c14b90a50ae22a0c1588aac95572aac11b8a6ea23f00e41b6511b868e))) (q (q (ReplayFast.packedGroup 6 0x162c15c52098cba16242e752078bc213a28ffc66723f3063425345578aae01ec8f8c31123df47e447145578aae47fa6b1cd611ac62d228ebc2cd038d155e2ab807a9b3f0f6c0724557a40a12d42598d9f0aaa2d4c8eb81eb23ba36341c18d851b46139c6d891ab0366155c18882e123de477c47051ef83160d3c8ec86eb23e21a7c36c8109055203648f751dd8762012c1bd51d79b3e15545a9831123ea062c02e91dc9b5717841734d9f9b3e36ac1d892029b5707ac25a84b30a9a06d48c492029b3f36bc5aa81df0966257c2a592030a060e1c1bb91d71b0e3694220842b09ce0e844b38d9f1b660f7c6d552058e0646c2901cdaf234e2d5288ac27111b5439e8739115069d358e1c18d62a40309c44dd51ff9ad615546b4504b85fe01b482551fd85fe08328fdc66722ad47e64fa91f7831647628fac27f119947ce13f8960a3e303c44e351ef938e278484c844113d147b6069914ea3d70dc421451e9850620ca8f3c0d90211479625380d9203d257e138827f12bd478e0ae8138a3c3141c4b751df832647628eed1d912d9473e8e791db82ee02d277ac385070e3bd2810d0211f463d328ecc66f208a3d328ebc27f12e1475674e8387174147465d080a718a547361418878a37f279c2c489e4a36309c4141886884b30a0c43d407b84b201ec8df5157a2ae129a117c1b305b101ee6b48d7b045e01ec6bd864d0c8a0c9c4fe91b10c59472e06c892480f701ec8e68d7b045e472c8e851d38d222b2a8e8cc0d1af6193432a86450c5a36a409b8283126221ec0ca8f611ec6413c8dd51cf896a12cc32b91b3016a127c04a854ca39b35ec3098da92397368c2f08f958812112a4ecc5e1089501ee32686450c5235ec117807b1f2a27f203dc64d0c8a18a46bd91cb1b62183c03d407f8b66174a03dc64d0c8a18a44ec400180fe000403d49d9845e09c44de828310f6025432681eb04aa02d48d98195061a24c418b89d8a39708bc8d2822f23923e563078db0984b30947ca51c984fe25ca88dc0312235471e141827f10a147167f984a68eaf1d9c3ab51c3812a096a8e0c327137946fe12c8daea35b1cc439f855884b346fc12c822d0aaa07c46af896f03aa344c5fc91ad237146fe12c8d6aa37b09542a651bb864e0c4c4ec51ad8c9a0b448d64125896e12d4259864d23420b1c14c8013024a072412a830ca3730c4c4ea51b784e2247a8dac58f0b1627fa8d9c16502e202d28d1c0c5053105360ca814ca22703cc8284259845a096268cc54b2311096612c8d19234615540f59113234a46c624791ad864a24b2889c4b7096a1934322862d222627f48d08613058e302c2d48155191e04c449651a3a3460e848b551a39a32303c32686450c5a36ac0f58137096a12cc5aa80a7004e01fc3468715070e361c273839d1b66365c30891a310f646ae1dd854ca3530ec48c451a7870a363a8d1c24504aa019c6984d199afa15546018d1903d5347630689fc9a3312d42598b4b014e21dc1dd854d036a0e141bd8d70960300c4580425984b208b668c822f045a303a68ccc03046235f268bc1af17652fe625a84b323450966326864504b2469c8d481d517f234842aa8d170c52166428389fa9a2f15544fe860f0c26348c68e84e7073e345c68c80310a1a01945808aa307b61d243a787430d220e4403e844d025e12428d4c96f0aaa46a4274832712e616642818970a353193432284e7074218a46d98dab0c2225ca8d3d1a904b3193432291ad04b218a431690110b32139c24791ab03be2d542aa89e313f624b44fa8667234d46ae4b7855522d7361c1c38b5484b312dc25a84b304b2077c5aa855522d6444a12cc4b5096625bc2aa8c0f16aa029c42883bb0a9a096405a8195235546be0ca80b4a35b35f42aa896f03be2d2a8d5c973065a243a8d4cd7d1a2a15540ea896ea2d7468455bc2c722d62ada8d3d07511c5469619389fca34709540e28011041546863268309061609548cfc06d0415444e4fe831913a902ee0cf80baa12b444c84a510d9e2e443283bc18d20ed40c60c490308d9b089436647698a261da2891c4db2245128e32e84a2a257076c895411d808e047286fd0e521bd428633090a0823f062408f43998c0e0e62367c02f0d9d29ae1f08a6a8bdb0d142f6519b80620d9a7e6c2831f9940e619a9038a02312248084feb83223faa8c2c225233544a607e91848f4317243d04529865214a24a7c02b129d1afe0eb86be955b00dc556502f87fa44a27bac485205d3dc61aa8f7080cf06740334f4d8cde3d3224dc49b1ee94676133826b0f89466e031850f03ed428e2e490a2a32b12048ca51998b660b0a582c1fb1609465e811870f075146561e39190a3273c8c79d844f1e614646091845ea31f1944326857d1fe946360248378a31705bc0b3814e87a3004c07d83d0a31313cc1bd5187808a05fa8c2c1b905b1460e8c18cc1053e32328c1c2ab05423552679c195012605fa127c50f049d32fe65f82a7054a33ca65fccbf056239c28c0d1811d0a0ac46625181854e0a94686517fa0d60a6a24fc49f012e05fa8aec18b0211435e0d0835f09f63eea3d0d0d702020fec21e479f8f3e1e842674725830a063c0c5882e8e27113c8ae847b88f61c94389517d88e633fa15bc289056d40fe29a80890dde1bb434b86e50e7e40fc058517b8a86133a09ec1870cde) (ReplayFast.packedGroup 6 0x40825b0c1db039a2d82850c32723bd40461fc843e80cf40441df80669edb0f1c55741d383be074c0ec8d1e97f73db45fd458786221bac1a744a3831a128c2c3863921414046808806723821504933924524c9499e1338886a4cb099c41a51c1906621d4326864523ee0c44193832510f642f4421501184f2019c2a0925f00ce150446d864d0c8a4704931901104de26c433780d92209470603385410c1609bc8e091f6a4c709bc4de5261864e47da46dc26f11b5497e13789b6a28b45142e7525d8cce129a92dc0190026028a92cd01f201545268a4925904ea09ac4345259a29221441338852a29309f413c9148a4af040416d525583b23242929cd2719120e14579525181a603644a651cb81a6472a927c18d094e1cb435380d3229e41dc0ae80a702713ff67fe9022a43b06340c48860a303199c4d34cbf83be076465f4d27a30232fe65f924f1b612bce579921c9837185431c85ce842f085c60082131835085e11482171a4d493e15482b11ab149365a9924b854e2e32924c66108e2408a90bc18b13ea19bc8fb870320ee03b40ae80f101e627244f58aaf214649242209216a4930f0c4fa84a70e561c84397876706221934322865113f6112c91085070baa0f1c315915713e227f431c861108a91c3638683a8a48f09e441d5245864647da24fc195093d490e23a832d20414906246862aa47f03ec1eb523d99d233bc1c08d00885303cc214523b82de0b6a8eac46108b6049c3aa4b638a06064c5b151cf8646477a8ddcfaf22b910a61b885b1085146c60c690eca35b19ac25351ab8cd6128265fd1811921322665f8c88a27344e434e515f83d606cc7c6c2e103e13e1619289209de30c948ef4de7a3be271a5e1cef11785378e2818f849b0347548d8895f984621da2acc55904ca257c13589b883e70e1c1c28d8080f7236c13888e280cf46ac03d81f300ce08ac10981eb04aa12cc5b58ded070a47746f44b698a062d8e33591ad094d1c0e3379050849f062c069832522be042a092cf8d0219019e91d806703e627d40f591df062204948dc40678e0602940f9807b09a2019c8d581cb03d62d8c12a855516d23b4c5904067a47607cc0e5807b0e061344259864d0c8a00ac0d486b10e2a46ac12291cf032a2c3c0f58b630356477412a8555247a379c27383a1073a189c0338343049e04948dd8de29bcf31841278de6a47b0d949038ef0961f47240f5406798da019c587523b83e207ca91cc325204148de5e082b1166546ae25a84b323561c0a91ac271136d48ce0868f8d0b9d1c0e1e0854b23aa1c0c43b854b184709bc4dc4c1f82020b62587cb0f183e0e1461152318816458a7c2c6651f091c0e381920494d329a4358522d805600bc5914b638a9609140e581eb035609540da918918d648c49168b62a46300bc0d486b10e2a3b4c0538be1178e0e040338bbf073a2f32635cc7b16460e146354b6396d609545b14f1f97c23c241c18f1ea43f193432283390c59149e29386b48e071c0c8ea521781b2278a8e4c1b305c144e636b82c49a2f34041528e7a982f031c90b41f380f607cc0e68c1700f607cc0ec827f13ea238c33791f7055641da0f9cd2f0ab2025403d81f3045625bc4b681930cd602d40ca84a70e6e1bc448781930cd62fe6192834e8ab309944af896e83e701ec0f9822704f6487a0f9c1f31a5e01ec2ac8311119a47dc4b6455992de09142688559121e44e401781a90d621af41928bf91a2e3ba22acc96f014a1344097800118b60c9c18991c91fb2258a0f9cd2f012a01ec0f98213238615644b75139921e0c9462d4ed3805e1a3c89c4001805e0004347c68f0351156633684b30c9a14c405a91b303020654487896d23ba129c398873f0ab23b4c917c31123b13b4e1868963062e2ecc1c28ed29b973a0c1528d0a97f337945fc8dcaa45b37a41c28dec95e72bcc59f82a51721043e0878b3c8e031c041c84d178aaa345a60bc22b1eda08a45fc8c16821f0a945c6410b821e0564085522b82ba04ea914cf9d12d5310e1538c42a38f089c115822918b534be69791c712de09f443b52279fca3f0c12d522586f6027412d4d19a446012c68c5221889611241fb843e9a97352c1548c82a42719a46c85211962a31441c38c48a3ab09ec909516b808e071a823d16b1b5d34c68ea8ebe97f72fec6984d918316411a6a8c36909d132266c88c8905523542602c231180934be13d92108aaf120c313426584f6489203dc2650aae01ec25a84b3235612cc69781eaa40704b4187407ba406155c910807aa44b09d4133897ca447012c0e2522184ea48825a0cb4103aa2d4a910c311243f477c4d051d7808e475a901c27b0aad099613285569a57368c2aa8da484cb09ec259826503d6477469592129a5f4774695c2551685099613d870304c92d0e5a19203043234bc1c28d2a9a6334c410b8c0e96872d5410c8b4297f708c410c8bfaa43b2bcc5ab50e78cd2062c873521b869e29b42e95219a3be292a519c0f301e228ca825cbdb17933d0c1c38f049197162446584a697872f5c5e18bb884ef05c4825825a84d32f245f1838117810996134886304ca2222134c26904ee25f290bc2fb053548561338a20a41f0634907521384f2099c444520f8b6603c4333920ea42309e413a8862a41f129c397920d8d3e1b643b3919902120aa42e7520b81b2)) (q (ReplayFast.packedGroup 6 0x4974397869f023e26b2351c11b24be1a8c394811b0642308c03391f70f8e0c4400e47c7823647dc1378313135d007629d864d02420b4418581a304160a4c00e46a38cce1a8a394c26f123d1c4633387c6803b00747fa46a381a6441222ac65d08a90c8608d8321222911560c38ffa8643046c91a8321031a1ca432686a308aa123491787109367129c4b5c7370de2431a472c64d0c8a42f2351c45502361c7406c9235031a153c2ac83210cd6129c397869f0e521a8c32b864d0caa1914328810901da03c4079905113660b7489482d705b23f8c7ec83bb0eea0dec5574455823648d40c6866b094e1cdc37890c716c50c8608d92350642046c8db866b0a9e156439486450ca211542cd896b20a21fee16e85e688ab046c8db80d30cd62d8c23a8333203d0c8608d91b7246a0c8438e43f18aaa3382190c66b16761cbc38c847301aa046c2a785590e521a8c03386570c9a1954322865108aa407c07880f3062241444d982dd1f36307c8d98fe323ba2abc1e187e907e214542bf830d0ff60c844725153831a03642389152a2af05bc187505184e226b20a8c0f102a11ca608d872924691fde24581548e53063408d920120a21ca43fb848d031a455c8bb47f7823648045b185890fed414608d92010e5248d408d91b7030641448abc57f0fef19943fb4ff39fe61742828c11b0cca46dc0c18ffb16c6034c876831120a143b63268645091218aa7fdc3331ff5414680f904188ca45da80fc18320461cbc396869f0d4e407691581089ff711d42c48cbfa4fa408a4d9c27113652d8e13889bc91cb09c44d74729823648d408d92010e521c723fdc11b04e21914326862913791ca60c6866b094e1cbc3b3858b0e511fde253872f0ece1ca628185d08e3b09c44d846d3831a034c22a8473167605747fd46a38a9e4812142c54722f505462d986a28237019c122854b0a92150408d81cb02a21fe43fd8f1720a2029414286d30d7a23943fb83c913d6238c4fa85410316152c4ee866f094e1cbc38e8729208227223fbc54113ea15043fb88e28fdb06343f647f7831a15044fd8667048a1fda472c11b02a24144472854111c615044fa866f13c632fc4f5809501e62d8a65fc54113c60254328908911c6272407888e313ea19bc5b1c45513af46bc49648e58a820544471854102a2046c0e5824520a2029414286d30d7a27d44fd8245031a199c3fbcb69139243b486585b3035e455a1e4c65107911fb6079925d0e5e1d9c34f91f702120abc87a4107a03a041a3b6c3c90fee133a36ecd030aaa3402352c18b203d1a8e06c858b2289054608d806702a245c447086a30cda15242a285f50eda27a4079818b0a96276c4eb89c70b6e47ac38f86dd0de21a9484c834f054245723b6c66d0a92152c32890890792271c07889e1031602548d7892b01aa32fa351c8e113ee2da40c5866d138e03c48d0876b0eca1db435186d70de245748cc82a1069d054682881510fd702548d78ef1117905460a890512506025408d85450a92152c0338651031a46b4397869f0e3a239407887ed22ba46bc5b191cb0fd616542134b638a9602548d785490ca2472c1e4c441079125ae078818d23d91fb60788721099e41041b1835f0fe210dc220915d0fda03548d787ae91cb025439491af1f0a477a394c09503660b7439480b482a319ac08d8193235a1cbc3b3815112d64684472496b96d223720a8c193235a1cbc3b390510cd62d8c4b591df01e2453c0a891a18a0601fa5b1cb69023525ae0c991ad0e5e1d9c32686450a62272c6f3850316c60c442e8857f0c1e25aa844c1b305ba307a828c54b0a820f0280fc0d3197f0c948b04b69836607aa4ebc1b305ba07ba4b5c62913990f261e48969887610dc07f837a8fef0d8c1af843682a303341888327062649cc06c89ff13ae06540908151091a27923f5cef1124d1fa60d283630af6133a3e3d08923611e5e3ca8797099d1c863f487eb099d17d63fa87f7099d0f3e65f8af2823715040338d2f2506046c3fd88e31e2e15044b7805d0ca227d4337905101da03c407989c913d625ac21f856f242d046e13f91f50a82019c326864512da1f1c2fa8971023616548fb8311064a0c9c487924112e5046e2a091f512da062c8d6872b0e4219b403387c71a5e259c1e791f3023625a407991e482371514080896b245e046a4b5c5450a92152c3288d1906f6470c16d8011052608322fac18b235a1cbc3b3864d0c8a14c48f08b6923ee174430785f4884f16dc07b864d0ca21c7436c84268beb0c442bf862912e5119e1548d5488ab063406a901f16750f3e2a0896f031619b4697809501e2453c06a91af121d046e3288101155e0f0c2bd83cf05b625ac8d0846712c617d408d8454a51336341c18d84a50f0f2422551e18a064782942c1d91b454a0e0d181a123854a068e588df01b622f2213c42721320f0c143857c8bab15bc2d245d18baa18d42e847878f0e1e1426747c78f8a1f1c78b527f891245da4ddc87904de26ea92fd25f10e949f6397872d0ece1cf42e7927b8c723f5293cc3390c5148fe21e923f086d49de034820aa4eb0364085527381a624bc907892088c7118c0b7843ea4e3036448a526f811e1c3607b870ca4db0cac8ef42f38be60bca935c7670e7a306e2c48c1a8e1b0dc42db870ca4d31b641614f6d88923db422551c1864e) (ReplayFast.packedGroup 6 0x31941c28c70a357195c32a823f03e207ac17082cd235605fa8d8c4491785118e326865108c546ae17f91829d1f3a3c2aa8e8ca34319b41a7519f8622090a8c1c06d1d9945ee1218150a2e319a41a742c181e20b028a9c4f306fd445616381eaa1ef09c45124d5b99260aa46ad50ed8ae20a62663c2a7198d43ae334921aa1c33ad42aa8eb29cfb34ac36e82a51cf943660238586a0830f2c21d4f3b816e125a68bcd171b453c7678282a71ccd2eb676e8ec7070e2eb273ece7b0aaa39f2766c515041d37b6279837693d7059c8ed404d896627aa00ac0150022001c0dc80f9009927b61df8151047e14541dd89ec9bd3242413888ee997f3c5479d838517a92dae76e8ecd070a2eb24a3c313064a0c9c4a34b63847e090c19a820e8e4303cc35246a38896112432886a30e4210fc1fc84e91fe92d0e0d1823e93db27b42a64a458c9a191423f862c86170904185820e93db13d40f549dd93ba255a4f5c4b50a992776138893a93af167c8bb49c3864a0c4c4a2495d92ba09c44dfc325064e24fa4aec325064e25722c3c6570c9a1954322858693733c741c18f0692bf1da41d142fb818e0bec14a491f808a0dea3f8c51504151fbe5a18213045637b46f4838516d51f7e05a80950ab11e5e036817e8ebb1d748d545879fc6072207bc0f70b0d1e1e06d88c684a306ac1284151803a099c0a8476388361d5e06180e28e4343ac2244499870e2c720a8c7210eae054424c8763127a0074510926d145221dc3b6c31123bd1d8e3ab849902a20074510832923bd1d5e1df872182a20074390827924c91c8600e8279003a054492292668e3f03b416d42938be211bc08a82928e1b16243338cbe8b0f11ac08a8762885311f488344278eae1742195c515041105462a0870d02a2126448441518eda4a0c04a832b09321c342a085490a960074033865114ae209478b8275031619a44d08429084e054487687210b0d10a6334818b148a2944214871f235e1bc44ab8329069d05462a08a57149619a40c58b6902a228d23b6c4990e1a150400e8279115d0cae24c870d0a82007452b8a590cba0cac13a818b13420d3c37587218a82295c5b4832114691c46115822917e91c368e7801c8d471a8c21f449984f60072213c56f0b2e112c4b443c9a1c64382190c0f10b66483208dc4650845007600e8321093214f429f853b0236019c32285310ca21e1c21389db136e17d404785950792179c4f482dd0e1a271a213c067003a0c843c3853d0a7e14ec08d86450a62194421385eb0bce11042ca859b0fde1e5c39087df0e2206343309144884f14c408d83210a7a14fc24c801d0f0e019c16e876d0792165433781930fe249fc3378193084e42844f647f1937e26b48a289c28edb14f429f853b0c8a14c432887210fbe247c93787ef08821db44b485e5034a10148c191de884f109c86c478786420efc3c34777864a1dda3c3c7870236497a3c3c321077e046c00e86450ca2236c80e818d0f0e1fc42f385931faa1984238896b20451fc624c801d02360b743f880f122291fc608d801d01b21e1c0c68b631faa164c82092588f0f1e1c190449989320efc19047ef8fe21fbc7fa47df8fbe1f747fa449982364522190c11b064226e400e88e322a6257c1dd89f513ba023c24c818b0a6219443379145094e27ac39584410e16410c1b7843d086e03b40bb83c70d0e27c408a89d68db71b6c87b51538642238c8a989f5139203c44f1818b0cde47928a9c11b0ab2454c00e515789e647728a2c371228a129a8a9c2dd03e1257e190811b12bd45163879042a25300541bd4bf9830a2fe288ac9ad04de21aa85ec4712381417e25f84c50a991aae069832503061aac1a747878a7a14ec08d80670f0e417c13787dca0bf14f429d811b00ce1e1c7fa826f0fbd40764d8826f10dd3f56931887a984703540c5832d08ee3f24355c6eb0dde1a7c354901c852704ec3558fd4803b0c8400e8293077e238a149c01d06420a4c1df89fa8da719bc3694293803a0c84149905e90ef123c3b9d1b322110a4e00e8c2305260efc1908fd913aa0c4c8fb45cf891e45da149c667031a308c19080670c9a1914149877310ee173c1888f8501e242f42cb862b08ca408c397869f0db204241509198a17b1ebc85e45cf8cce019c7a686eb0ece49fc2bf85970b9e16cc48f50bd923e3fd407886a50f5921de333818d0c9a19148e591f706223e1407885b30212451434f857f0e5e18ac23290228ee724b482889c88527199c61183210236019c85e91f712460c4429d864d05261dcc3d7c3250f5d1dce32b864d0caa19447fa87730346069443b4923864a0c4c49150bd925a0c94352902101e61194235847313d627c43e389e2984700741908c2320bf0efc4fa4139865a17cc089905f0c2a04e426f8ed2a0a303c43524c23864200741df926113f90a4e1498309233e0c2a5b1c66122a529f633080d308ea407a48fc7e30fc23fd243bd15705b51f1e32683c7155e116c27983931f711c463fe87ff099d1a8e943843c803b0c8408d80672292497c4dd88db0f8e1a8c43b801d0e2221aa394d0c70b1229f2351c11b1376236c92f86a304de1ca2351c11b0d46236e46d88328f8f046c92f832100ce1f1c43b82e1003b247c421801d23ed247e19291f6803b0c44189801d10d91b4e19286d28f8f1a8c1704729831a)))) (q (q (ReplayFast.packedGroup 6 0x3fee79c83e51a1937ae6f58e169fa73f4c65b83e9194d3f4e1f683eb1c553efe135827f142137ae69b81d11b6928ae5158dea930f045408989869f1b025405a4f5789ea070a518c0f101e628c25acc26b04fe28820e9c1d316b13c8646a8271119d15762ae889a9da713d48de4b5f97ae2d7c0e88b509d6f3dac10f8f6e92c325844b688cd219625c2718c225047234a2696cb8103ba351a515ca2b1a5a08946044deb9bd631cc10e8da4876313cc1d8854c9c5f15748154e1d9c1638041c38b6e9bcb0fa41b34b1b96360e045904bd3870e0e0c790455d9fa615725b0c3e907ba2f4a5a0cbfd18fe04cc6a141d383a62d845a04ddb92f209c44c94dc789c6394a689c4d91e952d6e6898b4916b62e7a689cdc71a26075c6b44dc783ba073c6e34dc989ba135c6d74dbd89b2137c2728f0898d313d40e24b5b83a22d6a59bcc6916662cdc1f18b3e98d331a41f783e517a531a65e083e7176d2d666348b7f16b22d12634cc691d6e3442634c1dd039e36f25acc1dd03a22d625aecc6917622d2c0e88b5c98d331a46bd81d71a2931a60e781dd1b91308e7178b7b070a390a610c98b062e246260dc9a104e225ea403cc1b04fe09ac4034c1b8fa609c43e44a7d955e1122536ca6d16fe2dd41c08b7294db38c41c283871c3929165bd8d4103ba390a515c21f1841287626f84d31b450ed61da8fb89437462445c801307ad19e605c8678872f08dc1cb4a178af6485a366c4e50d99086e10d90c2942b2fec00e421b9e9e376c10d8d46844308847a78dda9417112c808844893db316411b8d7a928b316c6f2821d1af91f1e3e3892d062a25124d9d1ad0a064482465c5030abd22e632884f312d237b2455ce2f1c860e0471148a7822a11ac8b9489b8cda0d4a2aec66d0ab922568228fa091230e0c634488181aa45f241ec1930cde4122401cfd320551f1e194831713a91b3610e8ed28d47064c0c58185118d195622583cb089116be5d180a718a916b633388ca88ff199c8e290f488c7195c32a8515041e460c034817e874f4664149c15d05e909461419244827311fc31340ab82a204e4440846301564a1c19383a681570a4c231818904a214fc13786690f8e49f42518803218a162419380590dd61bbc37386e924261ca435187670d2e1b7c39e815d0c7216b42d78a030ba202ac60d82f709a61b323e3c29308c61a8c41e429388c606244f6927b052619844d9446393da118c41f90a11071118e4f682510a7e054444a8b430a62062c33487c7116649fc443889b218e023c37586ef0e520c8437285b11122229408083a906de118a44cc5890572431a3e3c9ed0d461f1a44ad27b24c20a4a41ec18924ba1cdc378922a8f8f19a444c470d866a090a351c13902a20cd48bd43a784de477c477413993da065c09c8151074e090a231c6a321450e9e0a8823f1d9a01a48d5413982a204e419b917a857329b42e8423b834608ea149ca2b117106c63ba8aae827327b40a88139057247cc4f682510a7e054409c82b923da128c0c4927d04de476c50a90c71276282c3778c2301a61b94507829314360f1c29883a9074e0dbc1c58462808301040d842b993da05448ec81398422072c38688b1107219a4459884b0e4a48148b885890e42034c61186eb0dde1b9c37488a50526227436a86a90dbe1cf445482b9078e04e421488948e1b064c386882f107a20fc3378ffa8e1b48148fb44a384de2892128c15104a22204251412581e6049486944a393da09448ee87c703123d4c4578283248a0c9c251870d08d24904922864d04de499450e9195142d1f1e0a882510f8e220619d88e48f8f27b40a882511ea622bc8f291dd0c9a063445382430622128c386888108ca11a43e391952322472c1e1907c914f162433487291eae42f42d888ab113e465445347c784e22212128c7c713da47747a9825104de24f445783250cd2493a3e3c28304a327b48ee8f531f1a054410881cb0a6219a453e91f523c2213444486eb0dde1b9c19286d50ece1aa47df87c7113e162c90586a521b217440b084d903d63b4c12847c793da3d4c8ee80d302a2291444b9003115e1194334846b0d4a22ac07987c7114d291619b8a45115622bc2359238a3eb27b48fa91dd23ee22ba8fac325243529f64f691dd23ca47d4426895d14f947d690d833314fb29f44574a01940247d2943c26f11e94a0e8f98838942b09bc5129265142949fe3c6826f100949f60448087141549ee8f688b0a4e707c416681eaa4db417c02685a4a4cb162432e818f218a29b48695263a4f6482292cc283248149161378a28a48309bc50850d98e4a4362917c89f110309c444051d9832209bc4df91d8a457064413791d9218a0c4c50451e38326129a44cc193208a064c8ec90c506262262500c2831401436613891e1109a1bbc06986a5064a1aa48f150178cae195486c9017039128ae1378a2aa43709c4422521781920f5a906c91f087d47d68fa8892a40b0c9c192884e940309bc50051f584e221f28f2c88d04e222da8e5ca17114f229c44148afa39622ba50bc26f142d472e14191e4942f0a0c50b48afa39622ba453c271114d47ce13788eea3db09bc51151e584de28827a9d1e51ea609bc51351e59ea622d28eed1dd050609c441a51e197f221328eec83b04de23c28edd1db04de26fa8edc3251095472e1388886a383) (q (ReplayFast.packedGroup 6 0x4486418828311a9410607d8ce49b9316f48204dbd8ca219142f54d879b7a37246c384d31b0943d62c98599099d43068be827f04fa22d2846d0f504f64732814c89f04fa264a7f0c5c905c5398e7b880312119362637a852a9ab312242124ce58b7a10ea664cc910542356256ac4c515a932ee13f826b04fa222261cc54101552bfe606813319211d6e29f91528e1f0254130426d81123f8438791d884672c4c8f042238a0a19ac13642218622088c3ad8220844f0c441198227045908ce39a8d47046630e257ec01d0ac52bd657a885100ba20ca57ac05b00b22332571c5c924ad2b6e6fe82a5196d2a4e5498d888d971b2c5604ad583fe1d8253bca771fc92b161d58c86956b0a9c15682b119752a9e55382a50556398a553cce5053e332254cc1b304c12a2681480ac836306c47cd4a7b896a13142d3452d84fe0a0c433417994f62b1457e8a99046e00bc0bc8033068a0d240e686cf0d621ae438a869115fe2ad48968aa915e905e657e8a7b1532137c1a28a8915c604bc1a08ad5067a0844305817902f605ac0b9852d0ea21aec3678aa715b52bfe123918495ab0d141a4850f0a1a2ad48968af495132bfc8608a890542298c56a4affa1822a241578afea1832a641a28347214a0a7c56a506f87d2466a24ec49d20dd10a61e38428a10f41ac14e4fd387b603947e945298e6e1bc429442f182260bc2816c54115df19cc2b1472d820217247cd82db0e2f06cc173415b9efe039a059c3dd09ca466a056c0ad02b602ca2e9c6650dd61bb43b3873f237a174a1fad02307ea1c5c3964aed85ce0b62575c317205a044c8604ae98c720bd207bc66701ed2b9e64390a295c30aa46a44acf970639441c38e2a8f2f12cc25f85a6874f0c7c1d34207840e01a43cb4abf84e614dc335912123b12ac650b8aae9547042c0c5908695272d3473582a519d92a1e26e84d709c23d2a465c1a3119529de7c985b493ab16fc16b49ad9fea158a10cc9ad047e08624d7c0a700f126b65498abf14ee26b41a48345225a2b9c576850d04320844175855515d526b655f8033039a2a4a175c4df0efa1b3a147d1d30d7108661758abf04e20d141a48219041213141a3820700320a745678aed14ee08c47eb8ae706b2142c019819b0cae1924575856309de2a8c26989c913aa0a3c3a442eb86922afc576821914ee08c41a389ad068a0824262820700320a745678289135d08665768abf068a0d1c1a48ab124b208644d789ad05d6429457742eb85d62b841a38349135a0d144d78a8715d22bbe1448ace95d3193c1a28649068e0d245478a6315d22bbc19f833d07ce189c24689b085d70d241a289af0c9e1924188831905d626f45678a630c51497600c800901c5496601982471561493e0c5818f1071492e29c926e9fbb3f745f48135185506760ce8063092d49163318fc90dd649ac3744fa38b3645d2534ca6903511d9646a80d312310e9e14485b30be60e9c3b29208874f1b5c36f83a6964b47647d18fd0962716742ca84ce961b0d242a4865882572c4c59282a71619049e0958126a483185c82d9170a47f10342254f758c0e3dd2093c127004541fe83f834e8bff17fc30184cea45f1aec367507d891e41f20dcc01303720a52915c50d07212a562728a94a4471af485a521788ea0cb47f552058b26166414250b1868e16fc32c4f5584f24812643c04b216131de2de85e698cf3d540e44b4d990e0ac41538cbc963f31dc6338385163d07ce5a681f3251142c627d837a969f2d340ed924a969b2d4c5a68381169d353e18090b0990f321c1548d4ea427484c12e4577a0d60a5a2b9c5770ae61962909c099041915ae2b6856b0cb1482e2fe830ea40b063c7e54f9181be03848064add8cc211c42c785f31f22128256dcadd15b605fa8fac635058947ce33686d08b7316ec2dc84cea3db0d4c0b086eb0d3e42ca881c18f220547862de84410bc93e3e5658f8f071d476e0c7805704fa440e88180b09fa30a0c44d426d9fa209b2859c18921653ebe7d7889aa3b319ac87c51c58ce2189a8dec63d0abd2ffe5f382a917fd46462de843c92d312cc25b8969247e0f5c009837a9c872dec72183871c4525f68c8897d04de218a8d5d259245d46661bb8ded232713dc32c5191850609c44295183a12209842a58dec9e730f741f48f38a2fb219414189a69197068413144278a06109c465517b86c20d741d1517389660db21a8c18f06a140fe0c7866d207e0d42465c665119502be88180aea25312fc2d250f5916a09e44fd4ffb9ff63c2a86cc4c32251434e2819192a18712fc48f4fd39fa6389472683ef19614226712838716f941f619d862ea09309fc29a855e85271bac37386d90dbe0a4c1615045891218ba4d9c6651365225632686410ac51b460c98894849b093483686e50da1410e0ec86cea01f244413889189e373d0c1c28f1a9fbb04cc09b8ca49837403c61b4a5394a62964237895696b32d6460d4f6f8a0a156a08ec0c5023907d60c981f49c632fec7184ed38a2a3b4a6e4c4e51b913dae2df90888b8314e482143d18b820f42367c4df0d9d307e2e48c1e9e9f13ec9114eb786723f72228c49508a1346627a8d18983b10fc2244107831a041a4a2cc1d128938c67b58eb71ede087461c41e383c61b143754c1d9e9e38c4601821f183938c611b8e30821b0434808cfaf0695) (ReplayFast.packedGroup 6 0x58c31fc5ab0e3d0d3637786e520d904b609687db0c7e20340d281a3060e04843e082bf035a09ac0d083251b6904b6193812c861300c4541412d857e0c2409681ad04761f12184c1a30c7e09043f0412d834234540d28dc303460c1c09083090bde04b411d82bf233a1fcc3d6846f054e0d3231fc1a50342068c18483070c9648ea15fc7990342068c8e187990f3a1ebc1e042bd85de0af415f863e8f5f06840d187788f57482c19e47a98b560b6a3d3c6631ea91e963d287ad062e1f923d2c31506521eca1a8c31906a11e76050854b11951e663cc880123ee2d0c19187dc8d4f1a9c374834a8f371bbc39990f88f273b9c6bc82a71cb91e4632f85230c29132e0c4805702090b0e57482c2825b04b4265478f86760552379c6f321f51e36333807e8f13064c29a83bc8eff075c0ee8d1a8e5311048c8471b8bae177432c47038ca219142f246a18b7613f22fac1690b3b05c40a7434d8cc63c641a645959eba386a266cfdd2011132e0d281a30c0e0c3a263ccbb12f9130608085c92442428a25cd029050609fc42d43bd8cda3eb21b1d12110750d7e1af8ba5070a3b221afc38307022ec21aec00f0b2a167488642c580b2440a010c43f0885005e0c58faf22b9003e01082c50042005c007835d06c619b413d91cf0646062c94c881f22c238bc35280cd01b2148c40e8829252a166c21142c5a39e1e92010c0210f4a207c1de82c5012a0d7a1dec81f002e153c3c683c124d201640c490b30f921a844028f7904e602c21afc0170a9e0d741af929f14d90b1600b91af0cda1a943dd4021802e153c01083c10f921c0a010c0170da2477c1388311064e0c941898021058a20243e18813012a40e2162d17b091e09043d881fb0f6900863d787ff1fb21f9a00bc4cb0972131c1ae84c106be0ef438d8017031607cc01087e301e217d48ef866f0556453a010c71b004201648e7878d077e1dfa010c017077a00843f191cf1015008638d818b002e132c1de8021053241e434f86eb218a0b141918728858b1c6c0c590790d3a1b5c07884cd1b2218d482682c4802f005c3bfc3bd0996008414c882523be3bc419383130f7a20ac75b8810802f005c949800f0bc2132c1de802105320d741af917b0486296c6444017801e19d480a84cd077a005c26081c903dd1ca63d783130ffe3adc3f3471b8f4a0ef426580210532477c778832706261e443d58eb70f391c0e3c786d0899b0ef4266871b077a1f2c3c980f10e061f4238dc71b077e1dfa1dec00f06be0d8c557879b05ba1ca41de477f8f4e01743e9472986ba0d7c39487930f9a1f4407981f30cde47dc15591508e530d7c1ae8a6d03b207ca38dc7290efe1e4a1dec00f0f360b743c48793001e1e6c0c5835f05ba0d7494981f314da17841348363155e1ea415891df02161a7434f871b0dd60d3c31a87bf077a20543c487cd01e647aa3c4c35d06be003c9498a6d0bc209a40e982c7169d0ef63e483bd0f111efe007879b05ba0d741af8a6d06c62abc410880701e647ac3e488168e53017439447a986ba0d7c0f982ad04d11b4633786d08eff016c3bf479b86be0d743cd87a39d263a6c1c28b948f370d7c3cd879f972e0e045cf479b86be1e0e1c183871d451dae5b78e0b070a380a394c0590f051bce7bd86f2801f003c22592928b0b1cdc378811a8b0316142c08c2486c32eec5e2838117b9003e007835d06c218e624483a288ff064c23f4481832a3e32007c00f105a4a4c3d5844906be0d8c557880f241e20a210bc217213d046e1938f4c801f003c3d487a50f3648243b587330cba11543c884810f4611a4250400f801e0c9c08d86390f7d003e26584b90b42198c00746398902208c41384692041046e19385890cba0d741b08729031618e492084650745003e010835d001e0d8c09786ab01c6046a3cdc4cb0972131c260835f06c616c42d9879f155e1e6a84fcdd31a6a08746144a99812a2a6229cc53922891206240909ea4d3022404392968dc749a437152a184fe19fa94fc80504e2209294ec66322050dc61b885c0a53719b4138855ea53314d429b9297902a1f2440248a78d52229a94ac48b09121f0a52dc14b0042003c071417582ea1962272c4e514b50a06346874309d503d614080f48efb00ac26f877d03514a4e1af835d17854a4621086250839401620b83a289e313940d4404189e20102682d0051e0a34141f28f32a51f179c946c64b0c5132265498c890702349a55ac443158e10fa553cab5154d4a2e16781c6903f0d7c1b180f101e6202c557881e899b13340e952898cea405276cced91dc60f7476447c98a960d7c1b080a1076d1e263e4827d04d61e223e4c78304de1f2284fc123213d4a1e1c28ef28c630284318527f855a3552370c6e11f3949ee25984bf135949be1dc8c86992b338c6be82b11dd9320664082ad154d32069378c9505463202937c2a1055e3572935c4890845115e32c845707ad49961dd8c86a4b30d0412143d78ae60f5a92bd12d0745474e137897aa0270cd480951cd9c621f127fec18708d63ff25a6c5190602083a549cb4d1525435607890d4a24309fc8904cc18ade169a646cd05191a0a9c66048b784fa22da13ac86504ea21e28ded25101b6232241dc83b11a9466e4a68a4b2486293a8c2c6710bd545f64b6890f248625ca426c84d04de24f241dc27d1075))) (q (q (ReplayFast.packedGroup 6 0x8b4188827904f6224a5e3c2e1177f176c2f186588caf2c5462483831895192632486570ac52e9e78f8ef5177e0e045e346558caa30721afc35f174e3b1224ccc710932317a27ec4fd0eed34a63e2911082a313e494540678ce6158c03381510f16164c3e24d1587d23baa679c27b248d331e3388628998311048484cbb8c9619042f34893a1ce224a5d3ced1070e2e9a65cce910562332a64fc5b90f09326684e83c0991315ac267422da38e08b2640c3851ae1319e16390c895b7030401146138c1a184c70d462b95b618aa631c4e708023302090c1950242053a612c67118231ddc3134c0b898a0a5a4e9cd4913a6394a5ffcc0b219e350a093c12708bd2f1625e820e9777391c6a082a71bed2e5e1358886969f08fc17f824295b70ac456d4b258792438c7064b139f661c7a347c02f0d1e00bc5654b0d846e143417547018a1a1c02574c81d0531116628b839a82e711640b94ae18bfe118256acd41195e0a946fb4a6b8aca29aa564c2ab055a32da55ecc8d05620a9473f4a95a48627da52dcc011ace04cc64149af97960e147874815804e26ba03fd0d5070a01fa3e5c1951029081655387cb190904a6102812920c2097a427c84f03b2076c5f14a1585f21dd2023c047008605fa4d6c0c90af62aca4bec43b01f6039a465c06d02fd213e6a48e5103ba2e0a424c2551d9920ee727816d9c520e1c5c0404982da01223e0c16d0f811c6e0b6871a8aef05b42bb445782da115a1ebc16d07ad056e0b6815a840f05b4103482d82da421a415c16d161920a60b6917e8ae705b42b9456b82da15aa413c16d233120960b68c66904705b4858482182da33ca2f6c16d0bd9207e0b68ac8903b05b4835481782da409240ac16d209d1dbe0b6876e8ea705b43a9481382da3f8a3c2c16d0f0920460b68f828d4f05b47bf465982da19620bfc16d02fd0c5e0c2831720fe400a0b1c185064a1a9c0b1480f82da01241bd480d822a3ff2258c5650961202e20a9162901300641064807800e4162402c21f14e9080e121823f04060d02400c84f109211a442547ff8a06141448d436789ae00d41b345b7a23e0e8a149c5b705120a4c1a747fd81e645423fcc4890b363fc23fac66120a51fce6ad82b1198d1f9e137827d12f51f961588cb88aaf17ec2ab47e38d1a2a0a3f0cbfd184e0a9c61d47999c1e34d41538dee89e3068c3cc84f1168647322afc66b0abd1f765a290ad16d91f6e65b8ca1054e31fa1b8c6ef0dca0dc223fc58908fd1f4e188883c809301248c347d180de146c10547cd832a053a3e5cd7f055235323e4c1911f110a3e11480a700560a3c82146af8362321c60f45f18be211a4357872b20c91f1632886450bcd1f0e06c80f323760d2a061c0390186100c07347c189e6464a007c00f21e91efe007927a8f7b003c56a4233801e08ca3ddc00f162517fe00785fe8f6b003c4d64127801e049a3d9c00f1f211ec6007907a8b73003c2dc47af801e481200ac00f00290a1600782848f5b003c8c747a9801e443a3d2c00f21291e76007910c8137003c04d4795801e3c5a3c5c00f1fe91d8600787608f0b003c7e34777801e3eea07cc00f01f11d360078f768047003c01144cf801e133a161c6eb0dce1b6436f82c28c7f18fc7b3472197fe304238fc60d0a551b3612a823f14291a1e114822b18c518fe114822b18f918ae5708d3289e306840e9405f80be1d34891417581d60d02086c18b021905ce0b9817489930a0c81f43518cc60d42249c53725350bbe1888c808447063411141398bf604e2176c19316490af601b8a9484cf19a43904265806e13c2125c4411b91092633791e2848f1384837423b8326493a10dc18f1fa1084e0078245057e40320d6c4f5202d058e0c28776825b3e64913401b825a058c0d686731f56006c264821b07720e6a0d6c2490426058c0d6823b0496099413387f90fc2091c3fa90bf0dce1b7c884812321521fca132c163091e04b2125c24b034a06840e581ad014a084c0b1812d003e068c006848f1ec6055416d86430c9618ac07384190822378462b8ec70d9a35da125c23b0496084c15f81a1233a37ac3e2424b8492084c15f82450346099483841ad834608f410981ad04ce092415f81a50342068c3c287f9010e14dc139818f0cda40ac6ea8db5157a1b9c17682ef0d0e0af435780ed0f521f82124c1a5034604b47fb826704821f92109c12d02c6084c24791090246006c26483bb0736086a123c271057d086e0b1812d091e055425d800d0c5e42141d14215890e4422109c313034a068c0968ff70f160afc137823b04361f92054c0570151058e11d871f034a068c0968ff7057e068410982150fca1eb43fa8113030e091c0d68db505de092c124828902c61f82123c1a5034604b47fb87a482c7124c0d281a10cde42fc37786e702c618fc35742158f3a084e38f8795042a084c1234795834a068c0968ff70fea1e948fb87948e3f08ec0d281a3025a3fdc3d28ddf1a52007c00682a501c61c7a096c12d04cf0afc133879d8346086a096c12d0f3306840f54247857e06840d18d371a52091c68a471f857e06840d18ca5193e091c64c41ad857e06940d081a31bbe37c41238dc2825b04b415f823b233a1ff43e287e50fea198c18c8493032642fc37786e7057e06940d081a31b6a37546f881ad0496092417687e12232) (ReplayFast.packedGroup 6 0x418634f84caa0b7146428a8c48a0b33eec0464f7f99660ac472847db9efe1f6a807c27112ed22461a3889098df31bc0988cfea007400c13f900e853b0c0c8a5829c9ce707fc7395053a26a10a48964fbf8cb21c3c5a64f019e0234041f78f429bb73efc6ed504f92ae141448b504d8c9619042f250498fa238c2823c51b074540fe1ee8f32a05311d4461502584e226023c4c5050f11405e26c800092b7391c71183e91c811ffe3ff895b0a0e2462806c79504c14026616802d194d400e807826b127939ce0df84ce9cbf194416d412d9e9e13ec0964cc59cbe0aac14f8cc49cbf397c1528ce099ef32cc6a282a51bf1274e6ca8e73054a33da31fc63f13a50d76278835c9ffb06348f3413d845204f2491c32312453c0e1918f028d0f094c343480589be201257ec22915f91ef625a87bc9fe719b47f94ff78062422a3cec22922f11d86278879c85fb13c43b042bd8af20bf2094c0990251092e11482bc81f703ec12548138356204a7fac18b22c11b2e11286ca85d708dc1754ff38a0a412256ec31f15b9087663f8c9d043a2fa200ec22900393fbe13e86d09fc7259c13e886e99af0aac1568cd69fc334e4714823718593f761148c7f196a08dc5f44eff9dfe3c141f68ce89fa338ac69c82b1194d3f1e6f982a71a71355e08990ae97af0ab41518d568b874a145eb42d58b86068416a4fc3847e083c7ddc23f05f2090a7d9c3370eea4a42750ce991d420e0c5ce4fad818e05fa7d4cacb20e63e9a315c62b1945260e8ef8983134a268c1d3898887a30a541e882969f2b293418c8a369f233b3400885869d9f3b3c5d7474d8e9a10ea3dfc6730f7e158c29d800f0e053e26036820e9f07118c11f4ecf9dc60e147674d29969a08fa3a9c6730c5a3e547f741e983d219cc324910b0f7e34a43a9800e893b127432c42b98cea1efa08dc5890572046a7bfc0cd0c553df647088e7248622f27bdc32724893dde0f9889305560d7a7abc5411ead0bf617e82969ecf011c0e24f6383be076c5a84f598892112c1fe8aae9eab0bf44144f4d9eb237fa3e5c3430f960cfa78fc2b119452cee333858b1fe62cea78cc6d113ed3c5e326862c9b9f1b4419389f896bf19a433189fe8eff2d7c3bf8dcf039e368a781c327064a24c277ace8d1abe07745c947ab8f560d0a779c4490b92282a777cd651d6607745cd48138066204a773d18d1dcd3bae4db89c713d2492c4ed4ee79e9e43f41bb412182420cfa3e1c18b0f851856331861520b6431a5b3cdd7070e2d9a768d0f11229040e081817e8137208404d4ec788e611c448e4ddd9876352410e8ddc9d8b34e471582a71be53a8e1a2817e9d3b006c0078628898313042244e9b881a168a749cb15169208dc5d04e919bfe34d411a8e0c9cbb20f44d24e11990e0ddc8c690fc95cf2b9c57149459c2e2dc41c38e10844308844a24e2f9a6e385c0ee8b709c0734dc70d82b1194937ae11482271a6e30ac11b8e189bc31e8426091769bbf135c2698e289b8f137c6e345c38b860b5a6e1c06d23f9352e7f08448980b170c16d4bfb8ad63012300c0d901b622fa187c30f0c022fea04dc0910135255652a847508d22552646d1770f0931ae3258c6a84f73a745d083831d4908b62dc85e4845308a411683bf045209ec8e79214841314641044c6b8a3a170a13cc607240508b613c876d0459040e008810284130c041044c5f8ae61d5213cc27924cd05ae0b5817b0169301e92891bd11fd2c6e02381c095cb19dc32c4abd8c960bf416d47ef90262092311c61d0c451a1e7d481690d0d1de68ea83d28d0f49dc25e882484531de41148687042234bc3f791c28ef308a43bc87ef84521fba448c5c30cb117161a4825d04be010c55e452f8ff23e8a1e4cd4b1ad90b962e28b1b070e2242118c05910c508a6118854105ca42dc1168211077208a4643837b06f2098425e8ae301322b92172c6870462405433a82e48453437c114852e85cb0b941e4422b97b23c0c1c38f40845308a41c28c6b0456301a118c2110d0e34bc04a91af042208b462f833c845308a411890df234e14ba62fc2110d0e34bc646822d05f20c046e18c5f0ca209546eac9eb05b5317e6e4872d18bd372633888229b871a1c16f83c89b6b00e47be4c8d84221a1c6978095235e08b4108834298bb10ac6f64b1984a60b6a55ec813038d171662e8c61070a2c62065c0cb0045127624e85c5099d119e6468abd08ce369a6adc4c5041933ce2258c77088533c61c383851dde3bdc1ef8ef299cf0c0419f4c93a3822c72343c1eb03661a1c2a081f122220b8262fc4491ed130162b9842297f718142674be786921f047e14b35888619c463b46238c461962599c3ef07da3bfa483c7c106f5224e4498ceb167a0e0c678489391260e1c1c08b3491272ccc1c28ce68b87171c2e184ce8a8b091415f85490a8a1eec38147118a2e1962343c349045a08440f581f103662fec36688930d0e3da42f185e1177e18fc1808d4f0aee002400c89070e221fcc15882310e41224e0f581b303562f9c4494107820e47e25f3c1eb0fde09540f88095069208b4108915f235e0d0c19e8f690bfa2efa3f7cf99190e1fba343d0df0a5e0e1c3438c05208d1c463888be70462324a624c5d90bbe1962449c211211a224c6794c1d96a2368c1c38d8295272a4c57983871a4d040e00c81029127)) (q (ReplayFast.packedGroup 6 0x26da745c31d12c5332e07080df0045311e6658e8b0266311a05ec0bd087d47467578e9ea39f24ac49682ed1085473636888e09def1b444e34305860a196266bc875050627d2063c299052e031c7ed425784ae49da151c2a31a65295e3688a56997332e466b8d6d055e320a5b0c6431ded1b265b086c8a38f3eb414a50619a022ce41c28cee9f8b19b41a991db0dd605848304cb185622d122c3c2dd03d609542c34ca99ebe081264bcb2b19660e1465448b7992e0ac4688452d8a5a22dc4d443e79c7632c41f38e4c9e5f33fc79f83e71e5d3c6e5c18b7d07be2de2768cf1b17b51e960da87a494fb0ff453e4a879da22a1c7e24ecb99b20ac476551c38b6603c49194e259a86139471251c1868a0a52109c1fd04251d4e3a98c2ca37b07ac17350c985fa43228ddc2b11125469e2f08bc297130e045c44ee795c63b9a8cec85510ae0e9c433425184a247920a3c14706bd0bf67cc82fca307460c04e80a106f1466658782e6a113422472442fd85fa321c2599224a32b1cb41704bc197820a9c5c34b5797b60f8c5e743cf83a60b1c1e74ad3909e36c45698b56879f0f3c3ed4ec7826604dc670425b9d8e36b2109c21304b51e9612a87a4a32726ac4d18475123546468d98824a31f23fc1418836a31b388471583df1c49461e0d181b704aa327a89dc1eb05ba4322890c0e1224143de163913aa1870a846f88d32a07f42447c990c8a0030c4c4894ffba1ee29627efc2cf05c10f5621583d485fb3e6464382fd2186096a05dc03f01753d260e482dd03893ce60d580329e6b07ac16e88249e1b1514109825e81f329a407380f901820b6a782cf05055a37465f181cf1ba13c161568b6583ba07445b2441d9eca055c20e4efd8af6106a2a6c54d0cb129be2779222828f09a415681f28283051c0a0817e94d30024537454d902615322bcc4ef14d10b4685285a90af20b4277dc0f905b53b465438f0c8ae715cc7ef4e819e723bf41ef8f0a9a2b34547644bb79e923c1c1f18f3496c32d845db83df178128ee1938313147533f674083e919f93a0681f8f049b5b3b444c8432d92960cb45264d238bfa15da5ebc6d113211e4e5eb879283af2d5c6d881d71a452d1e5ab82a3168d2f5e5eb8dad053e3a0272dce5b1df60a8c93f4efb9cfe0a7c6d34e5b9dc2396c1538d769def192c328865309393a8e751829899fb0f7c77d4bd39af232140998c02905b3fec8008cfd07c633aa134c26917a63bdc1c28f0a9013252c03a889c860b14641828809105945fe0a58ff0a21b11dc48b48cb865a3fe23d1c7770c511e7e03488ca8f071e8c3c1879e88af10b422b46fd9c3a07bc37e83bf16b6443411485cb1a62090c1888961212a01645ca8b9f169244ac13251198886241c21f510d9c3a1bf433a8afc8147004c0518fac9d1b16ec8864e898c361c6a5c9ce8917260e1c7464f9f864e26927b8c6d11349386e36889f89c330c1488c4e15870e33825fdc6d112d92c0670d8e190c1a38521ecc44117f60f623a9cc37070e2c421f7cb3907de2f6a37ec1ef1f3e2d6c1df844b07b638743a983111a6248444b080a7172a3dc437e922f169125868ef88608ea707bc5ad8f9f0892307c1df8e1d0452258422583db077222542a78753048245fc9088b01014e44d45c98429232a251a8bfc865106245fc4304b01a3a2029c5ca8b1516022e628bfd20f10a945ee368887494cb00c453251798a1e29924b0caf512c145ae0b487b3029d45862fe833ca2a720f44b651518b2e167c26748cf919e20c28a7cba305622cba1e9c57307a5452e1d780a2919f09bc46751458772443a890c0df0f49439e85190e69627137c58981a88a4f149c0d451198a3218227b3c8131ecd443e643910ea00b106480243ff87fe0e8a887cc1f06ee463427b82d8a1e3152c878510d8b7a0df255ccf4115722f6287acb51070a362a878c0a104c543b65c08b45046e2c42873d16b08793f2e1148fca8f231bb439f87909d2f062c44d48a988de22a26afc22906463fe227ccf930b6a10dc21c84f922d518ee6af8b9b1aca3acc57a83870056253c0528e970d720e743488ea715963132198c3310c761e723c8c2290a46156a31dc63b0f21438e04a92769abf08a47034cb99972357a86dcfad05353a461148e909e630e1479850d591360d4c3348a569ccf058c4824d839b0633a272cc2a51cb1360e6c182a51ccd433e73c8cff054a368263ed0db134531065f982a5188113f68e2917709f9310e78e8d8285df31f46218c0e840b0bbc10250b7998a35ea0a4c54b22a5050e0a4814302fd15661df8559003a1c3a858c5ff08bd31ae3288c6a90530a6c82f8828a0f341e463f4f219e4209fc13588f09f5b03147d6506f81a6400a3ddd05b0f7536666698d69054a395a350c1bf0d41354e11f906f0485322e6458d990552354a857c2df1e3d42b62b08774a15343b42b88ea3818e031475182969be30aac6f84ff79fee374a84fce3105f237aa6f8c2a51be142568ef88d2a11719c42f350878ae2169a6f7cd3519460a946f747118b4e417c2b545138a261c42824c2112091421600e90270ab141ee069810a8a2f144c28b8bbea013402401a803117d11cee2f0873aa0f30abc6a45013832a404a78fcd351e3e383a7bfcf7f1a891dbe41591d70edd41c66e482dea0df07ec1a0506b8b321e12832cfbb0535) (ReplayFast.packedGroup 6 0x158c29f8859202a214c1b886868e5319d42b1853b057222541df86c98c2a0c444b04687877e219c1df90c71061182632c82cb0aed180e01781a88987123c0aa442195c6321c3d043079bf22db40ee8d32840f1b246788bb682a3011c0a840b593d602d404a820685a30b3c79642799e9e3b9a010c279098600840d6c48f0c5d008613c8243098606547c68b6b05ba00848d991af03d644ec21081530d0e06b425e84bf090a0b4418386090c05130e1dd802109862f7c1d085b783d6321c5e144c384f200845b582dd01ca41141218f03077603341df91b313d607ac6f58c870e523b3c7be90d106be32a4061839d081e117452a40bd817a110a13ccb6b04f219c457281951f1a008409f814b07760b748d784c31e6a024404d84b308b216da13ccbc516d60cfc0108ae5029604fc0ca8f8d07760b748d784c303d63cd40488687013612cc25e84bf223e16a41d1827907352f165b5802115ca06547c6813f235e0cd4048823f178a3cd2572cb6b004203941dd925d15ca1224338845918de14ba572cb6b068200840728fad0776201c92e81eb047e2b947dd8c87169a161c301cbbf0c0532a61df91cd0582476a04dc9eb2366065404d91ae8987130c2104c6f8816103c1d14b6b877607ac6438b6b08963d7c3014b6b877607ac643802105c23d7c53e8602884f14dc21345198a32082a4f9c9af1e4527be4f789f318dd27be66e8c5702663b6a494c229246a27d231ec63d23f5209633886291a46331a33cc35b0cf11e8e7658d6e876b13cc1da4463858e3a8a210d19103d50b063368ff480db0b24036817e837346ec13441818b7a45d20a6c9bd04e227f2010c0211bd607ac12191b3029a27ac0c081b9036a06dc160904d198e3c0c8748b6a8583178c87482c11e060d7c1d0839d1d9e3a2c8d483f908ba27ba160c7a3074218ba0dcc18105ba44ec7bb83bb074218bc7818ecf1d1646a41028729221a24a47754181995207aa010c31113d607ac0d58825050e3d7c16382bd0372008404a8f8d235e1f2c0c0833d238a427c17c8465204e46143668ef705821b5c373834a804307ac4128f5f058e26b415e81b9227610844f591b30042308c2f187ef02d21f2c8e2840714d9008661185db0041108600e8bbf08c6107c1d0842088c701ec1df914301b241820dcc1eb1ebe08fc2318fbb068206e48b386710b0e2072572c23f03d607fc0fd83411aa2461a412c1eb0776321c9294463847e27ac8d981eb077e06548d7833b0902404c0488d2908c640dc25e88251e6a0b3c572471d845246da309c3bf0e39184630886131ca53866725860f1c99295676f8ee11dba15543068a54994f207470c865897232e44653407b84520efc03d5185a04223828b9c4590c712dd62158a6c808301045ba51619e062eb28a1c22922c11c76114801d13c61c3c38e44598aae11643135037a02640da314c6450c9a18a2116c4e904590e5e26f83970d9d43f62f491850b4d322627385df20b632223e0c7c106f90dfe57190fd06fd34a60488d288f47006c27487a2933f267c48d500fa01e262a63ec37906ee001c8b94a5794ae31f2559c2c722862aca842c3bf21092ac65588f9aa36f46dc49651a9987e0c944924e8b9d1611cc2388930a2c31c744f151298fe63a1c6d982a51a1d008e0d0804b00453a2e4fc847712550c6e18d8e8b121d43c61cd84c522b142de31391610c5d3d8e2599128860720f44f0406d80da0c0c6ad90da9e5b3b4c32c4b9199660e1c5954b47968e0a7c1568b909cb3166c8224ded9cb235ba664d1a914d904f6235813c998b331466490b684c7424413190f11bd929168d987aa82eb441c0ba45c3948a3d8c2e14ed19cea36bc26d8db09ceb136426a84d31b65371e6e38d4709a635125c7cb8f16aa0a9c5f246039da2180c73d8da28c0743d41538b8b070a39b222dcf2d1b2e0a9c73a420da20e3f5c106860308b547069268be29e873d0c73dc2a71cf539e673c8f3f054e3682605cfbb18163f0a2e9c5030ba544361cc90aa8fbf0efc3ef4a578a0e141452b4c7d8da231f211cc239181940765f18b3d05622d4a7d6c343067a12242fe91c4853b05fc7d6829c93df24a44f7500d9cfa2b5207bc0f710850f2e00c83cb0e9926ee11489ba99430a7c6504fe183664272658cb2b19622e0a6f8c181029e1a8a5f3cca51be234da574d1c115d1244e114901c90e30fa41ee8e3e905704fc071475b97ce098207ec65115c60b6c07e875a81ef21ac439887510e203dc43c45c78b8e20aa18dc32f0636244a61fd1df13c12f6e5ed8b8b054e2d424d2cc75187e0a9c604425b84b644344d24fcf9f9e0d027e5c54118d13e2600785b910551ec640981c881971ec40654f5584d6220a4bac26f12e9040e1078f8900d2040a05ec0e7224a02f271dce3b07c63932593c1db03be2c9a740cb3119c207746424bb79d022eda10ec22904391a861148fe0853b01b414e4215824608522a4c5490d413a76278900c95b7190474e47bd8cc63f2a343c1710d0d0ae626182b88be313c43de42578a2a095a2c0c1a515b503d633580f4892b12542f8435586aa160203fc66700fd0a4e18982929d3b19347aa46158ce23a722d9c3270c2911462d98450933f267c23589a293df27e44f7846f1255096612c89fca3cb0ff41ea51e3988e04dc09a8beca3b71b444fa51d58da2))))) (q (q (q (ReplayFast.packedGroup 6 0x299a54dc4e507b6458a545ca8b153605e45298ade95372a6c5838a8b14ba0a9c56b4a8b95362a2c5848b0714c60a9456b4b0995360ac4545413182621302546c56f205d175658482b1151904de20085d4826304c46718bf5026e342227cc5e11d3504b627c812c98f30efc46a4c5b814e393a5f9c07f10c504d61148b7082632fcc09a813118f12fce62d81331dc92cce2aa80a71f512c6e79783ed07c23cca516ceff16660fac79f498997e632cc68382291d8e13024a1c2cd16350cbe108833d12860cbc1148dfe928723e44a183bf147a08a46c4898905ba28b407880d3002d3626108833d065e069c1148d36865f0cbc4a14b0185ba0af45df448d8bbe19da243c48d090e285a1cbd0411f260a621adc35b160105ee26f839680d305ec0344a7180724532364c1a314e1194e0c586c884c7028413141518ca605421e5c00b07952b6e12a8f90842b0cec10a464f8c9e2b6a6b7cac72231109679a81f087b30f6421240f5832203d22c3c58703e1357613f8fc49ab73e8486a43f38692461a07cc3f301f1115e22b8c5e9aa344ec0f84d298622430a691c1a31ce5343e00791c49a1b166c8e2411183160c9483f811099f311940aa420b8f3e082a676c89509e219cc31385970f69313e01082de94af295c7054c478856460a48ec327064a24725b0d1e3188e313c0988cd08ec32d842dc844889ef025474e443b812a1d8221cc43b087213dc1bd4cb7a4ba16025fbc2291fc52cfe1588f0a8e0308dc272446f967e33b45fb8b3e872f019436787010a1a08dc487846f072d2fde65b8bf71a1a343c2aa84d3014e009c1148fa919f111de26e80a704520764821800109ca1ad423b8d8899db33b41c38d0c99f30e7467c4cf1848a40fa40fc53f103d2f3e7898f31179d23d647a826f107d1bce4de86f310f52bfe57f8da8995305542604a53882227624aac95514a522a623a88a8988b07ac16f4b01833e451a308cb010c2238621f1c3e323a23af21f1cc451d5a0f8c74c4c459d5e0f7c74a4bff8796192c328851d16c12f16207844a976f44dc1074ba384522ffc61a82371c95217e20780e480d301a442f4b859f4e2a7e0328a9e905702fc4154b6d80420b9a5b5c1ed0c752b965d182a717092b2601081f08ec71d8c6ac4ab781a649c20f1c05d031619b428281e30d9102ee01380ba955f106484146b3881a27621c0c039081e420a0e6cdfd1d0a0e046e28d5d039a1acc735839d1d0e311473b855516191ace1c08dc51aba0734114824b09ca0f6c73f8e87155644aa1c0cdfd1d0a0e042aa8e8687033a1c6fe8381073a39dc2868d5d1d0a076c1758c44870335746fe8e8503b613641148e6b04ca1ad437a8fa7070239dc5628e708cfb04cc48744ad8d9e0bac35984ad0cf915662ac9148893b12743e04aa58ce634ba544c775155e0f42541ce03159241e253ac5e10b85086e1418a890435295660f8f4f036124be52a892e94e31e547664a55a26641f2222c2e7088924c6321928c925f0cec2614445888a1a02496c5930f69149e26f8526925736043ed426384c618c200ac2e1002a0b9a184d073061121c68c688711c75249e7068c291fee3802492ccbb0c4d24868878aae921f00bc5528602917b00bc0158b1090bf353c12b865890b3178485c4843950641cc53a48319b02390a401cf3903d51fee1a191608feb12dc2598ab68fdb07c431d478d82aa27bc260478182ae441c85544b186b612c2395c62f1a9e4712394c2830b811c6600e91111b011c2e0d58033034241aa36cc01d231222aa2f6c2830ba6086a260c8bd12560a849308930864319843fa816120650a8649582a1121e0c841df8fef10850c86150890f12560634496866b235a1cdc37886c885430a84497892b0cde063412486d123be1cbc3f68927064213042e489230bda473c54c871c85431c2c338859b23c2249c15089210b7e1fea150c92b0cde09248ef87fd0e5e1b6415090988e171c2c8e7892b04921cdc3788fa10ce62bf2385c92512560efc496866b23f21cdc378872f0d3e0634364890f23e624ac1df84c10e3a1c3c0d9892101e23ff2364c27f06a51a1e07990b28b9b062c2d88a708b83062402c86690a7347b4881451981ca32ba260c92b003a1b42250c6670cc227fa190c3211241125624a866b230112564d086651345124e1fe912488a3146432c443d87fa03921f9c00d003e039a1e1c295052e00646ad438d84e2200c2494373847e090c100834086e338042728d3486df380469a8e091c1e0fa427243559c5613946a4425b8c8a3c5a047c25b1b5901fe1df8831077e01fc43286750572158c29d8895011e1b24433408f877e4984430407f877e01fc2b1867310ce0c9c4b0407f877e218441891ff0e561c2c39787670d3e48741e1885b0cce172c1b8885d22161e04298853f0a82216442985c1011e41b41b783f300fe0dcc42a81010f42378453e84c11eda3bcc433889310be09a42348495071a17341aa8f0687e70dbc333885d087a428c86680ed10aa1284228885e87870efc430866706e2217441891f90e5e1a7c38c87670a72162c907927501b2174442a8f9307860e1c1f9453987b62aaa250c66709421cbc3b3885521960e143c64371877e0dc443288610cce1a1c43386730ac6405429f8853032614e442c4687877e21841b8847f10c90dc61df87290cea) (q (ReplayFast.packedGroup 6 0x2d69148962812f123c43b83390622025c4978195235e46cc05a8095012602440a784f1199644cc71880391fe22b243ef915303a6170c7a780bc812f123c3b980970676007419c8311077e0e8c7eb902723be24a204bc195235e025c04a8f6106760ce405a8311077e0e8c1c58e31107a26dc47089f513b6062c1a6902a8ff31fe42cd908a920308a46ee48fb9d7a359c1538e5491d70ecc0bf43499dfe28b41a48cfe9197112431d44ed89da36e2461c22912da09fc4fa443988720de240ac6750b3213c449647a785ba2ba23c8c22910291e2643d805911cd1cc67b1837a8dbb08a40ec81a8815f063c05744b99bb612e412281a6862b0c5411489b11426283c85d8ef11269184e3c887a6865b01640c4872f0e621a7c7bc909a862b1b4450741e3877e184c0d388eb1422376c36e8e96834f0cb40d38095235e0c541df91b3077643fc0e981ab1186078c47f88fb04fe1e220f1c1ab1186078c4e191f69187292c47e81e384fe078a329c8fd01a6252a196c095235e0c541df832d233609fc32989011186313c46546538cde3124329432d93ce0efc52588fd065a09fc81586ed0e7e09fc0f18ff30356427451f43158c2625e44c88095235e0c548fb88d0862b0c9448a41a78c2627940d38bf5132e27041948315122a3f644c249c1877e264c4688991031627048344bf5932223440c58c490f79069e1df86131382069c3688a4a834f069c4f3c193031623f20d3c3bf0c26270444d86ed0e7e069c1dd89e6834f0efc30989c111361bac36289e500ba14140d349e79fe623ea4f2c61312ce0efc4f1866d11be194c3778733049227824e0c22913c609fc4b34613877e2fd462f8c89191a08a430989e3036e06cc4e089e7035608a446f801d1bc6279438585d70bb243824f3cc8d13ce30fa646c1f103d627649328c229913317c6448bf4987f08a461f4c89991212040108c8c993f0cf484f87da991b0efc61f91df0452252c47e8a4b1c0e19b422584431ed641445174c89890232124f3c323064e279a642c3250646130262fcbf50902317c5fa8ac90e8e354a62fd15f17e9313e814890098931bbc610c73304912fd61df8a13141e1b447789143217624d2509c8eb1426431c36ec6ef0e66092450741e58dba32ba0d3c1a703c92fbe18e8d56978f37ac3c64bbf98422a044d34b319a8239146198e4102f638d21f3c3e7166232b41ef846e9087007412f8d808fcb06dc42143c987921f942378b83854a07323f2c2a70fc9136e26f84db1ad92c6e58d8f2f08de0f7c67d4b6d8f3e353a15ec2c705792cc61f383e107da38fa2eac5d516f92c265ac91d300fd2c1e36889a2806700cc62749438066250a580c0331601127e019849e903f00cc40f4ac980662b22581c03316d91e7e019879e893b00cc24e402180660082412c0331049182601986088f8300cc3e0406d806601b205ac03301690b4601982d0813700cc04d4af98066329a56fc03319192b5e0198c888f7700cc3dd4acd8066471a14ec03305390c160198304820700cc0814573806615ca2a6c0330a990506019814088af00cc22b44258066109255dc0331d110f4e01983d287b300cc1ec4ab1806635ba555c0331ecd2a760198c5e952f00cc86d41438066050a28bc0330a2d2a46019905a905300cc41445138066144a545c0331f7d188e0198622950b00cc5e349078066241a3f7c0330fdd29fe0198c4894cf00cc5df4a638066327a023c033008d203e019880e809300cc024471b80661c6a2bbc0330aed0f5e01983d682b700cc0ad456b806615aa413c033104d20860198820903b00cc40e48178066205a3c2c0330f09204601988108d4f00cc3534659806619620bfc03302fd04f6141883c822b045409e434987d60d2252fc40d20b9028e01988290032028a52ec31d07e126ce0bb920c92df062482b4843a4263a72318c3930c61200e13e827f10f60efc4fe47e38f2a409a3d5c27f2049060e0c190928c7b26cc281863c84270024109457989b215e23a3c5990b2610ea109c01904251d162208ab0833b06743f1471181e619bc352464980661c42266cdeb099a32a2323c5411d9917562328b831e360fb41f48b7b16562dcc01c84928ab3495459e44d7958a29b2228d12d048103ee3c591108047424407d802287e3338467184511d02321467183f119b614341758bee87e30fc41ce8cd888a3155465243f19c2a2cc21a4c3e908dd09961218ce1190a3294114834919b2338c0ed84e504ca0f6c8958aab19b90d261df8ca504520fc41d089f519be05541a484c119ba11cc20689e287e332941f88ce2869311bc6718cdf0c5e34721a3c0390c8d082e019820a868b00bc26f884280eb246403a896e84af06247d790b284970e14719421983e207ac63387aa83ab00cc12b845082f3036c45d416ba23e12dc817403390060d24019816b0c92131a019ca631522297455d803322660a9c566403380662a2c10c838714bd00ce5428349068a15648968a8b00660754114821909ae0d1c17085cb02f217841258a7f153a2be448784e50baa04bc5ef8b0284972a2c01981d5045213bc10c84d70aaa14243a387450d761bd41258a668ab300cc0d5834903d608fc2ac4a85806606ac1a481ef0dfa05ac2634a679f4e2a5a531ca8514ce298c56682b11521299e55d82a515210c2626e82250612) (ReplayFast.packedGroup 6 0x3262b882990026055c8d186210c36025c1dd8ab0812f025c051c59f0b32112a04bc0810c4a0e8c310861b0ae206940518097019203dc41140c9834a15c430d86210c4a02041d180a3012e032407bc78b0781032613b80a3810218941d185710c42186c0d2860b1eca2a8414c878105f200643b4821d0e36028c1ca876081470e8c00c8013120e0e6c28584bd05c20f0437e8f51042e153c0e38d6304f6072c29340818ae2020414d800b14be028c2b88081052e098c10e82d30c42186c3048625002a2d6c0cb8a97075e03da051c57101020a5c131821d05a6139c310861b034a22440648015014617c419e40a3832e028a131c0c9067103de6b28eb11d6a31340bd8ea6819315c42738621034a1ed2040c0810ae2139c0d2878b15dd0206195800b09ce0db419c8571182e189419580c901d60a4419b82f909ce188430d8311002a06942cd840d0026002c1ce83c10a3a2ffc24e8263076e3604718808101ee3c642f691ee867315c427381a5090d0cae19c857109ce06941958487850a0f02195c57105320be427381a506550ce62b8829905f2139c0d2878b065708741ce8c6a835b2dcc2728b44816b204c0e24097850a0e54448407189e21e2a033c245057e1e5200ac0712176019c31d82e7002a025c2fe832b14fd025e03890bb00ce18ec1738671016a3eac04b801509e21efc697859b0bb20cac32c861903590cae47280b580e2025c85d80670c760b9c00a84f10f7e176410e87af0781019e03890bb002a025c2788dab016a0c4419c806706560f0452b87af15750cae877902d15de0cac10b915280cf13c403340b5802a01c46d590bb012e13c405a806780ce34ba05ac01500e236ac85d80971d2202d222ccdfb1a8e0a9465a42778892172410ec6210c3619620a7c22919ad01c60388aef091e01c400a814f043a09dc31080bd0cb109de0a784c2843b005430d8154829f07c485d801500e2025c278913314a608742cc85d914fe07ac3c290d7036e053a10ed15f106106b672089d11c25053e6c08c22817b07c40f58a7f1fbd01c600a84f1029e151c2a19151017a29a42478071093644cc4af4071802a13c42b782850a9642ec0b48eb70656139c038905512bd05a6243921f0ee902f62788015029e1ebc05e81eb1ebe07c205ec01509e2053c2a3854322a242ec0f8801d0179053e0f8848f002a025c0a7859f19da0f020a7c48f2176053c0b4905d002905a60f5801d09ae0e8a0a7c48f04b6487c85d801d0c9a19143288015012e13c4005808d03d6204c05e8a71027e05141d18513001e01ac17040bd93b22b5204fcbe71a52328463f4069912a3eda00ac01503e201a204cc671124901267f2875a802b027c04c833b00920054034848f22ee02f40b491c904c102f60a791c904ed027e04c804905c2025c04f833b1b02005443b81eb00d1027e2e78aee81330054261404980d201242ed80bd0132123c278821d03d502662e7806905ba19c404f84b7052e06b418884d1017a40b404c892f0092176c00a81cb012e188c3ed812f1a4e11647eb822923de155417787f308b6243c6d944598bea210a05ec5cf012e026449780690ce2027c16e8015222215dc4954099a0fa01242ed8671013e01a404b84f1240e026438c801d14ce1e142fb85f90fc9026602492070bb601a427880bd091e026410ec1b715bd02f6338809f00d202f487b81ea817b00543ed4099a2ee097413080990e55027e2fe9278809345d42478ff0802b02f400a9175009101ae035804703d50126247801520fa45dc034809705c22bbc0f5915f1b020b1c5dd4015843a2f14247821d05c206b409f8145067202f427883a308b2001c0088049008e00542498efb013e126c8784459812e06b424783a3043a0b8409f814500d201ae8af927302fe01ac8a5421d80d2123c8bb9111035a025c09f8145067241f410e890d081e205c1e080a1084a12cc88f421d8ce245dc88883a31fae087438c83c104bf0eac536421da2ee116412f40bda2fe24c205acaf516dd01a685d80b500d206b40a2814b22ee02f471882df05ce37243388b6d059a21b205ec0b5035a052c8bb80692176025c05e80df05be0b9c6e48671069a193c57a8d2f0fb902f605a81ad029645dc85d8097017a34bc5528562817b06b418890bb012e08744b389e110de42fc37386df017a1f7402b88de843b02d40d6814b2176175404b8af480d306b485d80970c1604bc19c8b2500d22a9469a8e0f1c1a30a401784e3068a374c7eb8e05153e3e02034c097217602d419c814b1fe201a40a2812f22ee18ec10e8679081e33ca33cce1d22920e8c22ccf990132116210ec63b0d4e097c4869149124e383c70483e91c0101a60a581451fae01a4353863b121a0e8a05ac0b504523c7c10e867105cd0876247821d10e602d411481ad217645dc313887710d9087648a8873016a08a43bd81ad016a087448082bb04520ce47a887db10ee0ac445b877517fa34945a2819b09de34fc031803d0cf242d248ac873016a08a40e988778fb60b1c78f4873816a08a4857486d8c9608240348260816b42ec04b80b50ee734bc5528afc8dc321d413e896c869b225441140b58fb6025c85d81ad06220ce4143877509360d340c7834b0dce1b7c05a8f1f079e0b7a1a6c87510da21cc37090be817b0ce44e78311050e1dd47ce849b13bd))) (q (q (ReplayFast.packedGroup 6 0x8a48d784c101aa0c1428e8ad700410c1638783bb190e224a150c229003a09d454c83bf13921d844e5866d11ba409c38781b7012a13c4182843f002a0a8433886c701a62fe4192859b02721bbc4e388a7138910fe114801d04ea2a644e688dd03161d6c3ae8fc8860b08a413a83bf1392237400e80210f7615fc2ef85d914fe10fc1db83050e1617bc66289cd0aaa16ca3b0c01d04ea2a6411488dd03161d6c8b8875d8dde1ccc12489c68eb709d400e8a9904523e141148015064e273218fc28313910966114825885eb17cc144831f05e91d5608990a68e8b46d48df472b854a2caa37bcb45070a34ea379c0cd08ca04cc65444cd84861332256c4df095908e61218274846b08d411c46e18ae202042d34497804e125c3468fb101c91b2601c8aae826f139c09b46c7a502039428e46818896149a33ec9f5248627f233cc0f523b1149e2938b9a8c9f04bc80c45279d663ad42698e070452193c75385271899193e1c38fb48c3f187c13888fe8c633a7c1588d608c3f078c8c745f98c620f022d7c5f90b5e029c61e82a7180117e65728b488bef04fc0a2817e8a3719c409c41218242055226dc51b09b6296a2fac24304ea133226dc2b109b510e611b8d3c87670ecc21c45f1816a074a2eac5e30ced173e00987548afb0aac156846e83db00840f6455fa0e20b9a014c02d00522c5a2acc1b705bd05c60b8916a8a8f08a446d454389be08dc48744db9d8614741d08ebd09b635b4707854303b63b022a1c39d1d56315433e82291c1d147628d851d0742333228ec51d19a5149e0138b328a37334c28d8ccd0a3b0e1c597451b9906328c66981db17da334466a817b073a333a289c6210ad5142e17c83c889c3163c2374205840a2f7c3c944d78f8e477a13ac275077e230c11484d7032a3bc426044d78fbe09d2268c015216d09d63b98275003a44446974275845209d44b984d10dc208a4428818f0b0a4922268c4d10452130426b887b24861b8226bc22904fa45f2268c22917ee2bd413a88cd16be1b848ef9077062203343fb427584ea1344283822904fa226441944d18452200a13ac27d04e9130e2ec821d0b2616643ca42a3855a0a8a24ed14f1691126e5938558890f186430f865888c72bbc4eb8cec88af1f9c5cb8860888b0304578443f843a339c53f441d8d9a02aa1ebc75d0abd0ede8d780e4871b0e344db439b956e22ec06d88d0872b46242b143718f121bca19cc243065708fc19a814b24ad0c6e1a08fbb06850c36040916c826308a4121815502610b4e1218bc68597016406e429d853a20020b9c457153a0f5c570842d02e50a7645488ad08d622ca14dc81d20c90a663e88fe90a363f0c2be4291887e0ecc4d9427b964a0dc213bcac50745099611490ec84c72c745e58b5117b205ec5ea42219f2628547cd421984de22c2105c4e11bc907562cc85930f2a37220d2c283243505a6188816902ca09fc4e141699a5e418c2634165864a4002036c06d0b32031a036c0810ae201b42fe915b05360a5c8b3801909ee419c11082410432031a07bc0d3064a0fc2036c06d01ee020400a83bf034a37ac12180c70b362a4453f80e525023e241d8801d192d03de33880c79ebe46f2036c06d02ca02042b880c704420c3412082c722b608648de406d80da42a416491b302fd01b60368081048501b60b8806d002a02042b880f7018e3f6c163915b02d2166c16e928103a60c6c1f84169858e46f207bc17701ee15c40b487d104162a442b881d480db03dc2b881690102084411087d100da438c54881d58c721692036c06d215103de2b88169010237ac07b416989ee025423140f7810215c40b480f723460b8414e879f0ce2176412181d481ef05a4164879f059600541a380810486130403681d50ce203da10cc0150b36178416e9281210a32ba0b4c015010208f4260834701ee166c94091b304ca3f6c49140f7810215c42d28413081a27ba064c6f71009025e00c8291041d020604085990c42186c064882302d2025c51580970c4a02042cc86210c3603244118169002a343407b41698ae20be456180190d9103de11f801d25021462064c0810b320054312861b1a1a025c2b886211eca468c550829902ae339419b82f90016004c3e0836d14564a0491e4081812e15c406480810b4a0b8434040818ae2032414c801315420be419b80970c4a188430d81a50b3e107404082e116d61f8c3d840c9819203dc10e82cb012e1a02064c0f7043a0b4c16585ab0192025c2b88c170c4a188430d857f02d2020409b80eb16d60cec19b829b00261f041df86a303da3bbc65f899f1d66140c5df416981ee15c42d2821d05a60b2c04b8b6b012e0cdc8ad8fb281ef032404b86210ae2186c07b816904320cdc173801d1c0d0866328829b0026031405a8aec82d315c40d280670f52111207bd11503e103262e4821d012e3e4c3ba8571019216942738337003a390a064c0971f261dd419b85712146172410e81a502d2285460b859f0f520a14887821905cd028e2248d0d0885025e30d8621019203dc3108625012e0efc064861b0ae2069405182850f2a098c68685e10886443c0d88c1f0e8a204c7dc856084c7112422587a1221e321c8de40f7904609da064c0c9081a166c2cf83db0ae22a8419b82f905d2188430d80970532004c0d282e10fc61b1c3d881e72109) (ReplayFast.packedGroup 6 0x2400385e30bb6002c5a68cc90cb1002e0468039000e332412182990442354c0a2813f0bc6176c11f800b053608b48c1843302fe094c05a8c44845b023401c8a6c84430a6411f82cf011a00e40068009002a0b5c0ff822d17be481c11085db22ee298c8c185490ab213f2116c299059e08fc0048039011a0b5c0ff800d0ce208b216bc243066e08fc5a68ecd14ce390a167c08d00720a64166ca531c850a6601c808d1c3906c669c8b45070e35120c1c2c11341047e166825302fd02d60bb8b18811b02341df81b10306047c01c8009000e090c11f82d7059a0b3c163834d07fe0ce45a680b5037610745778299032e0d042238bc3169e23ac57343ff800e06c404682d7069a1c5c0c1434d85724a247a442d7823e02340d8803903d60b5c19c928905cd0b5e16b81eb023e090c0d881830636354c57182e7023e090c11f8009169a02340c18039000e16fc33a82b90f820a645e142d7823e08fc121808d03060024339833705ae191c1a642d783d602d617381b0811b047c121808d016a0b5c84e81b1030646642df811f1aa606c401c800d0012130c338917501ca2f7c8b942d7823e023401c81b1016a354c11f82430306003416786cd043a13a40df81b303fe298c17340b58362047c01c823f0486060c0058009000e2d341f182d707fe02d46348f4f0abe17545e143ff8362060c004811f00720234005824307c60b5c167823f169a0b740dd80e5088e0a645e18f93158a0ffa14cc1b100720024529843d17be13a414c83a2888f42448d842d785ae37542df91bc87c741942628fc285af07ac2634221888203920d8c1f10306047c0d885bf0442023407283e3073e0b5c686859b19750b5e1218d530636131c4f582d687c731bc80285e8844307c401c80070dfa0ae494481c48363060c1109145023e090c0c1803917860f8c0728447066a06c21f1ca7d0305088601c8783011a047c11f8243030600e488783ab074608bc5ef82208307060c17083e2884b0a0c52541c7850629420c1c11f047e071c1f1811f007200240038587030635445e18a67169a090a0c1c1c703d6047c01c81fb04a61094072835d048613a40c18340884b071c0038587222202321f1c1f1038f0b7c0e343058ce2186c2cc8f88838f149c0e3811f047e00e400584250b6a2d6c18284c703f6427414a83e30b5e218c42b88551a620a242aa8e5687c7047c121800708221cc42eb837b09e608743cb4305823e00e418283e2838f047c1218311047e00e400382df0dfa3d5c0e381c115de43bc15c81fb1305109601c878287c7047c11f80e52366090c01c840b07fa05d41d18173877644d2046c11f007202341828172811b0f8c046811f00720ce47f083c087c7047c01c8304811b047c01c808d060b120419c408d801a00240038ccb0972005408f80390a5a163c046824322c60e8c18283ab07810c1601c82690072093e5298bc2811b00e4046878282832e245c6408d801a00240038ccb0972131c08f80390016443c17e9183014207ec0808f9b028202348ac857b07c505ce08f824302e6131c01c800d0012001c66582df097200542938783230610ac0a5813f028a093c84e880f0f2e0f8a127c2df040f16d43c14173823e07ac121814b023e0cd40068009000e332c0e5800b052a047c1148039004a0034004800703e208fc1708849176e0e8c6c385cb036e2b145e181f3174e294c2f1920702e606a41348207054e13948958e68830707fc1f9414d8452053208fc11f04ea00e40f881eb0306003c0108a53080a40fc5e1418384ea07c4114811f01c2130400e818323323604577827503e246644dd8547045203543c48669049d060e13a81f105ba07ac0d58229023e03842608039001a0334212867d0ff61efc7d183050b56060c07891388cfb09d40f5811f01c200e42058441212219f42318687829e360233ecf0306860d7a212c01d0d39047e00e800b019a069c212867d14a6039400a8687023e1a7688882a0823f007413a85e30f4e0b740f581ab0452062c08f89cd01e204243c4869d168e1b5c8fa8ff48d0f4664489801504523f5411490bd24bd19f638586870cfa007411480390e3200543a285a320951c6657783428e1709d40f5867d034e039400a85a31ebe396a343c2750cfa10948af8d808cfb109438c9289029d10960d382752366003c01080e5032a00543cb84250b4516ee25984bf0b7643f232ec0e5032a056a250c56f0ef10cb685b8342845f112429341898a8214fc92d4125865a43e206ad261094203542c4865d023e08a443a818900b2470c09289c713d21724080925f04ea0c7c11744a1877e08a4250926113e9128606a85031131035608f860b094208a44fd908d01aa480208fd2610c1609d411490c70dd61a7c33e887524be1a1c08f89e91ed6271a33ec3bf01aa24a2250c229077e21e430589f7094210fe4b590f8876f034c260431f85c22da413a414f801e08a40a78325064e130400a8258829f003c8ef814e860b08a418f886a854308a48f488e2801f035413a801d0e1e06dc81384f1034e00848af8a91001d035606a8305003a0a8438781ab012a0efc11491af098219f46f18a9513fd035606a830584521fac47040d581aa09d400e870f036e409c27881a70f7600820d3c1f104e9035604a83b7048a069c13a801d0e1e06dc813809509e2)) (q (ReplayFast.packedGroup 6 0x23f402b80731f2a2934042812f146e22742128123009e00144f0404f842203341a886e70dbe206440d843d1322013c0af808701120bd418a8a3f1fc228ba027c3510dce1b7c37786970be6063c81e80b1004e013c03e828b092e067403082f680fb440417981170339015e44e842500e628dc52683510dce1b7c37786971f2a0214097818f1036048c10a833f0422041406b80d100ae0aa488082f302be40f4058804f0339015e08280d706a21ba439e86e70dbe1bbc34b86eb0daa1b142f9812f0cda063c2d986170a42147c232918b00ae44041798f9d056a046423c87230e4e1c5434986bb03ee01f405481a880af0a1c14482a5145e16fc02b89d4820b0d4437386df0dd61b54362869f031e147408282b702a628ba082c51d1032206c2c681050512078451780ed05ba132c4c84105a2020acc0ae81170232132c0828f510352013c88e41e1850e0a241538a2f0b7e015e16e82db132206ac02b81e0842b0d44374873d0dce1b7c2f983f1042a2bec523848502a908563368cf90c2d0216091889d00e628dc4a58085145e23f407280d30a3a054e16e843d1321021616188fc81071ebc10e4073824622742128073062a021c33682c511f901ce091889d084a054c4f088fd000b22740c7832320561bb439f86e90e7a1bbc34b86eb0d3e19b440c881b00b225bc042821b02c2020c4048073020a00540688a4d000a0cc4309879d09aa160c27f85330d59054e84783c08247054c47f8123113e00545278663218e1bbc39990f91495041e0c891f909ae041a0fac0e5180e1472091c8ff024629240fa8a4f149619bc00a894d08d61aaa0fac8ff064e47dc52541238246054e4a68ef11495048e0a98123090a08548848335147648620a9c31d002a0c740ca81f5024612140a9839911fe062c52787bd067e1bbc372848503c618dc2b08a41071641b218ec399129a0ca40f18245228620f452541f583c609148a18399149207d44a68329149611ac7fc41f594920e640fa8a391fb2293c52584691abd07d60f181f5149502a604380a88587044c0c2832501e20a24161834f0c6618d4371831c8a8f08741a043718452151c930837088630fe42158430829b0e1c616407b829a01ea24ac5db1a950cee49185fd1e0508b6338928e831302445b141418282017402d88368283216c02c88d0827705041c183871cdd04560c4857680eb045403a8993217a268208ac9a900ea005446a899312321b4c4d04075934201d44d486610d3a218c0c883270f363f2203ac9a10d3a218c116813b0732005448c8075022a142c4ce413b934208b42cd8671092a0c4419d83371232262c0898139133a11ac09d8fbd0cf91256244822d0b3618ba116c8d50912268424a869d10c608b487c872f0d3e1b5c83d9105123203343c746d78d3a218c13a9031002a01d234ec6d70d3a264a36bc9a118f21b4c85e8919002a26a234ec9a109e23bc404d8918827724640c28765027519f60c2846b201506960d2884c8cf33d6c502826f112d053606a814c8ce702348414189852a062456646478aaa1806114814e8bf7137c68945f985ba11222e7c3bf20de3c820bccab702f116be2fb880688630ddc1bc84bf0b9d028e2d7864b0862028a2d7cff1081a1e0a1ccc8e3073227d493085fa89af05847b9439993ea32148fb414f93ea16bc30089e3029e130423589f10732003c2fc842909ad0e662d7814f098211ac4f884651b0201ec8fb8311073246e20a7c465002a27f423489f10246053c6c091f1221117e68c185f88c0311cc23885fb098116be81085af234917ee00a89fc8b5f408400a8c848b0f37440eb457b8c020c522bccc3915dd0afe12282bf0f5208722afc97312da498446643f5870e0fd22accd2d03be076c5aa454996ae2ee225ac4b506d90d5e1ab84d522c90ffe1d583a282a305441ff4235846a27b2151c2a31eb90a8603d82a0863b0c743aa454780f6151a294c4f10fc5146e0b789428a17166c28d416b87f205aa1e5c02b0db901ee007807a803f007c1e54189877e062227ec4890ec513ce25c8bd6879f0f3c87744c5a2d23eb2223c27517f510f60c58d5c87ff1dbc555434d83a215e2195c22924bd068e0d18ad6862f09f47aa42d783461eea167c50b19710a6e0e690a508dd061e4d182d7059e0cac0c3829b062e25c486082d7066e0d34582899f12360c947fc434d86560a6c18b8971030e269c43283370fb21f5433c897e830f0a6c18b89710656269c0c3827112fe46cc87f418786560b5c48d81871892356a18bc32b092a269c16b891b030e14a4253429b853626544c682d71236401c46b429b931a0b5c48d88d7065612543eb848905ce0a6c38883170a3a26644cf8807078e17ec093808d160d0cae33788d7077e219416b829b22090b5e16b8015065620f216bc2d7134e4304138848112fd0cae19389aa85af268c1df8865002a26ac33190f90e6e1bc486388d6859f235c4d5891b0cc6464c355425780b24a740b082568537235c069891a8463201c0058cb6845b08c446a408580a202148814221867e005419e417f89ce2162005c211011a00e414c82cf0016090c116923102fe08847e983550536031c7e3429b89ca06c2116c08d0072390a110c1cb05cd05fe14c800b233205fa005c08d0072002c721417f848600e4195400b8532090c11f808d0072) (ReplayFast.packedGroup 6 0x373c27883bf073227ac004894506861f2c04d8095060647548e68e1b0b1e036429b8427002e3c640ac80f1077a379c16e85050abd026600482990075022e0048e1c80f30024721402b8f5611d480140258866110a006c53507ad0026004800d0072124c4f58009073a00346378443158e36d425983bb156a26cc1bd91af01d100360128b25004a08a4108800900f20e841ce86b31606003401591b3174637ac39a82650c7e38c43e6860d0412471423088c500ba3972015c0090d662c0c2f18025074202541088deb235e0cb2012c00907420eec04c802501160254278848113d608fc1218d5303fe02c48bb802b04c20b7c64382c724a502c62068305089500ae04a917704c2321c015408b8132002403c83bf0486022c27386b3081a1b848778d9900ea15546f7408b8132090c11f83a1056a00241dd83bf01622c0c24a82df0bc6022c1638fbb063620a48bb8019151502c678f85cf0a3902661df839906ca02640078025088e4734282805d07121bfc3788e9681330efc1cc83a1013209d48e691d5236617d422382231be20c44282838c813300241d083bb001a02c41e48cb902420264224844b07f2136c49084c105f61f32058c00d00120eec1df84e7081a112c2ee8649002a1b1a015cff10132282a006c00d0011009600481f1001b1acc564400981620034293807907420e741dd80bb000e002401280390056034408b82df05a6177c2ec80a501f20484305861b0986087448387f1145603ba07cc5d9077e0ad40f5823f1da629fc180854681a300ac05d836b0162149c1dd83bf01a203e42d185df056e192207cc211005602ec01280b10a4e01e41ce83bb014a182c0368ae718fa03be50e89f31f021d3c3a886910d762b2c58e8c09129e31c2068c02b017600e41b58025016201e41d0839d077602947b4878d02421b8430d862115ce128441380ef1925022e13c92528057149c01983a1017600e4581904d238a0084233802b058e022a05dc0b10a4e417458180bb01620db4293905d07420e741dd904d096e12cc01985bf01a21de458d913f01f2197404a8f4881a33e4c57390ad12d102ee058836d0966149c82e80210776078c12280bb190e07140e18013058e039c92940bb8a4e02c482e8021077e1dfc279400d801a12ec1b640b189e20e741d0852702c214bc1df802b0176008489984012366026c169831b08ba02c205dc3db0a4e01e41d0839d0776029416f808b190e0b1c06880bb005e08dc077ccbf13e62f3c2868281159502ee6d08d9316a2362c6aa8d9b00ca02ea068c4030802119a045c52705be0aec03c8a1d07420e741df80a50efe098c03a80270116364c6d18d1b1a560d640328553033600f427790b505ee1b0c34886890d062b2c03b922b01de0344191880d0305022e11b86cf0d1e1ac47918a6f1b9900ae03c8a1d0a4e0e841ce83bb077e2c746048c7103ba00ac1c2808b190e305427781eb05be01d415d8555216a1af435881a90a460c8c72e41618a4e0b9c2938161004215fc89981990136467c1ce807903da149c1d091b31be211741708f93077e0a2c06981ae8517477c481890b0b622a020f6cd0117e233d4657815f167106be0d791df12a6434c4ac41afa3be255a0ccc527004244cc1d082e1039605847c9836900f20e741dd8bc704c60c34090861b0c42209c04583851a2d05862008b02819f3c9479f8c7502f6369a045cc651e1e3c540bd8d8a80f30e741dd83bf014a07b4145807505e6022c6d78c0f1b2e0c740138065070a08a403c8d8f0d1a321c35e8d2104e206ba045c2f303da0a2c1628199245a0bd473a8385063a09d41e582430d620c44067818b0115033e0f6828b063a09d412183112129022e1df807523421bac377869f0e661b941df80750aa20eec124898f0f9e2c241d4848102c2022c82780cf22b90c761df807507760bdc0c5855d113614d43778c21131d0bde8f988d285eb07b41df828b00ea0b141ce80a51e9631ec79484e30d1e08a486e855b0ebe1bc47f642f385160b141ce80a517ca2c8c5aa8bcd09c60994347409793d608fc27b8c05012e4192162c2c51d7e35ac6298ba1004e0294899851d07423aec099839d1d52019403b86910d7205f470642c58d6644cc1d08d031b4a31cc79e8bd91e8204cc0ee82c483db0e840e581ed226607c43598c731e7a0b140998d02858b1acc7a08c73014a36947b4901683db0eec0108ba11d7e0e140f68c871d490ade2408d52856b06542ce91ae85673ae470485551d75048609083428517156487942878a0614140c34273a1ea368a10dcd230e1d0856637844a802f0efc1cc80172399041e02c8106824f17fc09341f788f615a20f0cd53068506762f483fd0f8a31dc2b9415f89a6009c1148b3282bb0c9c46c4153810e09cc3e441199136174c78c407b877e01ea08bc2e10a4d01ee007807a820b18642fe861b08a20e8a06bc3bf1bd102c68068955219d02a61ed80e51b0229a40058339096a2d8a044c0d90112094400a81a50e4a02a47a9858b115e2cec457866908e60fd483a40a98112094400a81a501b20f6c26388af08e6220464780a913b207c2054c46f22ee026431782a71602330a044d0bd115d02162fe8337198d01f6005912480e72a3c820829480c30364270405781b21e1a027c00b1021010e02185ae800b001400a8084800b)))) (q (q (q (ReplayFast.packedGroup 6 0xac1ed83e508862dd45bc40578032119400d809b001240240078211014a0e1c71b87531c9e019426e8f8f1cc63ea429a83d700ad003600d8caf00360024804801908ca003c10880a51c6a30cc7228e2316f601947c784dd1cc63ea402b8387001900ae5888b8122362dda00dc01901ca003c00580e317be007c403800907760de45e1401980120e8c00c800f003646bc2408188803700ac00d800909d1006e00c8017001e0efc121823f1aa60dcc1a08b4d02e601b40f881eb091a006c7cb406d801e08fc0b9801704860d04883831b06e6354c5a683bf00da0b9c16f8a7f1baa0eb4769406d802e003c6a98009077e43bc04c8075224e0acc28e808f0b9e0f6c13d402b8032005c0078079097e01ec03781730056169c036808b012e4962055cef50175025e88383fb0a4d022e00b84bf0b4205cc037800f1686177c16f809709ea06fc7cb820e80db12fc00b85a10032003c21d820f0c0e07c40f584f514fd00ae564807b02e601bc03c8019002e00241df802b00662c0c04581bf09f6083c303806d1785022e03c807b00de05cc0158033097e00640078b43012d00ae25f8017001e084400483bf01161e0405584f721de01d41b78b59005623ea055c009002e003c27a80ab20760d044a38b928157070440383c8811700644f5800f077e0b5416c8231037e083c17c8f4d16c2400a03dc23f001d01e600c800f168646cc00b84cf00f215bc85881731f9e090203cc019001e2d0c26791b3002e002403c83cd02e609041a0830f0fd208c42114079803227ac00b800f00120efc0728243047e0c6c6a98373169a0f240198b0300420b6c036834909721f6a036c5d514ce006e1d6854c8033003c0049047047d005e03680091c86006400d82e705c2005c2e485f8802f005c007808b003601e4225800f0032006c00b82e705c201ec0dd81a122a2145411f407980da01e203dc019237a006e00c8017001e16642c9807b002e002400d86250746006c00b80190bb208742f08009077e0ed45e1401b8ce2003c00d839f0c5a17f4228401b8036005c00c85d90b26166404a8487050a005c00a859b01ca01b400c84650146176424385e10b2600242418a1b1125028e33f80d0812b00241d1406d8032005c03685e1001202545e1800f077e028c1d883b515220e8c31282408147003c00c801700da002404a810514fd025600b806d0b26166400c800f00f71d1c294806704360b7a036c017003201b417082e700f62a640d989eb1cbd01ee00b801905ce003c055807b01170874121407b8032005c170806d001217242248bc30776384200cc00f217607c4045807b00321224051408b8032003c85d808b012a028e0518526812b003c85d8489011500660048e1d001e0064278809503e242ec00b800900f6165c2cf82bf0f523a7411e821b040d02ee03a81651d1d01ee1df80e503ea12e428e827f02f1006600b807b043a006203dc07b03e2003c85d8017017603bc2e7851d0822149a077c01700f602ec00483bf0c720ed453640bb877e0eec936407b83e2003c85d80170b32166c2c980e500f6019c28e85cf01171b44077407b802e01ec2eb852680f7003c85d80170b3619c40f883bf0cb217f407781f50da2477c13f81648033090c007401780320c448ef80168033003c83e8ac9002e0efc31790450c521194072801903ea1474950867f2042173c81d81648033003c317846520fa2b2400b83bf1606021481081652542270a00bc00f00120efc00a801901de0eec00b8489208a18e41179177066e1abc1e8807b011614749358d590c560f1c21591350cae3a84813813313b9022e00789eb09123fc40048639002e002c07184fd0caa2b140f7407b877e01ec3ff8287121228f41618a3480f73b0472b82a71ad100665818671004200541df8557002e0064463890911a623f40458904803300540078b03010a008400b80d101ca19c42ab83bf003201ea045c27f02c501ee03a8991122e266c4c3866d08da044200cc05d09362caa00bc50b0ce200241dd848922e645dc00c925d07b1003e00b800f0da1005e00780091c3a005c03d8489017501ee00783bf00f624240c5839906460d2c375869f0776005c09180d90f8645740858a5101e2017451a807501160b74010844b00da2b9a045c3bf03ea3f64357407b802e01ec045801501df039428e80d180ae194a045c07b0776005c00480d108962c0c170806d15ce022a068c07b01a22764007807881a3005c338807b006616fc06881010d09034607c80330b7e005c338802100f619b400782db01a2123c35183530dde1aa40778cc7067a074c84f844681f300cc00b867100f619b41dd800f077e0b1c068848f0d460d4c37786a901de331c1688a4481df039423280170bfa0cec30e83f12502015c197894b17de23f2068c4d1002d01ee00b848900f602ee05d83bb002e002458182e100da1084224808b9c222f0a03dc01709120eec007800900f6022c3518119045e0e8c10b80d108523f5a068c3a3226a085a05dc6710b361342058c4c51cb1026e0048b908117005400b407b802e166c3388015091242da007c229077e053c00789290cd6005c00a871d054206348fc87370de20c948d0401780f646cc4f58009077e0eec045801714da390c86c8c87044e25141a1833f0baa208404d890714e62af401940178116) (ReplayFast.packedGroup 6 0x2404440058012001215fc0090d0d09660048258856f0024345417189e205c214ec00905390ad627884c282d300240b441d589e20752159c00908ad0866004821880d7002403541418012050214cc00919310a460048bf2851713c4687428580124a0a0d2c00903490a06004852c84ff002447a427b89e23bea13cc4f1182109c62788c2484a313c4665424780120c5a120c009233908f6004825084770024467423580122582119c4f10e99089e27887be84470024860421d8012360210dc00906c5083e27882328413002457a4207801208ea101c4f10f65080627885b883eb13c43d741ef8012131a0f6c0091401078e00491aa838b00248e541c3801247720ddc009115d06be0048f52834313c4142419d801248720cdc4f10f5906660048fe6832f13c43bb419580120f020c6c009032d0626004887e8307002442e417f8012214a0bcc00910a905ce004884082c3002443d41598012215a0abc4f1099d05460048884829f0024422413b801221a209ac00910f90486004888c823300244434117801220fa088c00911490416004888e8203002442340f98012228a077c00910c10376004888281af002441a40cb8012222a064c009107102f600488668177002441740b98012212a059c009116902ae0048888814b0024459409b91260a9404a406d834a46ac33c80db14b900d601a80dd0d361be41b385111c9d00a65d98b7100f2155411484d300da2e9458b83a1073a2ebc5d4850d1f4e1d243a787430d2213ac5d580c307e22c2c0148aa880db2d2c09a80a506ca2c5c03c809b0d721aec37d84e506be2eb40368baf073e2ecc03e8ba880db2c5c12380b307d602aa01bc0370c1a0fa403640ab976a0fc45468baa814b01e45a581db16e1026e26c894f0c062c5a04cc4e7081a169204bc8950be1025609d8e691cca0e145c340938912118a048c3bf003a0c7c1958aef06e1023e78c917b0b824732045cdbf1b8218346dd40779c9e39443068e48800735dc601807916960e741d08d7d1ae635e4269850d00ee36d489e84b71afe18341c28d71205e35d427583df0aca1c1400187390a02164203bcd7d073a35cc03283a11af22d2c01383f117a6023c0458d750d1a1a6405c83e1059601da047cd7d1ae6300c048808f00f102466018d7300ca1c2434987911a6d023e1c783a508623202045c50d00ca0d64013874309d60e3c9158d75074a11341fc8431142e35c46a6803f033e3cea03ccc591dd208d46bd80791dc6022c7648e17048609d41cf81cb1dae1b3c35d807c80f3023c1f8846501163b247748d7b046a2ec403c81d91c2d023e7748c59046a090c379408b9c2e0e7476b8c5917623ba41478d7a80fb13743848751001d01ee03280b90cf613aa03cc3651af63b8c2728d151db22eb4546835e80db0324288405782860e8a026c4e7061900ee206817e8067178409b402b86c226e41c39286804317642ef841309ce121c2b58a7b0f2e133a00dc4e30bf5005e605823f04022982007c00908a500361f78bb880130034328864b001202f45644009801a194432580090056008400c801700120034015802121de24742bf86a30b562a040c3400980360034328864b0c86003c00491af090227ac5a18243047e02440498335225a02540a5803b019615dc30485bf0b9208ba015c00909d2003400b800f005613c410185b880571a8c00686510b56005c00783bf05ce43bc0158075030e40ec7dd879916b216b43d5401b802e003c15b801a8057005c4a38341077e2c0c0558dfe80370034004801b086a10b45e1401b8056006c581822e8057006c564801b001a16fc01985e90c8606740ab85bd00560fdc221402b8a3a0ad42e7862a8043194432585d9017a0b9a00dc017001a006c1fd864b0c8600245e183bb086a209a00dc6510c96168c2ec80198e36149a006d1b313d60034410849f0902065400c801700120efc245848500361914326905f009a46242d3802b004205440198b0305b6179450b8ab4805733cc5e1401b801a0064242848b002e0efc00d802b0cee015c50b800d0032065424591b313d6208424f801700da321c407837f0f2e00cc2dd406d80122f0a02bc00d236627ac41091af00120ecc5e1402b8036003400786590e1a003400c8485236627ac410849f002e0024360837b1785006e0068019090a122c8d989eb1042127c0078481002e0efc22584430036196401590130d2a1b04324837b0bce00cc5448f4905b500ae0068019001e052c121401b801a00642458443001e46bc04891b313d6208424086410036002c2c0814b00fa0c2c25e829080370064006848b0896178c0048e1d001a006424591b313d6127c22585e3001e404c2408017077e006c64381d303d62c2403a900f09722b743d5401b80121e0a006c019073e005c00683bf00f2006c015805700da3fec33189dd01ae006423286aa80f3005c00d802b00ae003400c8465077e01b44ae902080db003c00481fb05fa224a02bc341128e0fc2015c00d0056003c00b8d530b9d00ae01583bb001216da015c00d001e005c1df802b002e003c6a980190812003456485ce8057301c1388d530af5003600d8019002e003c1088009014a4024006809b0056387c6168e2900ca1434565868d0e860e442268491081238ac1588d388057006c006809b0012003c10880a500ae)) (q (ReplayFast.packedGroup 6 0x2405e4053801217a2027c053009e01b400a852f01a21462029c04f00b2062c00c831100ce404483d404f8ce20124027822700a62bf2027c04f05061802027c06d037601640ca8019066e012400a80090ce202842a58fe10aee06340278af280db006418891f680cf019c3b6801880cf00543518019062202e4463805900ce0a0c1378957251224ea033c8c7021a0d2c07989510dd6110434f80d10215014e00c8337002a00243388aef03d24a248bb82dd01260e840c6844309d204540cd842f1f05006600c8053001218bc4989175002a119416e88250409014e004822c803300248228009002a01240728a82801300242f081f121de03dc2cd801507361472004c0f70032014c30d85f50b32014c0cb85fd0c3603dc40a80190b3600540f581b700121332029c0f7102a006407a86710c5a01b403381cb03e207ac02985d914fe204c0418fb91661019e00c86710c5a205403385d902d1019e02480f7102a166c00a90ef00ce0e6c0f2406d803219c4316859903aa0ad40f882010fd9019e6038cae80a702240e140198b26166403680190c3218941d0819503ea1c6c5d6401982a6021c00a80f50b26166400c807100ce06842988465064a062c06c81a5020e24ec93e8957062619b45518fcd0aba02bc02986ca82a7164c2cc801900e2019c2328015064a02e4083c1a50cfd021e00a8087064a02ea043c5930b3200640388067034214c42328015064a231c46488bf118206443358153157e021c1c29196820319ac08340f7802a166c07240198c32006207ac0f701ea006653f801881eb16642c980f70ce203d4232862d0b36019c03881e30fa6001207ac59b0b261664033807103c603d47fc800481eb166c2c9859900e2048c0338315002a0c4419281010f6e1ee40c781770cda0c8c4a580f5204503de30d859b002a03dc00a859b0bfa05dc8ef40f79296039407b88fc82ef0c4c192894082d3020c0ca416789ce10342d34165832a122c1ff404582ee01120acc1670a35055e0248222826b05544c44111838e0442096c1df1c5d011602283b2823f087c1a2411b80b20c82073c3270149038e93781ea81bb08f42c481ae81af106c1a3841e817b2cd422540b58016039a03fd1e1104d0186030826f00c209ac03f81ee80c302f408c80bd03de018405a8121002a2bbc12d814f08ca48e205ac049017a032c05a8507023502f613e80b5817a02d40bf897b0b0a43ea05ec97b002a3bc406b406180c209ac030827d04ea02f403083350566005402481210312032c23f83a7048e04d41738a54817b018413e804901c6047c06580dd017a048206ec06100920c4413a8337025a0b9c02480cb030a295406e85b10a0e43aa096c0cb0cd22fe437386df066e06241888135051240d4178411f84d60182071c06104d6053a05ec4550231018605e827501ae005419a806081af2444137817280c301240c380b505ce01841d3822f14aa25d412040bd817a07bc0978049030e0c44159866704761154069901f0a4e02d428e84651f1601a205ec04905cd02d64c0826f017901864bb826f02b1012606b81ef04ea090c06b8267009201840b48bc32306065484e80a107560dd48eb80568093099c13a8049016a354a05fc56d0c0a055a05ac2b50485012613a8d5304720124030816901ae09d419b8d59058a12e2024c0b504ce01840b48bc3009202fc27d812d05ae039205fc2670092176403081691786023413a8213046602fc2a280e9029102fe13a825d03f6151c121404980c205a45e182750e0602fc0248a770ce20bd412e40bf80c21c0c8268169178609d484e8f990b6a07ec6e482da816b02343ab40498bca413438185bd0091018613a80bf01ae099c2ed85e104360b7c03080fb01c607f40e983cf037a0942030c2df043600541408275097201840468673047e039c05a88170485038e06b80bf002a0a0403a865f04ce17840b4844123060b540c181f304d20ac43fe4095854e025205fc2670bb6035c13a81bf00ea059413c808d0462038c92e82df04f603ec05f818d023d09e606b821b04ce17840b480d304f20a647e08a9284f305a444941bf84ce0b7c06b826702d2074c90385e30bc209d41e781bf01ca102c07d827905eb07ec16d42f38bc22b4a0b4c0d705e601d416a82f5002a05a48ef42f585e6035c03a820705aa46b439b86f10436431c14042f384ce0bcc06b8a75079e2b4c2e1840f10be12e400a858f0501060e141818285e70b7c13342019b7a17ac2e281ff04010a6606b829885b7496413a426781ae43bc13342d9852a0a5c0098ad885ab0a0c0774165850605ca06bc0d702ca01fa06bc27d04d60ae433a9289112a158c88581d301ae0acc29d915700ba19bc88991df20ee0374188832701b2439c220861501f105960b2832705a9059613782b90cea09d494488950ac60acc4c0853b002a185419b816523bd0b5694491df0565099e03a828304ce005414083270469099e0b98325046905e610d807503de09d40c382e70cca0a0c16a8281002a05cc06986a504ce1474078818304621cb40bc42d5831622642aa8f7a83bf00a40ef807885a70a0c06442d1853e32f2165caf721ed0b16682877508cd03ee7cc819480db13c407d4009801201b2047c009011d020e2788082804313c4010412789e2049a054c00901510b0e00486788113) (ReplayFast.packedGroup 6 0x1c01282e300a600ac02082d905f2085c11f820880ab40b40f0405180ca29b2015c0250056018402b86fd00a201941ce8007042a3c7a015c05100ae1bf41d08063000e00ac7c381710895014602b86fd073a0e840128b5b00c608442a7826305222cc403080a7048a01540288c7118120d3460a4065800e48fa031c057000e0094465863b0dfa307c225840d081e014c104821707920b3c1e14057800e009417340418082001c012854f1bd6090c0e983b904ea061c148896d12ca199c10483c48083001c0128243077209d464380410742308c5e284cc8083009413a8a6c807f093c7bb40078cea001c2b1403da34e09a2017c38700f1009e0eb8b650b0d001e012854f00ae0a442a083b9009219d40278007036229b441d8753046e321c2af86fd007a0b7a003c0570a7614f432683b9004a012433a83a1004e241c1bb80070026083c82e8703086224341f38bd6804f00942a780570522013c0248c230ed60e8402b80250092172c2a784f91ee2371c03b8611005e022c01385090e821af401f82bb05bd00fe85a8040805f150401280491eae00bc0ac803e80af15041dc8025009219d40e9809721de321c7ab82c700260c1c5368c23121a0bcc1548c96807f010c43b403d804a34641ca80fd0022004c1f1403398960e1462840319a8e34dc3078d48805f00947e5402d9c3e0e1c5bb4025804a07c49448b0e805740b46a94025805600bc0128b8101c6092a012c02d0056009401781cb0a9e038c01883851c5a2c3469d403196ee2c345a2402d805e00ac588838501c630ba013c4ef09d900961ce81f1005e2254015854f1bbe00941c5825f073e42243a98a6d1c8605b45628033005a0ae428b85e1051600c45678871062a1834013824d148500b6225844907b6009c8298b66804f0894031850f1f4a29943a4874f16e638846db87150d7a1a44013803d0d7e0d6c27781f9005a0aec6f984b105d22a8414d403398ba10ac8888448804b00bc72183a3005e00ac0b687530396153c01283db00660e1c3808b448067072c70f8b0d03610096019802f03e200fc39d8acf08ca225440f844b004a0ae41bd891f227e2e440518057055e251201fc02f0066005457780930a7e46241d180e908ca028c5c8403394da00be017802b0066172c0e5854f007e2e9c17284ad03e500fe6a8803383e201c40f88033048608fc896833505fe0b840c6806a806700bc1d1846518722bbc103803f006601948b886eb0dd21d9c39e926309460292032c3270946039a01fc2071872158c32d84a70e6e1bc401f8aef0452477c863919f137a09bc0b0403f98722bbc14291df064e09fa017c1f101c600ba019c219144500c644a867500fd00be038910b112a090c11f8311005e30e42bc85630cb600c46498a0b0896112421780ed02de103c203918b163e117c14e88c500b23642018c071048608fc017803124e60b82018c22900e200bc885802b0a9e282c87a8ab909b205f435a86f51f4e0e744d7402f83d6225433a911105ba2b6c0178335031900be56d82ff0fdd00ae0f890df00d2153c0e58031006600fc5868f47005e00ac03284a9003644cc685813315521a3415282ab0e863a0c03c84eb0102318c79b40658a9e072c0188033007e2c34033868e807f00c4019802f00d200ac0e5854f21be0e747938f2916261b3c79586b50dea14ac30584f91e4500ce0158033073a31b2019c031164231ec0e5854f0a1a437c3be4031981a2d4c034802b0a9e36bc6d483b9073a3654032850d006600c47688db10c1a14943a786910f223512019c03f007a36346438d1e806300ac8998c9100d22bfc6d7839d1b2a14341ac854f1b52009c0188211170a12ac03d8da300663672034c3a1005500c60388d448057072c2a7802b00623c246308ef90a1a0bac6c240318062090c2a7802b0746072c0f5926f174e0b945e181f305d648c453c850d203a0e0c7884031805601c4018854f0396393c71b850d05d63512018c071186d00ae1dc8083010e01b41cf802b00d20b92015c089006208442a781cb03d649bc5e181f3005611dc3808b1307d62f8c5298892811308442a781cb177a31847838027014e361c0f58d8524de2c4c0008bc304d204cc5298cea810f01a45364083a1be0e7c0388e491c4e01b42a78e4314da020c6ec913500de1f44623820c810730dc018830922f204bc6cf8c1a80e30074888809080db2e9c034cac503d5019e62d8be080a7014c5d0405f8ee229aa029cb4921de2c540298b9500ce2e640bd805e80cf014c1ce8b9480bf0e845ce402d826600b48aa405397420d940298365162a2d2437e8b5b0d9e1ac43c18743032a0e941d5838f1731014e58a8b491d262e540188b9f21de228435887430f062b146438ad11731013e00a806701ca014c02780090ce2155c03480090ce245d40c087031fe20f4c2328d0511fa017c33f40698012014c8ba83a11fe1019e029852e80bf089c30f4053802a1a8c027805300320c4403491df12124684376873f0dce1b7c3778697050619b403380090ce2172c2ab890502c623f422084890162240c31383370bde23e41498aeb1f3a23dc14682dd11a6016c2828f6f015a2f8c02f8bdc80d3014c2ed804f00320c44004867100ce01a423286232042150414284890aae399c47e4069801201a2002c123027a0012029c7f900a6))) (q (q (ReplayFast.packedGroup 6 0x1b6c049403d83d6178c2ed802b011a124c00881b7036a01a4207840b19820344903812704e200f40f9825515f20252034c0e500de0514121403b807600ac2079199012d00ee12182e1047e00ec0a2802b011a20ac918806b006900ee015808d105648c4249885f02ea0e8c01d9134806b00ac02482e7005643bc02480d4805700ac01a80a900d206c2054d13d036100d60088025006a00ac80d8d491b8e02a400181b107020e745fe8d331a7a067c2b383590a1a1c1c3a58357074a13bc69d8c871a2102a60158d44806b0e8401a40978152025a073ced51dbe05ec62b405d80b6017405b40e381460092037c00b00dd038636681ea81b701247214053840e0b9c02990c50dd61bbc3b3873301b6162402f85d081b709240cc406388fa018a06cc2a51715033e0678f4480bf172c02f40c9870e360a05dc5890b06448a05bc0c9016e3bc405d40b781920054850811680df03640ad405f8a0e035a02ac0db1ffd001659f8cea800737ac0018004806b00ac0d840058d4209941c390de800708a40128b251ed20e845d1800309f218fc306839d006a00142078039210600ac06180e51a6634fc09783df0e2500161148025164a0e7401a850d1ed20e845d1800309f218fc3068fdd000a0fe41588bfd00be34fa002cb251fba3da41d08ba30622000c22586b30c7e0fb400280f8806b08a421c8c30800703840668229006a0154157806d002a08440378c9f000501be01a80e10452033402b40359bd608a407080cd0102116401a8237054a309a01ac0e1010208a469980b70c4a350c0668def001215fc00a82111c622ff45a080e32102370c03785a509ce1a841d183eb006a412415b91950b9a2522037c625019a2d046a180811a661884305856b0ade34fc07583e103ee113c69e806f0ed1038e30d86210c4a00242cf859701c60e8c2068f6881c738c48248fe90b8e0b82070c21101c2038c06f87ec81c71474070c2111fba019e00a801100cd037e00a8f8b00cf019c072406380c60e8a06ec18b0a71036611f825303d5035e1438074800f001c06e40d5800e05e2002c0070009034600380fa8153001c05440bd800e0b0a05cc007024501d600380748167001c32340b1800e0e62057c007054102b600382808157001c11e40a5800e055a051c0070439028600381ec812f001c0f14093800e0712048c0070385022e00381ba8113001c0d74087800e23c2041c007144d01fe00380b280fb001c055407b800e281203bc007144101c6003893c808b001c5144011802203945298419082e10140388e430746011456283ab03d622e4130806080e31064127401180ee1064529801100ca390a008c07701c2037c1218335047e416409f814500f6176403e82df002201c4128407d800e2a4403b85d9080a106452982dd00fa040c0b2843680fb080c1ae407b8486051409f8077082e106417082e700d701ac1d1407780ee001c00a85a30bb2294c066808d224e25f403d8311057e0cd410385a300920b7403e91df000e044452c8a3d222e28d203ed1df05a628c4160407b8486019203bd133059901c6037900480db0ac402a406980d2381c0158f1e80d335046a280691a7e3c7c0b586f680d30e846a18d4907be3c7c0f8840f02822d12018cdeb048600c40328a83000e0334260833307320394033816111ce04044fc4031848601a4032803080d3001c00a824304b200541218deb1c3500c654180250062183c0158e4680cf0054058806900ce019406387da80d3019c0d38f1e80cf001c033840f0806122400a82bf01ae2eea033c0070912019c935841b057e00ac00382bf0361019e0338007057e015a033c06507fa18e402883ab1155019600382be80c70e4c02840579fa23dfc1c38cb080ab2b3c0128d4908de0e8461d8e4d02662b4c2a1839d1c7101460038194808f10742894041800e096406a82a08077039463783af011a06344084037800e042407880f314660bb4082403385461654016c29f039900ae012802b005a15fc156803316221f846148c2b070248c46168c3507d200dc2728c19039e11146094033805a00ac153802509be00cc1c0830710be04bc487839d1be900ce01682a71c3a00cc0e581d317a20c1a019c02b005a22f401286cf0d6a1bd435b87390d721bec156857f09be29b44a292312112183438f820b0eb2389c76284af0a0647944388590805b0094019802d159e213c1ce83a11c7205ec726402d94a644cc01290ef0d9e1aec015803b16e62dfc0d68a6d151a2de41ee8b7d073e01f4016403b804a43bc36786bb00563804380838714da2a3471e83dd1c920e7c03e8e36806700cc61d402b804a08dc015863f006744f43a9402b8afe00948728265046e1f841c0814c804b2e04012802b1c5244cc72980391a8e391420782a7210637ea015c3871c9d0096727816d1c8a351c7068cb50562116401d8e5280230044023827a800f009401580070066015c020805100c23d3c7ac8c2280a30144020c033004a0104003854115de08bc0f080530d022c941dc848b02e2082481c86ae80a3001c012802b1e9e018402a80411e3e014402688aa80ab00cc0038f9b045d00ce012802b000e0b8c2da805300c60154012854f21de37bc14880a700650156003802505c608bc340805300563d5c02080650382015459291210411019607f804280c7) (ReplayFast.packedGroup 6 0x457a007c00309b200945f4839d001e32aa022c0030162001473e8043800a37da01fc02f006207ac11f803d16d206dc12a81a305c100f60178031007a0a9400d802f0062013c0f58385207e33ba01ec01b009e00ee0f58005070a40fc7364031800a119a017c1eb005e00ac0188a79005609dc0164031800a2a4a017c02b03961acc0018f5111421ad437a8005008a44a43ed846f0aaa0a9c5f584ad0b1214aa016c005013500a6002810e8037001406c8b388033001401482ab053e2cb200bc00517b63c741c38e7b2095004e00282ad00590016002800d00760b7a002c013000a000c121801709ce1b2400c8413099a01440aa83b7015d005e00180050026090c05881cb006201e400b80390056420c20a802e802f2a0c2aa8c94802700140f881eb0036005c15e82c70ae2139c0048081009a45bc2d385df14fe004c2a287b0803700140f881eb058e00e4060802b088a420c01e8f0d018d005e0f881eb058e072c0018f5100361ac438a80170442009c1748065007d005e02181f103d626b41638017047e3eec0ff825322ce0a5425b80c51ebe0fcc1a08143083e2c6c05c8005039607941588053873a033a021c00303e2072c7a8801b0d621c540f582c7006e088401382e9007e00745808f5e807f00940368c9d15822fa201bc2c7057a005c11f8255150900260b38009013100be76d839d01cd009e17c83c2802b0a548a08296800b00140138015002200bc0e581d3025a3f04155849b192d00be01a8027002a0044017800516d22a848318065008500560028015025a0ab45694015806a00bc0028b6903d606d400a802b214a04a40188581011a384a017c02f004e001402980c100222acc01f803680a700bc0308005008725141558b90807f3c1401a403796ba00d200cd0b90032421a017c027000a07ac633803f028d00562be87a3005e00a2002c037000a005485282f901a100de0028015006e311401ec5a9097e42940e4811d008500de002802b03e201847034015800a00ac00a8037058e1dfc01a4037801a0056002802b007a00540a580531fc206cc0f382c9006e17dc898809d0db20972029c005007a2ab40a58015025e072c001802b03e2004454381a90d6e1ce401b80e3014644c44ad8e2509ca0d5405d8dd7023e30b201bc0110056030401b8efd016900f600281f10462019c18d4005800a0164031803d00a60c3201ec063007a036a01dc2c70075018e0028059007a07ac15e80c703d645bc00982c7135a15c42ef8a7f072e1ec40a48bc280b300f429340538fea00ea01ec005004e1784063402783e200368778034800b001401380570456126482582b109361c0400683871e01009e001800500a6015c0dc802718ce0af416386cd1509009e0dc8059070e018c272803d0562009a031c3db07aa20b202cd01d00b2139401381d105622ca202cc3db07aa2cda002c005246e2f241588ce8800b014c7e88005037201540f582bd058e455c542405580be0292029c49d0a3a0ac431883871d81014612184cd026202cc09a404f826e0024631404585622e0a020c041055637b2020c2d107e100ee0e98035807600d40248053015900d601d80350da23e7a01ac075006a19b411a805901b900ee01a80750082061c173803b0e5203ba020c075033a01240208c491135010602780ee807700d400a80750076034c1768172806b02dc03a80350bda061a01ac8d3016e01d4027815d0279001e0208045006a001c028872902310116020804480a3001c511404591de001e0348006808300d4037819300aa010425287370de20c9c8638feb016d010602a806f0006011400a804108d2018c4da8f7500a1018e037805508e20c542348465008a0054020833500d6018c0a8406b80aa0c9c0378469008a005402080350cda10fc26488ed1eea23a202ac04500de005405586d0808b01bc02a807100d601dc022846908d624fa022c06f00aa01c4035807700f600d403e893f127211c418a909708520114136893680fb01bc02a807100d601dc03d8035242e11cc50f8315212e10a4022826d143101ee0908475029d01de037805500e201ac01a8193094a1cdc37880770242431c05b407780e201bc01a805500d626fc7f5407180de00d4001813b0982013c90b89bc80d700240424055806a01bc336806b008200643388009009e0c440a7811300aa0c5409c815108d64082031d10702aa100c031406f806a046403788ef0506095a037ca25009e0462022c0351266485c506403580fa00d4022804f006a01140348076806b00d403b404180d60c4c02080ab10790106020866f00de10fc043406f80d60c6409e406b80f601ac50381891406064405e863c80d701bc0358a0880df013c0c4406b80f606245018327027901a6035808911e619bc092806880d70054034806b1de222fa035c66f23fe0bb439b80150de22fe4038400780d2001c176804480d3032c03e866500d2053c6248bf880d3001c00a8120800f001c020d261016d001e00382ed0105001e00380410236021a020c007032218f2003c007006b182c01a91de800f476439787670a06182c00385d0807b324464d81cf167900ee293802b0a3900de7dd91588037006c0d44035864e0112015c0350056037c0204035806a07c401a802b019a00ec16e81eb040e06ac01e80970122022c0508441006e)) (q (ReplayFast.packedGroup 5 0x740008003011e000400c802b004a0b742f08a830fb6088401382e90026015c1d080111ea200f43654001800a00040078016800b000402a8005000200b406b828700be01fc02d801a8003090c003800900560002003c1eb001200ac0058035018633c4003400983e20014010800903d600040259091001a119c0278cf10081003611f82c71f7600ec14b80150aea007a004c021048607c400681eb001200c2010c035048607c40f5802f158a0e8c53c8030801b0034002803f247e0072006c7db150600640f58037003900160028049001e006a002c033000207c4019800d0086001400582dd03d600e48648029004500360198001008600cc0f882dd03d600e4864909109f6003401080730346119a021c035006707c416e912f006300ac12181eb006e1f6c9298d27225200c45798ac502be00ca01dc29500860032003c03b000d00060008272808709141654041a32a001a01fc001036100f60008b40807309146a8403580023072019c001191500c60008720805f00040f9402d80023512014c1fd000d008612a8006803b00046a0401b80022d1200cc0011a69005e0008b5280270004692401180022ff2006c1fb000d0016534913f223e00e40618e8d096608cc1be4001800200340098005002e004400c81d903b6470200cc017002200140158bba802f004c00b81d903b600a200bc00500420c1c0ee872a8027000401a400f80ba00d2000c1f1001e00040028cc500f200440094001803a00640088a870056000c0e58005002e006c1778001000a2e3c053868f073e116a000c0190022006c0028001171d006e00c81cb003a00ac0088017011a001400d8bc102561c041ed91250a91006e0e58003003a0064015801100022a6c0028c42800300640e5801d0056004400b808d150e000c0028f1d134a39e427280a719fa0f6c3278000803300740078021000a07ac014801b00320a3c0168ac513a500860028cf6803b003c00e802b002200147a1401d801e00146938cf703d6002468b401b800a372a00cc005188100262f084f9008e002200bc0051775003e002800f002e006c0028041070e006200dc02b0022396a00bc00f000a090c00b80110066004c0598e61054e3bb200bc00f0486001404f8aa7014602cc00e81310042457a007c02f001e006c00880168037003c017801b000a0322007c00f00620a9c008802f0396202c0294031805e010c032802f001e004401e803903d600ec018403d800a2f6a01dc23f04a61e9440b818d0d4d00c6017800f018600ea007c03f0442072c017803109ce07ac0018f5111421ac435a87430dea00f40db80bf008a0a9400780e114fe) (ReplayFast.packedGroup 0 0x500060004003801a8003000413a400780020822002c00100ca))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26059 : (runProg 6 (evenMask 217) (s26059,get4 s26059 0) p26059).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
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
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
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
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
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
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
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
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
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
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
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
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2513 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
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
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3981 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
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
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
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
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h28 h32 h36 h44 h68 h70 h76 h82 h88 h90 h96 h100 h102 h104 h112 h116 h118
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s26059 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4354 u112 112),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1057,Z5440,Z1057,Z1057⟩,⟨Z2170,(R (R (R Z6905 u28 28) u70 70) u82 82),Z2170,Z2170⟩,⟨(R u127 Z3163 127),(R (R Z7502 u28 28) u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z300,Z4806,Z300,Z300⟩,⟨Z1201,(R Z6102 u82 82),Z1201,Z1201⟩,⟨Z2381,(R Z7040 u82 82),Z2381,Z2381⟩,⟨Z3322,Z7629,Z3322,Z3322⟩⟩,⟨⟨(R u79 Z557 79),(R Z5041 u76 76),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1482,(R Z6690 u116 116),Z1482,Z1482⟩,⟨(R u36 Z2655 36),(R (R Z7164 u44 44) u116 116),(R u36 Z2655 36),(R u36 Z2655 36)⟩,⟨Z3661,(R (R Z7760 u44 44) u116 116),Z3661,Z3661⟩⟩,⟨⟨Z758,Z5221,Z758,Z758⟩,⟨(R u36 Z1821 36),(R (R (R Z6804 u68 68) u88 88) u118 118),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2966,(R Z7248 u82 82),Z2966,Z2966⟩,Z3981⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4684,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1084,(R Z5503 u112 112),Z1084,Z1084⟩,⟨Z2186,(R (R Z6941 u44 44) u70 70),Z2186,Z2186⟩,⟨Z3216,(R Z7525 u88 88),Z3216,Z3216⟩⟩,⟨⟨(R u79 Z346 79),Z4887,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u26 Z1294 26),Z6242,(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨(R (R Z2475 u40 40) u44 44),(R Z7082 u88 88),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨Z3436,(R Z7656 u28 28),Z3436,Z3436⟩⟩,⟨⟨(R u79 Z647 79),Z5075,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1510,(R (R (R Z6728 u68 68) u70 70) u116 116),Z1510,Z1510⟩,⟨Z2764,(R (R Z7186 u82 82) u118 118),Z2764,Z2764⟩,⟨Z3733,(R Z7795 u116 116),Z3733,Z3733⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5307 u112 112),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u104 (R u102 Z1961 102) 104),(R (R (R Z6827 u28 28) u68 68) u118 118),(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R Z3013 u90 90),(R (R Z7283 u44 44) u82 82),(R Z3013 u90 90),(R Z3013 u90 90)⟩,(R Z4100 u76 76)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4751,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R (R Z1126 u70 70) u88 88) u118 118),Z5820,(R (R (R Z1126 u70 70) u88 88) u118 118),(R (R (R Z1126 u70 70) u88 88) u118 118)⟩,⟨Z2271,(R (R Z6968 u70 70) u116 116),Z2271,Z2271⟩,⟨(R u127 Z3248 127),(R (R Z7557 u44 44) u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4913 u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1362 u28 28) u31 31),(R Z6366 u88 88),(R (R Z1362 u28 28) u31 31),(R (R Z1362 u28 28) u31 31)⟩,⟨(R u113 Z2532 113),(R Z7102 u44 44),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3501,(R (R Z7686 u28 28) u116 116),Z3501,Z3501⟩⟩,⟨⟨Z704,Z5131,Z704,Z704⟩,⟨(R (R Z1549 u90 90) u96 96),(R (R Z6748 u68 68) u82 82),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u127 Z2841 127),(R (R (R Z7210 u44 44) u82 82) u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3793,(R (R (R Z7846 u44 44) u116 116) u118 118),Z3793,Z3793⟩⟩,⟨⟨Z964,Z5345,Z964,Z964⟩,⟨(R (R u104 (R Z2081 u100 100) 104) u112 112),(R Z6847 u68 68),(R (R u104 (R Z2081 u100 100) 104) u112 112),(R (R u104 (R Z2081 u100 100) 104) u112 112)⟩,⟨(R u127 Z3056 127),(R Z7319 u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩,Z4186⟩⟩,⟨⟨⟨(R u1 Z199 1),(R Z4780 u112 112),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R Z1180 u88 88),(R Z5990 u68 68),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2345,(R (R Z6998 u70 70) u116 116),Z2345,Z2345⟩,⟨(R u63 Z3267 63),(R Z7586 u118 118),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z503,(R (R Z4948 u76 76) u112 112),Z503,Z503⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),Z6494,(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨(R u49 Z2549 49),(R Z7125 u116 116),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3591,(R Z7726 u44 44),Z3591,Z3591⟩⟩,⟨⟨(R u15 Z735 15),Z5195,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6776 u68 68) u116 116),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2885 u40 40),(R (R Z7228 u28 28) u82 82),(R Z2885 u40 40),(R Z2885 u40 40)⟩,Z3847⟩,⟨⟨(R Z991 u28 28),(R Z5399 u112 112),(R Z991 u28 28),(R Z991 u28 28)⟩,⟨Z2143,(R (R (R Z6881 u68 68) u116 116) u118 118),Z2143,Z2143⟩,⟨Z3113,(R Z7439 u44 44),Z3113,Z3113⟩,Z4262⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4368,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1071,Z5453,Z1071,Z1071⟩,⟨Z2174,(R (R (R Z6912 u44 44) u70 70) u82 82),Z2174,Z2174⟩,⟨Z3175,(R (R Z7508 u28 28) u88 88),Z3175,Z3175⟩⟩,⟨⟨(R u15 Z309 15),Z4810,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u26 Z1236 26),(R Z6150 u44 44),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R u102 Z2391 102),(R Z7044 u82 82),(R u102 Z2391 102),(R u102 Z2391 102)⟩,⟨Z3326,(R Z7633 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R (R Z588 u28 28) u44 44),(R (R Z5051 u76 76) u112 112),(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,⟨Z1495,(R Z6710 u118 118),Z1495,Z1495⟩,⟨Z2669,(R Z7168 u118 118),Z2669,Z2669⟩,⟨Z3670,(R (R Z7766 u116 116) u118 118),Z3670,Z3670⟩⟩,⟨⟨(R u15 Z763 15),(R Z5254 u112 112),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R (R (R u36 Z1844 36) u40 40) u44 44),(R Z6809 u68 68),(R (R (R u36 Z1844 36) u40 40) u44 44),(R (R (R u36 Z1844 36) u40 40) u44 44)⟩,⟨(R u26 Z2978 26),(R Z7256 u82 82),(R u26 Z2978 26),(R u26 Z2978 26)⟩,Z3992⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4720 u112 112),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1088,Z5507,Z1088,Z1088⟩,⟨(R Z2214 u44 44),(R (R (R Z6947 u28 28) u70 70) u88 88),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R Z3225 u118 118),(R (R Z7529 u88 88) u118 118),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨Z374,(R Z4894 u112 112),Z374,Z374⟩,⟨(R u26 Z1298 26),(R Z6282 u116 116),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨(R u49 Z2510 49),(R Z7086 u88 88),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3456,(R (R Z7665 u28 28) u118 118),Z3456,Z3456⟩⟩,⟨⟨(R u79 Z658 79),Z5083,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u32 Z1514 32),(R Z6732 u68 68),(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨(R Z2776 u38 38),(R Z7191 u82 82),(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3756,(R (R Z7815 u116 116) u118 118),Z3756,Z3756⟩⟩,⟨⟨Z887,Z5311,Z887,Z887⟩,⟨(R Z2002 u40 40),(R Z6831 u68 68),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R Z3017 u90 90),(R (R Z7287 u82 82) u116 116),(R Z3017 u90 90),(R Z3017 u90 90)⟩,(R Z4116 u76 76)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4763,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1141,Z5844,Z1141,Z1141⟩,⟨(R (R (R Z2293 u76 76) u100 100) u112 112),(R (R Z6972 u28 28) u70 70),(R (R (R Z2293 u76 76) u100 100) u112 112),(R (R (R Z2293 u76 76) u100 100) u112 112)⟩,⟨(R u127 Z3252 127),(R (R Z7561 u88 88) u116 116),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4918 u76 76),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1370,(R (R Z6390 u88 88) u116 116),Z1370,Z1370⟩,⟨(R u113 Z2536 113),Z7106,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3521,(R Z7694 u116 116),Z3521,Z3521⟩⟩,⟨⟨Z713,Z5172,Z713,Z713⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R (R Z6752 u28 28) u68 68) u82 82),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u127 Z2850 127),(R (R Z7214 u82 82) u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3810,(R Z7850 u116 116),Z3810,Z3810⟩⟩,⟨⟨Z969,Z5349,Z969,Z969⟩,⟨Z2112,(R Z6855 u68 68),Z2112,Z2112⟩,⟨(R u127 Z3063 127),(R Z7350 u116 116),(R u127 Z3063 127),(R u127 Z3063 127)⟩,Z4196⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4784,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1185,(R (R Z6018 u68 68) u116 116),Z1185,Z1185⟩,⟨Z2351,(R (R Z7006 u70 70) u116 116),Z2351,Z2351⟩,⟨(R u63 (R u32 Z3271 32) 63),(R Z7594 u116 116),(R u63 (R u32 Z3271 32) 63),(R u63 (R u32 Z3271 32) 63)⟩⟩,⟨⟨(R Z510 u90 90),(R Z4958 u76 76),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1447,Z6546,Z1447,Z1447⟩,⟨(R (R (R Z2593 u82 82) u116 116) u118 118),(R Z7132 u44 44),(R (R (R Z2593 u82 82) u116 116) u118 118),(R (R (R Z2593 u82 82) u116 116) u118 118)⟩,⟨Z3615,(R (R Z7730 u116 116) u118 118),Z3615,Z3615⟩⟩,⟨⟨(R u79 Z744 79),Z5202,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u102 Z1755 102),(R (R Z6790 u68 68) u116 116),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u49 Z2932 49),(R (R (R Z7235 u28 28) u82 82) u116 116),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3861⟩,⟨⟨(R (R (R Z1018 u82 82) u88 88) u116 116),(R Z5404 u112 112),(R (R (R Z1018 u82 82) u88 88) u116 116),(R (R (R Z1018 u82 82) u88 88) u116 116)⟩,⟨Z2153,(R (R Z6887 u70 70) u88 88),Z2153,Z2153⟩,⟨(R Z3121 u116 116),(R Z7459 u118 118),(R Z3121 u116 116),(R Z3121 u116 116)⟩,Z4282⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4504,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1076,Z5491,Z1076,Z1076⟩,⟨Z2178,(R (R Z6916 u70 70) u82 82),Z2178,Z2178⟩,⟨Z3196,(R Z7512 u88 88),Z3196,Z3196⟩⟩,⟨⟨(R u79 Z328 79),(R Z4834 u112 112),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1273,(R (R Z6178 u82 82) u88 88),Z1273,Z1273⟩,⟨(R Z2397 u112 112),(R (R Z7050 u82 82) u116 116),(R Z2397 u112 112),(R Z2397 u112 112)⟩,⟨Z3378,(R Z7642 u28 28),Z3378,Z3378⟩⟩,⟨⟨Z618,Z5058,Z618,Z618⟩,⟨Z1500,(R (R (R Z6717 u68 68) u70 70) u88 88),Z1500,Z1500⟩,⟨(R u49 Z2719 49),(R (R Z7174 u82 82) u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3686,(R Z7773 u116 116),Z3686,Z3686⟩⟩,⟨⟨(R u15 Z767 15),(R Z5294 u112 112),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1896 u38 38),(R Z6817 u68 68),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2986,(R Z7264 u82 82),Z2986,Z2986⟩,(R Z4052 u76 76)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4734 u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1092,(R Z5639 u112 112),Z1092,Z1092⟩,⟨Z2223,(R (R Z6951 u70 70) u88 88),Z2223,Z2223⟩,⟨(R Z3229 u118 118),(R (R Z7536 u88 88) u116 116),(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨(R Z378 u40 40),(R Z4899 u112 112),(R Z378 u40 40),(R Z378 u40 40)⟩,⟨(R u26 Z1308 26),Z6310,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R u49 Z2524 49),(R Z7091 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3488,(R (R Z7678 u28 28) u44 44),Z3488,Z3488⟩⟩,⟨⟨Z688,Z5087,Z688,Z688⟩,⟨(R u26 Z1518 26),(R Z6737 u68 68),(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨Z2806,(R (R Z7200 u82 82) u118 118),Z2806,Z2806⟩,⟨Z3761,(R (R Z7834 u44 44) u116 116),Z3761,Z3761⟩⟩,⟨⟨Z941,Z5320,Z941,Z941⟩,⟨(R u104 Z2009 104),(R (R Z6836 u68 68) u116 116),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u63 Z3024 63),(R (R Z7291 u82 82) u116 116),(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z4132⟩⟩,⟨⟨⟨(R u36 Z148 36),Z4768,(R u36 Z148 36),(R u36 Z148 36)⟩,⟨(R Z1155 u31 31),(R Z5857 u112 112),(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨Z2303,(R (R (R Z6979 u28 28) u70 70) u116 116),Z2303,Z2303⟩,⟨(R u127 Z3257 127),(R (R Z7565 u88 88) u116 116),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u26 Z462 26),(R Z4930 u76 76),(R u26 Z462 26),(R u26 Z462 26)⟩,⟨Z1381,Z6414,Z1381,Z1381⟩,⟨Z2541,(R Z7114 u28 28),Z2541,Z2541⟩,⟨Z3542,(R Z7702 u116 116),Z3542,Z3542⟩⟩,⟨⟨Z720,(R Z5179 u112 112),Z720,Z720⟩,⟨(R u32 (R Z1630 u31 31) 32),(R (R (R Z6759 u44 44) u68 68) u82 82),(R u32 (R Z1630 u31 31) 32),(R u32 (R Z1630 u31 31) 32)⟩,⟨Z2866,(R Z7218 u82 82),Z2866,Z2866⟩,Z3817⟩,⟨⟨Z974,Z5358,Z974,Z974⟩,⟨Z2125,(R Z6870 u68 68),Z2125,Z2125⟩,⟨(R (R Z3095 u28 28) u44 44),(R Z7396 u116 116),(R (R Z3095 u28 28) u44 44),(R (R Z3095 u28 28) u44 44)⟩,(R Z4240 u112 112)⟩⟩,⟨⟨⟨(R Z244 u70 70),Z4793,(R Z244 u70 70),(R Z244 u70 70)⟩,⟨(R u32 Z1191 32),(R Z6042 u70 70),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2360,(R (R (R Z7028 u44 44) u70 70) u116 116),Z2360,Z2360⟩,⟨(R u127 Z3291 127),Z7604,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4963 u76 76),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R Z1468 u31 31),Z6570,(R Z1468 u31 31),(R Z1468 u31 31)⟩,⟨(R u49 Z2610 49),(R Z7142 u116 116),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3619,(R Z7736 u44 44),Z3619,Z3619⟩⟩,⟨⟨(R u79 Z748 79),Z5206,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u36 Z1770 36),(R (R Z6795 u68 68) u88 88),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u113 Z2947 113),(R Z7239 u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3868⟩,⟨⟨(R (R (R (R Z1022 u68 68) u82 82) u88 88) u116 116),Z5409,(R (R (R (R Z1022 u68 68) u82 82) u88 88) u116 116),(R (R (R (R Z1022 u68 68) u82 82) u88 88) u116 116)⟩,⟨(R Z2159 u44 44),(R (R Z6896 u44 44) u70 70),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u63 Z3127 63),(R Z7490 u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩,Z4292⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4657 u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1080,Z5498,Z1080,Z1080⟩,⟨Z2182,(R (R Z6932 u70 70) u88 88),Z2182,Z2182⟩,⟨Z3209,(R (R Z7520 u88 88) u118 118),Z3209,Z3209⟩⟩,⟨⟨(R u79 Z340 79),Z4848,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1285 u90 90),(R (R Z6214 u44 44) u82 82),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z7057,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3412,(R Z7648 u28 28),Z3412,Z3412⟩⟩,⟨⟨(R u15 Z632 15),Z5070,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u32 Z1504 32),(R (R Z6721 u68 68) u70 70),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u113 Z2744 113),(R Z7180 u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3710,(R (R Z7789 u44 44) u118 118),Z3710,Z3710⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5301,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u102 Z1906 102),(R (R Z6821 u28 28) u68 68),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨Z3002,(R Z7271 u82 82),Z3002,Z3002⟩,(R Z4062 u76 76)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4747 u76 76) u112 112),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1096,Z5690,Z1096,Z1096⟩,⟨Z2237,(R (R (R Z6957 u70 70) u88 88) u118 118),Z2237,Z2237⟩,⟨(R u63 Z3237 63),(R Z7545 u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u1 Z415 1),Z4903,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R (R u26 Z1314 26) u28 28),(R Z6342 u118 118),(R (R u26 Z1314 26) u28 28),(R (R u26 Z1314 26) u28 28)⟩,⟨(R u113 Z2528 113),(R Z7095 u28 28),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3495,(R (R Z7682 u28 28) u116 116),Z3495,Z3495⟩⟩,⟨⟨Z692,Z5097,Z692,Z692⟩,⟨Z1536,(R (R Z6743 u44 44) u68 68),Z1536,Z1536⟩,⟨(R u63 Z2826 63),(R (R Z7205 u82 82) u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3765,(R Z7841 u116 116),Z3765,Z3765⟩⟩,⟨⟨Z951,Z5324,Z951,Z951⟩,⟨(R u104 (R u102 Z2059 102) 104),(R (R Z6843 u44 44) u68 68),(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨(R u127 Z3045 127),(R Z7311 u88 88),(R u127 Z3045 127),(R u127 Z3045 127)⟩,Z4163⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4776,(R u36 Z159 36),(R u36 Z159 36)⟩,⟨Z1174,(R Z5870 u112 112),Z1174,Z1174⟩,⟨Z2340,(R (R Z6989 u70 70) u116 116),Z2340,Z2340⟩,⟨(R u127 Z3263 127),Z7578,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u26 Z475 26),(R Z4936 u76 76),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1392,(R Z6442 u118 118),Z1392,Z1392⟩,⟨(R u49 Z2545 49),Z7118,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3575,(R Z7720 u116 116),Z3575,Z3575⟩⟩,⟨⟨(R u15 Z727 15),(R Z5188 u112 112),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6765 u68 68) u88 88),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2880 u40 40),(R (R Z7224 u82 82) u116 116),(R Z2880 u40 40),(R Z2880 u40 40)⟩,Z3829⟩,⟨⟨Z982,Z5362,Z982,Z982⟩,⟨Z2135,(R (R (R Z6876 u44 44) u68 68) u118 118),Z2135,Z2135⟩,⟨Z3101,(R (R Z7408 u88 88) u116 116),Z3101,Z3101⟩,Z4247⟩⟩,⟨⟨⟨(R Z270 u38 38),Z4797,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u32 Z1196 32),(R Z6070 u70 70),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R Z2370 u38 38),(R (R Z7032 u70 70) u118 118),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨Z3317,(R Z7623 u44 44),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4998 u76 76) u112 112),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1478,(R Z6622 u118 118),Z1478,Z1478⟩,⟨(R u113 Z2635 113),Z7151,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3637,(R Z7745 u116 116),Z3637,Z3637⟩⟩,⟨⟨(R u79 Z752 79),Z5215,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1813 u100 100),(R (R Z6800 u68 68) u88 88),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2956 113),(R Z7244 u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3880⟩,⟨⟨Z1048,(R Z5414 u112 112),Z1048,Z1048⟩,⟨Z2164,(R (R Z6901 u70 70) u82 82),Z2164,Z2164⟩,⟨(R u127 Z3152 127),(R (R Z7498 u88 88) u116 116),(R u127 Z3152 127),(R u127 Z3152 127)⟩,Z4302⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4355 u112 112),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1058,(R Z5450 u112 112),Z1058,Z1058⟩,⟨Z2171,(R (R Z6906 u70 70) u82 82),Z2171,Z2171⟩,⟨(R u127 Z3164 127),(R (R Z7503 u28 28) u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z302 15),Z4807,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R u32 Z1202 32),Z6106,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u102 Z2382 102),(R (R Z7041 u28 28) u82 82),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3323,(R (R Z7630 u116 116) u118 118),Z3323,Z3323⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z5043 u76 76) u112 112),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1490,(R Z6694 u118 118),Z1490,Z1490⟩,⟨(R u36 Z2664 36),(R (R Z7165 u44 44) u118 118),(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3665,(R (R Z7761 u44 44) u118 118),Z3665,Z3665⟩⟩,⟨⟨(R u15 Z759 15),(R Z5243 u112 112),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u36 Z1822 36),(R (R Z6805 u68 68) u88 88),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u26 Z2972 26),(R (R Z7252 u44 44) u82 82),(R u26 Z2972 26),(R u26 Z2972 26)⟩,Z3984⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4704,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1085,(R Z5504 u112 112),Z1085,Z1085⟩,⟨Z2187,(R (R Z6943 u70 70) u116 116),Z2187,Z2187⟩,⟨Z3219,(R (R Z7526 u44 44) u88 88),Z3219,Z3219⟩⟩,⟨⟨Z349,Z4888,Z349,Z349⟩,⟨(R u26 Z1295 26),(R Z6246 u28 28),(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨(R Z2477 u44 44),(R (R Z7083 u28 28) u88 88),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3437,(R (R Z7657 u28 28) u116 116),Z3437,Z3437⟩⟩,⟨⟨(R u79 Z648 79),Z5076,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u32 (R u26 Z1511 26) 32),(R (R (R Z6729 u68 68) u70 70) u118 118),(R u32 (R u26 Z1511 26) 32),(R u32 (R u26 Z1511 26) 32)⟩,⟨Z2768,(R Z7187 u82 82),Z2768,Z2768⟩,⟨Z3742,(R (R Z7809 u44 44) u116 116),Z3742,Z3742⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5308 u112 112),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R (R u102 (R Z1975 u70 70) 102) u118 118),(R (R Z6828 u28 28) u68 68),(R (R u102 (R Z1975 u70 70) 102) u118 118),(R (R u102 (R Z1975 u70 70) 102) u118 118)⟩,⟨(R Z3014 u90 90),(R (R (R Z7284 u44 44) u82 82) u116 116),(R Z3014 u90 90),(R Z3014 u90 90)⟩,(R Z4104 u76 76)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4752,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R (R (R Z1128 u70 70) u82 82) u88 88) u118 118),Z5822,(R (R (R (R Z1128 u70 70) u82 82) u88 88) u118 118),(R (R (R (R Z1128 u70 70) u82 82) u88 88) u118 118)⟩,⟨(R (R (R Z2290 u76 76) u100 100) u112 112),(R (R Z6969 u70 70) u118 118),(R (R (R Z2290 u76 76) u100 100) u112 112),(R (R (R Z2290 u76 76) u100 100) u112 112)⟩,⟨(R u127 Z3249 127),(R (R (R Z7558 u44 44) u88 88) u116 116),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4914 u76 76),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R Z1364 u28 28) u31 31),(R Z6370 u88 88),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨(R u113 Z2533 113),Z7103,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3505,(R (R Z7687 u28 28) u118 118),Z3505,Z3505⟩⟩,⟨⟨Z707,(R Z5134 u112 112),Z707,Z707⟩,⟨(R (R Z1552 u90 90) u96 96),(R (R Z6749 u68 68) u82 82),(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,⟨(R u127 Z2846 127),(R (R Z7211 u82 82) u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3794,(R (R Z7847 u44 44) u116 116),Z3794,Z3794⟩⟩,⟨⟨Z965,Z5346,Z965,Z965⟩,⟨Z2083,(R (R Z6851 u44 44) u68 68),Z2083,Z2083⟩,⟨(R u127 Z3057 127),Z7321,(R u127 Z3057 127),(R u127 Z3057 127)⟩,Z4188⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4781,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1181,(R Z5994 u68 68),Z1181,Z1181⟩,⟨Z2347,(R (R Z6999 u70 70) u118 118),Z2347,Z2347⟩,⟨(R u63 (R u32 Z3268 32) 63),Z7587,(R u63 (R u32 Z3268 32) 63),(R u63 (R u32 Z3268 32) 63)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z4949 u76 76),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨(R (R Z1444 u76 76) u90 90),(R Z6514 u44 44),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u49 Z2550 49),(R Z7126 u118 118),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3593,(R Z7727 u116 116),Z3593,Z3593⟩⟩,⟨⟨(R (R u15 Z741 15) u31 31),Z5196,(R (R u15 Z741 15) u31 31),(R (R u15 Z741 15) u31 31)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6777 u68 68) u118 118),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R (R Z2907 u88 88) u116 116) u118 118),(R (R Z7229 u28 28) u82 82),(R (R (R Z2907 u88 88) u116 116) u118 118),(R (R (R Z2907 u88 88) u116 116) u118 118)⟩,Z3854⟩,⟨⟨(R Z995 u28 28),Z5400,(R Z995 u28 28),(R Z995 u28 28)⟩,⟨Z2144,(R (R Z6882 u68 68) u116 116),Z2144,Z2144⟩,⟨Z3116,(R Z7441 u116 116),Z3116,Z3116⟩,Z4264⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4456 u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1072,(R Z5484 u112 112),Z1072,Z1072⟩,⟨Z2175,(R (R Z6913 u70 70) u82 82),Z2175,Z2175⟩,⟨Z3177,(R (R (R Z7509 u28 28) u88 88) u116 116),Z3177,Z3177⟩⟩,⟨⟨(R u15 Z315 15),Z4811,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u26 Z1241 26),(R Z6158 u116 116),(R u26 Z1241 26),(R u26 Z1241 26)⟩,⟨(R u102 Z2392 102),(R Z7045 u82 82),(R u102 Z2392 102),(R u102 Z2392 102)⟩,⟨Z3327,(R Z7639 u28 28),Z3327,Z3327⟩⟩,⟨⟨(R (R Z589 u28 28) u44 44),(R (R Z5052 u76 76) u112 112),(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,⟨Z1496,(R (R Z6713 u68 68) u70 70),Z1496,Z1496⟩,⟨Z2700,(R (R Z7170 u116 116) u118 118),Z2700,Z2700⟩,⟨Z3680,(R Z7767 u116 116),Z3680,Z3680⟩⟩,⟨⟨(R u32 (R u15 Z764 15) 32),Z5255,(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨Z1871,(R (R Z6813 u44 44) u68 68),Z1871,Z1871⟩,⟨(R u26 Z2981 26),(R (R Z7260 u44 44) u82 82),(R u26 Z2981 26),(R u26 Z2981 26)⟩,Z4002⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4728,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1089,Z5508,Z1089,Z1089⟩,⟨Z2217,(R (R Z6948 u70 70) u88 88),Z2217,Z2217⟩,⟨Z3226,(R Z7530 u88 88),Z3226,Z3226⟩⟩,⟨⟨(R Z375 u40 40),Z4895,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R u26 Z1305 26),(R Z6286 u118 118),(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨(R u49 Z2513 49),(R Z7087 u88 88),(R u49 Z2513 49),(R u49 Z2513 49)⟩,⟨Z3458,(R Z7666 u28 28),Z3458,Z3458⟩⟩,⟨⟨(R u79 Z659 79),(R Z5084 u112 112),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u32 Z1515 32),(R (R Z6734 u68 68) u88 88),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R Z2777 u38 38),(R Z7193 u82 82),(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3758,(R Z7816 u116 116),Z3758,Z3758⟩⟩,⟨⟨Z917,Z5312,Z917,Z917⟩,⟨(R u104 Z2004 104),(R Z6833 u68 68),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨Z3018,(R (R Z7288 u82 82) u118 118),Z3018,Z3018⟩,(R Z4120 u76 76)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4764 u112 112),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1142,(R Z5847 u112 112),Z1142,Z1142⟩,⟨(R (R (R Z2294 u76 76) u100 100) u112 112),(R (R Z6973 u28 28) u70 70),(R (R (R Z2294 u76 76) u100 100) u112 112),(R (R (R Z2294 u76 76) u100 100) u112 112)⟩,⟨(R u127 Z3253 127),(R (R Z7562 u88 88) u118 118),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z455,(R Z4920 u76 76),Z455,Z455⟩,⟨Z1371,(R (R Z6394 u88 88) u118 118),Z1371,Z1371⟩,⟨(R u113 Z2537 113),(R Z7107 u28 28),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3524,Z7696,Z3524,Z3524⟩⟩,⟨⟨Z716,(R Z5174 u112 112),Z716,Z716⟩,⟨(R u32 (R (R Z1627 u28 28) u31 31) 32),(R (R Z6753 u68 68) u82 82),(R u32 (R (R Z1627 u28 28) u31 31) 32),(R u32 (R (R Z1627 u28 28) u31 31) 32)⟩,⟨(R u127 Z2852 127),(R (R Z7215 u28 28) u82 82),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3813,(R (R Z7852 u116 116) u118 118),Z3813,Z3813⟩⟩,⟨⟨Z970,Z5350,Z970,Z970⟩,⟨Z2113,(R (R Z6858 u44 44) u68 68),Z2113,Z2113⟩,⟨Z3071,(R Z7351 u118 118),Z3071,Z3071⟩,Z4204⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4786,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u32 Z1187 32),(R (R Z6022 u68 68) u118 118),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2352,(R (R Z7007 u70 70) u118 118),Z2352,Z2352⟩,⟨(R u63 Z3272 63),Z7596,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R Z4959 u76 76),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1452,(R Z6558 u116 116),Z1452,Z1452⟩,⟨Z2594,(R Z7134 u116 116),Z2594,Z2594⟩,⟨Z3616,(R Z7731 u116 116),Z3616,Z3616⟩⟩,⟨⟨(R u79 Z745 79),Z5203,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u102 Z1757 102),(R (R Z6791 u68 68) u118 118),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u113 Z2940 113),(R (R (R Z7236 u28 28) u82 82) u118 118),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3863⟩,⟨⟨(R (R (R (R Z1019 u68 68) u82 82) u88 88) u116 116),Z5405,(R (R (R (R Z1019 u68 68) u82 82) u88 88) u116 116),(R (R (R (R Z1019 u68 68) u82 82) u88 88) u116 116)⟩,⟨Z2154,(R Z6888 u70 70),Z2154,Z2154⟩,⟨(R Z3122 u116 116),(R (R Z7481 u44 44) u118 118),(R Z3122 u116 116),(R Z3122 u116 116)⟩,Z4284⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4512,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1077,Z5493,Z1077,Z1077⟩,⟨Z2179,(R (R Z6918 u70 70) u88 88),Z2179,Z2179⟩,⟨Z3197,(R (R Z7517 u44 44) u88 88),Z3197,Z3197⟩⟩,⟨⟨(R u79 Z331 79),Z4835,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1274,(R Z6194 u82 82),Z1274,Z1274⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z7051 u82 82) u118 118),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3380,(R Z7643 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R u15 Z621 15),Z5061,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u32 (R u26 Z1501 26) 32),(R (R Z6718 u68 68) u70 70),(R u32 (R u26 Z1501 26) 32),(R u32 (R u26 Z1501 26) 32)⟩,⟨(R u113 Z2738 113),(R (R Z7176 u28 28) u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3701,(R Z7782 u44 44),Z3701,Z3701⟩⟩,⟨⟨(R u32 (R u15 Z768 15) 32),Z5295,(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨(R u102 Z1899 102),(R (R Z6818 u28 28) u68 68),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2992,(R (R Z7267 u44 44) u82 82),Z2992,Z2992⟩,(R Z4056 u76 76)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4735 u76 76),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1093,Z5640,Z1093,Z1093⟩,⟨Z2224,(R (R (R Z6954 u44 44) u70 70) u88 88),Z2224,Z2224⟩,⟨(R u63 Z3232 63),(R (R Z7537 u88 88) u118 118),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R Z379 u40 40),(R Z4900 u112 112),(R Z379 u40 40),(R Z379 u40 40)⟩,⟨(R (R u26 Z1309 26) u28 28),Z6314,(R (R u26 Z1309 26) u28 28),(R (R u26 Z1309 26) u28 28)⟩,⟨(R u113 Z2525 113),(R (R Z7092 u88 88) u116 116),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3489,(R (R (R Z7679 u28 28) u44 44) u116 116),Z3489,Z3489⟩⟩,⟨⟨Z689,Z5094,Z689,Z689⟩,⟨(R u26 Z1519 26),(R Z6738 u68 68),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u63 Z2808 63),(R (R Z7202 u82 82) u88 88),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3762,(R Z7836 u44 44),Z3762,Z3762⟩⟩,⟨⟨Z948,Z5321,Z948,Z948⟩,⟨(R u104 Z2010 104),(R (R Z6837 u68 68) u118 118),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u63 Z3025 63),(R (R Z7292 u82 82) u118 118),(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z4142⟩⟩,⟨⟨⟨Z152,Z4769,Z152,Z152⟩,⟨Z1167,(R Z5863 u112 112),Z1167,Z1167⟩,⟨Z2304,(R (R (R Z6980 u28 28) u70 70) u118 118),Z2304,Z2304⟩,⟨(R u127 Z3259 127),(R (R Z7566 u88 88) u118 118),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u26 Z471 26),(R (R Z4933 u76 76) u112 112),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨Z1382,Z6418,Z1382,Z1382⟩,⟨(R u49 Z2542 49),(R (R Z7115 u28 28) u116 116),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3545,(R Z7703 u118 118),Z3545,Z3545⟩⟩,⟨⟨(R Z721 u70 70),(R Z5183 u112 112),(R Z721 u70 70),(R Z721 u70 70)⟩,⟨(R u32 (R (R Z1631 u28 28) u31 31) 32),(R (R (R Z6761 u68 68) u82 82) u116 116),(R u32 (R (R Z1631 u28 28) u31 31) 32),(R u32 (R (R Z1631 u28 28) u31 31) 32)⟩,⟨Z2870,(R Z7219 u82 82),Z2870,Z2870⟩,Z3823⟩,⟨⟨Z976,(R Z5359 u112 112),Z976,Z976⟩,⟨Z2130,(R Z6873 u68 68),Z2130,Z2130⟩,⟨(R (R Z3096 u28 28) u44 44),(R (R Z7399 u28 28) u88 88),(R (R Z3096 u28 28) u44 44),(R (R Z3096 u28 28) u44 44)⟩,Z4244⟩⟩,⟨⟨⟨Z259,Z4794,Z259,Z259⟩,⟨Z1192,(R (R Z6046 u70 70) u88 88),Z1192,Z1192⟩,⟨Z2361,(R (R (R Z7029 u44 44) u70 70) u118 118),Z2361,Z2361⟩,⟨(R u127 Z3292 127),(R Z7609 u116 116),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4964 u76 76),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R Z1469 u31 31),(R Z6590 u116 116),(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨(R u113 Z2632 113),Z7144,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3620,Z7737,Z3620,Z3620⟩⟩,⟨⟨(R u79 Z749 79),Z5207,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u36 Z1771 36),(R (R Z6796 u68 68) u88 88),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u113 Z2952 113),(R Z7240 u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3874⟩,⟨⟨Z1023,Z5411,Z1023,Z1023⟩,⟨(R Z2160 u44 44),(R (R Z6898 u70 70) u116 116),(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R u63 Z3128 63),(R Z7491 u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩,Z4294⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4659 u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1081,(R Z5499 u112 112),Z1081,Z1081⟩,⟨Z2183,(R (R Z6934 u28 28) u70 70),Z2183,Z2183⟩,⟨Z3210,(R Z7521 u88 88),Z3210,Z3210⟩⟩,⟨⟨(R u79 Z341 79),(R Z4879 u112 112),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1286 u90 90),(R (R Z6222 u82 82) u116 116),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7065 u116 116),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3417,(R (R Z7649 u28 28) u116 116),Z3417,Z3417⟩⟩,⟨⟨(R u15 Z634 15),Z5071,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u26 Z1505 26),(R (R Z6722 u68 68) u70 70),(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨(R u113 Z2745 113),(R (R Z7183 u44 44) u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3716,(R Z7790 u44 44),Z3716,Z3716⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5303 u112 112),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1923,(R (R (R Z6824 u28 28) u44 44) u68 68),Z1923,Z1923⟩,⟨Z3003,(R (R Z7278 u44 44) u82 82),Z3003,Z3003⟩,(R Z4072 u76 76)⟩⟩,⟨⟨⟨(R (R (R Z87 u68 68) u70 70) u82 82),(R Z4748 u76 76),(R (R (R Z87 u68 68) u70 70) u82 82),(R (R (R Z87 u68 68) u70 70) u82 82)⟩,⟨(R (R (R Z1123 u70 70) u82 82) u88 88),Z5692,(R (R (R Z1123 u70 70) u82 82) u88 88),(R (R (R Z1123 u70 70) u82 82) u88 88)⟩,⟨Z2238,(R (R Z6958 u70 70) u88 88),Z2238,Z2238⟩,⟨(R u63 Z3238 63),(R Z7553 u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4904 u76 76),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1341,(R Z6350 u88 88),Z1341,Z1341⟩,⟨(R u113 Z2529 113),Z7096,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3496,(R (R Z7683 u28 28) u118 118),Z3496,Z3496⟩⟩,⟨⟨Z694,(R Z5098 u112 112),Z694,Z694⟩,⟨Z1546,(R Z6744 u68 68),Z1546,Z1546⟩,⟨(R u127 Z2834 127),(R (R Z7206 u82 82) u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3769,(R (R Z7843 u44 44) u116 116),Z3769,Z3769⟩⟩,⟨⟨Z952,Z5325,Z952,Z952⟩,⟨(R u104 (R u102 Z2060 102) 104),(R Z6844 u68 68),(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨(R u127 Z3049 127),(R Z7316 u88 88),(R u127 Z3049 127),(R u127 Z3049 127)⟩,(R Z4176 u112 112)⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4777,(R u36 Z160 36),(R u36 Z160 36)⟩,⟨(R Z1176 u88 88),(R Z5958 u68 68),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2342,(R (R Z6990 u70 70) u118 118),Z2342,Z2342⟩,⟨Z3264,(R Z7583 u44 44),Z3264,Z3264⟩⟩,⟨⟨(R u26 Z478 26),(R Z4937 u76 76),(R u26 Z478 26),(R u26 Z478 26)⟩,⟨Z1393,(R (R Z6474 u28 28) u44 44),Z1393,Z1393⟩,⟨(R u49 Z2546 49),Z7120,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3578,(R Z7723 u44 44),Z3578,Z3578⟩⟩,⟨⟨(R u15 Z728 15),Z5190,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6767 u28 28) u68 68),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2882 u40 40),(R (R Z7225 u82 82) u118 118),(R Z2882 u40 40),(R Z2882 u40 40)⟩,Z3830⟩,⟨⟨Z983,(R Z5393 u112 112),Z983,Z983⟩,⟨Z2136,(R (R Z6877 u44 44) u68 68),Z2136,Z2136⟩,⟨Z3107,(R (R Z7409 u88 88) u118 118),Z3107,Z3107⟩,Z4250⟩⟩,⟨⟨⟨(R Z271 u38 38),Z4798,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R u32 Z1197 32),(R (R Z6082 u44 44) u70 70),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R Z2373 u38 38),(R (R (R Z7034 u70 70) u116 116) u118 118),(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨Z3319,(R (R Z7624 u44 44) u116 116),Z3319,Z3319⟩⟩,⟨⟨(R u79 Z551 79),(R Z5029 u76 76),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1479,(R Z6662 u116 116),Z1479,Z1479⟩,⟨(R u113 Z2636 113),(R Z7158 u44 44),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3639,(R Z7754 u44 44),Z3639,Z3639⟩⟩,⟨⟨(R u79 Z754 79),(R Z5218 u112 112),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1814 u100 100),(R (R (R Z6801 u44 44) u68 68) u88 88),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2958 113),(R (R Z7245 u82 82) u116 116),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3881⟩,⟨⟨Z1051,Z5415,Z1051,Z1051⟩,⟨Z2165,(R (R Z6902 u70 70) u82 82),Z2165,Z2165⟩,⟨(R u127 Z3153 127),(R (R Z7499 u88 88) u118 118),(R u127 Z3153 127),(R u127 Z3153 127)⟩,Z4304⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4356 u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1063,Z5451,Z1063,Z1063⟩,⟨Z2172,(R (R Z6907 u70 70) u82 82),Z2172,Z2172⟩,⟨(R u127 Z3165 127),(R (R Z7504 u28 28) u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z305 15),Z4808,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1205,(R Z6114 u88 88),Z1205,Z1205⟩,⟨(R u102 Z2383 102),(R Z7042 u82 82),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3324,(R Z7631 u116 116),Z3324,Z3324⟩⟩,⟨⟨(R Z586 u28 28),(R (R Z5047 u76 76) u112 112),(R Z586 u28 28),(R Z586 u28 28)⟩,⟨Z1491,(R (R Z6702 u116 116) u118 118),Z1491,Z1491⟩,⟨(R u36 Z2666 36),(R Z7166 u44 44),(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3666,(R Z7762 u44 44),Z3666,Z3666⟩⟩,⟨⟨(R u32 (R u15 Z761 15) 32),Z5251,(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨(R u36 Z1828 36),(R (R Z6806 u28 28) u68 68),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2976,(R (R Z7254 u82 82) u116 116),Z2976,Z2976⟩,Z3986⟩⟩,⟨⟨⟨Z35,(R Z4712 u112 112),Z35,Z35⟩,⟨Z1086,(R Z5505 u112 112),Z1086,Z1086⟩,⟨Z2188,(R (R Z6944 u70 70) u118 118),Z2188,Z2188⟩,⟨Z3222,(R Z7527 u88 88),Z3222,Z3222⟩⟩,⟨⟨Z353,(R Z4890 u112 112),Z353,Z353⟩,⟨(R u26 Z1296 26),Z6250,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R Z2478 u40 40),(R Z7084 u88 88),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3439,(R (R Z7658 u28 28) u118 118),Z3439,Z3439⟩⟩,⟨⟨(R u79 Z656 79),Z5081,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u32 (R u26 Z1512 26) 32),(R (R Z6730 u68 68) u70 70),(R u32 (R u26 Z1512 26) 32),(R u32 (R u26 Z1512 26) 32)⟩,⟨(R Z2774 u38 38),(R (R Z7188 u82 82) u88 88),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3745,(R Z7811 u44 44),Z3745,Z3745⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5309 u112 112),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1977,(R Z6829 u68 68),Z1977,Z1977⟩,⟨(R Z3015 u90 90),(R (R (R Z7285 u44 44) u82 82) u118 118),(R Z3015 u90 90),(R Z3015 u90 90)⟩,(R (R Z4108 u76 76) u112 112)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4753,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1129,(R Z5832 u112 112),Z1129,Z1129⟩,⟨(R (R Z2291 u76 76) u112 112),(R Z6970 u70 70),(R (R Z2291 u76 76) u112 112),(R (R Z2291 u76 76) u112 112)⟩,⟨(R u127 Z3250 127),(R (R (R Z7559 u44 44) u88 88) u118 118),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4916 u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1366 u28 28) u31 31),(R (R Z6382 u44 44) u88 88),(R (R Z1366 u28 28) u31 31),(R (R Z1366 u28 28) u31 31)⟩,⟨(R u113 Z2534 113),(R Z7104 u116 116),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3510,Z7688,Z3510,Z3510⟩⟩,⟨⟨Z709,Z5135,Z709,Z709⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R (R Z6750 u68 68) u82 82) u88 88),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u127 Z2847 127),(R (R (R Z7212 u82 82) u88 88) u116 116),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3795,(R (R Z7848 u44 44) u118 118),Z3795,Z3795⟩⟩,⟨⟨Z966,Z5347,Z966,Z966⟩,⟨Z2108,(R Z6852 u68 68),Z2108,Z2108⟩,⟨(R u127 Z3061 127),Z7331,(R u127 Z3061 127),(R u127 Z3061 127)⟩,Z4190⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4782,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1183,(R Z5998 u68 68),Z1183,Z1183⟩,⟨Z2348,(R (R Z7004 u44 44) u70 70),Z2348,Z2348⟩,⟨(R u63 Z3269 63),Z7588,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R Z4950 u76 76),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨(R (R Z1445 u76 76) u96 96),Z6534,(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩,⟨(R u49 Z2551 49),Z7127,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3613,(R Z7728 u118 118),Z3613,Z3613⟩⟩,⟨⟨(R u79 Z742 79),Z5200,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1712,(R Z6778 u68 68),Z1712,Z1712⟩,⟨(R u49 Z2920 49),(R (R (R Z7233 u28 28) u44 44) u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3858⟩,⟨⟨(R Z996 u28 28),Z5401,(R Z996 u28 28),(R Z996 u28 28)⟩,⟨Z2145,(R (R Z6883 u68 68) u118 118),Z2145,Z2145⟩,⟨(R Z3118 u116 116),(R Z7442 u118 118),(R Z3118 u116 116),(R Z3118 u116 116)⟩,Z4266⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4466,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1074,Z5487,Z1074,Z1074⟩,⟨Z2176,(R (R (R Z6914 u70 70) u82 82) u116 116),Z2176,Z2176⟩,⟨Z3194,(R (R (R Z7510 u28 28) u88 88) u118 118),Z3194,Z3194⟩⟩,⟨⟨(R u15 Z318 15),Z4812,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u26 Z1242 26),(R Z6162 u118 118),(R u26 Z1242 26),(R u26 Z1242 26)⟩,⟨Z2393,(R (R Z7048 u44 44) u82 82),Z2393,Z2393⟩,⟨Z3372,(R (R Z7640 u28 28) u116 116),Z3372,Z3372⟩⟩,⟨⟨(R (R Z590 u28 28) u44 44),(R (R Z5053 u76 76) u112 112),(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,⟨Z1497,(R (R (R Z6714 u68 68) u70 70) u82 82),Z1497,Z1497⟩,⟨(R u49 Z2706 49),(R Z7171 u116 116),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3683,(R Z7768 u118 118),Z3683,Z3683⟩⟩,⟨⟨(R u15 Z765 15),Z5256,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1885,(R (R Z6815 u68 68) u116 116),Z1885,Z1885⟩,⟨(R u26 Z2983 26),(R (R Z7262 u82 82) u116 116),(R u26 Z2983 26),(R u26 Z2983 26)⟩,(R Z4036 u112 112)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4732,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1090,(R Z5594 u112 112),Z1090,Z1090⟩,⟨Z2218,(R (R Z6949 u70 70) u88 88),Z2218,Z2218⟩,⟨(R Z3227 u118 118),(R Z7531 u88 88),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R Z376 u40 40),Z4897,(R Z376 u40 40),(R Z376 u40 40)⟩,⟨(R u26 Z1306 26),Z6290,(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨(R u49 Z2514 49),(R Z7089 u88 88),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3460,(R Z7674 u28 28),Z3460,Z3460⟩⟩,⟨⟨(R u79 Z660 79),Z5085,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u32 Z1516 32),(R Z6735 u68 68),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R Z2778 u38 38),(R (R Z7197 u44 44) u82 82),(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3759,(R Z7817 u118 118),Z3759,Z3759⟩⟩,⟨⟨Z922,Z5314,Z922,Z922⟩,⟨(R u104 Z2006 104),(R (R Z6834 u44 44) u68 68),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u63 Z3019 63),(R Z7289 u82 82),(R u63 Z3019 63),(R u63 Z3019 63)⟩,Z4126⟩⟩,⟨⟨⟨(R Z139 u68 68),Z4765,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨(R Z1153 u31 31),(R Z5849 u112 112),(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨Z2295,(R (R (R Z6977 u28 28) u44 44) u70 70),Z2295,Z2295⟩,⟨(R u127 Z3254 127),(R Z7563 u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z459,(R Z4921 u76 76),Z459,Z459⟩,⟨Z1375,(R Z6398 u88 88),Z1375,Z1375⟩,⟨(R u113 Z2539 113),(R Z7108 u28 28),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3525,(R Z7700 u44 44),Z3525,Z3525⟩⟩,⟨⟨(R Z718 u70 70),Z5175,(R Z718 u70 70),(R Z718 u70 70)⟩,⟨(R u32 (R (R Z1628 u28 28) u31 31) 32),(R (R Z6754 u68 68) u82 82),(R u32 (R (R Z1628 u28 28) u31 31) 32),(R u32 (R (R Z1628 u28 28) u31 31) 32)⟩,⟨Z2855,(R Z7216 u82 82),Z2855,Z2855⟩,Z3814⟩,⟨⟨Z971,Z5351,Z971,Z971⟩,⟨Z2115,(R (R Z6861 u68 68) u118 118),Z2115,Z2115⟩,⟨Z3073,(R Z7372 u44 44),Z3073,Z3073⟩,Z4232⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4787,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1189,(R Z6026 u68 68),Z1189,Z1189⟩,⟨Z2355,(R (R Z7013 u70 70) u116 116),Z2355,Z2355⟩,⟨(R u63 (R u32 Z3273 32) 63),(R Z7600 u44 44),(R u63 (R u32 Z3273 32) 63),(R u63 (R u32 Z3273 32) 63)⟩⟩,⟨⟨Z512,(R Z4961 u76 76),Z512,Z512⟩,⟨Z1464,(R Z6562 u118 118),Z1464,Z1464⟩,⟨(R u49 Z2597 49),Z7136,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3617,(R Z7732 u118 118),Z3617,Z3617⟩⟩,⟨⟨(R u79 Z746 79),(R Z5204 u112 112),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1762 u100 100),(R (R Z6793 u68 68) u88 88),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2943 113),(R (R Z7237 u28 28) u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3864⟩,⟨⟨(R (R (R Z1020 u68 68) u82 82) u116 116),Z5407,(R (R (R Z1020 u68 68) u82 82) u116 116),(R (R (R Z1020 u68 68) u82 82) u116 116)⟩,⟨Z2155,(R (R Z6889 u28 28) u70 70),Z2155,Z2155⟩,⟨(R Z3123 u116 116),(R (R Z7486 u116 116) u118 118),(R Z3123 u116 116),(R Z3123 u116 116)⟩,Z4288⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4636 u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1078,(R Z5495 u112 112),Z1078,Z1078⟩,⟨Z2180,(R (R Z6927 u44 44) u70 70),Z2180,Z2180⟩,⟨Z3199,(R Z7518 u88 88),Z3199,Z3199⟩⟩,⟨⟨(R u79 Z334 79),(R Z4845 u112 112),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R Z1282 u90 90),(R Z6198 u82 82),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z7052 u82 82),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3395,(R Z7646 u28 28),Z3395,Z3395⟩⟩,⟨⟨(R u15 Z622 15),Z5066,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u32 Z1502 32),(R (R (R Z6719 u28 28) u68 68) u70 70),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u113 Z2739 113),(R Z7177 u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3703,(R Z7787 u44 44),Z3703,Z3703⟩⟩,⟨⟨(R u79 Z786 79),Z5296,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u102 Z1900 102),(R (R Z6819 u28 28) u68 68),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2994,(R (R Z7269 u82 82) u116 116),Z2994,Z2994⟩,(R Z4058 u76 76)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4736 u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1094,(R Z5647 u112 112),Z1094,Z1094⟩,⟨Z2229,(R (R Z6955 u70 70) u88 88),Z2229,Z2229⟩,⟨(R u63 Z3233 63),(R (R Z7541 u44 44) u88 88),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R (R (R Z400 u68 68) u70 70) u88 88),Z4901,(R (R (R Z400 u68 68) u70 70) u88 88),(R (R (R Z400 u68 68) u70 70) u88 88)⟩,⟨(R (R u26 Z1310 26) u28 28),(R Z6330 u44 44),(R (R u26 Z1310 26) u28 28),(R (R u26 Z1310 26) u28 28)⟩,⟨(R u113 Z2526 113),(R (R Z7093 u88 88) u118 118),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3491,(R (R (R Z7680 u28 28) u44 44) u118 118),Z3491,Z3491⟩⟩,⟨⟨Z690,Z5095,Z690,Z690⟩,⟨Z1534,(R Z6739 u68 68),Z1534,Z1534⟩,⟨(R u63 Z2814 63),(R (R (R Z7203 u28 28) u82 82) u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3763,(R Z7837 u116 116),Z3763,Z3763⟩⟩,⟨⟨Z949,Z5322,Z949,Z949⟩,⟨Z2015,(R Z6838 u68 68),Z2015,Z2015⟩,⟨(R u63 Z3031 63),(R Z7309 u88 88),(R u63 Z3031 63),(R u63 Z3031 63)⟩,Z4144⟩⟩,⟨⟨⟨(R u36 Z154 36),Z4771,(R u36 Z154 36),(R u36 Z154 36)⟩,⟨Z1168,Z5867,Z1168,Z1168⟩,⟨Z2318,(R (R Z6981 u28 28) u70 70),Z2318,Z2318⟩,⟨(R u127 Z3260 127),(R Z7574 u28 28),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z472,(R Z4934 u76 76),Z472,Z472⟩,⟨Z1388,(R Z6430 u44 44),Z1388,Z1388⟩,⟨(R u49 Z2543 49),(R (R Z7116 u28 28) u118 118),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3566,(R Z7707 u44 44),Z3566,Z3566⟩⟩,⟨⟨(R Z722 u70 70),Z5184,(R Z722 u70 70),(R Z722 u70 70)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z6762 u68 68) u82 82) u118 118),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2872,(R (R Z7222 u44 44) u82 82),Z2872,Z2872⟩,Z3826⟩,⟨⟨Z977,Z5360,Z977,Z977⟩,⟨Z2133,(R (R Z6874 u44 44) u68 68),Z2133,Z2133⟩,⟨(R (R Z3097 u28 28) u44 44),(R Z7400 u88 88),(R (R Z3097 u28 28) u44 44),(R (R Z3097 u28 28) u44 44)⟩,Z4245⟩⟩,⟨⟨⟨Z261,(R Z4795 u112 112),Z261,Z261⟩,⟨(R u32 Z1193 32),(R Z6050 u70 70),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2364,(R (R Z7030 u44 44) u70 70),Z2364,Z2364⟩,⟨(R u127 Z3295 127),(R Z7610 u118 118),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4965 u76 76),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R Z1470 u31 31),(R Z6610 u44 44),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R u113 Z2633 113),(R Z7147 u44 44),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3632,(R Z7739 u118 118),Z3632,Z3632⟩⟩,⟨⟨(R u79 Z750 79),Z5209,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1808,(R (R Z6797 u68 68) u88 88),Z1808,Z1808⟩,⟨(R u113 Z2953 113),(R Z7242 u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3875⟩,⟨⟨Z1025,(R Z5412 u112 112),Z1025,Z1025⟩,⟨(R Z2162 u44 44),(R (R Z6899 u70 70) u118 118),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u63 Z3140 63),(R Z7493 u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩,(R Z4298 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4660 u112 112),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1082,Z5500,Z1082,Z1082⟩,⟨Z2184,(R Z6935 u70 70),Z2184,Z2184⟩,⟨Z3213,(R Z7522 u88 88),Z3213,Z3213⟩⟩,⟨⟨(R u79 Z343 79),(R Z4885 u112 112),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1287,(R (R Z6226 u82 82) u118 118),Z1287,Z1287⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z7068 u88 88),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3432,(R (R Z7650 u28 28) u118 118),Z3432,Z3432⟩⟩,⟨⟨(R u79 Z645 79),Z5072,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u26 Z1506 26),(R (R (R Z6726 u44 44) u68 68) u70 70),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R Z2750 u118 118),(R Z7184 u82 82),(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3719,(R Z7791 u116 116),Z3719,Z3719⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5304,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u104 (R u102 Z1951 102) 104),(R (R Z6825 u28 28) u68 68),(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨Z3005,(R (R Z7280 u82 82) u116 116),Z3005,Z3005⟩,(R Z4076 u76 76)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4749 u76 76),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R (R Z1124 u82 82) u88 88) u118 118),(R Z5702 u112 112),(R (R (R Z1124 u82 82) u88 88) u118 118),(R (R (R Z1124 u82 82) u88 88) u118 118)⟩,⟨Z2240,(R (R Z6959 u28 28) u70 70),Z2240,Z2240⟩,⟨(R u63 Z3241 63),(R (R Z7554 u88 88) u116 116),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4905 u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1355,(R Z6359 u88 88),Z1355,Z1355⟩,⟨(R u113 Z2530 113),Z7097,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3498,(R Z7684 u28 28),Z3498,Z3498⟩⟩,⟨⟨Z695,Z5099,Z695,Z695⟩,⟨(R (R Z1547 u90 90) u96 96),(R (R Z6745 u68 68) u116 116),(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨(R u127 Z2837 127),(R (R Z7207 u82 82) u88 88),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3773,(R (R Z7844 u44 44) u118 118),Z3773,Z3773⟩⟩,⟨⟨Z960,Z5326,Z960,Z960⟩,⟨(R u104 Z2066 104),(R (R Z6845 u68 68) u116 116),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u127 Z3050 127),(R (R Z7317 u88 88) u116 116),(R u127 Z3050 127),(R u127 Z3050 127)⟩,Z4180⟩⟩,⟨⟨⟨(R u36 Z161 36),Z4778,(R u36 Z161 36),(R u36 Z161 36)⟩,⟨(R Z1177 u88 88),(R (R Z5962 u68 68) u82 82),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2343,(R Z6992 u70 70),Z2343,Z2343⟩,⟨(R u63 Z3265 63),Z7584,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z481,(R Z4939 u76 76),Z481,Z481⟩,⟨Z1429,(R (R Z6476 u28 28) u44 44),Z1429,Z1429⟩,⟨(R u49 Z2547 49),(R Z7123 u44 44),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3579,(R (R Z7724 u44 44) u116 116),Z3579,Z3579⟩⟩,⟨⟨(R u15 Z731 15),Z5191,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6768 u68 68),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2883 u40 40),(R Z7226 u82 82),(R Z2883 u40 40),(R Z2883 u40 40)⟩,Z3831⟩,⟨⟨Z986,Z5394,Z986,Z986⟩,⟨Z2141,(R (R Z6878 u68 68) u116 116),Z2141,Z2141⟩,⟨Z3109,(R Z7410 u88 88),Z3109,Z3109⟩,Z4254⟩⟩,⟨⟨⟨(R Z272 u38 38),Z4800,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u32 Z1199 32),(R (R Z6090 u70 70) u116 116),(R u32 Z1199 32),(R u32 Z1199 32)⟩,⟨(R u102 Z2379 102),(R (R Z7036 u70 70) u118 118),(R u102 Z2379 102),(R u102 Z2379 102)⟩,⟨Z3320,(R (R Z7625 u44 44) u118 118),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z5038 u76 76) u112 112),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1480,(R (R Z6682 u44 44) u118 118),Z1480,Z1480⟩,⟨(R Z2645 u116 116),(R Z7160 u116 116),(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3641,(R Z7756 u116 116),Z3641,Z3641⟩⟩,⟨⟨(R u79 Z755 79),Z5219,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1815 u100 100),(R (R Z6802 u68 68) u88 88),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2961,(R (R Z7246 u82 82) u118 118),Z2961,Z2961⟩,Z3885⟩,⟨⟨Z1052,Z5416,Z1052,Z1052⟩,⟨Z2166,(R (R (R Z6903 u70 70) u82 82) u88 88),Z2166,Z2166⟩,⟨(R u127 Z3154 127),(R Z7500 u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩,Z4310⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4360,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1070,Z5452,Z1070,Z1070⟩,⟨Z2173,(R (R Z6908 u70 70) u82 82),Z2173,Z2173⟩,⟨(R u127 Z3166 127),(R (R (R Z7507 u28 28) u44 44) u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4809 u112 112),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1235,Z6130,Z1235,Z1235⟩,⟨Z2384,(R Z7043 u82 82),Z2384,Z2384⟩,⟨Z3325,(R Z7632 u118 118),Z3325,Z3325⟩⟩,⟨⟨(R Z587 u44 44),(R Z5050 u76 76),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1494,(R Z6706 u116 116),Z1494,Z1494⟩,⟨(R u36 Z2667 36),(R Z7167 u116 116),(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3668,(R Z7763 u116 116),Z3668,Z3668⟩⟩,⟨⟨(R u15 Z762 15),Z5253,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u36 Z1834 36),(R Z6808 u68 68),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨Z2977,(R (R Z7255 u82 82) u118 118),Z2977,Z2977⟩,Z3988⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4716 u112 112),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1087,Z5506,Z1087,Z1087⟩,⟨(R Z2212 u44 44),(R (R Z6946 u70 70) u88 88),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R Z3224 u118 118),(R (R Z7528 u88 88) u116 116),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨Z365,Z4891,Z365,Z365⟩,⟨(R u26 Z1297 26),Z6262,(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨(R (R Z2479 u40 40) u44 44),(R Z7085 u88 88),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨Z3452,(R (R Z7662 u28 28) u44 44),Z3452,Z3452⟩⟩,⟨⟨(R u79 Z657 79),Z5082,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u32 (R u26 Z1513 26) 32),(R (R Z6731 u68 68) u82 82),(R u32 (R u26 Z1513 26) 32),(R u32 (R u26 Z1513 26) 32)⟩,⟨Z2775,(R (R Z7190 u28 28) u82 82),Z2775,Z2775⟩,⟨Z3749,(R Z7812 u116 116),Z3749,Z3749⟩⟩,⟨⟨(R u26 Z875 26),Z5310,(R u26 Z875 26),(R u26 Z875 26)⟩,⟨(R Z2001 u40 40),(R Z6830 u68 68),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R Z3016 u90 90),(R (R Z7286 u44 44) u82 82),(R Z3016 u90 90),(R Z3016 u90 90)⟩,(R Z4112 u76 76)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4761,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1130,(R Z5843 u112 112),Z1130,Z1130⟩,⟨(R (R Z2292 u76 76) u100 100),(R (R Z6971 u28 28) u70 70),(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨(R u127 Z3251 127),(R (R Z7560 u44 44) u88 88),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4917 u76 76) u112 112),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1369,(R Z6386 u88 88),Z1369,Z1369⟩,⟨(R u113 Z2535 113),(R Z7105 u118 118),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3517,(R Z7692 u44 44),Z3517,Z3517⟩⟩,⟨⟨Z710,Z5137,Z710,Z710⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z6751 u68 68) u82 82),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u127 Z2849 127),(R (R (R Z7213 u82 82) u88 88) u118 118),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3800,(R (R Z7849 u116 116) u118 118),Z3800,Z3800⟩⟩,⟨⟨Z967,(R Z5348 u112 112),Z967,Z967⟩,⟨Z2110,(R (R Z6854 u68 68) u118 118),Z2110,Z2110⟩,⟨(R u127 Z3062 127),(R (R Z7340 u28 28) u116 116),(R u127 Z3062 127),(R u127 Z3062 127)⟩,Z4192⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4783,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u32 Z1184 32),(R Z6014 u68 68),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2349,(R Z7005 u70 70),Z2349,Z2349⟩,⟨(R u63 Z3270 63),(R Z7592 u44 44),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z4951 u76 76),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),Z6538,(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,⟨(R u113 Z2575 113),Z7128,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3614,Z7729,Z3614,Z3614⟩⟩,⟨⟨(R u79 Z743 79),Z5201,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1737 u38 38),(R (R Z6779 u68 68) u88 88),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2921 49),(R (R Z7234 u28 28) u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3860⟩,⟨⟨(R (R (R Z1017 u68 68) u82 82) u88 88),Z5402,(R (R (R Z1017 u68 68) u82 82) u88 88),(R (R (R Z1017 u68 68) u82 82) u88 88)⟩,⟨Z2146,(R (R Z6884 u70 70) u82 82),Z2146,Z2146⟩,⟨(R Z3119 u116 116),(R Z7450 u116 116),(R Z3119 u116 116),(R Z3119 u116 116)⟩,Z4268⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4468,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1075,(R Z5490 u112 112),Z1075,Z1075⟩,⟨Z2177,(R (R (R Z6915 u70 70) u82 82) u118 118),Z2177,Z2177⟩,⟨Z3195,(R (R Z7511 u28 28) u88 88),Z3195,Z3195⟩⟩,⟨⟨(R u15 Z320 15),Z4832,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1248,(R Z6170 u82 82),Z1248,Z1248⟩,⟨(R u102 Z2394 102),(R Z7049 u82 82),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3375,(R (R Z7641 u28 28) u118 118),Z3375,Z3375⟩⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z5057,(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,⟨Z1499,(R (R Z6716 u68 68) u70 70),Z1499,Z1499⟩,⟨(R u49 Z2707 49),(R Z7172 u118 118),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3684,(R Z7771 u44 44),Z3684,Z3684⟩⟩,⟨⟨(R u32 (R u15 Z766 15) 32),(R Z5288 u112 112),(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨(R Z1894 u38 38),(R (R Z6816 u68 68) u118 118),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u26 Z2984 26),(R (R Z7263 u82 82) u118 118),(R u26 Z2984 26),(R u26 Z2984 26)⟩,Z4040⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4733 u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1091,(R Z5634 u112 112),Z1091,Z1091⟩,⟨Z2219,(R (R Z6950 u70 70) u88 88),Z2219,Z2219⟩,⟨(R Z3228 u118 118),(R (R Z7534 u44 44) u88 88),(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨(R Z377 u40 40),(R Z4898 u112 112),(R Z377 u40 40),(R Z377 u40 40)⟩,⟨(R u26 Z1307 26),(R Z6294 u88 88),(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨(R u49 Z2518 49),(R (R Z7090 u44 44) u88 88),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3465,(R Z7677 u28 28),Z3465,Z3465⟩⟩,⟨⟨Z671,Z5086,Z671,Z671⟩,⟨(R u26 Z1517 26),(R (R Z6736 u28 28) u68 68),(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨(R Z2779 u38 38),(R (R Z7199 u82 82) u116 116),(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3760,(R Z7833 u44 44),Z3760,Z3760⟩⟩,⟨⟨Z940,Z5315,Z940,Z940⟩,⟨(R u104 Z2007 104),(R Z6835 u68 68),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u63 Z3023 63),(R (R (R Z7290 u82 82) u116 116) u118 118),(R u63 Z3023 63),(R u63 Z3023 63)⟩,Z4128⟩⟩,⟨⟨⟨Z146,Z4767,Z146,Z146⟩,⟨(R Z1154 u31 31),Z5851,(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨Z2300,(R (R Z6978 u28 28) u70 70),Z2300,Z2300⟩,⟨(R u127 Z3256 127),(R (R (R Z7564 u88 88) u116 116) u118 118),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z460,(R Z4922 u76 76),Z460,Z460⟩,⟨Z1376,Z6410,Z1376,Z1376⟩,⟨(R u113 Z2540 113),(R Z7110 u28 28),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3536,Z7701,Z3536,Z3536⟩⟩,⟨⟨(R Z719 u70 70),Z5176,(R Z719 u70 70),(R Z719 u70 70)⟩,⟨(R u32 (R (R Z1629 u28 28) u31 31) 32),(R (R Z6755 u68 68) u82 82),(R u32 (R (R Z1629 u28 28) u31 31) 32),(R u32 (R (R Z1629 u28 28) u31 31) 32)⟩,⟨Z2859,(R Z7217 u82 82),Z2859,Z2859⟩,Z3816⟩,⟨⟨Z973,Z5356,Z973,Z973⟩,⟨Z2121,(R (R Z6869 u44 44) u68 68),Z2121,Z2121⟩,⟨(R (R Z3094 u28 28) u44 44),(R (R Z7389 u44 44) u116 116),(R (R Z3094 u28 28) u44 44),(R (R Z3094 u28 28) u44 44)⟩,(R Z4239 u112 112)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4792,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u32 Z1190 32),(R Z6038 u70 70),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z2358,(R (R Z7027 u44 44) u70 70),Z2358,Z2358⟩,⟨(R u63 (R u32 Z3274 32) 63),(R Z7602 u116 116),(R u63 (R u32 Z3274 32) 63),(R u63 (R u32 Z3274 32) 63)⟩⟩,⟨⟨(R u15 Z513 15),(R (R Z4962 u76 76) u112 112),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1465,Z6566,Z1465,Z1465⟩,⟨(R u49 Z2598 49),(R Z7140 u44 44),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3618,Z7735,Z3618,Z3618⟩⟩,⟨⟨(R u79 Z747 79),Z5205,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1765,(R (R (R Z6794 u28 28) u68 68) u88 88),Z1765,Z1765⟩,⟨(R u113 Z2946 113),(R Z7238 u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3866⟩,⟨⟨(R (R (R Z1021 u68 68) u88 88) u116 116),(R Z5408 u112 112),(R (R (R Z1021 u68 68) u88 88) u116 116),(R (R (R Z1021 u68 68) u88 88) u116 116)⟩,⟨Z2156,(R Z6890 u70 70),Z2156,Z2156⟩,⟨Z3124,(R (R Z7489 u28 28) u88 88),Z3124,Z3124⟩,Z4290⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4640,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1079,Z5496,Z1079,Z1079⟩,⟨Z2181,(R (R Z6930 u70 70) u118 118),Z2181,Z2181⟩,⟨Z3200,(R (R Z7519 u88 88) u116 116),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z335 79),Z4846,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R Z1283 u90 90),(R Z6202 u82 82),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7054 u88 88),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3397,(R (R Z7647 u28 28) u44 44),Z3397,Z3397⟩⟩,⟨⟨(R u15 Z630 15),(R Z5069 u112 112),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u32 Z1503 32),(R (R Z6720 u68 68) u70 70),(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R u113 Z2743 113),(R Z7178 u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3708,(R (R Z7788 u44 44) u116 116),Z3708,Z3708⟩⟩,⟨⟨(R (R (R Z810 u76 76) u96 96) u112 112),Z5297,(R (R (R Z810 u76 76) u96 96) u112 112),(R (R (R Z810 u76 76) u96 96) u112 112)⟩,⟨(R u102 Z1901 102),(R (R Z6820 u28 28) u68 68),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨Z2997,(R (R Z7270 u82 82) u118 118),Z2997,Z2997⟩,(R Z4060 u76 76)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4744 u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1095,(R Z5689 u112 112),Z1095,Z1095⟩,⟨Z2236,(R (R (R Z6956 u70 70) u88 88) u116 116),Z2236,Z2236⟩,⟨(R u63 Z3234 63),(R (R Z7543 u88 88) u116 116),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u1 Z414 1),Z4902,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R u26 Z1311 26) u28 28),(R Z6338 u116 116),(R (R u26 Z1311 26) u28 28),(R (R u26 Z1311 26) u28 28)⟩,⟨(R u113 Z2527 113),(R Z7094 u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3493,(R (R Z7681 u28 28) u44 44),Z3493,Z3493⟩⟩,⟨⟨Z691,Z5096,Z691,Z691⟩,⟨Z1535,(R Z6742 u68 68),Z1535,Z1535⟩,⟨(R u63 Z2815 63),(R (R Z7204 u82 82) u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3764,(R (R Z7840 u116 116) u118 118),Z3764,Z3764⟩⟩,⟨⟨Z950,(R Z5323 u112 112),Z950,Z950⟩,⟨Z2029,(R Z6842 u68 68),Z2029,Z2029⟩,⟨(R u63 Z3037 63),(R Z7310 u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z4161⟩⟩,⟨⟨⟨Z158,Z4772,Z158,Z158⟩,⟨Z1171,(R Z5869 u112 112),Z1171,Z1171⟩,⟨Z2338,(R (R Z6987 u44 44) u70 70),Z2338,Z2338⟩,⟨(R u127 Z3261 127),(R (R Z7575 u28 28) u116 116),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u26 Z473 26),(R Z4935 u76 76),(R u26 Z473 26),(R u26 Z473 26)⟩,⟨Z1390,(R Z6438 u116 116),Z1390,Z1390⟩,⟨(R u49 Z2544 49),(R Z7117 u28 28),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3572,(R Z7709 u116 116),Z3572,Z3572⟩⟩,⟨⟨(R Z723 u70 70),(R Z5187 u112 112),(R Z723 u70 70),(R Z723 u70 70)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6763 u68 68) u82 82),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2874,(R Z7223 u82 82),Z2874,Z2874⟩,Z3828⟩,⟨⟨Z980,Z5361,Z980,Z980⟩,⟨Z2134,(R (R (R Z6875 u44 44) u68 68) u116 116),Z2134,Z2134⟩,⟨Z3100,(R Z7401 u88 88),Z3100,Z3100⟩,Z4246⟩⟩,⟨⟨⟨(R Z269 u38 38),Z4796,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1194,(R Z6062 u70 70),Z1194,Z1194⟩,⟨Z2367,(R (R Z7031 u70 70) u116 116),Z2367,Z2367⟩,⟨(R (R Z3316 u96 96) u112 112),Z7611,(R (R Z3316 u96 96) u112 112),(R (R Z3316 u96 96) u112 112)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4987 u76 76) u112 112),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1471 u31 31),(R Z6618 u116 116),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R u113 Z2634 113),(R Z7149 u116 116),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3635,Z7740,Z3635,Z3635⟩⟩,⟨⟨(R u79 Z751 79),Z5210,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1812 u100 100),(R (R Z6798 u68 68) u88 88),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2955 113),(R (R Z7243 u44 44) u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3879⟩,⟨⟨Z1046,(R Z5413 u112 112),Z1046,Z1046⟩,⟨Z2163,(R Z6900 u70 70),Z2163,Z2163⟩,⟨(R u127 Z3151 127),(R (R Z7496 u44 44) u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩,(R Z4300 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4680 u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1083,Z5502,Z1083,Z1083⟩,⟨Z2185,(R Z6937 u70 70),Z2185,Z2185⟩,⟨Z3215,(R Z7523 u88 88),Z3215,Z3215⟩⟩,⟨⟨(R u79 Z344 79),Z4886,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u26 Z1293 26),Z6234,(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z7071,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3434,(R Z7651 u28 28),Z3434,Z3434⟩⟩,⟨⟨(R u79 Z646 79),Z5073,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u26 Z1507 26),(R (R Z6727 u68 68) u70 70),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨Z2755,(R (R Z7185 u82 82) u116 116),Z2755,Z2755⟩,⟨Z3724,(R (R Z7794 u116 116) u118 118),Z3724,Z3724⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5305,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u104 (R u102 Z1952 102) 104),(R (R (R Z6826 u28 28) u68 68) u116 116),(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨Z3008,(R (R Z7281 u82 82) u118 118),Z3008,Z3008⟩,(R Z4098 u76 76)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4750 u76 76),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R (R (R Z1125 u70 70) u82 82) u88 88) u118 118),(R Z5819 u112 112),(R (R (R (R Z1125 u70 70) u82 82) u88 88) u118 118),(R (R (R (R Z1125 u70 70) u82 82) u88 88) u118 118)⟩,⟨Z2241,(R (R Z6966 u44 44) u70 70),Z2241,Z2241⟩,⟨(R u63 (R Z3247 u31 31) 63),(R Z7556 u88 88),(R u63 (R Z3247 u31 31) 63),(R u63 (R Z3247 u31 31) 63)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4906 u76 76),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1356,(R Z6362 u88 88),Z1356,Z1356⟩,⟨(R u113 Z2531 113),Z7098,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3500,(R (R (R Z7685 u28 28) u116 116) u118 118),Z3500,Z3500⟩⟩,⟨⟨Z703,Z5101,Z703,Z703⟩,⟨(R (R Z1548 u90 90) u96 96),(R Z6747 u68 68),(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨(R u127 Z2840 127),(R (R Z7209 u82 82) u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3774,(R Z7845 u44 44),Z3774,Z3774⟩⟩,⟨⟨Z961,Z5344,Z961,Z961⟩,⟨(R u104 (R u102 Z2072 102) 104),(R (R Z6846 u68 68) u118 118),(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨(R u127 Z3051 127),(R (R Z7318 u88 88) u118 118),(R u127 Z3051 127),(R u127 Z3051 127)⟩,Z4184⟩⟩,⟨⟨⟨Z194,Z4779,Z194,Z194⟩,⟨(R Z1179 u88 88),(R (R Z5974 u68 68) u88 88),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2344,(R (R Z6996 u44 44) u70 70),Z2344,Z2344⟩,⟨(R u63 Z3266 63),(R Z7585 u116 116),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z492,(R Z4945 u76 76),Z492,Z492⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R Z6482 u28 28) u116 116),(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,⟨(R u49 Z2548 49),Z7124,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3589,(R (R Z7725 u44 44) u118 118),Z3589,Z3589⟩⟩,⟨⟨(R u15 Z732 15),Z5193,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6774 u44 44) u68 68),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2884 u40 40),(R (R Z7227 u28 28) u82 82),(R Z2884 u40 40),(R Z2884 u40 40)⟩,Z3832⟩,⟨⟨Z989,Z5398,Z989,Z989⟩,⟨Z2142,(R Z6880 u68 68),Z2142,Z2142⟩,⟨Z3110,Z7412,Z3110,Z3110⟩,Z4256⟩⟩,⟨⟨⟨(R Z273 u38 38),Z4801,(R Z273 u38 38),(R Z273 u38 38)⟩,⟨(R u32 Z1200 32),(R (R Z6094 u70 70) u118 118),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2380,(R (R Z7039 u82 82) u88 88),Z2380,Z2380⟩,⟨Z3321,(R Z7626 u44 44),Z3321,Z3321⟩⟩,⟨⟨(R u79 Z556 79),(R Z5039 u76 76),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1481,(R Z6686 u44 44),Z1481,Z1481⟩,⟨(R u36 Z2653 36),(R Z7163 u44 44),(R u36 Z2653 36),(R u36 Z2653 36)⟩,⟨Z3660,(R Z7759 u44 44),Z3660,Z3660⟩⟩,⟨⟨(R u79 Z757 79),Z5220,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1817,(R (R (R Z6803 u68 68) u88 88) u116 116),Z1817,Z1817⟩,⟨Z2965,(R Z7247 u82 82),Z2965,Z2965⟩,(R Z3976 u76 76)⟩,⟨⟨Z1053,Z5417,Z1053,Z1053⟩,⟨Z2169,(R (R Z6904 u70 70) u82 82),Z2169,Z2169⟩,⟨(R u127 Z3162 127),(R (R Z7501 u28 28) u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩,Z4312⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26059 ok26059)
