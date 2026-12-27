import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1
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
private def s30814 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 963859940119330832) (lf 8117450199120411656248) (lf 57349)) (node (lf 127004935774343) (lf 9150666016837537234984) (lf 127004935774343) (lf 127004935774343)) (node (lf 7315480645) (lf 891817741928415288) (lf 7315480645) (lf 7315480645)) (node (lf 16309182643) (lf 7305712375291212873748) (lf 16309182643) (lf 16309182643))) (node (node (lf 9731907717) (lf 1116992774085738550) (lf 945866979670638666) (lf 9731907717)) (node (lf 1071961176664260750) (lf 8043744292016778559552) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 133604958691475) (lf 7231754255613330292744) (lf 133604958691475) (lf 133604958691475)) (node (lf 1007727) (lf 107756703318052) (lf 1007727) (lf 1007727))) (node (node (lf 7674566190327676371080) (lf 9297915697060171284496) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 8120639543) (lf 860278797688422412) (lf 8120639543) (lf 8120639543)) (node (lf 9224371956933029675162) (lf 7674692286165279014920) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3424537) (lf 91266444820518) (lf 3424537) (lf 3424537))) (node (node (lf 10805747853) (lf 1135007169977434136) (lf 10805747853) (lf 10805747853)) (node (lf 1564855) (lf 12818645028) (lf 1564855) (lf 1564855)) (node (lf 66528037642281) (lf 7748461250260765179916) (lf 66528037642281) (lf 66528037642281)) (node (lf 3162451) (lf 909835981346619440) (lf 3162451) (lf 3162451)))) (node (node (node (lf 1204363) (lf 107214866432024) (lf 990893080071340088) (lf 1204363)) (node (lf 31338833174537) (lf 8043645202929371578414) (lf 31338833174537) (lf 31338833174537)) (node (lf 12249052440094292082700) (lf 122608163815484) (lf 12249052440094292082700) (lf 12249052440094292082700)) (node (lf 8121147447) (lf 7231970434992514236436) (lf 8121147447) (lf 8121147447))) (node (node (lf 13624369291) (lf 1080969474624847936) (lf 13624369291) (lf 13624369291)) (node (lf 11216124835161333628944) (lf 9298276019115222040654) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 5704818709) (lf 666607518621007880) (lf 5704818709) (lf 5704818709)) (node (lf 1958079) (lf 97863514603556) (lf 1958079) (lf 1958079))) (node (node (lf 12013723795) (lf 8855274904083629555728) (lf 12013723795) (lf 12013723795)) (node (lf 66524279021593) (lf 1004423672578670604) (lf 66524279021593) (lf 66524279021593)) (node (lf 138553297944788) (lf 666609713886167052) (lf 138553297944788) (lf 138553297944788)) (node (lf 3326247) (lf 882796793409601574) (lf 3326247) (lf 3326247))) (node (node (lf 270363) (lf 963886874261880856) (lf 270363) (lf 270363)) (node (lf 581699) (lf 1004418176765280294) (lf 581699) (lf 581699)) (node (lf 7584194667) (lf 882782499758440460) (lf 7584194667) (lf 7584194667)) (node (lf 3514795) (lf 115455969345584) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4630814725) (lf 864783498371137576) (lf 909830486070214716) (lf 4630814725)) (node (lf 11342758024) (lf 8855419035764380090414) (lf 11342758024) (lf 11342758024)) (node (lf 8781650092566125297862) (lf 1004423676470984774) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 13872528070710259417144) (lf 7674737328758622568468) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 5301723143) (lf 981902379597906006) (lf 5301723143) (lf 5301723143)) (node (lf 3825623077) (lf 9298276037806919712880) (lf 3825623077) (lf 3825623077)) (node (lf 118211661586583) (lf 747672311913824264) (lf 118211661586583) (lf 118211661586583)) (node (lf 17249050817) (lf 103361341259812) (lf 17249050817) (lf 17249050817))) (node (node (lf 5838659603) (lf 9298122862643030704144) (lf 5838659603) (lf 5838659603)) (node (lf 94905178124558541550665754) (lf 891817739512496148) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1925349) (lf 882782497342259212) (lf 1925349) (lf 1925349)) (node (lf 3359031) (lf 7674728333653995716650) (lf 3359031) (lf 3359031))) (node (node (lf 1564823) (lf 7822203205952626606120) (lf 1564823) (lf 1564823)) (node (lf 12027736550504384708614) (lf 108864469516336) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 8855513644349823500462) (lf 990868890815528972) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3482023) (lf 7674728338052042227762) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13355786375) (lf 963865988708352046) (lf 936856481612562500) (lf 13355786375)) (node (lf 1540266) (lf 9298276005921082507318) (lf 1540266) (lf 1540266)) (node (lf 16174948559) (lf 990907379560972370) (lf 16174948559) (lf 16174948559)) (node (lf 16846119099) (lf 990873289130475540) (lf 16846119099) (lf 16846119099))) (node (node (lf 44531361882121) (lf 864770297587499024) (lf 44531361882121) (lf 44531361882121)) (node (lf 93696104730989123407757334) (lf 891817738707189768) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1794139) (lf 7674647250169005228040) (lf 1794139) (lf 1794139)) (node (lf 3211529) (lf 945870276460675108) (lf 3211529) (lf 3211529))) (node (node (lf 6107389979) (lf 1116985074618007576) (lf 6107389979) (lf 6107389979)) (node (lf 8389140541) (lf 105015306240036) (lf 8389140541) (lf 8389140541)) (node (lf 7047258149) (lf 891789696731316236) (lf 7047258149) (lf 7047258149)) (node (lf 3293509) (lf 945857082320945200) (lf 3293509) (lf 3293509))) (node (node (lf 319523) (lf 8043645199630836695080) (lf 319523) (lf 319523)) (node (lf 1663051) (lf 1004410480989077554) (lf 1663051) (lf 1663051)) (node (lf 16175186128) (lf 7674593213570546450452) (lf 16175186128) (lf 16175186128)) (node (lf 3441023) (lf 936846586007912498) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 90119) (lf 1080953530431176720) (lf 7674737348549831868472) (lf 90119)) (node (lf 8486322024707362447522) (lf 8855256906177794457646) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 7315480589) (lf 945860937456959544) (lf 7315480589) (lf 7315480589)) (node (lf 16980582629) (lf 8117369114535909539860) (lf 16980582629) (lf 16980582629))) (node (node (lf 1138699) (lf 878307492936286266) (lf 945870277937086544) (lf 1138699)) (node (lf 26941189333009) (lf 8855419045659984740416) (lf 26941189333009) (lf 26941189333009)) (node (lf 8043744303020015894674) (lf 630578721870413832) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2105591) (lf 115454224236580) (lf 2105591) (lf 2105591))) (node (node (lf 936836693155217544) (lf 7600842263873569800208) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 31339772715033) (lf 1004400582834143244) (lf 31339772715033) (lf 31339772715033)) (node (lf 761947) (lf 7453367386077380771848) (lf 761947) (lf 761947)) (node (lf 3440927) (lf 7674647266661679644710) (lf 3440927) (lf 3440927))) (node (node (lf 14832377997) (lf 1080966172666970136) (lf 14832377997) (lf 14832377997)) (node (lf 96718788228421268288241696) (lf 1004396186532397094) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 13282196222757368004648) (lf 7231970430594467725324) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3342675) (lf 108858631045168) (lf 3342675) (lf 3342675)))) (node (node (node (lf 1597587) (lf 116561319460888) (lf 7453367414664683094076) (lf 1597587)) (node (lf 26940786647049) (lf 7822347324439237607470) (lf 26940786647049) (lf 26940786647049)) (node (lf 12322920481182758551622) (lf 1004413780731969604) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 16712130791) (lf 7748479269057321205780) (lf 16712130791) (lf 16712130791))) (node (node (lf 1140957195) (lf 1135012670153392192) (lf 1140957195) (lf 1140957195)) (node (lf 7718002739) (lf 9298122900026426048596) (lf 7718002739) (lf 7718002739)) (node (lf 14295916741) (lf 801715503818375176) (lf 14295916741) (lf 14295916741)) (node (lf 8658067577) (lf 891813885987192868) (lf 8658067577) (lf 8658067577))) (node (node (lf 14161436819) (lf 8855301925681393827856) (lf 14161436819) (lf 14161436819)) (node (lf 136902151184553) (lf 122604942622732) (lf 136902151184553) (lf 136902151184553)) (node (lf 761937) (lf 7231790286609372577804) (lf 761937) (lf 761937)) (node (lf 3244331) (lf 909818391442309158) (lf 3244331) (lf 3244331))) (node (node (lf 188431) (lf 1135023662652096536) (lf 188431) (lf 188431)) (node (lf 1630403) (lf 122606687453222) (lf 1630403) (lf 1630403)) (node (lf 7584211023) (lf 891789699013197836) (lf 7584211023) (lf 7584211023)) (node (lf 3228003) (lf 6936804531906789441586) (lf 3228003) (lf 3228003)))) (node (node (node (lf 10000375941) (lf 963877533915988008) (lf 945859282820808764) (lf 10000375941)) (node (lf 32438747488267) (lf 9298239972726016966702) (lf 32438747488267) (lf 32438747488267)) (node (lf 8781650092016033906830) (lf 122608834936902) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2056315) (lf 7674755343157132083220) (lf 2056315) (lf 2056315))) (node (node (lf 11745239183) (lf 1135024766928781398) (lf 11745239183) (lf 11745239183)) (node (lf 3422855189) (lf 860268901815189512) (lf 3422855189) (lf 3422855189)) (node (lf 1108007568553853078) (lf 846751500763267080) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1157563659344281792) (lf 945863679390810148) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 12282159239) (lf 9150666003643397701648) (lf 12282159239) (lf 12282159239)) (node (lf 138001394393259) (lf 945860935041040404) (lf 138001394393259) (lf 138001394393259)) (node (lf 1925351) (lf 945832893064970252) (lf 1925351) (lf 1925351)) (node (lf 3359035) (lf 846774590507466800) (lf 3359035) (lf 3359035))) (node (node (lf 8191210140627507527822) (lf 9297942731852075089960) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 15503909063) (lf 115461539381296) (lf 15503909063) (lf 15503909063)) (node (lf 70926084186217) (lf 801722100888141844) (lf 70926084186217) (lf 70926084186217)) (node (lf 3424633) (lf 882803390747803698) (lf 3424633) (lf 3424633)))) (node (node (node (lf 13355901063) (lf 1080971124630487086) (lf 990899677141106756) (lf 13355901063)) (node (lf 1433647) (lf 7896161328929044070458) (lf 1433647) (lf 1433647)) (node (lf 131955422773392) (lf 122609640243282) (lf 131955422773392) (lf 131955422773392)) (node (lf 14020102025499227553884) (lf 846767993437601828) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 82209907429028706310520840) (lf 981863889643962384) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 101717107859607) (lf 945860934235734024) (lf 101717107859607) (lf 101717107859607)) (node (lf 51133398212635) (lf 801715507710803976) (lf 51133398212635) (lf 51133398212635)) (node (lf 3326217) (lf 990907372917112868) (lf 3326217) (lf 3326217))) (node (node (lf 1794203) (lf 864786790262095896) (lf 1794203) (lf 1794203)) (node (lf 16980091067) (lf 107764957872164) (lf 16980091067) (lf 16980091067)) (node (lf 1876165) (lf 990868890009862156) (lf 1876165) (lf 1876165)) (node (lf 3260743) (lf 882808885621522480) (lf 3260743) (lf 3260743))) (node (node (lf 1400995) (lf 7822347321140702724136) (lf 1400995) (lf 1400995)) (node (lf 129206509461643) (lf 1004417078058942514) (lf 129206509461643) (lf 129206509461643)) (node (lf 1990771) (lf 801722100888240148) (lf 1990771) (lf 1990771)) (node (lf 89619861536784) (lf 990889781536456754) (lf 89619861536784) (lf 89619861536784))))) (node (node (node (node (lf 1138821) (lf 1134996725959720976) (lf 7748542339243313807416) (lf 1138821)) (node (lf 1384489) (lf 7822257252446690033710) (lf 1384489) (lf 1384489)) (node (lf 7315628113) (lf 122607895380024) (lf 7315628113) (lf 7315628113)) (node (lf 1135043461781422292) (lf 7231952420594004721684) (lf 1135043461781422292) (lf 1135043461781422292))) (node (node (lf 5033517067) (lf 1135014320964337722) (lf 114356457898064) (lf 5033517067)) (node (lf 62125695688721) (lf 9298239982621621616704) (lf 62125695688721) (lf 62125695688721)) (node (lf 1744981) (lf 6789068426640514777096) (lf 1744981) (lf 1744981)) (node (lf 2056439) (lf 828760191729549348) (lf 2056439) (lf 2056439))) (node (node (lf 5570224147) (lf 9150368766067990708240) (lf 5570224147) (lf 5570224147)) (node (lf 4362543129) (lf 882810539720867852) (lf 4362543129) (lf 4362543129)) (node (lf 761941) (lf 909801898499457032) (lf 761941) (lf 761941)) (node (lf 3195173) (lf 7231970444888118886438) (lf 3195173) (lf 3195173))) (node (node (lf 14832607381) (lf 963875879145439256) (lf 14832607381) (lf 14832607381)) (node (lf 141300197728441) (lf 1004403883113906214) (lf 141300197728441) (lf 141300197728441)) (node (lf 7315742763) (lf 7748479264659274694668) (lf 7315742763) (lf 7315742763)) (node (lf 3473755) (lf 111057654333488) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1409359877) (lf 131952334995480) (lf 882808888037507132) (lf 1409359877)) (node (lf 57727112224777) (lf 7896161322331974303790) (lf 57727112224777) (lf 57727112224777)) (node (lf 114912858300615) (lf 122608700686404) (lf 114912858300615) (lf 114912858300615)) (node (lf 16577880247) (lf 7305793440084505690132) (lf 16577880247) (lf 16577880247))) (node (node (lf 1155211) (lf 1080977171206242382) (lf 1155211) (lf 1155211)) (node (lf 133602945163411) (lf 8855419057754612645974) (lf 133602945163411) (lf 133602945163411)) (node (lf 121510330671253) (lf 909801896485879816) (lf 121510330671253) (lf 121510330671253)) (node (lf 8658034801) (lf 101162317971492) (lf 8658034801) (lf 8658034801))) (node (node (lf 5704458261) (lf 7896134284241535614992) (lf 5704458261) (lf 5704458261)) (node (lf 136351858475176) (lf 105013292957716) (lf 136351858475176) (lf 136351858475176)) (node (lf 876645) (lf 7748299120674179547148) (lf 876645) (lf 876645)) (node (lf 3457327) (lf 945847188461338662) (lf 3457327) (lf 3457327))) (node (node (lf 1319055) (lf 1135024762163740696) (lf 1319055) (lf 1319055)) (node (lf 11953940565910645915652) (lf 1004411579963850794) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16175194343) (lf 8117477196528920117260) (lf 16175194343) (lf 16175194343)) (node (lf 3211625) (lf 828760195219259442) (lf 3211625) (lf 3211625)))) (node (node (node (lf 1105927) (lf 1116999921246863400) (lf 7453376426261984362564) (lf 1105927)) (node (lf 11745452171) (lf 8043645207327418089526) (lf 11745452171) (lf 11745452171)) (node (lf 5436465169) (lf 111063493050442) (lf 5436465169) (lf 5436465169)) (node (lf 16980599027) (lf 909808495837659156) (lf 16980599027) (lf 16980599027))) (node (node (lf 11745222791) (lf 1135026965952036954) (lf 11745222791) (lf 11745222791)) (node (lf 4093943829) (lf 1004393985495842824) (lf 4093943829) (lf 4093943829)) (node (lf 991319) (lf 945830694041813000) (lf 991319) (lf 991319)) (node (lf 3219847) (lf 909835981346619428) (lf 3219847) (lf 3219847))) (node (node (lf 1677910037) (lf 819747494782369816) (lf 1677910037) (lf 1677910037)) (node (lf 7010609527555859234970) (lf 122605479460884) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1990891) (lf 747674507178983436) (lf 1990891) (lf 1990891)) (node (lf 3408193) (lf 990889780730806320) (lf 3408193) (lf 3408193))) (node (node (lf 270361) (lf 9150404808059149271080) (lf 270361) (lf 270361)) (node (lf 13356277897) (lf 12818645040) (lf 13356277897) (lf 13356277897)) (node (lf 70926084153393) (lf 891794094777729044) (lf 70926084153393) (lf 70926084153393)) (node (lf 3375485) (lf 891810589734125618) (lf 3375485) (lf 3375485)))) (node (node (node (lf 22541666230281) (lf 878304194132918326) (lf 909835983628353606) (lf 22541666230281)) (node (lf 91277957943850287122169870) (lf 9298276008120105762874) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 102157552558725185994768402) (lf 12818677864) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16980599005) (lf 91266444738596) (lf 16980599005) (lf 16980599005))) (node (node (lf 79724190736521) (lf 6420223621556246741008) (lf 79724190736521) (lf 79724190736521)) (node (lf 9076653869361651925158) (lf 105012488110088) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12765696388745191309338) (lf 7453313342881852227592) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 3457297) (lf 7248609316) (lf 3457297) (lf 3457297))) (node (node (lf 14698111115) (lf 1080959575597105176) (lf 14698111115) (lf 14698111115)) (node (lf 16980123837) (lf 111063492804644) (lf 16980123837) (lf 16980123837)) (node (lf 6912794663) (lf 7231925394598193938444) (lf 6912794663) (lf 6912794663)) (node (lf 3391821) (lf 103361072824368) (lf 3391821) (lf 3391821))) (node (node (lf 30239724216359) (lf 9150539916047970631720) (lf 30239724216359) (lf 30239724216359)) (node (lf 1053955576127045770) (lf 1004423675128807474) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 2023667) (lf 891794094777827348) (lf 2023667) (lf 2023667)) (node (lf 878297594512916496) (lf 7453331383668640809016) (lf 878297594512916496) (lf 878297594512916496))))) (node (node (node (node (lf 1138823) (lf 95668450738200) (lf 936849884542795832) (lf 1138823)) (node (lf 57727112241189) (lf 9297996778346138517550) (lf 57727112241189) (lf 57727112241189)) (node (lf 6241689613) (lf 1004411581171810364) (lf 6241689613) (lf 6241689613)) (node (lf 138554707312852) (lf 7748461254658811691028) (lf 138554707312852) (lf 138554707312852))) (node (node (lf 13624254603) (lf 963875884313002048) (lf 120953527664732) (lf 13624254603)) (node (lf 62126769446929) (lf 8855401038958056620110) (lf 62126769446929) (lf 62126769446929)) (node (lf 51132995625029) (lf 7453151213295266594824) (lf 51132995625029) (lf 51132995625029)) (node (lf 2023663) (lf 909824986230177828) (lf 2023663) (lf 2023663))) (node (node (lf 10134659219) (lf 8855256889685120040976) (lf 10134659219) (lf 10134659219)) (node (lf 8120639513) (lf 909832137485139980) (lf 8120639513) (lf 8120639513)) (node (lf 139103053766869) (lf 990866692060708872) (lf 139103053766869) (lf 139103053766869)) (node (lf 3162407) (lf 7453367402570055188518) (lf 3162407) (lf 3162407))) (node (node (lf 990895282853200020) (lf 1135012667535654936) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 9445602264933595545760) (lf 1004410480183771174) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 16846250187) (lf 7453367388276404027404) (lf 16846250187) (lf 16846250187)) (node (lf 3408225) (lf 114356189265968) (lf 3408225) (lf 3408225)))) (node (node (node (lf 2483134469) (lf 783718705078321192) (lf 891816087292264508) (lf 2483134469)) (node (lf 57728185999369) (lf 9298113871936450363438) (lf 57728185999369) (lf 57728185999369)) (node (lf 114912858267791) (lf 1004417079401119814) (lf 114912858267791) (lf 114912858267791)) (node (lf 9150697582724241866934) (lf 8117450179329202356244) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1171471) (lf 1135020368882270286) (lf 1171471) (lf 1171471)) (node (lf 1089971177395601554) (lf 9298239994716249522262) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1761367) (lf 747672308155727880) (lf 1761367) (lf 1761367)) (node (lf 8657969217) (lf 936852081955274788) (lf 8657969217) (lf 8657969217))) (node (node (lf 116558232961156) (lf 8855391997673941401616) (lf 116558232961156) (lf 116558232961156)) (node (lf 33539064487979) (lf 860290892853379092) (lf 33539064487979) (lf 33539064487979)) (node (lf 843843) (lf 747674506507878412) (lf 843843) (lf 843843)) (node (lf 3244337) (lf 936842186350526506) (lf 3244337) (lf 3244337))) (node (node (lf 1269903) (lf 1135039055815114776) (lf 1269903) (lf 1269903)) (node (lf 1630279) (lf 105015708942384) (lf 1630279) (lf 1630279)) (node (lf 16040943791) (lf 8117504218126684389388) (lf 16040943791) (lf 16040943791)) (node (lf 3244397) (lf 846774593460338738) (lf 3244397) (lf 3244397)))) (node (node (node (lf 4765048839) (lf 837765199141748782) (lf 8117477227315245695044) (lf 4765048839)) (node (lf 15771984011) (lf 8855364996966898057270) (lf 15771984011) (lf 15771984011)) (node (lf 925777) (lf 1004418179583852624) (lf 925777) (lf 925777)) (node (lf 16846315739) (lf 8117513229723985657876) (lf 16846315739) (lf 16846315739))) (node (node (lf 1187857) (lf 756683904919994384) (lf 1187857) (lf 1187857)) (node (lf 65424633258023) (lf 860288693024784392) (lf 65424633258023) (lf 65424633258023)) (node (lf 696345) (lf 6936777487219280986120) (lf 696345) (lf 696345)) (node (lf 3350935) (lf 945866977925742628) (lf 3350935) (lf 3350935))) (node (node (lf 3825410057) (lf 954855485616750616) (lf 3825410057) (lf 3825410057)) (node (lf 1548349) (lf 122606686879780) (lf 1548349) (lf 1548349)) (node (lf 1990819) (lf 7231889365801174908940) (lf 1990819) (lf 1990819)) (node (lf 3547567) (lf 882806686598234160) (lf 3547567) (lf 3547567))) (node (node (lf 1319057) (lf 9150422822457658785832) (lf 1319057) (lf 1319057)) (node (lf 114362498449544) (lf 1004403883919212594) (lf 114362498449544) (lf 114362498449544)) (node (lf 111225898279995991730552880) (lf 990873288056274964) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (node (lf 3473789) (lf 909824988243640370) (lf 3473789) (lf 3473789)))) (node (node (node (lf 92918464454791) (lf 927848737836482614) (lf 7748569370736682729546) (lf 92918464454791)) (node (lf 131403384971431) (lf 7896161332227578953792) (lf 131403384971431) (lf 131403384971431)) (node (lf 133605092925651) (lf 630578717843881992) (lf 133605092925651) (lf 133605092925651)) (node (lf 16980353213) (lf 93465736462372) (lf 16980353213) (lf 16980353213))) (node (node (lf 114908697043081) (lf 7822176171160722800656) (lf 114908697043081) (lf 114908697043081)) (node (lf 1515577) (lf 860268902083624972) (lf 1515577) (lf 1515577)) (node (lf 138003407855819) (lf 828737105206640648) (lf 138003407855819) (lf 138003407855819)) (node (lf 3178773) (lf 846767993437683750) (lf 3178773) (lf 3178773))) (node (node (lf 14832328853) (lf 954863182198259736) (lf 14832328853) (lf 14832328853)) (node (lf 516151) (lf 115461539381284) (lf 516151) (lf 516151)) (node (lf 16577781927) (lf 7231952416195958210572) (lf 16577781927) (lf 16577781927)) (node (lf 3440975) (lf 945863679390810160) (lf 3440975) (lf 3440975))) (node (node (lf 96218610196615) (lf 9150548923247225389096) (lf 96218610196615) (lf 96218610196615)) (node (lf 6241787979) (lf 122607492759602) (lf 6241787979) (lf 6241787979)) (node (lf 16577880275) (lf 990873288056373268) (lf 16577880275) (lf 16577880275)) (node (lf 864780748316999696) (lf 7305793459875714990136) (lf 864780748316999696) (lf 864780748316999696)))))) (node (node (node (node (node (lf 90117) (lf 963877532305375248) (lf 882806689014251576) (lf 90117)) (node (lf 100617059360903) (lf 9298239969427482083368) (lf 100617059360903) (lf 100617059360903)) (node (lf 5033730061) (lf 1004411580903374904) (lf 5033730061) (lf 5033730061)) (node (lf 16980582643) (lf 7453286327881157722132) (lf 16980582643) (lf 16980582643))) (node (node (lf 11342520453) (lf 1116999922186387510) (lf 990902975675990090) (lf 11342520453)) (node (lf 1071961176664227982) (lf 8855401031261475225664) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 120410953375891) (lf 7453115184498247565320) (lf 120410953375891) (lf 120410953375891)) (node (lf 974959) (lf 108856349163556) (lf 974959) (lf 974959))) (node (node (lf 936828446616682632) (lf 6715398548333900709904) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 35737953558569) (lf 1004393985764278284) (lf 35737953558569) (lf 35737953558569)) (node (lf 9224371956933029609626) (lf 8117414143935113560072) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3490073) (lf 91266713255974) (lf 3490073) (lf 3490073))) (node (node (lf 12684894357) (lf 864793387331960856) (lf 12684894357) (lf 12684894357)) (node (lf 1564847) (lf 14966128676) (lf 1564847) (lf 1564847)) (node (lf 13282196226605860044900) (lf 8117396131735627300876) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3195219) (lf 936857579513495600) (lf 3195219) (lf 3195219)))) (node (node (node (lf 1335435) (lf 105564055535640) (lf 990893080339775544) (lf 1335435)) (node (lf 57728185999399) (lf 8855301942174068244526) (lf 57728185999399) (lf 57728185999399)) (node (lf 12249124504285802430476) (lf 891820491177246788) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 7986896951) (lf 7305757411287486660628) (lf 7986896951) (lf 7986896951))) (node (node (lf 13624500363) (lf 1080971125838446656) (lf 13624500363) (lf 13624500363)) (node (lf 1466419) (lf 8043744303011894837332) (lf 1466419) (lf 1466419)) (node (lf 51132995510293) (lf 666607518889443336) (lf 51132995510293) (lf 51132995510293)) (node (lf 1827007) (lf 97863783039012) (lf 1827007) (lf 1827007))) (node (node (lf 14161207443) (lf 7600923328666862616592) (lf 14161207443) (lf 14161207443)) (node (lf 106115288719529) (lf 105012756545548) (lf 106115288719529) (lf 106115288719529)) (node (lf 1827035) (lf 6567707499954620760076) (lf 1827035) (lf 1827035)) (node (lf 3424553) (lf 882796793678037030) (lf 3424553) (lf 3424553))) (node (node (lf 270351) (lf 981901273039798296) (lf 270351) (lf 270351)) (node (lf 614467) (lf 990896932522786854) (lf 614467) (lf 614467)) (node (lf 8389533805) (lf 882782500026875916) (lf 8389533805) (lf 8389533805)) (node (lf 3539297) (lf 120953259130928) (lf 3539297) (lf 3539297)))) (node (node (node (lf 9463472261) (lf 864783491928686632) (lf 8117504244514963456060) (lf 9463472261)) (node (lf 101166412513416) (lf 9150566940944269787182) (lf 101166412513416) (lf 101166412513416)) (node (lf 8191291231262545068174) (lf 108864469794886) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16712130745) (lf 8117459186528457113620) (lf 16712130745) (lf 16712130745))) (node (node (lf 5301985295) (lf 1080981569252753494) (lf 5301985295) (lf 5301985295)) (node (lf 3825623061) (lf 14966128703) (lf 3825623061) (lf 3825623061)) (node (lf 1108007568553951430) (lf 6789167505832317108232) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 17249018097) (lf 891820483057057828) (lf 17249018097) (lf 17249018097))) (node (node (lf 5838921751) (lf 8855419019271705673744) (lf 5838921751) (lf 5838921751)) (node (lf 103916399648939) (lf 1004411578487455764) (lf 103916399648939) (lf 103916399648939)) (node (lf 1990885) (lf 891789696731217932) (lf 1990885) (lf 1990885)) (node (lf 3408183) (lf 882798992432857130) (lf 3408183) (lf 3408183))) (node (node (lf 1826967) (lf 7895990182247599030312) (lf 1826967) (lf 1826967)) (node (lf 14430101703) (lf 122608834625584) (lf 14430101703) (lf 14430101703)) (node (lf 1974385) (lf 990868891083964428) (lf 1974385) (lf 1974385)) (node (lf 3506545) (lf 7748515314347014651954) (lf 3506545) (lf 3506545)))) (node (node (node (lf 11208351879) (lf 963877534318641198) (lf 936856481880997956) (lf 11208351879)) (node (lf 1392780) (lf 7822284280641524072506) (lf 1392780) (lf 1392780)) (node (lf 14027448465) (lf 1004423677276291154) (lf 14027448465) (lf 14027448465)) (node (lf 9298289549712696230074) (lf 81371109064724) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 44533509398537) (lf 927820693310210064) (lf 44533509398537) (lf 44533509398537)) (node (lf 101717107957927) (lf 1004411577682149384) (lf 101717107957927) (lf 101717107957927)) (node (lf 51133398278219) (lf 7748434226463977652232) (lf 51133398278219) (lf 51133398278219)) (node (lf 3227913) (lf 990906273405468708) (lf 3227913) (lf 3227913))) (node (node (lf 1269907) (lf 1134999473395925016) (lf 1269907) (lf 1269907)) (node (lf 12953559227) (lf 122607492284452) (lf 12953559227) (lf 12953559227)) (node (lf 7315693637) (lf 909804095509233676) (lf 7315693637) (lf 7315693637)) (node (lf 3342661) (lf 990893079265738800) (lf 3342661) (lf 3342661))) (node (node (lf 352291) (lf 8855301938875533361192) (lf 352291) (lf 352291)) (node (lf 6107553867) (lf 891817741525762098) (lf 6107553867) (lf 6107553867)) (node (lf 140753663541456) (lf 747678909252026388) (lf 140753663541456) (lf 140753663541456)) (node (lf 3473791) (lf 936846586276347954) (lf 3473791) (lf 3473791))))) (node (node (node (node (lf 155655) (lf 1080971122617221136) (lf 8117459206319666413624) (lf 155655)) (node (lf 8486285992611741450374) (lf 9150404811357684154414) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 6241787973) (lf 990896933730746424) (lf 6241787973) (lf 6241787973)) (node (lf 16980582613) (lf 801722104512135188) (lf 16980582613) (lf 16980582613))) (node (node (lf 2885787659) (lf 927843788759089210) (lf 945870278205522000) (lf 2885787659)) (node (lf 62125695688745) (lf 9150566950839874437184) (lf 62125695688745) (lf 62125695688745)) (node (lf 8929188018558074372242) (lf 666607514057605128) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 2105583) (lf 120952453464100) (lf 2105583) (lf 2105583))) (node (node (lf 1204243) (lf 7822203192758487072784) (lf 1204243) (lf 1204243)) (node (lf 66524279136297) (lf 860288693293219852) (lf 66524279136297) (lf 66524279136297)) (node (lf 8389369947) (lf 7674728314962298044424) (lf 8389369947) (lf 8389369947)) (node (lf 3490079) (lf 7231952430489609371686) (lf 3490079) (lf 3490079))) (node (node (lf 14832607393) (lf 1135009369000722456) (lf 14832607393) (lf 14832607393)) (node (lf 96718788228421268288176160) (lf 122606686961702) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 13282196226605860044840) (lf 7305757406889440149516) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3277145) (lf 108858899480624) (lf 3277145) (lf 3277145)))) (node (node (node (lf 7158066364012550996100) (lf 117658683621400) (lf 7674728343549600366652) (lf 7158066364012550996100)) (node (lf 57727649128485) (lf 8855364992568851546158) (lf 57727649128485) (lf 57727649128485)) (node (lf 12322785372643846045710) (lf 1004418178778546244) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 16712130775) (lf 8117414150532183326740) (lf 16712130775) (lf 16712130775))) (node (node (lf 1206973497100812292) (lf 1135014321366990912) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 92487031319406406267060242) (lf 8855419056655101018196) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 117112149942421) (lf 828737101985251336) (lf 117112149942421) (lf 117112149942421)) (node (lf 8658067569) (lf 936849882931986468) (lf 8658067569) (lf 8658067569))) (node (node (lf 7748434236364146507923) (lf 9150449830861283524624) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105565532897448) (lf 105013292859412) (lf 105565532897448) (lf 105565532897448)) (node (lf 1056861) (lf 7305577262904345001996) (lf 1056861) (lf 1056861)) (node (lf 3309867) (lf 7748569350945473429542) (lf 3309867) (lf 3309867))) (node (node (lf 10551816850932691550222) (lf 981902372551442456) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 1663171) (lf 860288695306485802) (lf 1663171) (lf 1663171)) (node (lf 7584210991) (lf 891789699281633292) (lf 7584210991) (lf 7584210991)) (node (lf 3309923) (lf 7231952437086679138354) (lf 3309923) (lf 3309923)))) (node (node (node (lf 13221601413) (lf 981891932425502760) (lf 990895279094595644) (lf 13221601413)) (node (lf 10994736874783047434250) (lf 9298276001523035996206) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1712209) (lf 1004417079669555274) (lf 1712209) (lf 1712209)) (node (lf 8389615707) (lf 7748542319452104507412) (lf 8389615707) (lf 8389615707))) (node (node (lf 13892722831) (lf 1080983768276009050) (lf 13892722831) (lf 13892722831)) (node (lf 4094107685) (lf 1004384089891045384) (lf 4094107685) (lf 4094107685)) (node (lf 9076798001593970114710) (lf 882780298319101960) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3162371) (lf 990899676335603748) (lf 3162371) (lf 3162371))) (node (node (lf 14429642887) (lf 9298239956233342550032) (lf 14429642887) (lf 14429642887)) (node (lf 102816351084699) (lf 990896931314827284) (lf 102816351084699) (lf 102816351084699)) (node (lf 1990887) (lf 990868890009763852) (lf 1990887) (lf 1990887)) (node (lf 3440955) (lf 882803388063301680) (lf 3440955) (lf 3440955))) (node (node (lf 1318945) (lf 7084369471799921393704) (lf 1318945) (lf 1318945)) (node (lf 14430036103) (lf 122609640030256) (lf 14430036103) (lf 14430036103)) (node (lf 62129722695761) (lf 828743699055018004) (lf 62129722695761) (lf 62129722695761)) (node (lf 3449251) (lf 7453376416366379712562) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13356032135) (lf 1116988376039227438) (lf 990899677409542212) (lf 13356032135)) (node (lf 26941189349415) (lf 8855392020763685584954) (lf 26941189349415) (lf 26941189349415)) (node (lf 1728595) (lf 120959097700444) (lf 1728595) (lf 1728595)) (node (lf 14020102025499227553852) (lf 882796790993436708) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 82209907429036952849072140) (lf 1080943082922508304) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 135802102669479) (lf 1004418174752014344) (lf 135802102669479) (lf 135802102669479)) (node (lf 12765696388745191374922) (lf 6936804508817045258248) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 3244301) (lf 115455969345572) (lf 3244301) (lf 3244301))) (node (node (lf 12550627475) (lf 927837185984806936) (lf 12550627475) (lf 12550627475)) (node (lf 16980091067) (lf 122608700391460) (lf 16980091067) (lf 16980091067)) (node (lf 1892455) (lf 76972793659404) (lf 1892455) (lf 1892455)) (node (lf 3293511) (lf 891816085010481200) (lf 3293511) (lf 3293511))) (node (node (lf 1466531) (lf 8855364989270316662824) (lf 1466531) (lf 1466531)) (node (lf 129207314768011) (lf 945860937054306354) (lf 129207314768011) (lf 129207314768011)) (node (lf 7986896979) (lf 828743699055116308) (lf 7986896979) (lf 7986896979)) (node (lf 107212047581200) (lf 990889781804892210) (lf 107212047581200) (lf 107212047581200))))) (node (node (node (node (lf 1204357) (lf 1135014318145765392) (lf 8117477220718175928376) (lf 1204357)) (node (lf 26940786663461) (lf 7896044228741662457902) (lf 26940786663461) (lf 26940786663461)) (node (lf 6241787917) (lf 105015709368376) (lf 6241787917) (lf 6241787917)) (node (lf 138555110080740) (lf 7305739396888977145876) (lf 138555110080740) (lf 138555110080740))) (node (node (lf 9597722763) (lf 927847087293972544) (lf 990907373722501202) (lf 9597722763)) (node (lf 35737416572945) (lf 9298276011418640646208) (lf 35737416572945) (lf 35737416572945)) (node (lf 6241820755) (lf 6936642379230459625480) (lf 6241820755) (lf 6241820755)) (node (lf 2056431) (lf 846774590507466788) (lf 2056431) (lf 2056431))) (node (node (lf 5570256915) (lf 9297942718657935556624) (lf 5570256915) (lf 5570256915)) (node (lf 8120705081) (lf 1004410478438940684) (lf 8120705081) (lf 8120705081)) (node (lf 8389369941) (lf 909801898767892488) (lf 8389369941) (lf 8389369941)) (node (lf 3227941) (lf 7674692302657953431590) (lf 3227941) (lf 3227941))) (node (node (lf 14832607373) (lf 981890277923356696) (lf 14832607373) (lf 14832607373)) (node (lf 141300197728417) (lf 860290894061338662) (lf 141300197728417) (lf 141300197728417)) (node (lf 7181262891) (lf 846753702739410956) (lf 7181262891) (lf 7181262891)) (node (lf 3490139) (lf 111057922768944) (lf 3490139) (lf 3490139)))) (node (node (node (lf 2483101701) (lf 131954482479128) (lf 882808888305942588) (lf 2483101701)) (node (lf 31339370061833) (lf 8043735274921919152174) (lf 31339370061833) (lf 31339370061833)) (node (lf 131405666967755) (lf 107764958199876) (lf 131405666967755) (lf 131405666967755)) (node (lf 16577781975) (lf 7453367392674450538516) (lf 16577781975) (lf 16577781975))) (node (node (lf 9731940485) (lf 1080977173353726030) (lf 9731940485) (lf 9731940485)) (node (lf 133603213598867) (lf 9150566962934502342742) (lf 133603213598867) (lf 133603213598867)) (node (lf 14832803989) (lf 936823494652755976) (lf 14832803989) (lf 14832803989)) (node (lf 1056889) (lf 882808885621522468) (lf 1056889) (lf 1056889))) (node (node (lf 10182981044251920580612) (lf 8855364976076177129488) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1116998273120780456) (lf 801722101760671764) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 942181) (lf 8117234002149041668108) (lf 942181) (lf 942181)) (node (lf 3506479) (lf 990883184735125542) (lf 3506479) (lf 3506479))) (node (node (lf 1564833) (lf 1117012562409111576) (lf 1564833) (lf 1564833)) (node (lf 15369674949) (lf 945860936517435434) (lf 15369674949) (lf 15369674949)) (node (lf 16175194319) (lf 909804097522712588) (lf 16175194319) (lf 16175194319)) (node (lf 3260777) (lf 7231970451485188653106) (lf 3260777) (lf 3260777)))) (node (node (node (lf 2617319431) (lf 1134999476013858856) (lf 891820485607211076) (lf 2617319431)) (node (lf 15772016811) (lf 8855301946572114755638) (lf 15772016811) (lf 15772016811)) (node (lf 7583965263) (lf 122609103339594) (lf 7583965263) (lf 7583965263)) (node (lf 16980599019) (lf 8117504222524730900500) (lf 16980599019) (lf 16980599019))) (node (node (lf 13892706439) (lf 1117024662070427760) (lf 13892706439) (lf 13892706439)) (node (lf 1387141674337452052) (lf 860280996443275272) (lf 1387141674337452052) (lf 1387141674337452052)) (node (lf 712729) (lf 990866690986606600) (lf 712729) (lf 712729)) (node (lf 3285391) (lf 936857579513495588) (lf 3285391) (lf 3285391))) (node (node (lf 2214797333) (lf 837761893560287256) (lf 2214797333) (lf 2214797333)) (node (lf 9224227824150620029082) (lf 105013293449236) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1925315) (lf 7231871351402665394188) (lf 1925315) (lf 1925315)) (node (lf 3440961) (lf 97863514603568) (lf 3440961) (lf 3440961))) (node (node (lf 4362346513) (lf 9297978760649094119464) (lf 4362346513) (lf 4362346513)) (node (lf 14027382921) (lf 14966128688) (lf 14027382921) (lf 14027382921)) (node (lf 62129454063665) (lf 909808493555646484) (lf 62129454063665) (lf 62129454063665)) (node (lf 3391869) (lf 891810590002561074) (lf 3391869) (lf 3391869)))) (node (node (node (lf 9740061023700435124228) (lf 864791194952532022) (lf 936857581124190278) (lf 9740061023700435124228)) (node (lf 91277957943850287122137102) (lf 7822347334334842257472) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 102158438002440724053245970) (lf 14966161512) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16980598973) (lf 91266713174052) (lf 16980598973) (lf 16980598973))) (node (node (lf 114908697059469) (lf 6862945479326081286160) (lf 114908697059469) (lf 114908697059469)) (node (lf 9076653869361651925142) (lf 122604674154504) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 121510733439179) (lf 7674674271766769500168) (lf 121510733439179) (lf 121510733439179)) (node (lf 3490065) (lf 765703199339659302) (lf 3490065) (lf 3490065))) (node (node (lf 14698373275) (lf 1116988373152940056) (lf 14698373275) (lf 14698373275)) (node (lf 2072765) (lf 122609103093796) (lf 2072765) (lf 2072765)) (node (lf 16040911047) (lf 7674647252368028483596) (lf 16040911047) (lf 16040911047)) (node (lf 3457357) (lf 103361341259824) (lf 3457357) (lf 3457357))) (node (node (lf 88859811084653856798556166) (lf 9298113868637915480104) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1053962173196812426) (lf 105015306682418) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 2056435) (lf 909808493555744788) (lf 2056435) (lf 2056435)) (node (lf 819744752043212816) (lf 7748479288848530505784) (lf 819744752043212816) (lf 819744752043212816))))) (node (node (node (node (lf 1204359) (lf 107214061027352) (lf 936849884811231288) (lf 1204359)) (node (lf 31339370061863) (lf 7600923345159537033262) (lf 31339370061863) (lf 31339370061863)) (node (lf 7315431437) (lf 1004413780195098684) (lf 7315431437) (lf 7315431437)) (node (lf 138555109966036) (lf 8117396136133673811988) (lf 138555109966036) (lf 138555109966036))) (node (node (lf 11476787339) (lf 963877535526600768) (lf 11476787339) (lf 11476787339)) (node (lf 11215908654132681310224) (lf 9150548944137946316878) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 46734814781461) (lf 7674512142180183867400) (lf 46734814781461) (lf 46734814781461)) (node (lf 2023647) (lf 936846584397053988) (lf 2023647) (lf 2023647))) (node (node (lf 10403094675) (lf 9150404794865009737744) (lf 10403094675) (lf 10403094675)) (node (lf 35737953443865) (lf 1004413776973873164) (lf 35737953443865) (lf 35737953443865)) (node (lf 14832853205) (lf 74774039298056) (lf 14832853205) (lf 14832853205)) (node (lf 3211559) (lf 7674728331454972461094) (lf 3211559) (lf 3211559))) (node (node (lf 990895282853200012) (lf 963883575726948376) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 1153027620231151776) (lf 1004411579695415334) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 16846250155) (lf 7674728317161321299980) (lf 16846250155) (lf 16846250155)) (node (lf 3440993) (lf 114356457701424) (lf 3440993) (lf 3440993)))) (node (node (node (lf 4630618117) (lf 878297596123529256) (lf 7748542341442337062972) (lf 4630618117)) (node (lf 89462576903014139050622984) (lf 8855401021365870575662) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 131405666967695) (lf 945864786217418822) (lf 131405666967695) (lf 131405666967695)) (node (lf 2039929) (lf 882786897804951572) (lf 2039929) (lf 2039929))) (node (node (lf 3154255887) (lf 963886874261880867) (lf 3154255887) (lf 3154255887)) (node (lf 1089973376418857106) (lf 9298276023513268551766) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 5839151175) (lf 6567788562548890320904) (lf 5839151175) (lf 5839151175)) (node (lf 1056833) (lf 945859281344233508) (lf 1056833) (lf 1056833))) (node (node (lf 1237015) (lf 9298113855443775946768) (lf 1237015) (lf 1237015)) (node (lf 32439015923739) (lf 1004406080929234964) (lf 32439015923739) (lf 32439015923739)) (node (lf 843811) (lf 76969035464716) (lf 843811) (lf 843811)) (node (lf 3162419) (lf 7231925411090868355114) (lf 3162419) (lf 3162419))) (node (node (lf 1564827) (lf 1135043453861691416) (lf 1564827) (lf 1564827)) (node (lf 12027736550504854511682) (lf 122608163455024) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16040911055) (lf 936825695286984716) (lf 16040911055) (lf 16040911055)) (node (lf 3285391) (lf 846774593728774194) (lf 3285391) (lf 3285391)))) (node (node (node (lf 9597689991) (lf 864786796906020910) (lf 909834883848290372) (lf 9597689991)) (node (lf 129204361715851) (lf 7896161326730020814902) (lf 129204361715851) (lf 129204361715851)) (node (lf 663569) (lf 1004423677142073424) (lf 663569) (lf 663569)) (node (lf 16846315707) (lf 945837292588253204) (lf 16846315707) (lf 16846315707))) (node (node (lf 9346855575561) (lf 783705503086870544) (lf 9346855575561) (lf 9346855575561)) (node (lf 65424633258007) (lf 1004406080123928584) (lf 65424633258007) (lf 65424633258007)) (node (lf 8120868889) (lf 7231925392399170682888) (lf 8120868889) (lf 8120868889)) (node (lf 3482023) (lf 990902974870536228) (lf 3482023) (lf 3482023))) (node (node (lf 84626873552489231146975240) (lf 963862685005709336) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 4362575931) (lf 105014769303588) (lf 4362575931) (lf 4362575931)) (node (lf 8929278100447367282850) (lf 801717702841729036) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3178821) (lf 891813885987192880) (lf 3178821) (lf 3178821))) (node (node (lf 1581217) (lf 7600923341861002149928) (lf 1581217) (lf 1581217)) (node (lf 13289160840) (lf 860290894866645042) (lf 13289160840) (lf 13289160840)) (node (lf 111225898279994892218925104) (lf 81370840072212) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (node (lf 3506557) (lf 909824988512075826) (lf 3506557) (lf 3506557)))) (node (node (node (lf 9731907719) (lf 981891933365026870) (lf 8117504252211544850506) (lf 9731907719)) (node (lf 131403384971407) (lf 8855392024062220468288) (lf 131403384971407) (lf 131403384971407)) (node (lf 118211795902611) (lf 6567671468958578475016) (lf 118211795902611) (lf 118211795902611)) (node (lf 1153060609606779068) (lf 97859890708516) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 114909770817677) (lf 7895963147455695224848) (lf 114909770817677) (lf 114909770817677)) (node (lf 4362543159) (lf 1004384090159480844) (lf 4362543159) (lf 4362543159)) (node (lf 138003407790235) (lf 828737105475076104) (lf 138003407790235) (lf 138003407790235)) (node (lf 3195157) (lf 882796790993518630) (lf 3195157) (lf 3195157))) (node (node (lf 12684845197) (lf 963870381587218456) (lf 12684845197) (lf 12684845197)) (node (lf 516143) (lf 122609640030244) (lf 516143) (lf 516143)) (node (lf 15503777959) (lf 7305739392490930634764) (lf 15503777959) (lf 15503777959)) (node (lf 3457359) (lf 990899676335603760) (lf 3457359) (lf 3457359))) (node (node (lf 127005338443943) (lf 9298122875837170237480) (lf 127005338443943) (lf 127005338443943)) (node (lf 7315529803) (lf 1004406083345154104) (lf 7315529803) (lf 7315529803)) (node (lf 16577880243) (lf 81370840170516) (lf 16577880243) (lf 16577880243)) (node (lf 878307490117713936) (lf 7453367412465659838520) (lf 878307490117713936) (lf 878307490117713936)))))) (node (node (node (node (node (lf 286725) (lf 981874338628845584) (lf 882806689282687032) (lf 286725)) (node (lf 127005875364007) (lf 9298275998224501112872) (lf 127005875364007) (lf 127005875364007)) (node (lf 7315628107) (lf 936853738202202168) (lf 7315628107) (lf 7315628107)) (node (lf 16712098005) (lf 7674647256766074994708) (lf 16712098005) (lf 16712098005))) (node (node (lf 11342585993) (lf 1135014320695902262) (lf 990902975944425546) (lf 11342585993)) (node (lf 8781505959233624260750) (lf 9150548936441364922432) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 133605361344659) (lf 7674476113383164837896) (lf 133605361344659) (lf 133605361344659)) (node (lf 14093889000144529899582) (lf 111055640854564) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 936836693155233932) (lf 6862972500923845558288) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 35737953558553) (lf 105012756086796) (lf 35737953558553) (lf 35737953558553)) (node (lf 9224371956382669815962) (lf 846751503716155400) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3359007) (lf 7231925408891845099558) (lf 3359007) (lf 3359007))) (node (node (lf 14832378005) (lf 963872580610506776) (lf 14832378005) (lf 14832378005)) (node (lf 1581121) (lf 12818677796) (lf 1581121) (lf 1581121)) (node (lf 108807751488355205487820840) (lf 828739304229896204) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3277139) (lf 945864778902454320) (lf 3277139) (lf 3277139)))) (node (node (node (lf 1597579) (lf 107215269134360) (lf 101162318364728) (lf 1597579)) (node (lf 57727112241161) (lf 9150449847353957941294) (lf 57727112241161) (lf 57727112241161)) (node (lf 1695823) (lf 1004411581708681284) (lf 1695823) (lf 1695823)) (node (lf 7986667575) (lf 7453331363877431509012) (lf 7986667575) (lf 7986667575))) (node (node (lf 7453250302387237781643) (lf 1116998271643877440) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3959873587) (lf 8855401042256591503444) (lf 3959873587) (lf 3959873587)) (node (lf 121510330785989) (lf 747672307484622856) (lf 121510330785989) (lf 121510330785989)) (node (lf 9445859000902036996286) (lf 846777889042399268) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 12013756563) (lf 7822284257551779889168) (lf 12013756563) (lf 12013756563)) (node (lf 136902151184567) (lf 122604942589964) (lf 136902151184567) (lf 136902151184567)) (node (lf 1827031) (lf 6789068428839538032652) (lf 1827031) (lf 1827031)) (node (lf 3162411) (lf 7674755353052736733222) (lf 3162411) (lf 3162411))) (node (node (lf 221207) (lf 1080980466318344216) (lf 221207) (lf 221207)) (node (lf 680003) (lf 1004423674323501094) (lf 680003) (lf 680003)) (node (lf 13429788193594314408036) (lf 7453376395475658784780) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3162467) (lf 120953527566384) (lf 3162467) (lf 3162467)))) (node (node (node (lf 10000343173) (lf 878307491728326696) (lf 936852083566051388) (lf 10000343173)) (node (lf 12349415560) (lf 9298140893534214635566) (lf 12349415560) (lf 12349415560)) (node (lf 8781650092566125297806) (lf 122608834904134) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 17249018041) (lf 891794097059708948) (lf 17249018041) (lf 17249018041))) (node (node (lf 9731956875) (lf 1080981571400237142) (lf 9731956875) (lf 9731956875)) (node (lf 4094058533) (lf 860264503768612872) (lf 4094058533) (lf 4094058533)) (node (lf 999917328870719638) (lf 801715503818473480) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 17249018049) (lf 909834881834975268) (lf 17249018049) (lf 17249018049))) (node (node (lf 12282159251) (lf 9150566924451595370512) (lf 12282159251) (lf 12282159251)) (node (lf 103916399648923) (lf 909832138022010900) (lf 103916399648923) (lf 103916399648923)) (node (lf 1876163) (lf 909804095509135372) (lf 1876163) (lf 1876163)) (node (lf 3424567) (lf 882798992701292586) (lf 3424567) (lf 3424567))) (node (node (lf 1564815) (lf 8855220874082240544808) (lf 1564815) (lf 1564815)) (node (lf 15503843527) (lf 111063492804656) (lf 15503843527) (lf 15503843527)) (node (lf 62129856946281) (lf 76973062553612) (lf 62129856946281) (lf 62129856946281)) (node (lf 3539313) (lf 8117450195821876772914) (lf 3539313) (lf 3539313)))) (node (node (node (lf 13355835527) (lf 981880387217866798) (lf 8117513256112264724548) (lf 13355835527)) (node (lf 12617859212) (lf 8855301948771138011194) (lf 12617859212) (lf 12617859212)) (node (lf 132505178595473) (lf 115461539561554) (lf 132505178595473) (lf 132505178595473)) (node (lf 2072701) (lf 91262686642212) (lf 2072701) (lf 2072701))) (node (node (lf 82208726765350394861289480) (lf 954842291477086224) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 101717107957911) (lf 909832137216704520) (lf 101717107957911) (lf 101717107957911)) (node (lf 51133398278171) (lf 8117369107938839773192) (lf 51133398278171) (lf 51133398278171)) (node (lf 3260681) (lf 114356189265956) (lf 3260681) (lf 3260681))) (node (node (lf 1269899) (lf 819750793317302296) (lf 1269899) (lf 1269899)) (node (lf 12953559227) (lf 105015708942372) (lf 12953559227) (lf 12953559227)) (node (lf 7315693605) (lf 936825693676109836) (lf 7315693605) (lf 7315693605)) (node (lf 3162439) (lf 101162049536048) (lf 3162439) (lf 3162439))) (node (node (lf 417827) (lf 9150449844055423057960) (lf 417827) (lf 417827)) (node (lf 58829979639883) (lf 1004411580500721714) (lf 58829979639883) (lf 58829979639883)) (node (lf 140753663541456) (lf 6567806583544469602324) (lf 140753663541456) (lf 140753663541456)) (node (lf 3506559) (lf 8117513246216660074546) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1116982327450206224) (lf 891813888537444408) (lf 77978150488493595035746308)) (node (lf 8486322021408760414342) (lf 9297978763947629002798) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 7315529797) (lf 1004423675531460664) (lf 7315529797) (lf 7315529797)) (node (lf 16711983317) (lf 801722104780570644) (lf 16711983317) (lf 16711983317))) (node (node (lf 5033271307) (lf 1080966176089964602) (lf 990906274210873424) (lf 5033271307)) (node (lf 35737416622097) (lf 9298140903429819285568) (lf 35737416622097) (lf 35737416622097)) (node (lf 8929206032956583854226) (lf 666607514862911496) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 2105567) (lf 6979715108) (lf 2105567) (lf 2105567))) (node (node (lf 3422724115) (lf 7895990169053459496976) (lf 3422724115) (lf 3422724115)) (node (lf 66524279136281) (lf 1004403881369075724) (lf 66524279136281) (lf 66524279136281)) (node (lf 6241869909) (lf 882780301003620360) (lf 6241869909) (lf 6241869909)) (node (lf 3522847) (lf 828753597881057318) (lf 3522847) (lf 3522847))) (node (node (lf 12684796045) (lf 927847081589604376) (lf 12684796045) (lf 12684796045)) (node (lf 96718788228421268019740704) (lf 860285396503117862) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 13282196226605860028456) (lf 7453331359479384997900) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3359067) (lf 936859778536783920) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1089541) (lf 117660831105048) (lf 7748515319844572790844) (lf 1089541)) (node (lf 31338833158153) (lf 9150512897748741242926) (lf 31338833158153) (lf 31338833158153)) (node (lf 12322920481182758551566) (lf 1004423676336767044) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 16712130743) (lf 846758100785922068) (lf 16712130743) (lf 16712130743))) (node (node (lf 9731940491) (lf 963883583041880142) (lf 9731940491) (lf 9731940491)) (node (lf 102816619585683) (lf 9150666041026793046100) (lf 102816619585683) (lf 102816619585683)) (node (lf 14295916693) (lf 846751500763168776) (lf 14295916693) (lf 14295916693)) (node (lf 1056893) (lf 990893079265738788) (lf 1056893) (lf 1056893))) (node (node (lf 1220629) (lf 9298023783451228373008) (lf 1220629) (lf 1220629)) (node (lf 1116998273120780456) (lf 860278798225293332) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 1585337443753263136) (lf 7453151215494289850380) (lf 1585337443753263136) (lf 1585337443753263136)) (node (lf 3326251) (lf 8117504232420335550502) (lf 3326251) (lf 3326251))) (node (node (lf 1319067) (lf 1080981565829988376) (lf 1319067) (lf 1319067)) (node (lf 1728707) (lf 882810541734133802) (lf 1728707) (lf 1728707)) (node (lf 7449731119) (lf 7674755338759085572108) (lf 7449731119) (lf 7449731119)) (node (lf 3342691) (lf 7674674294856513683506) (lf 3342691) (lf 3342691)))) (node (node (node (lf 13221666949) (lf 1080956280485314600) (lf 990895279363031100) (lf 13221666949)) (node (lf 10994736881380117200906) (lf 7822257256844736544822) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 663631) (lf 1004418179181199434) (lf 663631) (lf 663631)) (node (lf 8389615675) (lf 8117477200926966628372) (lf 8389615675) (lf 8389615675))) (node (node (lf 11745222795) (lf 1080983770423492698) (lf 11745222795) (lf 11745222795)) (node (lf 4094107669) (lf 105012487553032) (lf 4094107669) (lf 4094107669)) (node (lf 712789) (lf 909801896485978120) (lf 712789) (lf 712789)) (node (lf 3187075) (lf 107759119400996) (lf 3187075) (lf 3187075))) (node (node (lf 14429905047) (lf 9298275985030361579536) (lf 14429905047) (lf 14429905047)) (node (lf 138001260109995) (lf 1004423673115541524) (lf 138001260109995) (lf 138001260109995)) (node (lf 1892547) (lf 76972793561100) (lf 1892547) (lf 1892547)) (node (lf 3350935) (lf 891810587452260400) (lf 3350935) (lf 3350935))) (node (node (lf 2214797329) (lf 7822239234749645635624) (lf 2214797329) (lf 2214797329)) (node (lf 8486466157489704943750) (lf 120959097602096) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 62129722695729) (lf 846758097832935444) (lf 62129722695729) (lf 62129722695729)) (node (lf 3187075) (lf 7748524321546269409330) (lf 3187075) (lf 3187075)))) (node (node (node (lf 7305658333200028598407) (lf 1116999921649516590) (lf 107759388131396) (lf 7305658333200028598407)) (node (lf 25841409253391) (lf 9298113878533520130106) (lf 25841409253391) (lf 25841409253391)) (node (lf 63227623530515) (lf 122610311299164) (lf 63227623530515) (lf 63227623530515)) (node (lf 14020102025499227422780) (lf 909818389160312868) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 82209907429036952849072136) (lf 1116971880478343184) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 100617327796375) (lf 990896930509520904) (lf 100617327796375) (lf 100617327796375)) (node (lf 12765561280206010400794) (lf 7231952413996934955016) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3293453) (lf 120953259130916) (lf 3293453) (lf 3293453))) (node (node (lf 14698111123) (lf 954858784151683096) (lf 14698111123) (lf 14698111123)) (node (lf 1581245) (lf 108864469516324) (lf 1581245) (lf 1581245)) (node (lf 7047274567) (lf 76973062094860) (lf 7047274567) (lf 7047274567)) (node (lf 3342663) (lf 936852081955274800) (lf 3342663) (lf 3342663))) (node (node (lf 10773348921001831055364) (lf 7896161319033439420456) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1053962173398212802) (lf 1004418177570586674) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 8255332435) (lf 846758097833033748) (lf 8255332435) (lf 8255332435)) (node (lf 756694357259911184) (lf 97863783481394) (lf 756694357259911184) (lf 756694357259911184))))) (node (node (node (node (lf 1335429) (lf 92369915805720) (lf 909828287046959160) (lf 1335429)) (node (lf 31338833174565) (lf 8855274920576303972398) (lf 31338833174565) (lf 31338833174565)) (node (lf 7315529741) (lf 882810542942093372) (lf 7315529741) (lf 7315529741)) (node (lf 138555110080724) (lf 7453313349478921994260) (lf 138555110080724) (lf 138555110080724))) (node (node (lf 10403029131) (lf 927848738507571264) (lf 990907373990936658) (lf 10403029131)) (node (lf 62126769446953) (lf 7896161339924160348238) (lf 62126769446953) (lf 62126769446953)) (node (lf 5704933445) (lf 7231790284410349322248) (lf 5704933445) (lf 5704933445)) (node (lf 2056415) (lf 882803388063301668) (lf 2056415) (lf 2056415))) (node (node (lf 5570453523) (lf 7084369458605781860368) (lf 5570453523) (lf 5570453523)) (node (lf 3825541145) (lf 891817738975625228) (lf 3825541145) (lf 3825541145)) (node (lf 1024093) (lf 936823496263729160) (lf 1024093) (lf 1024093)) (node (lf 3309861) (lf 846767996390572070) (lf 3309861) (lf 3309861))) (node (node (lf 846764701211852940) (lf 1080969471201902616) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 869299194305118368) (lf 1004406082137194534) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 16040943819) (lf 846753703007846412) (lf 16040943819) (lf 16040943819)) (node (lf 3318163) (lf 945870276460675120) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630585349) (lf 136352529055768) (lf 7453376421863937851452) (lf 4630585349)) (node (lf 57728186064937) (lf 8855392014166615818286) (lf 57728186064937) (lf 57728186064937)) (node (lf 114912858300559) (lf 122608700719172) (lf 114912858300559) (lf 114912858300559)) (node (lf 16577781943) (lf 7674728321559367811092) (lf 16577781943) (lf 16577781943))) (node (node (lf 1187981) (lf 1117005970372755534) (lf 1187981) (lf 1187981)) (node (lf 837769598262853778) (lf 9298140915524447191126) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 14295802005) (lf 74773770305544) (lf 14295802005) (lf 14295802005)) (node (lf 8658034753) (lf 891816085010481188) (lf 8658034753) (lf 8658034753))) (node (node (lf 14295408787) (lf 9150512881256066826256) (lf 14295408787) (lf 14295408787)) (node (lf 136352328261800) (lf 860285395295158292) (lf 136352328261800) (lf 136352328261800)) (node (lf 876647) (lf 666609717644263436) (lf 876647) (lf 876647)) (node (lf 3522863) (lf 91266713714726) (lf 3522863) (lf 3522863))) (node (node (lf 1826977) (lf 1135026961187029016) (lf 1826977) (lf 1826977)) (node (lf 14295801989) (lf 1004423674591936554) (lf 14295801989) (lf 14295801989)) (node (lf 16175194287) (lf 909804097791148044) (lf 16175194287) (lf 16175194287)) (node (lf 3309929) (lf 7674692309255023198258) (lf 3309929) (lf 3309929)))) (node (node (node (lf 4764803079) (lf 1135014319756378152) (lf 7674755369545411149892) (lf 4764803079)) (node (lf 12550758539) (lf 9150449851752004452406) (lf 12550758539) (lf 12550758539)) (node (lf 5436465169) (lf 111063493083210) (lf 5436465169) (lf 5436465169)) (node (lf 16980599003) (lf 936830093333495828) (lf 16980599003) (lf 16980599003))) (node (node (lf 13892968591) (lf 1135039060579942512) (lf 13892968591) (lf 13892968591)) (node (lf 1499191) (lf 860285394489851912) (lf 1499191) (lf 1499191)) (node (lf 8120885273) (lf 74773770403848) (lf 8120885273) (lf 8120885273)) (node (lf 3293443) (lf 108858631045156) (lf 3293443) (lf 3293443))) (node (node (lf 1677893641) (lf 864783491727163416) (lf 1677893641) (lf 1677893641)) (node (lf 9224227824150619963546) (lf 122605479493652) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1925283) (lf 7674593209172499939340) (lf 1925283) (lf 1925283)) (node (lf 3506497) (lf 97863783039024) (lf 3506497) (lf 3506497))) (node (node (lf 270353) (lf 7084387486198430908456) (lf 270353) (lf 270353)) (node (lf 14027366537) (lf 12818677808) (lf 14027366537) (lf 14027366537)) (node (lf 111225344864161882050265136) (lf 936830091722522644) (lf 111225344864161882050265136) (lf 111225344864161882050265136)) (node (lf 3416479) (lf 7674755359649806499890) (lf 3416479) (lf 3416479)))) (node (node (node (lf 9740061028098481635332) (lf 878307492667850806) (lf 990900776652734534) (lf 9740061028098481635332)) (node (lf 91277957943849737030778894) (lf 8855365002464456196160) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 102158438020455122562727954) (lf 5460866824533992112136) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 17249050845) (lf 882798990016725028) (lf 17249050845) (lf 17249050845))) (node (node (lf 114908697059465) (lf 7084306408210998558736) (lf 114908697059465) (lf 114908697059465)) (node (lf 9076653869361651826838) (lf 105012488142856) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 138003542139083) (lf 7748461248061741924360) (lf 138003542139083) (lf 138003542139083)) (node (lf 3522833) (lf 801731996492890150) (lf 3522833) (lf 3522833))) (node (node (lf 10403094669) (lf 1135002771930857496) (lf 10403094669) (lf 10403094669)) (node (lf 532543) (lf 114362027737124) (lf 532543) (lf 532543)) (node (lf 16040911015) (lf 801717706465624076) (lf 16040911015) (lf 16040911015)) (node (lf 3359055) (lf 909834881834975280) (lf 3359055) (lf 3359055))) (node (node (lf 88859811120682653817520134) (lf 8043744278822639026216) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8634058124478159274122) (lf 122607492726834) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1990867) (lf 936830091722620948) (lf 1990867) (lf 1990867)) (node (lf 878301992559493136) (lf 846777891995222072) (lf 878301992559493136) (lf 878301992559493136))))) (node (node (node (node (lf 1335431) (lf 100066497314840) (lf 8117513249515194957880) (lf 1335431)) (node (lf 26940786663433) (lf 7822284274044454305838) (lf 26940786663433) (lf 26940786663433)) (node (lf 7315628045) (lf 1004418178241675324) (lf 7315628045) (lf 7315628045)) (node (lf 2023543) (lf 828743702276407316) (lf 2023543) (lf 2023543))) (node (node (lf 13624270987) (lf 981890282822516800) (lf 13624270987) (lf 13624270987)) (node (lf 11216124835161333678120) (lf 9150666037728258162766) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 6241820741) (lf 7748299118475156291592) (lf 6241820741) (lf 6241820741)) (node (lf 2023615) (lf 945853783786012708) (lf 2023615) (lf 2023615))) (node (node (lf 12013707411) (lf 7084387473004291375120) (lf 12013707411) (lf 12013707411)) (node (lf 66524816023593) (lf 945860934504169484) (lf 66524816023593) (lf 66524816023593)) (node (lf 16980353243) (lf 666609713080860684) (lf 16980353243) (lf 16980353243)) (node (lf 3227943) (lf 7748515307749944885286) (lf 3227943) (lf 3227943))) (node (node (lf 990895282450497676) (lf 1080977167783411736) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 1153027620231119008) (lf 1004413778718703654) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 15772246187) (lf 7748515293456293724172) (lf 15772246187) (lf 15772246187)) (node (lf 3473761) (lf 990907372917112880) (lf 3473761) (lf 3473761)))) (node (node (node (lf 2483200005) (lf 878304193193394216) (lf 8117477222917199183932) (lf 2483200005)) (node (lf 101716168335497) (lf 9150548926545760272430) (lf 101716168335497) (lf 101716168335497)) (node (lf 131405532717255) (lf 1004418178912763974) (lf 131405532717255) (lf 131405532717255)) (node (lf 8121147497) (lf 882786898073387028) (lf 8121147497) (lf 8121147497))) (node (node (lf 5301739535) (lf 963886881576763476) (lf 5301739535) (lf 5301739535)) (node (lf 8929061901273685835922) (lf 9150666044325327929434) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 7986667591) (lf 6789149491433807593480) (lf 7986667591) (lf 7986667591)) (node (lf 17249050873) (lf 990895278289027108) (lf 17249050873) (lf 17249050873))) (node (node (lf 3691192343) (lf 8855401004873196158992) (lf 3691192343) (lf 3691192343)) (node (lf 67623924949035) (lf 882810540257738772) (lf 67623924949035) (lf 67623924949035)) (node (lf 106994141370981130044981282) (lf 801717702841630732) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3391797) (lf 7674692304856976687146) (lf 3391797) (lf 3391797))) (node (node (lf 1826971) (lf 6862972514117985091624) (lf 1826971) (lf 1826971)) (node (lf 12027664488512300269574) (lf 107764957872176) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16040911023) (lf 936825695555420172) (lf 16040911023) (lf 16040911023)) (node (lf 3375473) (lf 7305793456577180106802) (lf 3375473) (lf 3375473)))) (node (node (node (lf 10134560903) (lf 878307492130979886) (lf 909834884116725828) (lf 10134560903)) (node (lf 8633913991695749628042) (lf 8855392018564662329398) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 7583965201) (lf 122609505992784) (lf 7583965201) (lf 7583965201)) (node (lf 16846250203) (lf 945837292856688660) (lf 16846250203) (lf 16846250203))) (node (node (lf 18143082815497) (lf 819734300642705424) (lf 18143082815497) (lf 18143082815497)) (node (lf 93694038668630720082395158) (lf 882810539452432392) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 991257) (lf 7305712368694143107080) (lf 991257) (lf 991257)) (node (lf 3383707) (lf 111057654333476) (lf 3383707) (lf 3383707))) (node (node (lf 1269787) (lf 981877083783626776) (lf 1269787) (lf 1269787)) (node (lf 68723839311931) (lf 12818186276) (lf 68723839311931) (lf 68723839311931)) (node (lf 7315726437) (lf 828739301008605196) (lf 7315726437) (lf 7315726437)) (node (lf 3195205) (lf 909828284765110320) (lf 3195205) (lf 3195205))) (node (node (lf 12953329809) (lf 7822284270745919422504) (lf 12953329809) (lf 12953329809)) (node (lf 13960265864) (lf 882803388063408178) (lf 13960265864) (lf 13960265864)) (node (lf 140753663541456) (lf 81371108507668) (lf 140753663541456) (lf 140753663541456)) (node (lf 3359103) (lf 7748569357542543196210) (lf 3359103) (lf 3359103)))) (node (node (node (lf 11342520455) (lf 1080963977066709046) (lf 936859780147445834) (lf 11342520455)) (node (lf 855780147877691534) (lf 9150539929242110165056) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 133605361361107) (lf 6789032397843495747592) (lf 133605361361107) (lf 133605361361107)) (node (lf 1056891) (lf 101158828245028) (lf 1056891) (lf 1056891))) (node (node (lf 114909770817673) (lf 8855193839290336739344) (lf 114909770817673) (lf 114909770817673)) (node (lf 3825655849) (lf 105012755988492) (lf 3825655849) (lf 3825655849)) (node (lf 9224371956933029675210) (lf 7231970428395444469768) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3293461) (lf 891803990382477350) (lf 3293461) (lf 3293461))) (node (node (lf 14832328845) (lf 1080963973643681816) (lf 14832328845) (lf 14832328845)) (node (lf 1581247) (lf 120959097602084) (lf 1581247) (lf 1581247)) (node (lf 1108016365720617126) (lf 7453313345080875483148) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3490127) (lf 107759119401008) (lf 3490127) (lf 3490127))) (node (node (lf 100616656707719) (lf 8855419032465845207080) (lf 100616656707719) (lf 100616656707719)) (node (lf 5436432397) (lf 882810542673657912) (lf 5436432397) (lf 5436432397)) (node (lf 16846315731) (lf 81371108605972) (lf 16846315731) (lf 16846315731)) (node (lf 927831143100301328) (lf 7674728341350577111096) (lf 927831143100301328) (lf 927831143100301328)))))) (node (node (node (node (node (lf 548869) (lf 981891930814890000) (lf 7453376419664914595896) (lf 548869)) (node (lf 6715398561535624495238) (lf 7084369475098456277038) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 6241738765) (lf 1004417078461595704) (lf 6241738765) (lf 6241738765)) (node (lf 16980533461) (lf 7748434233061047418900) (lf 16980533461) (lf 16980533461))) (node (node (lf 756683911430455428) (lf 864793393975787578) (lf 111057923014730) (lf 756683911430455428)) (node (lf 35737416622121) (lf 9298122889031309770816) (lf 35737416622121) (lf 35737416622121)) (node (lf 8929206034056162730178) (lf 630578721601978376) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 2105595) (lf 114354578391076) (lf 2105595) (lf 2105595))) (node (node (lf 936836693155233928) (lf 7084333429808762830864) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 66524816023607) (lf 860285394758287372) (lf 66524816023607) (lf 66524816023607)) (node (lf 1810525) (lf 846751503984590856) (lf 1810525) (lf 1810525)) (node (lf 3408159) (lf 7305712385186817523750) (lf 3408159) (lf 3408159))) (node (node (lf 12684894349) (lf 981886979388424216) (lf 12684894349) (lf 12684894349)) (node (lf 96716463925156082222497824) (lf 14966161444) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 13282160193960349040680) (lf 828739304498331660) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3293523) (lf 990900775847247920) (lf 3293523) (lf 3293523)))) (node (node (node (lf 1335443) (lf 113262784528408) (lf 7305793462074738245692) (lf 1335443)) (node (lf 31339370061861) (lf 9298023799943902789678) (lf 31339370061861) (lf 31339370061861)) (node (lf 44535523139655) (lf 909834889686761540) (lf 44535523139655) (lf 44535523139655)) (node (lf 16712130803) (lf 7674692292762348781588) (lf 16712130803) (lf 16712130803))) (node (node (lf 1155085) (lf 1116999922857476160) (lf 1155085) (lf 1155085)) (node (lf 7717969971) (lf 9150548947436481200212) (lf 7717969971) (lf 7717969971)) (node (lf 14832804051) (lf 74770012209160) (lf 14832804051) (lf 14832804051)) (node (lf 2105473) (lf 882806686598234148) (lf 2105473) (lf 2105473))) (node (node (lf 14161240211) (lf 7896071233846752313360) (lf 14161240211) (lf 14161240211)) (node (lf 136901614297257) (lf 105012756578316) (lf 136901614297257) (lf 136901614297257)) (node (lf 1827023) (lf 6936642381429482881036) (lf 1827023) (lf 1827023)) (node (lf 3195179) (lf 909818391173873702) (lf 3195179) (lf 3195179))) (node (node (lf 221199) (lf 1117009263874179096) (lf 221199) (lf 221199)) (node (lf 1614019) (lf 122606687420454) (lf 1614019) (lf 1614019)) (node (lf 1957999) (lf 7674737324360576057356) (lf 1957999) (lf 1957999)) (node (lf 3195235) (lf 7248609328) (lf 3195235) (lf 3195235)))) (node (node (node (lf 13221568645) (lf 927848736896958504) (lf 936852083834486844) (lf 13221568645)) (node (lf 1400875) (lf 9150666020136072118318) (lf 1400875) (lf 1400875)) (node (lf 8781650092566125265038) (lf 108864469827654) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 140754200477880) (lf 891794097328144404) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 9731956871) (lf 1117010368419266646) (lf 9731956871) (lf 9731956871)) (node (lf 4094058517) (lf 1004379691844468744) (lf 4094058517) (lf 4094058517)) (node (lf 1108007568553951382) (lf 828737101985349640) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 17248952513) (lf 936856480001851428) (lf 17248952513) (lf 17248952513))) (node (node (lf 14429642899) (lf 9298140877041540218896) (lf 14429642899) (lf 14429642899)) (node (lf 138001394393267) (lf 1004413777510744084) (lf 138001394393267) (lf 138001394393267)) (node (lf 1876131) (lf 936825693676011532) (lf 1876131) (lf 1876131)) (node (lf 3506487) (lf 828760191729549360) (lf 3506487) (lf 3506487))) (node (node (lf 1826959) (lf 9150368779262130241576) (lf 1826959) (lf 1826959)) (node (lf 13893165191) (lf 122609103093808) (lf 13893165191) (lf 13893165191)) (node (lf 62129856913457) (lf 81367081975828) (lf 62129856913457) (lf 62129856913457)) (node (lf 3252619) (lf 882803390479368242) (lf 3252619) (lf 3252619)))) (node (node (node (lf 11208417415) (lf 1080959579020197934) (lf 945863681135755332) (lf 11208417415)) (node (lf 1540236) (lf 9150449853951027707962) (lf 1540236) (lf 1540236)) (node (lf 16174948497) (lf 122609640210514) (lf 16174948497) (lf 16174948497)) (node (lf 68726792364093) (lf 828753594659684388) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 82209907356971112272592904) (lf 963849490866044944) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 135802102669491) (lf 1004413776705437704) (lf 135802102669491) (lf 135802102669491)) (node (lf 67626206978123) (lf 801715507442368520) (lf 67626206978123) (lf 67626206978123)) (node (lf 3293449) (lf 114356457701412) (lf 3293449) (lf 3293449))) (node (node (lf 1532059) (lf 837765192095219736) (lf 1532059) (lf 1532059)) (node (lf 1548475) (lf 105015977410596) (lf 1548475) (lf 1548475)) (node (lf 6778560549) (lf 945832893065068556) (lf 6778560549) (lf 6778560549)) (node (lf 3211591) (lf 101162317971504) (lf 3211591) (lf 3211591))) (node (node (lf 1368227) (lf 9298023796645367906344) (lf 1368227) (lf 1368227)) (node (lf 129207314800843) (lf 909832140035276850) (lf 129207314800843) (lf 129207314800843)) (node (lf 17181843664) (lf 7231889370199221420052) (lf 17181843664) (lf 17181843664)) (node (lf 3539327) (lf 945853785262669874) (lf 3539327) (lf 3539327))))) (node (node (node (node (lf 1106053) (lf 1116999919636250640) (lf 7674755362948341383224) (lf 1106053)) (node (lf 8486322024707295297670) (lf 7084387489496965791790) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5436383245) (lf 105015709335608) (lf 5436383245) (lf 5436383245)) (node (lf 16980418773) (lf 6936804515414115024916) (lf 16980418773) (lf 16980418773))) (node (node (lf 2885902347) (lf 1116999922454822970) (lf 990906274479308880) (lf 2885902347)) (node (lf 62126769446959) (lf 9150666030031676768320) (lf 62126769446959) (lf 62126769446959)) (node (lf 8929206034056095482002) (lf 6567707497755597504520) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 2105535) (lf 7248150564) (lf 2105535) (lf 2105535))) (node (node (lf 5570207763) (lf 8855220860888101011472) (lf 5570207763) (lf 5570207763)) (node (lf 4362543145) (lf 1004406080392364044) (lf 4362543145) (lf 4362543145)) (node (lf 8389369947) (lf 891787499989942280) (lf 8389369947) (lf 8389369947)) (node (lf 3178789) (lf 828753598149492774) (lf 3178789) (lf 3178789))) (node (node (lf 14832279693) (lf 954868679756480536) (lf 14832279693) (lf 14832279693)) (node (lf 106115557171361) (lf 1004400584578973734) (lf 106115557171361) (lf 106115557171361)) (node (lf 1925227) (lf 7674692288364302270476) (lf 1925227) (lf 1925227)) (node (lf 3391835) (lf 990902974870536240) (lf 3391835) (lf 3391835)))) (node (node (node (lf 872488965) (lf 119859854393368) (lf 8117450201319434911804) (lf 872488965)) (node (lf 57728185999397) (lf 9298086850338686091310) (lf 57728185999397) (lf 57728185999397)) (node (lf 12322920481182758518798) (lf 107764958167108) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 16577880279) (lf 846758101054357524) (lf 16577880279) (lf 16577880279))) (node (node (lf 9731940491) (lf 981897979403911246) (lf 9731940491) (lf 9731940491)) (node (lf 133603213631667) (lf 9298239993616737894484) (lf 133603213631667) (lf 133603213631667)) (node (lf 14832804037) (lf 882780298319003656) (lf 14832804037) (lf 14832804037)) (node (lf 8658067521) (lf 101162049536036) (lf 8658067521) (lf 8658067521))) (node (node (lf 1677893637) (lf 7822347307946563190800) (lf 1677893637) (lf 1677893637)) (node (lf 136352328261814) (lf 860280997248581652) (lf 136352328261814) (lf 136352328261814)) (node (lf 843877) (lf 7674512144379207122956) (lf 843877) (lf 843877)) (node (lf 3359023) (lf 936839988938145830) (lf 3359023) (lf 3359023))) (node (node (lf 1319063) (lf 1117010363385823256) (lf 1319063) (lf 1319063)) (node (lf 1613893) (lf 891817740988891178) (lf 1613893) (lf 1613893)) (node (lf 16175194347) (lf 7748542315054057996300) (lf 16175194347) (lf 16175194347)) (node (lf 3178857) (lf 828760194950823986) (lf 3178857) (lf 3178857)))) (node (node (node (lf 882786900221427845) (lf 1080971124227833896) (lf 103361341620284) (lf 882786900221427845)) (node (lf 12550791339) (lf 7822284278442500816950) (lf 12550791339) (lf 12550791339)) (node (lf 7583965263) (lf 1004423676739420234) (lf 7583965263) (lf 7583965263)) (node (lf 8255135803) (lf 909808495569223700) (lf 8255135803) (lf 8255135803))) (node (node (lf 13892706443) (lf 1117012567442522202) (lf 13892706443) (lf 13892706443)) (node (lf 3825508373) (lf 122604673597448) (lf 3825508373) (lf 3825508373)) (node (lf 5839167513) (lf 936823494652854280) (lf 5839167513) (lf 5839167513)) (node (lf 3195139) (lf 107759387836452) (lf 3195139) (lf 3195139))) (node (node (lf 963870385950048390) (lf 783718697226534936) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 138001260044443) (lf 105013293416468) (lf 138001260044443) (lf 138001260044443)) (node (lf 1892515) (lf 76973061996556) (lf 1892515) (lf 1892515)) (node (lf 3375425) (lf 936846584397054000) (lf 3375425) (lf 3375425))) (node (node (lf 4362346521) (lf 8855256902879259574312) (lf 4362346521) (lf 4362346521)) (node (lf 14027382981) (lf 122610311200816) (lf 14027382981) (lf 14027382981)) (node (lf 62129722499121) (lf 882786895388770324) (lf 62129722499121) (lf 62129722499121)) (node (lf 3219847) (lf 8117459203021131530290) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1122313) (lf 1135002774548742190) (lf 909835983359918150) (lf 1122313)) (node (lf 61026049810471) (lf 9150566947541339553850) (lf 61026049810471) (lf 61026049810471)) (node (lf 63228026216531) (lf 122610311331932) (lf 63228026216531) (lf 63228026216531)) (node (lf 114852675792889672121417788) (lf 936839987327189028) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 82209907429036952849055752) (lf 1134986279256260624) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 7010591510958326464662) (lf 1004423672310235144) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12765696388745191374874) (lf 7305739390291907379208) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 3375377) (lf 120953527566372) (lf 3375377) (lf 3375377))) (node (node (lf 12550627467) (lf 963865983540641816) (lf 12550627467) (lf 12550627467)) (node (lf 16980123837) (lf 122608834625572) (lf 16980123837) (lf 16980123837)) (node (lf 7047274535) (lf 6789203536828359393292) (lf 7047274535) (lf 7047274535)) (node (lf 3375437) (lf 945859281344233520) (lf 3375437) (lf 3375437))) (node (node (lf 1368103) (lf 8855392010868080934952) (lf 1368103) (lf 1368103)) (node (lf 981897982089117834) (lf 990896933328093234) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7718199347) (lf 882786895388868628) (lf 7718199347) (lf 7718199347)) (node (lf 783715955024183312) (lf 7231970454783723536440) (lf 783715955024183312) (lf 783715955024183312))))) (node (node (node (node (lf 1597573) (lf 107213658325016) (lf 8117504242315940200504) (lf 1597573)) (node (lf 22542605918217) (lf 9150422825756193669166) (lf 22542605918217) (lf 22542605918217)) (node (lf 7315628101) (lf 1004410481660166204) (lf 7315628101) (lf 7315628101)) (node (lf 136355684057300) (lf 7674674278363839266836) (lf 136355684057300) (lf 136355684057300))) (node (node (lf 11476770955) (lf 954870336271843392) (lf 115455969525842) (lf 11476770955)) (node (lf 62125695639569) (lf 8855392031758801862734) (lf 62125695639569) (lf 62125695639569)) (node (lf 5704933397) (lf 7305577260705321746440) (lf 5704933397) (lf 5704933397)) (node (lf 2056383) (lf 891810587452260388) (lf 2056383) (lf 2056383))) (node (node (lf 82814444134824463330082835) (lf 7822239221555506102288) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 8120639529) (lf 1004411577950584844) (lf 8120639529) (lf 8120639529)) (node (lf 8389369941) (lf 990866691792273416) (lf 8389369941) (lf 8389369941)) (node (lf 3326245) (lf 846767996659007526) (lf 3326245) (lf 3326245))) (node (node (lf 990879889287708812) (lf 1116998268757737496) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 1153027620231151800) (lf 882810541465698342) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16040943787) (lf 7305793435686459179020) (lf 16040943787) (lf 16040943787)) (node (lf 3375457) (lf 990906273405468720) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1409392645) (lf 138551552344088) (lf 7674737350748855124028) (lf 1409392645)) (node (lf 57727649128457) (lf 9150539919346505515054) (lf 57727649128457) (lf 57727649128457)) (node (lf 131405666967751) (lf 1004413780866187334) (lf 131405666967751) (lf 131405666967751)) (node (lf 16577650871) (lf 7748515297854340235284) (lf 16577650871) (lf 16577650871))) (node (node (lf 1155205) (lf 1135020366734786638) (lf 1155205) (lf 1155205)) (node (lf 1089973376620322978) (lf 9150666042126304673878) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 990909030104334484) (lf 74774038741000) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1056881) (lf 909830483788398628) (lf 1056881) (lf 1056881))) (node (node (lf 14295408773) (lf 7896161305839299887120) (lf 14295408773) (lf 14295408773)) (node (lf 1531963) (lf 860288693830090772) (lf 1531963) (lf 1531963)) (node (lf 942183) (lf 666609717912698892) (lf 942183) (lf 942183)) (node (lf 3211569) (lf 882798990016774186) (lf 3211569) (lf 3211569))) (node (node (lf 1269911) (lf 1117024657037197336) (lf 1269911) (lf 1269911)) (node (lf 1026937276495052932) (lf 105015306240048) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16040943823) (lf 7748569336651822268428) (lf 16040943823) (lf 16040943823)) (node (lf 3342697) (lf 7748479285549995622450) (lf 3342697) (lf 3342697)))) (node (node (node (lf 4764852231) (lf 819750800632234030) (lf 7748542345840383574084) (lf 4764852231)) (node (lf 15772115115) (lf 9298023804341949300790) (lf 15772115115) (lf 15772115115)) (node (lf 62127843434513) (lf 122609103372362) (lf 62127843434513) (lf 62127843434513)) (node (lf 16980598971) (lf 936830093601931284) (lf 16980598971) (lf 16980598971))) (node (node (lf 7600842263877932630150) (lf 1135043458626453624) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 30239992635415) (lf 1004400582565707784) (lf 30239992635415) (lf 30239992635415)) (node (lf 991317) (lf 74774038839304) (lf 991317) (lf 991317)) (node (lf 3326211) (lf 936859778536783908) (lf 3326211) (lf 3326211))) (node (node (lf 3825410069) (lf 927833887449874456) (lf 3825410069) (lf 3825410069)) (node (lf 9224227823600260169882) (lf 105014500835364) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1990851) (lf 747674510937079820) (lf 1990851) (lf 1990851)) (node (lf 3522881) (lf 846777889042399280) (lf 3522881) (lf 3522881))) (node (node (lf 532513) (lf 8855274917277769089064) (lf 532513) (lf 532513)) (node (lf 13960265924) (lf 860288695843356722) (lf 13960265924) (lf 13960265924)) (node (lf 111225898279995991998988336) (lf 945837291111481364) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (node (lf 3441021) (lf 7748542335944778924082) (lf 3441021) (lf 3441021)))) (node (node (node (lf 9740061028098951421956) (lf 927841589735833654) (lf 108858899759174) (lf 9740061028098951421956)) (node (lf 96218744414351) (lf 9150512907644345892928) (lf 96218744414351) (lf 96218744414351)) (node (lf 120410953392339) (lf 630578717038575624) (lf 120410953392339) (lf 120410953392339)) (node (lf 17249050813) (lf 936842186350477348) (lf 17249050813) (lf 17249050813))) (node (node (lf 88520417976457) (lf 7600815242275805528080) (lf 88520417976457) (lf 88520417976457)) (node (lf 9076653868811560468630) (lf 122604674187272) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 121510733373595) (lf 8117396129536604045320) (lf 121510733373595) (lf 121510733373595)) (node (lf 3391763) (lf 828753594659766310) (lf 3391763) (lf 3391763))) (node (node (lf 12684845205) (lf 864791188308672536) (lf 12684845205) (lf 12684845205)) (node (lf 516155) (lf 122609505796132) (lf 516155) (lf 516155)) (node (lf 16577781959) (lf 801717706734059532) (lf 16577781959) (lf 16577781959)) (node (lf 3408207) (lf 936856480001851440) (lf 3408207) (lf 3408207))) (node (node (lf 100617059377319) (lf 8855401018067335692328) (lf 100617059377319) (lf 100617059377319)) (node (lf 5436432453) (lf 105015306715186) (lf 5436432453) (lf 5436432453)) (node (lf 1990835) (lf 945837291111579668) (lf 1990835) (lf 1990835)) (node (lf 837759150552727568) (lf 846777892263657528) (lf 837759150552727568) (lf 837759150552727568))))) (node (node (node (node (lf 1597575) (lf 107214597963800) (lf 945857084065988664) (lf 1597575)) (node (lf 57727649128487) (lf 7896071250339426730030) (lf 57727649128487) (lf 57727649128487)) (node (lf 12249124504285802479684) (lf 1004423675799896124) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 8121147479) (lf 828743702544842772) (lf 8121147479) (lf 8121147479))) (node (node (lf 11476885643) (lf 981891934036115520) (lf 11476885643) (lf 11476885643)) (node (lf 11216124826914795094032) (lf 9298239990318203011150) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 6241820693) (lf 8117233999950018412552) (lf 6241820693) (lf 6241820693)) (node (lf 1958111) (lf 990889780730806308) (lf 1958111) (lf 1958111))) (node (node (lf 14161191059) (lf 7822257235954015617040) (lf 14161191059) (lf 14161191059)) (node (lf 66524816023577) (lf 1004418175020449804) (lf 66524816023577) (lf 66524816023577)) (node (lf 16980353237) (lf 6124985642184786214924) (lf 16980353237) (lf 16980353237)) (node (lf 3309863) (lf 8117450189224807006246) (lf 3309863) (lf 3309863))) (node (node (lf 990895282853150860) (lf 1117005965339246616) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 565315) (lf 1004417077253636134) (lf 565315) (lf 565315)) (node (lf 1126030764498567338) (lf 8117450174931155845132) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3490145) (lf 115455700910128) (lf 3490145) (lf 3490145)))) (node (node (node (lf 4630683653) (lf 864783491727163427) (lf 909830485801779260) (lf 4630683653)) (node (lf 12349415590) (lf 9298122879135705120814) (lf 12349415590) (lf 12349415590)) (node (lf 113813078204559) (lf 990900782491205702) (lf 113813078204559) (lf 113813078204559)) (node (lf 8121032761) (lf 7453376399873705295892) (lf 8121032761) (lf 8121032761))) (node (node (lf 5301723147) (lf 1117009268907638868) (lf 5301723147) (lf 5301723147)) (node (lf 4094107699) (lf 9298239996915272777818) (lf 4094107699) (lf 4094107699)) (node (lf 135804116164807) (lf 6936723444023752441864) (lf 135804116164807) (lf 135804116164807)) (node (lf 17249050865) (lf 103361072824356) (lf 17249050865) (lf 17249050865))) (node (node (lf 3691175955) (lf 9150548910053085855760) (lf 3691175955) (lf 3691175955)) (node (lf 94905178124558541550665770) (lf 1004410478975811604) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1892581) (lf 828739301008506892) (lf 1892581) (lf 1892581)) (node (lf 3424565) (lf 7453367404769078444074) (lf 3424565) (lf 3424565))) (node (node (lf 1237135) (lf 7084333443002902364200) (lf 1237135) (lf 1237135)) (node (lf 12027736546106338197510) (lf 122608700391472) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16040714415) (lf 945832894810177548) (lf 16040714415) (lf 16040714415)) (node (lf 3457393) (lf 7453367409167124955186) (lf 3457393) (lf 3457393)))) (node (node (node (lf 11208302727) (lf 927837191689322542) (lf 8117504248913009967172) (lf 11208302727)) (node (lf 12684976269) (lf 9150666024534118629430) (lf 12684976269) (lf 12684976269)) (node (lf 7583965201) (lf 122609506025552) (lf 7583965201) (lf 7583965201)) (node (lf 16846250171) (lf 990873288862040084) (lf 16846250171) (lf 16846250171))) (node (node (lf 26939175837705) (lf 837748699420622864) (lf 26939175837705) (lf 26939175837705)) (node (lf 93696104730989123407855638) (lf 1004410478170505224) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1549304248285167640) (lf 7453286321284087955464) (lf 1549304248285167640) (lf 1549304248285167640)) (node (lf 3178761) (lf 111057922768932) (lf 3178761) (lf 3178761))) (node (node (lf 3959644179) (lf 1080956277062172696) (lf 3959644179) (lf 3959644179)) (node (lf 8389107771) (lf 14965669924) (lf 8389107771) (lf 8389107771)) (node (lf 7047258181) (lf 882782497342357516) (lf 7047258181) (lf 7047258181)) (node (lf 3260741) (lf 936849882931986480) (lf 3260741) (lf 3260741))) (node (node (lf 303139) (lf 7896071247040891846696) (lf 303139) (lf 303139)) (node (lf 13960249480) (lf 882810542271004722) (lf 13960249480) (lf 13960249480)) (node (lf 17181843694) (lf 7231871355800711905300) (lf 17181843694) (lf 17181843694)) (node (lf 3383707) (lf 8117504239017405317170) (lf 3383707) (lf 3383707)))) (node (node (node (lf 92918464454789) (lf 1080971125167358006) (lf 936859780415881290) (lf 92918464454789)) (node (lf 1071961176664260774) (lf 9298113881832055013440) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 120410819158163) (lf 6936606350433440595976) (lf 120410819158163) (lf 120410819158163)) (node (lf 1056879) (lf 103358119936036) (lf 1056879) (lf 1056879))) (node (node (lf 720655664502898824) (lf 9150341744470226436112) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 3825655833) (lf 122604942032908) (lf 3825655833) (lf 3825655833)) (node (lf 8191345281055680184474) (lf 7305757404690416893960) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3326229) (lf 936839987327270950) (lf 3326229) (lf 3326229))) (node (node (lf 14832607387) (lf 1116992771199516696) (lf 14832607387) (lf 14832607387)) (node (lf 1564859) (lf 122610311200804) (lf 1564859) (lf 1564859)) (node (lf 62129454243881) (lf 7674674273965792755724) (lf 62129454243881) (lf 62129454243881)) (node (lf 3539279) (lf 107759387836464) (lf 3539279) (lf 3539279))) (node (node (lf 127005875314855) (lf 9298140890235679752232) (lf 127005875314855) (lf 127005875314855)) (node (lf 6241738821) (lf 1004410481391730744) (lf 6241738821) (lf 6241738821)) (node (lf 16846315699) (lf 7231925398996240449556) (lf 16846315699) (lf 16846315699)) (node (lf 954852740864573456) (lf 7748515317645549535288) (lf 954852740864573456) (lf 954852740864573456)))))))
set_option maxRecDepth 524288 in
private def p30814 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe661be8398872b0df41ca45058a461412280c5230a0113fe29184fe8a07148c28150b5875642d28c9c3a9232545d61d69174a29b076c8a650ed8a4a43b2880c1eb220143be1c090eea1b3013486c51a98086021a8d3c79b0e031f2c3804281840e08342ba8280a34b188c1ed51a384fa034406480868e0f1c1c0d551a1807e0ec28cfc54b0c251c8e3e587228e8b1f2c3a2519d80c607228cdc5b50bbd46660b38194a32f076c1cd519580be01ac1ed519380d615ec1e650a981a2033401543b1873e0ec20b7c16f2151122e1d6848aa32316c42d7855aa31f058c01547c98f961f2240bd18f102e0c7c422518f86420c74412518d80be0114043448b8c02122a8c5c5250c660f2426451898a4a188c8bb86330991122e094848aa30f0f6c1ef84310799461642888a7063620d28c1c3ab0b3a156a1a9c37f06a546062c8808b0a7a092c3d6872d8e9a1cb200fc11f0919005e00b801f010d45fe8b99176a2fb006c043517b8926127476451798d1619ea8bbc05f041945d62918525090d45ce2bc85750d4945c61488a24a2df195c1a951058d7e44128b6c3ad091545ae2b680550b1201d48b4c7b50dcf1e543735167817609ca1aac37f06a945961bf865706a9458e0b3819aa2c31aa4336515f83b202d4082428387060a0a8aec37d03b60e528adc55f0b11456613f91578b7a16e42ad44df8976137a8a9c1e30116093221bc3df07b610dc1e64db19b62454c6cf84011b85454e6d8915307fe368a8aac55f0761454e2028db19b6a36c420b8d98a18b37ac0aa8cc68f531a4434386468ec31aac336472f880e100c835472b83c6024412647298f2a1d8237ec7950df91c763b186ff8e9a1bfa378c5490a96198a311c57b218904fe22f81d50d6e16ac1bd80bb066e1e5c3ce87df0f821c1439787dd0de21efc8a8827301d603b42eb85d9048e15bc029808b005e16442ae824d0e561ca43ca87c70daa1ea438e800d0a7a07d409f862303561a140ae864906a945462d5837b052202ec138514f819204128a6c37122971b041cd51498d5e0e228a3c6b708be14b28a2c1dd0735450e05890a100c600aa8a0c7250e1d44fe89486bd0d491cee1d485270a4a0f32084c7cd0e75040e08481b1020544f61458295120d44ee094848e85bf0de416f51398dc21d72884c375221144de1d4806501aa0f3288ac3a90a4e44545cf513585c64312899c4cd09a626a2898c09907dd44be0b4816507dd44b629290cd0056058c0e4512b8fbe1cba894c6530ca2156a893ce871dfe085c66751258b2a1702105c1e70415448e04c83f0a18b079c86251219f3610047c6439d86fa1b14192839ca23736b4831911b20a936b66d68403080236f26d6d07f083636b2011c59907e20fb401186590ab5447e1be839ca23b195428e867aa23710242008d9aa23316ac14585d8a1cb149c06a90e4a22f02641f9444587520a0c222911580d60f32889d11320c610646de5113882e10746cd51119b72423c20d905ea21f075c884910d8a5a1d543cfc7a10f3d442e0ee8106a213075c1c651078c9e05841a051058b5e1a92881c52306fe198435251018c0204a415c419f8be2156c3148616833b06740d6819ea1ff15c402c83c0a1fb085c87dc1ed21f301cc87bc7110dc31f3c37050f5846207b2879c6cd0eb543c611581ec8f731f1c3dc50ef8c6e053417950ed8c6e053426350eb8b66178a874c1b1035e0a0c34c82f4a1cf16d414145e78756439a2f0c5e10d16179a873c59d01460fc286fc5350b0d046e08d811903911c662b780050b12437c38c50e58b7e1112871c3830501438629385bf089142860ba81810162072408c81e7005605d40c090a0a17301a4015476b83d642e2390c52708891b6636c87208e3f1c7c3b2c7950ed51b363668764800b0014000856f03e5437e3e687ae8ee71f043b950d9874e4362392c7cd0e49437600280030b22092a3c2c4051ef51b4e3698784800f001c00087b18ada0efa368c6d10f611d9e3688766a1b70f3c6b0471b8f9e1c6a86cc569096a0eda13ec38304f91c9e38d87cf0e4d435e3e68718a1ab074422d80710a5a434e07790d18f3a433e3e086f0a19b051c0a5802aa19705240a2802a87370df41cd50c98caa05a428050c781760a3407650c580d6083236ec36503b60e6a1c5c37507151b6e2d584590d6e02ec0ea852d0f2e1e7436e86db0f1a1bc43df84f101d6430e20485d6a183047415c407980f201fc015461b8d1e1a2c12882808c2b186c2a1861494ab295418982fb061e274252ad0c114aa0bf44f250c186020c5c4e5497f92fe430418c830112ed43064bf8a5505fe265a4bfc31305f60c444bf50bf89b2135c26689aea17b124c24e8ffea177174c2e79024a17304742fb82b8a16f06bc0db819aa16b05940b483f2a16742cc80a841b1ff542ce2048403200942c620d9028a15f079c00f854d041d42b60d881b9033542ae171832e83db077c0f642af83ce152c157820ea1531a3c343825506a9202e347868702ce0d4a3f8c7f111461fec148885c8fe31fc4434828d1015429e14782991209429685285cf0b963dc2852cf730ba6413a3f8c28f05321fc2851c0632143019c0e4509f851e0a64488509d80960eda72cc495093a396263bcc77213a00bc0198d1ca13b31dc645803918e931de0188037007a31da84dc1d70711) (ReplayFast.packedGroup 6 0x472635691c8a4cb459c2965263850607e41018330a4c342a4141525f875a0eac27f525d89a62aca92dc0d50505496631282de8e0b1c143bf5187a30e03b2537c64d0c9629ba92bc323223e1a243459252a4ab0944871525183ee09fc13e869924a1494e0fb828324a306fc17a524f88ee43b28fcc36323f1461606a9184a49b1b443ae524b8d2e19ea8c7c527088e07241e3918ea493197c12b8354a4370dfc90d5247808a44f40155245a27a021a8dac1d72369490e08e8138a24344847bb52418a82154430b523784aa48da902d205085948fe3c78798a47b46ec8d6523b80e203b291cc0bd01d547f68f783b087b301bc1ec51f9a3fa093c1cd81ad036247e291bc2ad005548ce0ec80b5246548d61279164a467021407f416582c60594015514b83ba452a918c169033548be3c78776a45b059c8b2522b82c604d40cc52298d121a4433d52279ad2357c1ff8d62a44b1afc2ef522388063dfa910c62f0d49487e1f1921d8b5a10b290dc65b06a617ee2fd86a4a433076c90bc6c7073548562d68270a4271624908c6d10e2147ee0b391faa41f483c20c84071ee9483e7bd84031f1d48362cd825ca417197c1aa51138b46444a904d12b22a2091c1325113817616ac88952078be2185a902d18701d5480e35f919aa40302ec14680eaa3ff1ab429651fd849e1a1c34583550372475a88cc79d0f7e433c3cb912b052e02ec2d591190f960894076413f852204fa8fdc24f23f3475c3498354a3ef02d48ea438b8d5e0e2c33791f58f761d428f9d1f10d12466a8f8c1f705ea06fc873517f8d6e45fc8a351ef8e2e1d8a8f6d12b0ddd47ae32783e309e147a6129859e80ff01fc0598102a3cf432c17a51e5818610ba8f1c6610a09478605980af0055477e86582eea3bb117c14c91b4a36716a48d951db851a02ec8ecc38b237603aa8ebc24f21c547560428102a3a7112c2f051d182c213c28e7c25d04c54736064915ea397017c10551c9a2fe14b28e3c1690a0547160dc8100a387192c27845178a2e405a8e0d12b04e146fe0b986610a05176e1e184470d3213222eac5db0cfe17528dec6b9071546ee3798754a373032487151b78d760e2a8dac6bb221a0e2a8d9c0bd085946c602d8086a35f10346af47c58eae1f128c4c52d0f871e7c3e151878eea1bba8c2c5bf21c51d7e369875ea303192c277517f8cde459e3dd8798a2b3451c86880eca2ab089474651499ece3d6420d8d5ca287076c88f513d80b601740e450d388be434c8a3511583561eaa889c0eb0bae444637a87c4a21f006404351058786132287ec0bd01d943c623385e0a1d316d413f50c78252180415d413f86fe04fa84dc049228511161c18444902f0eac8c347e783c6460236dc5090db50a060f382808fcb0e0c8ac47e383ce45fa3f0c03321f91f7e0f391888fbb0dd488747d5a2264442397c4090e5d1f4e01a91548f9f194c88247cd902e46123e5c37b22cd1f1e14b913c8f830dd48a447b18a4a44523d0c1b321d11e561d087b080470eac01147938ac243c21c6c375071909c61bd8270849b078c126424b83c6092a1e0c1d3218d0eee1d083ba85c30e841e041f586f20b820f0c1e103e907ce0f081f284e70dec13942dd86f20b7219fc377067d09d61bd827485570794155475986ea426a1c4c37507110e1e1ba838688e70e9423943bd87420ef21dfc3a1077d11c61d284708e0b1d6438247578eb21d5a39ac7590e691bd63ac86f483571e840d5477d8f421df23a6c7a10f251bce3d086f28e071e84381400d8e9a003238bc74d0e2d1ba63a686e88dab1e5436a46ed8f2a1bb23c3c7950f0d1efe3e087be8ef71f043bd47318f821cc239fc7cb0e7d045e3ea81168f771f543e9478f8faa1e3a3b8c7d50ee11cf63ea873c8f4b1f7c3d246d78fbe1b5a3c6c7df0f191dd63ef87748e931f7c3a447418fbe1d023c5c7bb0f151ce63e387388dd71f1c37547378f9e1cda386c7cd0e191b2e3e686ca8f031f343c046858fc61a123d6c7e70d091eae3f286848f4f1f8434247a58fba1a1229ec7a70a791c363d2853c8e171eb429e47098f5614f20d5c70b03551c1638681aa8def1c240d546d78e0a06aa08bc6f7022d003636b800c8dab1b5400646cf8d9e0032365c6cb001912c602684b1076d0d061bb834088eb0e9423a4e59894239628bcc69322f145de0f39176a13b0e9c84e518383d2460a8b7c37f22dd007e1d6801ea26b15ec89a514783aa451a8d6c6bb22111cae2c9872aa29f07748a7512f875644ba898c3ab226144ee300913aa22f0eac88b510786ee441a891c3ab224543fe1d090fea1cf0e0c87350c98a3a432213fc38304fd0a161c182848893149c22451ab8756427227ec52309f90ede1d383b687eb0eac1fa43ef87560fba1f6c3ab07d943060f590c08887149c22144418a4e1102223c527088d0bc61c082f085eb0e0417a42f787020bda243c3ad090d0d5e1bf835686a30dfc1a8420d83ce0832104c1e70411083e0f3820e856b07ac15a42b983d60ae2247c3ad091d12261d68488840f079c10344cb8a4a132a264c5250991131e29284c685df0e0417742f387020bca30dc0cd0c351b761bf86dc857b07ac15e42b783d60ada15dc1eb057509760f4825c879b0ea41e643f187560fc21f9c3ab07e512361d6848c8987149426144c58a4a13121cbc37d072d)) (q (ReplayFast.packedGroup 6 0xe8c103820925d2014400c801b0a92152c2b5864704ba0af452a8bab17ae300456c84a9181230ec2f783a109220b843b687690da6003459b84ab25ea3022006c1e306fe0e0c018810d02aa00344c2824912dd0e8e58080a9180a1a7498181c1099212441bf8381042243641d186e515922bc42b684a9095e4c1457484bb021e2d2431d8605056e2b5456685ef0ac211cc2c486d10f052d26564810f09762bb42b692e715aa17bc23987830ece0eec212930115ca138c4d584dd15651b965f380a921b21b941088491095212bc9828b49006201540aa80750dbe1b343c08beb18ca12ec08782e10a6e11ca5f5c56d05c212ec63084d125fd2d2602a82110d3a4c0c0e084c907020df45a78b490ada12ec17086cd0f5e302c31f832f166d1b9602a821109220dfc1c0863b0c0a12a415b86e5169e2d2459a856d097604542f782e108e62d0636987688dcb00c402a815500ea1b943c584df17d60b245bc43a396024c0c6218ae1168230fc30283a316d930fe98184af187e4c140aa838106fa4bfc31f832f18014bfe28489b28db7058432786da98170e0c1be858b147a2a141478c0a980b2f9c34783810d3a0df497183d5047a2ecc6024c3b980212ec6044c0b935e2a1455981590d7614243ee493f927e134c4764bb38c8e25fa5d7c0c303551b3e3b386ce968b01d4597c6e1163b1c440f64b1585922fca3c3c71503d9164e0aa807487470dfc1c082c9056e2f8a054d30303820dfc35081c507021a741c183b7001e0044009802d009a011c0258207041e08442a4854b0ad609741d183f107e6111c23184e1099245b40548af9163a2c5456281550976125c4d040a98d3a0704264916d06fe0e0415e8593074202a45a78ac916562cbc59a8b490ac201540ef808b022a4bfc0f640a987420dfc1c082bd0152022c6058ad505922b32054c3a122da2b4c5d98c0b0976125c05489368b27310c5a08b6d17c630ec2b0810d0bde125c0f684750f0e1c521d1c37f07020af40e0869d260e2d141d1808d26164c246058c43175e2db45f1856103c6164c0f684c90e1e45b438685ef18754c261d1837f07020af40e0869d159a2b4c5788ad503be164c2b084c903da45b4387930915d14c2e1d1837f07020af40e0869d169e2cac5978b350ac2077c2c984c903da45b43878b49261317bc3864c0b80aa0dfc1c082bd18162d6c5b081e3021a1b2c0aa86df00e9302e02a837f07020af40ef8c0b0d9a1b2c170810f021a12e48b68bea98171c3c0f682c90ac22fca5f3d30306fe1a840e283810706112c2238c0b076e003c0088013009a012c10785490a960fc415e930707fa2d165a28b7105922f9a983caf9160e0b2457e52ff8daa1c52605c44b25fe302c98093058d2e06ec25484af0a01302e257852918154c0e1c08383250f15ec035820e9817112c1c08c0b0c464b8c1ee4c0b889607140d9928718d61a3c22592ff0d3a4c0c576823d0c8e302c31f9294a60731ac0dd86970a061a3c22586a10bca2f3407185d312664aec4a1530187020e0c1f683ef0a92006410752ff8d4207141c08383088e0f141e3820ea2a710c42f34ba389e6445a5cbc569095e42725abc7b90b491eb6547830d14a51cd639a87ac96032c045ab4b93804204e25c6c59122a52cb62ae85cd0b192c069738b8d05920b145968b93032206345d18b01083243645cb45858a6a161297ec56d00aa0b8297dc68f0d3a191a97cc56d22b54bde2f792f5822a11ca979c04525e312b4977c11f02714bb62b492eb808e0eda00fc5f5003d4ba61c0837d06554b9e1bf838125cb17dc15b52e387020e0c970c05f040d49ce2d59272a5bf0d843e052dd86ee19343d252db86ba050c31282a505f60b7c3e092d98e821d3a8ecc6b903a60a648ec52d7a3de07b296ac041007a379a969c1e903ce09fa968c6c30bbd17ee2ff85faa59f19343375255805642a492a46db85221b6a966d0e30506094c0fd855aa43b030c90e52cb8d121a642ef52c988c21782963c3b907b54b163cf874d0a5a068427850b98392049c85c52c382e6198428052c1818a031c01552bfa3760e328b2c36922c94af6356850b0a594aee28483e3089a41ea95cc36d07354ade0ea923988aa48e295ac625028607d2959c1dd25630ca4954474b8e8a1d2a957cfa71a3608a477852ad845a3a32955c56707614aa6362911ea54f4a9c11a82271de14a9e747822f1f4d4a9695292a71d5e08a47b252a7846e08c473e52a5998e33e41158caaa54713742698abaa5434334264529f861a04f431081f4a53b0534265529b8c964722842cdb10e5e416420d9084824f049c09181c8a53311dc26151a7a34e056a94bc1cf06c21abc1888388a52b116c2268934a5270dfc0b381c8a5234a444a4845515394a4622f845312694a3e2df80d5088d4a361e88240a4b3050c92c528b87a20912944c18302354a1e0428106a45b0dac91651b783ae46da8e8c64f23a147de22585e1089647dc9415285889a2a72941c45b08b225228b7c16722dd4a062fb8616a4ff4344075523582ce48d293ec0d104060a0a93dc477098d49e602981e0a4b716fc92d527784fa06fc17b5275814e099a939c2910bad1c0e3818746a4e3168c8e451678a26459a937c42d24db1dec3ce526b82c604d40cb5107854a441a934c14d0991459e3b09167228d499e05e80bb1459) (ReplayFast.packedGroup 6 0x1a3433d49b389a226ca5e9cc1117060b2c16782c118422d445fa89af8bee047460444b18d1a14940da852317a6304425889ab253a31b428589b10c1626bc189899106e20e6294ed29d1862149c292899b0a4626ac1f192ab18a54a7625784b0a42b030c90a44b1a60212c42888c6c8963148c2908525036a06f429185271356266c94e83e3164a31cc629841b06e60fb461881950a8212c2980c52513411c7638e8132a5eb085c5c152ab8a46149c8988b25083631ca498c5250a4e116c2268930a4f31adc22f91470f8617625e9c5250d3e1a345e985df13592f4e292927912b61a345e98297052a239c4c8914586da451293cc69f0d1a177c5e985250d3e071c34681b5135a4a74592927915e608f4141896f051e4ae44c8529d8a4e14944cd8523135644c41f18c52a4f3029c0e38525036a01bc07f80df11cd47d60eb86bb0c96142c1b092df165f47d43364077805e037c5978076a44f0b54198520f8922125458f84898a4a148c24451758bea45d2244c11f091148161d6913a962f2c5c8c98b02a38b0ffc20c8b1aa15f19840b9835498e3483c9134c6583ce08fa623c6c30c8d310e9268586987f08dc1d14c3b835a4712611c4dd127d304e02c81f298171a642ee4c0986ce0aea602c65509f92ff62a5820c97ef15241054bf38b3a0fca5f7c55d178a2f8e90881ec8b0b16142d24bdb82d214825c2c52116fb05a42824b7986860aea5b3d0ed05712d862b68055077d2d4e171820c969715bc93c4b3d8ada162259cc2e305712cd631b929c960f0f3403083de95fb159c02081ec95f3084c0f64a4d80824aaa34bc2a725ce293457c82c50d2d2be659a82d117b5293615392e7149a2c1c1648af8949b0a9c59c92e703262bf45268b4b082e2d4a59cc2a725ce2f7c1648b3c964f10045934b2b8dae1d3a57ecb5305922fda48fc115123d2936164841717dd247e2f784748d2f0b2459c42a9858a2f7a153d2e716c22e141538b2b058e2d9a153d2e716d22bf45f18b8516ce2d945b086970d1e0e041be8bf3054e0d7c152835b149e295c259867a854f2da45f982a7055212b42598b7916fa04545b4800d07020df4195832f042218ec5c0856f22b61ebc3c0850908e90aa61bf838306fa284453180b5123e0a345ae42a786fe0e042f782a705522de42568a4d17e712740c78b7c970b2da457e819316fa105c5c24beb89e60fba5f3c5410aa218425f1cb6115fa2f8c59582bf031a2d9a36cc6d90ec52f8e1618b6097af435c0f9475f87621d7c2394bcd842608545dc4bc58ada172c2c34b718ada2cde2e98586960315b42c34af585220a644b44af1896a04e2576c04123fa07b2574c035076244e40394add8c76456a2e2c6e715b9003600685c515d215842af8b6895d330bc2b38b808b8b00342e28b008def1d1437b4ae585320a4450e4add80aa01d256ac5510c252b162fa811f095a45b2385c4bb05c11b96007801b02711716372870b26060e041c18ac515ba2b945b08bf700821714103821103da08442b687110da2161c2e68bb68b8b010402f8ad5046217140f64ae586fe0e041c182b7056a152c570c01b041d2b161bf838115892b761bf838125ca2f7a569c25d04c12b169728be28e170dfc1c092e517e51b9615186e5185e1c2c5628af0959b0dcc30c4ac9812e0972562d303188601545c0804118e22f4411481ed0e2a1b9c03980df082e10045918c6b18a22b243cac19304c11c2e6388381070642bc0f381c10376017c1078549082e106c2008c6b164631440218099222e00ac279818f02551b9659b8acd0dca2b74971823d05822ff2372c6e515ea4b8c11e82c118251b9620086e515921c2c2c88ad325c608f41608baa8e171004372870b0bd217bc3ca46e580822dc457292e304221b923cac38107061e54108820704124b8c00c854915d20fcc279841715d91e56020838107061e5457481ed0e2a1ca41d88417083612445768bc515891e560208b7107020e0c02f820f0a9207b438886d10b0e17345e4841708362f345d18b048e171004020839f16e2079429e870b0ece1c5c3ca821103d91e5698183810706081c10492e300a200642a48ae115ca0fc4212879496e34c0c1c083830ad615b4107805f15c12b3659b930307020e0c5b48acd16da2e14971805f0ada08445ae820f0b9a152c2c387af17ae10045b84bd7873e07945648b5b0b222f5c3864b3783ca4c0c1bf838107062cdc1088231040e08245b48b6d170a014400c85490a9615ac1cf825d16b616442008b7107e210943ca876717ae14f259bd303166e308c5b68c4700824c0c0f687150e221b9c39486d107622f9c2e68bc097cf0e041c185870b1a15ac107805109b601d259bc2bd16d22e142008b710ada0e840f28ac916b6164459b87090bd22f5e2f78b7907020e0c20b841b16fa2bf42538bc589e6026424683f300362d262a4820e966f00d42b680550eca1b9c39482e100ea133c1d845c5806a103420d84010b890af62b6805500660af22e2c56d00aa1c3c38a87110d9a1b9c368879500ea01cc2c381cd017a17342e2920495930dfc1c189858b3a028c12e46e583da1c445e286d1074717342c342bd83da1c3c38a87110d9a1b9c36882e100ea13542c4400d8ad20032124d2110b0d02a62c8870c801b2c0498181c106fe1a3c1c0869d07060df40548c050992))) (q (q (ReplayFast.packedGroup 6 0x1a8c5cc8499031e2e92351c4910a7715a484e45398a4a149c98841c38a722f0c29c853b18720f546128b6f038615243518b17167e30dc2008c488df71d8c38b87928d4701042b0852b260a12848fe453b8a7214ec60c8b9b16de1a8c1688afa8d470b141658b8f11762e4229dc5391786174c346844b0d3e17945cd81c30a92148c5b7822b0a7614ac57d8b172616064459f8c03188230dc27189fd03fe08f43b58b9105822e3a29dc53917362dbc02f81c30a961a8c0e382c9059e2e3c5c882e3047a0adc1a182808a73149c292919307a62e7c1e88b99081a2ea20e1d2ab16de14e45c7853b17224aac5cd81c305962bec60c86fb03223094620841718911bee346869b0ad212d432392808a734aac29c8b9105822dba29cd2ab173608f48e58b6f05922e6c11e869f038e14ac57d8b1716aa438c61c89b318920fec61b40918ad615bc2b6809115a24aac29c852b15f62c5c62e86fb171e0b1498a46fb8ad615bc2b6809115a24aac29c853b262e2e4229dd2ab262514e62b7856d01222b442b58b9b18ba070e16482cf171e1bec5c84091812208c462e40918ada15bc0488b8f03860b2462e41c38ad615bc2b681c317361cec00d800f0a5e2bec3c38c5c838715bc2b68091171e1494293919318ba0b241628afb183230c40c88b8321b2105c5d34091987a01bc2b6856f0ad61a34292869b0a46149c0488b910c8e056431f89a70bee070c8c983db095e4bfc5c141c383861a6c5cd82f50e76006c15c409195e217dc04882d118b902462b7856d1812300c578810f02aa00c429c853b0ad614942938bf523261cec5718091172a014400d86df162e1b2c15d808b06862e225fac69f038e2e6c60c82e305720adc00d834321c6083a048c56f0ada3024601810f02aa00c429c853b0ad6149429391930e762b8c5ca805100361b7c36582bb06862e2404884b117e92bc62b6856f0a5e14ac57d8b1718ba0474024878780661e1c61e85390e521f4c5788ba6971f14942938b8ea62f15b42b7852b15f62c5c62e82cb262b063460c531397361bee11e805f16a51b8637086faa62330648c98b94987b15b42b7849122ea30f46018495174d30f6248856d0ade45d46018497092614ac5c18b97162d2e3e5f29193171d300e29285271742464c61e4ae38e76014403a4ad18a4a149c571919315a12e4629285271806464c5c84b178a4a149c58b530f847a45da986c21904622b4262ec5250a4e3172985c4ad09114bd686c8afa96ab03e48c64afb95f62d525a3c2e3056d2cde2b0822b166d2cfe291852701320fd257dc52b15f62d1c59f8b9725ea2d325a3c5230a4e44c42008b46a6131ebc2c150d383aa434a054c1e30aba02a2983cc5709c631a297ac5230a4e44c42028b46a49b129c8ba4c67a49a456a618c5250a4e15bc2b68c66964b0b8c10347e180a61f82561c24903d914ae29589b3014e098a295cb2518624bd462b81910a562b0a97ac40925e94c1601c8792a427484c0f64b5196a21d72980c04522fa04e297ac191083614ac61450f58ade014c11281f298e7158487a4c6d8ac207b2633cc4923262ea262ec56f0ada2d665ac919316dd30c65928b4718620dc629184af06e214aa618c403167d304633c861897eb1494293856f0ada2e748c98c368e0b1c142164ba78a4a149c2b7856d09d32e648c98c2489cf13a427391149567464c1ed4a9b8a4a148c2938ab307c62a6a5c1c5250a4e15bc2b68b79974a464c6204b2596f243645928b2b080e2c965928c4e96f32d342038b4696a31b442c14b2b880630b2592c41918512bce2fb811d05752b0e2018c3491770b8c3b544e58bee2de2258c5230a4e44c21dfc6cd0f0211cc238853707c60eea05fc0bf1862304463940bf817e12c425a8b5102aa2bcc25784e518d902fe05f8c310ad243641db804b077e06d40de81948a572e5c0da81bd21b206521dfc3bf18da02fc618852b21b22d42295c0bf186212c40aa8af309cb0f542948c5c877f148c1b8c6790a4102fe8ba8c67092a0dc405f804117050dc62b38b8282a301642b883be817f0ec43ad84b10d1a149434d852309a613745518aa70c8e02fc554850b0a4231b205fc2f90962134c29284dd154e148c55188bb0a4e2a540e8878122ea319c1d28ac325ea11cc05f85ef17ea2e9c5a88151164a0d6433c837118da29e4272852b16560e22592c1b5037a2c940cc4ba78a4a1dac08e8ba6a5eb45d463385250216043c08a8b5117ea1dac5d3c13905c60c9c0228ba713da4bd457952ab80c21cea94ec4a922e9314e2558488988b1494291852707de0fb40108551091d2f4e53f8aaf051e28e24d9c5230a4e028c2ce83f4930f17dc15d46958a461a541f189b28d2b149c4c344b18d2a12c46398bd318ba314c6088c31094a319c25d83cf1889314e34a8b2598e630446188c2118a610245cb8b249843148c29383ef07da00442a083b698234aac2008c5297a71a7c346844b0bba1134293899388b22672060c67f0a5902fe05f80c10d95261e268899e8d2b148c6368695136a31b429181b5037a149c4c38993032e44c42028c52932731b4608818d164a10744c3cc6d0a4630441b6899306ce0d645e982f90d5e142c3ac89870ea219343dd866a9327148c2858992982331b4610866718e526d628489b48d2b0dcc34a4c098a4a148c90246958d2a) (ReplayFast.packedGroup 6 0x3fa5ecc2910b0d2f360f3909a888b44dc2224bcba5a649525e2d15725990346068926280ef08a403b4bc38aba30fa5ddc50b25352ec60e991da8fc74b8c3f1469583aa1a525d7c03903d92ea62af91a0974f15745e24ba186f62eba5cfc0c3243d2e761b391fa973705848f54b9983a648025cac1d523b92e46363911e93fb05244fe41c78922071a5c7c03318e52d2e1128b4a86d30da491a47d3873e1f4a3acc6bb0eb1007e256801e9717148c8644b89835a06e40824b83a54a089c11a8cb496b3022c5aac59104952cfe25083b0963f13cc1f94b178c6e49a2586c1db25712ad628d8ab49607188416f4af186ce2bae12790ae95c7025c04990e295a314b4936842e956b11dc558c1690a012a6e0db81af032d2a5603281c893fb07f417a49f5a54a266e1198239255910ae05e8455085525760ec80c70391255e2b781f292632f34006482d8bf60aea415c527019607223eec82b105a156a3c9c793082e100481e4793a05e101481442d3854a0b4a3c3c59d014614741f9476586de452a3afc5b70ab51a5614880bb08be49fc8a344b18d761f7224cc0bd08ae16a421743f9814213dc1f943f58a12451a103c5a924f1071e24b84988217075422a92bc80af042c02b81b5037a0dc486c81968217015c94e81c309622e5c86c810b038e313410383d507f23162103c05703864a745cb90d915f6071c575803102aa042c10384b1189a1a5431d8b7b07ea15848b5420795f61494291875f040e2baa3afc3d50a5231620e3c569253a2e5c86c810b15f6012c1db84b10976071c395c3d50d4714a4625840518bd071e2928523038e2b9c103c1550a1226aa0e3c5250a46138c4d5851509ba2ad43058a9a82172bec25885250a46149c6318c4f0976042c1ea8aef02aa26ac1f1899a82171a7c34685250a4e316c21384590bca2a6202bc20700ae2bec985852b038e157c0e1810b16122c7c57f920f0bde045425d80410ebd0f9625d92f6840f015c57d852b038e081c3b582e30216157c0488aff161a483c020822f0c7e319c1d8410b83860ee41eb83db01f21a7c34685270bbe11a202bc057038e0f940e1855f007e0ec43b186ff0eb61b34048810b05c21a6e00581328217042c92681c707ca070c2af803f07621d74368869a8217015c0e383e50386157c01f83b10eba1b44096852502161a8c25b89a10d3712ec268869a8d471494291858f8bea123a085c057038e0f942af803f07621d8c37f810b0265015e103858f038e0f940e1855f007e0ec43ae86d1077214942918057249a17d424780130e560f5c35180f9188a31c2395c05f0122021c10884dd22b51a8e0e383e50abe00fc1d8875d0da2024435184dd0b051a8e2c780f9038e0f9402b924d0abe00fc1d887630e2e17345949305188a47145bf4057838e0f940e1855f007e0ec43ae86d100ae135425d869b87ea4be202bc69b0b1e071c1f281c30abe00fc1d8875d0da2054c3ad86cd01220eec1708057001613742c185a908a61adc29687970eea10b42e1878107720f5c35180f907c611c42018b1e8d47149c234469b838e0f940e1855f007e0ec43ae86d1025a14942918507096e137497c869b0a122a8a34dc1c309760fd22c7d2c7038514e62fb8b38838f070c1dc83db0a72071c5b5453983861a7c34685250a4614ac57d8b13261630d461584bb0a7212cc61684b11852138c5df85df0b9a2ac229ccc350d3e1a342928bbf0bbe17344d684d9154912262fb861287eb2dec1158bca840f0fd45cc8207173a10045d443f587ea2c0c2448b97174912261038b9d080a2ea21fac1b5037a029c295812d06e2065a103c20707ea12bc61043f5975212c4581841b1731081e2588b030a5604b40da81bd0962065a0e3c2c9059e0b441038b99182e2ffc5f0823d0bee071a103c2c9059e0b44346869b0ad2081c5fd8bd90c8e17dc3098679181a0f542948c06840f15a416483e503861a7c34685250a4e0fd48ba83d5184212242ee84bb154a2a542298be9173e17dc30c81bd00be08f417182b7040e093c8b243f583860b2416885250a46149c25484af0b1e17dc29c8b95183e307402f823d05c62d4c25d82b90a9200841fa8bbb183608ac27189f48a7317dc25784a9038614e45d0823d038d14e625d86a3038e0f5439541c78d3e071c02f85388e572e945cf841117511a8e11e83d5010a24c45cf458f97e20f542948be88a730b8c10382b70686438a1f2c49707ca124424cd175094230aa244cc4d18b20fec63443e586e20f92237c7650e290f962489175093e125c63141c3838614942938b58838714e43518c03074a070c568803307ca2bec244846f096a12643e987630e2e31ca29cc5250a4e2f0c8c98b8a88df0f940e18ad104622bec24485250a4e11bc8c984e9a1b20f6a237c69f0d1a177c1208ba90b9a27ba1f2c1c315a208c41678b910d46300c1d2856103be024429285230a4e05541648b8f05a217dc29c91931716090403b895d12ae256c58b84d108de16243d7870d0b1e0f9427445398a72070c5688033046215845cd8bc317ea0b8c03b8549056e2c5c59f8337068630dc5d8879322821caa351c5250a460eb489d8b8f26160b2457d44e9967e2e7224cc5250a4e13a2244c52b162e2bec29285270922122460186a323264bd46128499031e3102351cafb09221224601852b162e)) (q (ReplayFast.packedGroup 6 0xa3443553bb90120a3c3fc53a5851a28229d1c28f12054e6e489828f1295308e2d18a26927f308c49f84d111cd4e5e84f938989ba2bd29bbd38926ee24329c4d38905220a345415389943e0a6451d5377924e0a3c49e5171932e0a344b9509fa6ee427c547828d148d427e84f9170a6ef4ddc4a44af5a7122bd4470828f11b54e264ca88eb051a25c29bbd09f12554da634c93690ebd4dce26e84d314790f1e8638af3096d01b61e3806c84eb030c13a536ba70a0c1c40f530b914e0c14441518b8d421a7c090932680ff021403f510b9cbe3bb41648fe88d6b1ae41c445c1813e4ea2059c6b5071101fe34580b300fe4dac88580c7274901fe059810326ee01fc878869925ea495c8c584c9098e0f0c1e593970b8215548f0847b076e0f7a079d389261502ce8788463272e4df405992f50eca184a059c463272e4dcc9be86a10d261a7c34586990482079c8b9855b0b2e098c05980af2542433407952f5a7364bd49c4c4dd27114bd69cd92f527454e6e9cd84dd09a22644147896ea7374e8c269939aa77315cc1e65047a08e173482253b7880638f29dac5f705714ece065844281f71a4c12f8353275103ce03581e70ae60ea4350869f0d32118c2e091930b2e131c13180f301f6049c8f04bc38ada2f0a9d8c055275f00cc87d4a5f92fa0c1c4ca47ad94be1eb29d6c06727254eae23d84c6a753165c12e53a783b202d407f4c5d835e31729d1d3a3136d4e5e29f9396a74b4e4c12053a3932e0a3c4b953a18e7a1d42950d25725414dde0d79376a73f098c133836704b94e760f48262a73728f41478a84886f10dc2b983daa73309941a9825ca41f116490753978a8217029b9c54d26e54e4e35086930d3e1a2c9c953958b2a0fc204ac095012607229c9d173041d268626889a0a7231654891521f875a487a9c7c44d112947ee0dc8356913b07a40f5889d23f6221a9bac1af26e94e362298a1aa717487c263538989a226b29c3c4d3150911f628d847ca70b20941868874a7071374412538189ba1faa93bc1e903ce07ac93b4b07960e0f5a9bfc77d0ea94df62a585510b814dee203921ca6f30bcc178814904154dde0df8106a6eb06fc082447988f2131a9b9c5530b814dc61e184c2a6df079c0f582f0a6db431c87650f9806643e45c7536b864631329b4c3c317051d7e2dd875e980741046019032a6cf397424a8e3c88fb11f45585257875a0ea426147a18646495c0fb87a0a6cb07a40f38c1e9ba7373c6e984011bb94d8e2fa8616a6c319e430a4b8388f2130a119cb8304664a929afc00f041d4d760eb86bb0a2a443418792dea6b7035c0e453598a2a0d8488687c0a673132499c84c2a6af49b45cf522f973648bc5cf53558456084c6604f2fa6aa3b941098f2ea6ab08ac10f8e6e843b08dc10e82291ce1248e2268922a6a71aec0e78515221a4a5a9a8c51d238d4d263a09348a69f008400d80d6a4cb14549329160a69b14b49a5c79b0f2e1d149a4c74905ba09ac19f5347829a0bda9a2c2291bb54d0e26e88d8a68301bc120533f83ee08fa4fcc4d313f14cf6030844294bf0c7c1828a5ea67707644155339828e123299ac4dd12bd32ce99a8237045632ca99bc13d16054cd677282291a294cce35d910d0eb14cc63a78388a65f09040fb832f04894cb62698aa498b33164580434b86960722995c269041d4ca686582f3264f04940e450b38bce35f68598d871af210046be532584824c8e0fb832e9a37346c6888409190d4c860198b8f00aa43e298fc14d05e92f5e5eb870ea63b0dac33d4b5796ae1c4a868d0d101cd304e2b88c12a2cb421c6e2840320d92c7609291648e6f1cdc58e4ca399460b24674531b9fda0b247315315a62a328298cc78d17354c5e01e81eca62b0b246735313825212da988d193226e09f2985c9b725eb134c55b52d9846a086c738491b92360c6418088dc9237246c17f88eca59b4b3418c830112f94b3652f82ff136d23de47e845311ed42ee85d901b0b9a4062963c44d13d54ae61908994a55b019c106529fa53e33e410f8cbca53f08dc10e8f0ca537431c17b52799d9e353c2018edea4d3257c50084d513ed498e4af84d913dd495625384c6a46b3024767840f1a9d487e23d802a955b45d44db84d91559483e2268a74a403265c8fec4d914f947ee0b98356a3d713745004c3198623b7c76783ff1ddd4776035820aa3b7329410f8cb49963019c65851c5882e3502638c6b5039e31c2499c44d126546864ca84d3150545d626e84d7134945961a282baa29713744b8513b9292432626e88eaa137137446d503d8b9a418a817d02f0ba6173c731502f9cae173472a4d958d161a643234d8d87a613226c4c621027a44526a2c05f00ba0bda393d19504191b6636c8ba883e71c9c0f94cb185d20832639ccb10b9e31ca658cef10ba63b9a657c401196131ce2e68ee498e34a7c96c838898cf00c46574c5f8ade161a62ec1bf01fd31668b48072989b077488f4c458b7e11a261fc0df1a6d30f606580fe987310cc2f34c3198623b2c2028ec49863100420b8eda983f032413e4c1b98360c4c18889b698372a3c18c8994983336342008d88981b303476284091a81303620d84011a89302620684151a81301e763841b1a8d300e2018d94835b06b40dc80fe97ff0b945fdc12105712fd60ec819497e310cc8914be983b2) (ReplayFast.packedGroup 6 0xeda4e2c62b09911216242850491e323c44e288fd051a278a572cae527153c069f28f01045e088c73254058aee1a92478d40505320a3c4785405937e0a4447a5403a5a600ac854805f050550064f288ff05322802786c213044e3c329ffc1e705094ff60e987c28b1f163c25b53fb86be0d8453142738b5a48749f782728e6b0dec2d6873504e54fe695f80eaa7ef17d4243438983a6039c8dd8388a7cb3d949f28e7c965f0d843578b2f252d4fd6669840519994db69b690eea537053458b90ed23ba4a6a9f9d0a51ed94fc634986870bbd485690a921d27df1df4399405780ae02fa9f6c6c30bc9316602a85cd0aba08dc62c53eb834e10b29f4c10f021a3f0a9f3c27922a94e3635b86ad15213c56145938c8437086c11a8f14a693271c14789e4967f00c459f53378ace4d2223cc62f08f10c361869336970718bc5c151e58b5a47929a8c565175d11f632c847ca63f19549a8526d8c6e4c7a8eec57b23b92fc62ca8bf0a2df0dac8b750b9875242e2850c0492141444e22e9112886f49b421b4f019e02085474653e584323bda88dd11b1b6b36d4206841507f636629f1d3e327ca103420a8d78a7cb35fc20d8ffca7c7406c802840f1b0d4f7e1fd8ffaa10b13cc84244c181f20f5a247c4c1091d4f5e07c8266a0bb16541f64db59b6a0ff4207905c9b6b368c1fb8db4a7833cbc9e0515580be45529e8c1b70a014f2601f80411ba935466b582191aa14e269c48f70a58f116496353c5850e0a5451a53c19d0e3e6410c8efea71339fc10c8ef8a70b0a1c515532d819203fa434c869134a462626689ac90d3136499645d78d6e46242eb421d843a21a29b5c9bf243a276a9aac95f23b72554147894e93f327e44b084d112b527e626e89f89ce3134c4fb4cc1998e3d941128ef6997b4abc3e2ccd704623a3a3e1d1bd0f8a1f0a65ac1e904c1087610e935523b532964e089dd051e27ba54cc4d3153108e65cb867a8443088411c8cb5194a088c6554239847208bc10a8cc0847332f467c4221a6d608e4110822d1ce14dae9b58e67044a3aba9b5c231042e3c329a4c5630abe3bc2985c5610aca159c83651558aea082a892cee708023b5a65ec219197921a68928cd510d2329a892d12522aa3992892c231042e3c02734ccd5045e329a65fc1551bf132e66f98df907fe37ba434c231043232e2422c8451a0a32b410c8cbe908b211475f82251cd1211610b82311e2920ee41d884511460a2c42e4845852a0a1c434483b909e20ec1478844887b10f4892518b83d6462a942c601279149be01e8c94a4030fec2068f74a3a7480426e926e863f0c7c8e9438d8d720e3218fd36b063e4e123e1c6b90bad17563e185d4a4df135c4c74e0f82aa383a553caa709a6269a4d0c4dd09ae2682080c1af037e0402936c3a9074e0f6a057c251015e098a933c24f02ce0d9c1aa47038e06056a919c0c924651dc63b88798a4cb0d6c53851fd8a5a116494251d3a61620d23bcc7790e7e0b4a8b8c3732239443628a852c928b1d3c3a48945269142162ca843307d91706350869f0b2e09742e0809b039136c65818945834a0d0249ad3c105324f12397cdb1210a1cbc20e841920b901fe4a2807f01670dcc133407f8d162c349c4807f27c624d405993d722e24f7c1af864d23a61aa40ea9264816723bc9e388e111da474c35483610a2a075c88680b2926b49b426e81cd0d162c349c485b300fe1a4c2d3845b27a224d493391fd0d5a14541f0926f0a5949b63458b0d271216cc03f93c709ba49b29f1c94527c30d9c13351fd88b647f49e853df93060a344b34935926a28b41468a76a7a34f444a653dd86c6099a9edd0c716694f6602c81e0a75b261413153a386c24eb29c4c07f0d162c3484f868b161a4e22967c5a3259d4e1e9c393a2a7af25d414689989fe33fbc7fb84011fe14f561b0835f14cd4ef612282e904812b9657293bd14f54f069e2828d14914ef61468a34a717249449c828f121525163458b0d2716116c9c593bd0b662514349868b016e02c426e84d109ae4f041b9867b0a3e25b4146898ea78307542d3869927aa0a3405d8823133226344c8851527814f560ea85a70d3220644ba896b12de145405e93c1a5420ee49e053d3944e0d7c50753c39c1e3ea41648ea4a717251403f8699016e02c426e84d109ae1fac3f488e7271623929dfc40120f94e6e9cd892ca77b1a2c58693bca7174a8486683cb27154ef64a2807f27114eb61af8a64a74b1eec3345387a7860a649d2535988b224a28c5d18b005549b6495894d252a075c35d9358928b01fc345894511da2c348b84945814e01fc349868b128a02dc0588b0d213e4ef49df845b0b5e16cc89191fd27a20dcc2f0867b172e141c0be818924da091493381d10d3201bc1e990d125421aec9c3519d8d421a7c9d6919d041d49b6350869f065e432c0e480d700ca44f41ed51fd83a21ab49a98515144a29dc29687970eea2e7c54581690a06146c8fe494583a201fc349868b12222c3484f892b0b661aec49a929526a625341b9911d0cf625142838b9f24da14b2868d0d10a594f46525828d15254f3e18c8af4a79b0f0c58b53cb89aa4dda9e4c12909194f1e9e3892b063223829e3c311062623b29e1d3c314a54f165488291144d4e8e48a93a312314f0e1488a06a7831ab456853bf914e0a3443653bd914a)))) (q (q (q (ReplayFast.packedGroup 6 0x4ca2e2c6fd077a1d9c20a840922da1bdc25c85c48dfb0ef43b38415083a1e0c7f2916d09721bf23c1cfdf0dfa12ec1e78fce88eb0ef43b38037082a102420e8155092e11d48b684b90dfa1bdc2e2cfd51d320f3c7ec85c51f951bf67ef8e9f079e3fa47e785c5a8364bf223ac4151d3a3f741e78fe71f9a2e3c11885c50e290ef63b38415081210742a88543076e00441de849708ea0f3c3c183f30dfa3fa42798fe68f0717d47eb46fd8aa20fc421285f51d3a3f342f4d41b16c111d67ef8fd5163e3f721dec543076e00442a885e90ece1054204841d0dfa3f841e78fe91fb23f4458f83f107e601547f3842509c2043c25d83bd08e91bf63b381550a860edc00885510bd21054204841d0d363a7c74c8e9b07e60f3c2708e970dfa2c7c74e46fd821e11d45a094588d3700dc5c782310e2a1bf4373869b00e91d9e20a8409083a516ca2e8ca919ca338466f83cf19ce33742b685692572004400991bb19c6043c25d8cd90bd2154423983f10f0610943b383ba99b3107467282d118223362a2ec415083a5172a2dd45b28bb0f5402392b91fbd516e6728cdf2572004c24b8ce3237717d437bc4f3091903a68dd80e8861b04f437b830ca12b42542e59092a7b74f6c87754418a825102990c2312641515ea2b89010532279aa2bc295052e24b2a21c4af26c150ee1358b58a7ff06645cb8194a6cf4364154522189e6007a7d4c2a51f511e4602b85f28ef7149491044f186da0cfe05a8266834b0a940d242dd8a2a451a0d2c79b0f2e1d143a48341067e069412382dd03de09fa0d1c3e30c9e05845cd84f10f22068c3bd842ca64f076ca2152cf870a25fc96f52b9895e48fe2b483b682bf1eb44db40ef808a057a074c0e9034603ba4c9c44d1325461e05e9187093113c6296923f09e11e162008784a44f1b1c1cb4c638cca318a360c36f0d8143ee35592ce9b87017c1404ae980a6157c5744c5398a6269c6d8c6c5161931be29f854b0c31175622f85d5228d318e31d861498b718ec9134c5986be36c2629c63b229a1852627c6c528753106192862d0c8d30ce2a4855105764de2617c4130822368a616cc2d081e106c8484c2da0da10548304c27881a2de260ac19104cd2f7e2b3856120052f3e207841b1dcd0c7618e92b8977b42441fe9086976b07a49ff4bada1da188a5d3cb1723ba49b25d2c6c3064e191a5bfc381028a4c9c5b4c62d05e52c468c885de85534b9c5ef8bbd05522dfc619837f0d421a3c1c08383185e177c2e68a15054a2822154cc3306fe0e0c4c28c270552102458842a984be4b9c60a82a916d12dfe006826b17592de61d787d5081e102c6e14b4d8236011409c4b21a6ce128424b90668e171c2c5bf4aef85fe4e1a4d9c0df18b11c2e05f856128ae1c2c4d98c5b0ba62f3a4d9d457017e2c844d98c2d0a4e0f542348aef01b22de487c4b21974a170ca2b80bf0e1726cc61680910b0e1ebc3db86cd0e2e07b45c78001007a2bbc5a683d118a631043858c62936726cc2e18ba715de159c05f9457012209261248b8e93672e9c5778b790ace01044d985271642316c23480d9179e08a487d4b218a46149c1fb8b20974f159c02089b30a46149c05f9457012207b438886d10b0e170c595913118b60fdc6274b2b8a4e03e42344b21a262313a4d9d45713662bbc5908b2b185a0f446208c6f26a21c4436880bf174e0f5462d4ba58ac202fa595cb21083631ba4d9cb21179e08a406f89b318824c8405f49b384522de401c85250a4e464c5d28b2b189e26cc5da826b03e52cae59583fd079e316a5bcc5250a4e014c02a8b78a8b312ec97e5457817e08ac5e74bd788b2505a0f9c08b03e514c60b6812a83e72f5c298852f03e6092a5ebc1ed17ae1c3c29a8725049551562b08231171e484459e4bd797ae07b26d8c301054a19343548db10fa214543364ac3807a2b0aa29c6c70bbd36c63a087491b61458e8b7816722c606640249242a8a306bc88f544f8c56130aa26c60d0c0a156aa25c3830b7a1a92a24c1d9016a066a6dac5f5095218425c1c44b07be010c6da417182e22e0aa10c0432841511e31586c50c8d511622583d6a8870db490b54418aa21862a1fc6cd077550f60ee8394a8770c941cb5439a84e156c1f38502a86f06c45c854358caa19eaa19c1730cc20d4a882c62b22094bae1eb92eb07b950c62a385590c2150be1e1942c970705b401543eb88ee2e0c94c84c50d2218cc0db90cd0ab60fac282542d898a130c0df8699088d50ae1e285bb088d50a632a8504a3c705cc8f154278cb219742ad54258196111a1decb4107791ece35f85e28f171e2c3d953098d9a4c22a11c0f71055508604c802aa83f025c015415f823e00aa047c725011e09340af86ca8d831b041cb4af98ace2be2a0ec70f171d506e3b694198e2e2e3aa0bc6b70a5909ce0618272a667075c99954158c0618243af5413870218b435254118c3a1a640fa81ef05052fce0518bf2a147428c107540f8c6613222fdc5fb056d17f67308e3d07fe39422fcc5fd0bf21a92a06c0cd21c50a76982822b0e261ce414e47378e6e0a722f9c5f30be21a92a05d1170cbe16741aa5409826a04dc85454078b5a07c43e546278c52189c2ad52bf83a64afa94dc63725354afe95f80ec871b0a641c653e58d8a3132328c6550ca21a44305860926720f24894538b8952) (ReplayFast.packedGroup 6 0x10ca0f45a58b4a0f4c1e8876703d23b1c48f8acd87f63b123b3c7c70fce17342d287670aba15bc2c387af0e4a435c12583d11ce9092e135859112ae0024125491f87a20f4c76380610752508460447898146446a3b3c3d11cd516963f385cd0aba1f1c1e983d100c20ea43b3878903da1c3c38987110f021ee4368858d0b0e18ec29a856f0b4a3c6c1fd84110cca3c6478f942101321bf42aa81eb28620fcc78e8f050922138448f4789807a0ea403083d107a61f1c3f38767008617342ae87891e3638d42b78acd0b0e00ac3d780970e4a3d0413590dc8f1300f41d4806107a20f4c3e387e70ece010c3c48ddf159a2cce058802a959b07a4566478987a215bc59b87af21ae00141fd826b0f1207a496a8acd831a09823c4c04300c20ea4a10802b012e3cfa3b3c55d0ece4c140f68d531b3600b42b78b370f5e435c00283fb04d636643c48d588ecf17342ae87110da2161c2b787671e351f9e1e983d113d20f443f3930b0f8e0f4c03083a900862ccc0158acd15da07a42f0906120da2d342e79365230a2eb6404845111612d6622d8808959b12442ac854703d22b325a6c1e90bc24184790906d1e86173c1358866966702645998aef20c12cce599876d07ee421a599d3bf21212bbe3b6906c959b2b3413049e9985a37144c7cc2d131e36ea3b6c40d0ed926ce5778af4931f30b42068da08fcf0f4c1e88ecd1dca103477847c787a60f4479786ff081a1e0a3c4c1e9014600aa3c1c783043e08ac73947839de2084c79a476d87f6416a3b3c4151aa51d2e31682f68e5b4f1450e828b14f51c6e38d8289050e249238dca1d0526242a384c96909a6287a382cddb058e3a8237fc6ff1cd6087c76646ff8456084c79046ed8dda08ac1098f268ddb3b7410f8e6c8dbf087c6a646d58f8e1b54144828712511b56487829314451b2e26e89928a7b024c39044f5891e399c10f8eae891f08ac78644758b6a01fa236c267012e0982232c25b21c50fa6629898e874b1a24605430d87d21c82139c62b0c8d09be623869927d909b6064828283c7032c2d984650e41044e31584c68223117493940dd8c6e4d1a06dc4f32509023e1af82a5220e1d2c92c408b81b6106c74a8f4b011608449a887150dda1b9c06d841b011e336c01780df00e60024055408f8116084420d841501b63f041e98fbd1f8e15b404787b70e2e4d4474a408f8aba08442c385cd1e95022e27a841b082a036c7e082a917c210247df8fc70116336c1e98fbd0ada03747e184bb022209b404e81e305c20eec005842507da1384047878908e2124424b8b4d1bfd023e06d841b082a3f040458cdb07a63ef47e3856d01ba3f0c25d81e30776023c3968717022609ca0f1c0db0836078a136c0db083610547e0808b19b60f4c7de8fc70ada03747e184bb08123efc08883f1084a0eec0f1cf4b0eda1c5c06d841b1f8e044e9828e948223036c20d808b19b63f1c2048fbf0a92167479d808f1e0a472c1348b590e4a1c3c74a93051e95023e20d80db011e3f1a06ec41b01b610547e084f505522f8420e8fc508123efc2798117024e1bf2047c6ff1e95022e27a841b082a036c7e082a917c210747e284091f7e01bc0458fc309e6045c09383db08620fbc1f680a10aa2123c0e4408b8836036c7e3847501b6106c1d2846b005e3f1c5ee84151f8210747e284091f7e454c2188f3b0e0e078c04585911e0a08940298113061a1c9404786cb16b24fa4088846d04de09b46ff84b31d2a27a487c80dd0e090c363878b8f1d29044e02982250ade164404581e3074a00bc2ae80a90fce14f438486df0f5e09b438d86d500e601d42c48b4b022603741864707975a464a29bc4970a6d13d606d841b082a3f042048fbf014e13d4230869b8bce098a27ac0db08363d2c7e386ff1e0a17342ae841d1f8a10547e084091f7e13d4108870707a6454c66d8f3b01be1d9c2c69175092212cc74a8dff02aa1a6a3b3c08b005e1ed437680aa8e0f08447e38fbd16021edc74a871726091bfe06d841b0b9a157420a8fc1083a3f142048fbf043e15bc2c387af0e4a1b34a1d8f3b0146454c37f8fbc89eb3d2c0d791950e0e0f4c07e8fbd09ea13cc7e184c5097624f44fb829303b62a0a27ac4f50022021a383cfc71e96336c1ed91a501be08dc8a984312326477447e90ed210a46e237fd0ff02a212ec2128beb1f851bf625391ba88eb3ef423a8f4a8b8b45a42c444f587e605045fb4475805e26ca139c4090836036c7df8415084a09cc2f38b591e750ef62cc84f507e505065f9918507dd045e04e843507dd036e1de841508ea0ef420480db21b2380a06dc3d50b8a0ef486c8e0b191e036c70394592836372206dc5c500aa00bc1de841d1c122ccc1d0846b09e62fcc6e48de503be022c2c89321283a506c36580dd01b6023c97e8141022e1c1a2e2c3bd0b8a0f3c86c8e008b8b10541de8475a1b238121dec3bd095e0ef420a841d1fbe12a423a85c51fc914de0aa810f006e14da2e2c155021e124401b83cf0dfa14de02a84bb0b8a14dc3c182e08dfb12bc7e745c582aa043c01b84bb08e61bfc3c444759fbe0f5467243bd877a004c91f43bd88ea1d9c20a83bd1d36055434d8fe0877b11d42e286fd077a1d9c1e78ca91d420b447dc867919b315a430c4ca9806e055434d8e971d3a2d8625d92fd021e1e0e3b686ff8dfe)) (q (ReplayFast.packedGroup 6 0xf4c73c8d95185a020c2d28c090a2e464c29e8465003e0f4410880851bb207bc02b857b072617841d484db087e1e240fb91850b3a51343b38a7b155e269452e8aa5039e475c3578305256a29ac3a0835d26611e2621f928715ca2dfc0c484b689b70f4c6168c090a2e464c04283930bc2136a29ec061075200aca10853c8a2f169461680831812365473c80610752145c73a90ed00562b8c9434517985a18ac32386bd078611942d283d107a608440418dd90bc21e2423d8483152e44c429092bb155511966168c0907a20f4c2f08e7907261ea404180850f1237940fb82111bb215ec1d4926708ca0dcc3f3876688cb1c0c2488465078639d4241852109b2264c28b89b88fcf094c13047898b4a30b40418e7900c20ea459945a587a630b40418085181215ec6ca83931cf2178403083a90b4a00ac3c484d90056098c5e58259289a2b923c4c3d30bc22bd43c4940c8b4b0f441e98c2d0422020c0428dd918120e4c73c85e10b4a04a40918b6927c61c0e3f382ff1ab116961088dd90bc239d46738e7503de015c2bd8d95075244dc22290e30b3a513473a85e110d111966a984d91359007e774801e861b1694765401f825a0f441e98c2d0422020c0428dd9181236543d483931cf2178403083a900de119400f8703061a04d4015470383de29ec57289a51272074c0fb8bcb14ba39d4182813d154a1c0c95a4465985a020c9788c2d010a020c6048d950f520e4c73c83d30bc20184775830d8af60ea40108139289a0c3473683cd21da11949434eeb8af64c0c1d4802b023204d473a8ae52326099c89b8183231d3ba66168083181207bc02b93031b2a39e41e983a9092204e4010811f023a046473a8b6923264a1c06a918f251206041334e9fa12e1034844401f80c20ea4077801f031e02648e34dd9931e31cc85d882d059e40bc5768491093a125416582c10272302c0c8811f023a42547ef4c2d981215ec1c98e7907a617841d491dd185a010c022808104c6094ca268e9f1bb23b14639822721753b164758293132937662f08dd909b227ba74fc5e11cee498c6eccdd9217539de46c89550532257a616cc090c4647740f780571b2a0f4c0308087019246e40ec8b7f1859302603083d3047e1554009808722be0f441e98393047e1f1c2aa801300c2021c4c785e11812032473b4c09837e1554009823f0f8e0e4c1e980611cd6178404380c918113a6623d8e749cf3079c01385549cef4d5493184d918e62bb44164e75828e044a604cc0909a64d52736c09b013a167a735c62b2755379626c8af496f3028c131430d819e0c324c7d30b266e3b3c2ae8ecc8ecf180c304855a89b7439467343938726136c365c1db2561136e1c982110ece0f4c1e8806f09b61b2c5bc898e98830db48ae4b79a66e1b042f08aad01e612441e18b7915da3aac31f8ee496f325245608a9d017a2de45f5c36d04cd2de635689b7039a029c28a90d0931f17847fe8ec720c24c2c31f89b70b1a055c3db8e350e2e4c141658d9b031a40aa365c3d107a61d9c1c9821109b6178407983c30d964a4226dc5e118e64c2c416804103da1c5439483b1093a125485f84a1078640bc48f929109b6264a48fc82d123e17344c7818f2119247e8459091211e047c0c7891e905b20b42e9903c905b41842e7906c87271d9c0308beb0c460e4c39dc6c518810e4e311876707a6178403083930c6e021c6f280f2872701842bd873b0c461d9c1be8393072e447c0d782f3010e004c021826327ce0d0c41643938c461d9c1e985e116f237941c9814d01e50e4e3b38b7900863794131862305e639ac1c982669cd70e5431183d30bc20d0c86390ed01e5379602283d318e639ac85d476787a60df41d48081010a077462686890d161a343628de503ce477431180c9229e46e457193290ecd379604283d30bc21f1c2aa8de518e642ec4fc8147098e047c735c2cf205d379604286fba3d61bea6ecc157205d260e4cc835f1305368e84f93cb15e9366684f8af509b62b926acc2fb1329354e26988eb132a26244be89b903aa4b6a673caf509a64dda672d40119ca0a5c14a892a99cb25241498a8e9953188c14149ef927232a44f74cdfa4b6179a654c29314f5314e14b829913b930b63b38104981742948234c0993ee270c14789de97ef271c14888fe97d715545eec013010d2de6030808694a7009c010801323bd1f9e4be831114a51bee042895e8b4b125424e8ee9023e37622aac5a516f210343f38b790ba616942af87c700c20ea437d8e730ade161c3d787b521ae1ca42078d4f0ece39e4135800507ee102c1d88edf1dde1254a1080991dd6155458f46fb8fce2de42d2855f0f8e010437d83b107ee102c248849517ba15bc5f18b3697bb3ca479991bb1e612de63f385a50abe1f1c1e98b791dce010496b855f123e0ec4250849d1cae063c8474b798abe1f1c1e983d10b9a2de4737856f0b0e1ebc39290d7049639dc3b38c0696f317342af804103da100420b87150e221ca436883b10b0e124424a856f1e563c948dd8f2c8f130f4c1e887670f11247e2af8dbd0076100c1d8907f16f2124424a91bb211516963f383d307a2169479190630ade247c7a287671b463b3c5a6cb3724224c1248fc7e707a21694791856f07a6418c3e3826b1d9e4c2c59b87af0f6e435c38b800503d91d9e0f480610752) (ReplayFast.packedGroup 6 0xea41d5846903aa1adc6a988ab0a2a446c05383d89aa7310c44a83ad17160da444f88890a12068a1ecc3d921a134e6262889a98e3303444d4c438b7e310a62ac8890c96478c44f4c4387520eac06a8448985b06dc0d78198981b18ac92b4c098b661102603c16924bd2f761d383ab0e5d2e0e14791b496ff13742698b7f117e18ac45e4b7f89a6495c45e4b3381aa4382577c80b232d0e76192862d05e606bc1ce4aed8a7e152c5884ad588b2168c2eb4ad18c46496a566cc0d24f12b0e0ee839c956f17e42464aab86ce4662552d34914012a7620d840318a913d62cd834904b9123e24792d909e92a1e37f86ed08061b7e54382130dbd2a1e6ab822b1a7127ce28a851113e520e64268839051e210253ac31105fe272a52cc98705ed294e42087ed051a20e24f5c09526b527a64e384dd129d267626e8957929e0a4446c49338ace2bb248fd1eb12bd246673b8297052a23823f3c5f50c311f1e4a5829315210d2e14a892485db0bb41a5453d89ae14f23d8cec512bd1e264cc84d3150d1c1e31685558d7a191a29ec95909ba27c2113c27904c5007e113801f07a6473200fc53d08b20f4c00f82270a7a15540308045010e08f492d85e10deb116c499455580c21554108853d07a21bd45c180868deb1f1c1088e7900c20ea437a91930e0e179c1319421090644c237ac7c70af6007c987853d07a617841e1845b127a1bd42698ec48deb0c9447584d52505155629e801f07a617842aa823d08b623f22aac53d044e0f444c783d30aaa008437a85a50df71bec76783f71dbd1bee2068acc8deb00842d2911b0dea1bec20683fb082238cc82c819305a240a237dc6fb07ee2bb42508e508df73c8c3f38e3c8deb1bd457745a5a4b64e542d246f5881a2bb42bbc4a11cc514f61138269003e39e41e8898f07a61bd4108823d0aaa15dc37d87890f62418429e8e548f631ec478d8e350fcf15bc56147b180822bb40f687110da2161c250856f1bc11e266ea8e6f1d8e3b94250803f0ade310c1d846fb80420f4c1e88061075203bc4c786fb1d8e3b9c603818f082e3b8a37dc6fb0f5e1edc86b871703da00040208f1b12ae418237dc6fb1e36317c83046fb95da125474f8c5f1e5515de4c78c73105a15dc5768041093a12540f691ef123d1bd60308bdd0dea089c00f8e7907a20f4c03083a90aaa07bc2bd87b1010e4634016826704c61bec129838f0f1227a431d85e10fce31cc6ea8ec7094251344f747e7931e08ac2bb81ed242216323c4c267071e0cd23bfc54115a91bee9878cb103de0e0c133826304a6093c13b93e703920db419a86450ece504c3c881690cc51bd603091a88aef263c639882d205e14f62508aec84b7096c2dc91b8872711544f5422787a60e4c63983d1105a010400f82270aaa00843e38e79131e01841d48aed03da1254250849d0e2a40bc39480ef123e174c74f439387a6178400f82270f8e14f44af8e71003e089c3e383d30bc214f41c98555028e15dc5008e6b24c515de31d83308a7b007c1e985e107a20ee403780850a7a15dc4d6897115ea23ac1e180bb065226744db85ad08aa0754359842f15a21dfc28386f501ce029c3ea45778a7a021400f82270aaa00840098e7907a61784030857706fa0ca40ed86fb07520f0c06b912c8df7137455b457787a61784042853d003e089c2aa9377028e137426c909f1cd62b9229ec085003e0f4c2f084b90a7a0ca4673453d89720f4c2f080f28727007c113855507a617842328393010a0c8c1938da28727007c11385550f8e0f4c2f0839288cb0374222c12921d90e4e4af8145072604a48768e7087270bdc06e862d24d1089e11e91dc803f0f4c2f08393003e11140429397088a08fc1e981f708ca089c37d80210786007c1e985e10a7a05041f8816d09061974280851b155914f611386fb028e111411f81f72606021404183c30a4a007c1c98e7907a617841e88061075214f42bb835904ce09840b28277039242840c4917508f612da37dc3a900c211140418e79005608fc0fb83d308da09441ac8263284214f4232c465217514f6222823f03de021411383c3003e0e4c1e985e107a215dc96686fb0a7a24644758c7112511bee4ce8a5918e229d22bbca9d02be252429ec4511ffa406c28bc401201d111611383c3088a1c1c31190ef0252477403090c70a2e093c8d482628a2f39e403083a9010202bc0154445844e007c1c983d300c21f1c2aa926d0026021c2f08a5521761bea113c01f072639e41e980610752089c34c93b90b7e01fc8ee87c70aaa004c010853c844f007c1c98e7907a601841d482270f8e155411f8013004211143c485170702479c52981450aee0ab409283cd24b6508c9d64789888a089c11f87c707260f4c2f088f124b616962f3827e888b089c2aa8021002608fc3e3801f072639e41e985e100c20ea422283cd0aee14f68f385178bc2136e52a90bb24d1111692d8721019623c2113c44507a20f4c26d82270a2e3ac4753840d1d55145e115900320321034812422787a60f449538235044e3b342068ee489b7007c4fc4445803e0f4c2f0844503ee119485d80f288cb007c1c9897e888b021400f839307a617846d1401f9cf20f4c2f083d10752365460481ef0af6015c6168211010637642d28517232614f400f812902462da49438445230a1674a268868803f))) (q (q (ReplayFast.packedGroup 6 0x1e3e1c2810b004a154c1d583ad0c3e20ba3a0c3590182146c460887b24b21d043a787588cdb192c357866c811f15c433c85570a8a184c3bb82f90aa615343c787dd106e207c8fa808f01820d8c410478f8cf21e3c1b680c08f1f138428384d30c211dde17c8507064a030428d86110db647d426988368db7134c41746118aae15142a9854d0fba2304464864b165d15c62ab85450aa6153430887dd075206442b887770db61e3c2018d7b059e34aa3c7c3a9075638fc16790068db70e9c1d48ff9059e38c22b8c3a707560eb425d86db0ae20e9c1d583ad059e34c471b84031c951dde1d383a907563b0c76884031a8515c62b88ec88db70e9c1d583ad202236042018ffe8d630bec8fa468787520eb474e84bb1d2d18462ab85450cf2184c26986108cfb0ea41d68e0709763802308c5070aae00a41d583ad0c220aec30591e3119223043258b2f06ca0302308c3a70c223a547d582cf032237fa308c3590322146c46081d10a3e23243088d6f1a460b3c69e4611881e106c5dd45719a92100c76c45198922155c2a28c108a1b06f43524467896604e2210c62d05e10d460b38350863f0e6418f41f3807207ca1cbc6c5072d0f663168ba486ef43cc1d841a58ae24f620d1c48f1e01030606081a507520eac0d141a587b2227c1bb88ab034a06dc3088519112e0ea41d684cd1a710f669c7889501820ddc455810b10ba0ea41d6850907c648bc444922d06d6059c1239449242a02d428f889707b2119c41d8085099a317469c43d9874e0eac82a83ad092a41e2060c37711560f64308889f0842029c08580c1114621743fd85090d2910865ee83d986ee22ac1d68dd90216217406088a30ff6141c8a3879722564544123837711561b6c91688888183030421041a587560eb4a1440c18ff60f640ea850d0a0e03041bb88ab021621742ab80290cfa227c5cf922f0eea22243cb852d0d66229c305916f112e0ae431681a48cfb042c012855307560eb430fd1e3239d14365ee80c186ee22ac3fd80c1112e182c9c188a681830eac1bb88ab263e227c053810b10ba02ec0ea83d9018210863588894818314345cf83e30eee1dd4060878f0f2e108429684950cfa13aa1bbc61f0d0e0dda358c4610f991a1e283850b1aa5187e1d483ab08960f643fd93b3271d0f66225845f08aa228c3e6889486ef1ab4085885d0d621fc435683770cca0eac1d683d90ff6075429687990f7619b430f852087b30f6434385a311451a1e05a87f10d5a0ddc332810b004a154c1d383ab075a148488d91e30d0e09743cc82650f760d6433647f187b2042c42e83a707561fc428d889f0b46228c41287fb016a078c88d889526ae1a1a412c3d90fe2168c451851b113e1ab4085885d07520eac0ea852d0f2e1dd45cf88950b66118422047f18d5a042c42e86b1980e2f7444f80a7016a1fec0ea86950a5a228c3cb87750fe22e7c2308894834b13340d243d987b2228c358844b0f9a4e3a3f8c3ab0f9a4aec44a46b18d621e923e6c3a9075630223d2c3a707520f5a358c51507b2228c35683770ede1a1e28a86ad0a5a075423387fa8c3f478c1af888887b31a1c28383d90c3e042c42e85ab0d5a0ddc1bd882503a2505c3cb87a510ea229c2698c708d0f301c44f850b07b202d45ee461f87520eac2258453276622521ecc10b10ba16ac2e187fb0fe2075422f85d686ef0eac1d6864d18a9068e23193b28217042c0648c43075613c444a80b5239a2e7444481a3263e227c5ee850717361e343cb8467114620940e88bd68347042c27883d9113e22ac1bb88a30d56310c44a85a901922e7444491cd089602d45ee850703450f6608584f103b202d40648383074e15341d583ad0a462df40b481c90d2648cc1418cb10f521f346be43778216119c8e641a5a4ae226a085c3d90216187c99382d506ee141c62183ab075a47e4620914d161a0be4343868b0d8a2df4358884911a6223c537914706be0692424cc5909ba208241ec36515dd187e1ec810b06ee141c30f914d06da20f2423c2eb041920f60ed91f907361b149938847107a21fa423d1470f321eec41e888510e2220c326835f22c120f62ab85450aa615341d483ad166a1f7426888348c3f45342ab8545005247e415d861f161a1b14407c4dd11051b5e26e84d3116a3034456461f873a184a265c69904fd042e1ec810b06ef36c49c0880e82170f648a6810b03b64ac446a410ba64e301c62183a9075a2c348fc86a70d121b144598847109e2154425883d10a202f42d4810b0c960ddc0b081d50f2e1e7c3d586d70c3e04ec26588489167301c1d5846911a2356446692bb1165356614b845b0b463e6a468c3ab11724aec46848d58aae1514309489183b64aa2358c8d5112222e446888d7106e22142d486b106ee058405e864f039a3622602c40120f518461d583ad18091146363919a87b3155c2a28d5908a2227c6f083d90a3618421ecc3d91bcb1b0c8cd487587520eb4310861f10ea2cd444d4de1875a11446eccb8b113d1dbe9d2879881831dbc3b987750f3a030421644518ff60754621889508a237641ec4d59988622541ec8269074e0eac603889f0a120f8c7c78d5920b137668cd85091886225435386870a5a499c3cb9319111135662e190831db6157c11580410e6d354e603889e87b3228c3fd8c43112a16a422b80bd074e) (ReplayFast.packedGroup 6 0x126403783b907b91b5e0f4833d86b2098216cc37903d6079c0f482990d72074c7a78f391dfe0b5e19d833d05ae0b6488a46af83ce07a4874408f8052079c0f490e9005219ac9b2808f0cfa2eb2047c1eb00524b4c34981e903ce09f40dc83570d3249dc9b28211002a468c89386af052e1fdc3f982a5011e3a6a357c1eb1012223443e86af10611ac641184d311311abe152807119c119f6014866b08be19f2343ce9b1d560b0c6ea467d88a61ff2336cf0f204a0864758466b81aa16fc5da435183d21e52014c0290a0e19ac1a885150a1221bc43286bf28690d4601483730a2a21ba014c35110b219ac65a835906e621bc01487ef0c9f02d49ce40298cda1934014885b0c9e1d443dd916110d61b0c999844b08aa43ac42f466d8052216c18888188cd7219c177802910b621bc1b0835110b2193432787510f7614543b0464f8052216c94b881886a307ac0f4836706a10d06053939c85df0dcc65a40298052193a0aec36f196900a633e82ef10ae19b401488590ab2151c332864d03b60db490b88670d56168c33587d70fa21cfc3a482a505a6441c1a0812d10ca18640ae851b033119f6177885705fe2062177c81903d6079c06e886105de0c9426a886a85df07ac0f382f105de1a24a28466d805221641af864fa29a21ba30fc6c5228900a60f581e90051113e0b9844e8c3b187424a84971c21187670c84a11ffd18462b78561043216222b8c5670abe3a322a2c03f0a89155e42685a310a5154e314857c8a9b00fc08785458e3a0ec227ec45b26b9113e0f581e90cc20d5a1e0c7f30ff220443fb92db10010eb636a88f08757358c7ba841b1f250d2e4f78c53069623e21d4c9190f610e9e00b86050c1a2f121ccc51109610dae1e091ed0f950c7e31682f4860f0dac0ec916285bf3e943c28f8e82c31e4c820903307fe413209dc1bf0891042e0ec80b5265900a61b28350804b1df43a6844f07c64fac8e14017874e0eb400b810b0ae212dc0968025181a00a446a410b863e0092014c025181a0ea41d68b350aae00a415c916f02160be4360897e82170ea41d68025098a005c92b8699075606fc22483990d2213f409d861d181a2cd418388351106233c44781d102c20a9416f87470e862e8439e886d05a60d6c085430787520eb401284c5002e495c34c83ab037e11241cc869109fa04ec30e8b3509ba1acc40f882f10420de432782a516061d0c3a2873d0f4e0b4c2d6835b0d0d078e72c8e39092e4192060c4931c6d009600b83a70752203c01284d30c3e182c60388370db6142c3568db10182075c1b0866d0fb61e7ca22852c804b005c40785570a8a154c2a687dd09ba231c3058c071192230428586111b62030200bc017060e078c01284d3016a20cc05385070f4a1fac34a84691886206a00bc30703c6005c30fc4d10d5d0e6636b8826802f0c1c0f18803004a029c28383a707520f6c1eb806f089603e423080170312147c28d92b101820f641cc86bb03a614b486887a3017a1d5c45c887905f64b7a1ccc813100e1ac43fa41e3804a06240c981e30182203c30f83a707521b141cc832907b60f5c07c801683c719f40f187fa8c3f155c2a2861e8d5f134c41a45198d5e4afa012c51900491d06133826306c60972343c10b103514661d383a9075a1a1c28c874108121eac6ce468787520eb43438777080636fc25d8daa8f5712ec6cb4741874e0ea41d583ad0f99146620d84010a311a1e1d383a9075a419c25d90528a330ea41d583ad1b4a12ec6d7431f981a0c7a012c025060f3034183831f89b2135c41a43078752495c34c83ab075a13140df8449036e1a44282851906f204ec30e8c0d0a0e0c7c4148835105e209c359851f089a0f8c41b864b258a1d1c3d585ad1036042c1839410863f137418f461f8a3e184a18fc3a924ae1a641d583ad098a06fc22481b70d2214146068b35117e233c45a81d10a3e1d0422683e311ae1e5c3d187750eae487443692cf021500963fd80250cf20db406081e38a0e146c3084025804a141c33e851b1192230418f87f107560d840f188ad089a0f8c99982c11d6d0c7e2ab85450aa6153434340258aae15142a9854d004a0c7c30f88250d0f1a1c46348258ff619f428d85070c221fc6060878f8d8a465a33ec5570a8a154c2a6851f0fe1187e26684d31052134426988350f1e009430f8557005219f415c8c4f01820d8441b467d896619f23c7c51f10051dde1d483ab075a420425d90708d0f13743ee467d8cfa0b44343461f8c3e1e3c3bb480f8ff6200e26685708ff7155c2a285530a9a1fc645e84d90fb91f3682b84bb20a11e3e20183a707520eb481684bb204d078e621886307520eac3c7880303c64ecc462844b17051e3e6218863051a2e548da88c508961f323bbc3a9075a362c25d8d908c3f0ea41d583ad206a12ec81d431f804a0ea41d68b3524ae13146068689035e0c7c30f8c0d07520eb426281bf0756495c34c8449116a06dc3488505119e20d430e813b0a320b7c3a3879f0e8313640e88b7f0a3e235c22692bc8c3f00941d483ad098a06bc0db84dd09ae20a425981948a330ea41d68c0d166a203c40f431f85f20c7a012c025181a19e446a40258a3200942b8cb7f1051023e1148213197500962b882f90aae1514012855307560eb433c86130eee023c3a0838502161e3c269861f1181)) (q (ReplayFast.packedGroup 6 0x1abc61086af0a0e06d40de84b5032d1abe3578c35083a2c4a357c41708322ca2355c69925a1193e28a84b08c5f14245eb45e592621cc22ecc7a7101d155e008910e8a7b010c92244bd8a2a4cca217c42f12da113e26e8a36885f135c26c8972885b14f44f884d912c10d468ee8b16868318bc0a384c4867744048f143398b56206a0aec41d1efd050e22d81f082231aac2d18110803b32d401485590a8e00740a1842d06720a44144815d10990ce62168cb5005215642a3880905161fb40aec36f0c260ca463241438672050c2d9815c803b050c00e85b302ba0ce60a182ef8b6611849f641ab8b6611842f2415d88c20cea00ec34105de057400e884d0fda06ac420415d82ba0bbc1a0801d0fda00a442685ab196a0d642ab93fd06da2102177c5590a8e0bbc30981e7047e0ca465a8359273a029c0c68351085e12f428a8338885f07ac6fc842f1d1503ae0ea80ea872f1adc2ec437b9fbe3b8c1648e5286eb146c1f943418896050c1a0845916b10d062d993ed067715642a387b30c25050e19d845b02850cee3fe844d028506ae01480bb196a0d641a091d8828732d41b68375196a0d6401481ab0ffa1fe42d686bb236e46d43aa874f0a0e1df490e91e507c20bbc40885130a161ffc4028169089e13fc3fb847702864b720d5c1ab067632d41bd8373116d0dee0148cb506b21aec5d891b70eaa1df49bd91b4867732d41b988a8835706ac19d887303ce07ac06e86b0867732d41ac81f0835732d41ac81ab03e314548da41ab996a224c0d58367110d06ae01485ad072e1ab40ea80bb06f607ac0f381e90c9e21040f886af1de63bd419d81aa8c9f1ab40ea86650c9e12f4296464f83ce1e74867934121f90dd665a83590052079c32787f3051a20dc1b3837303aa221c454864d0d5a0dd443982a5047e0be4411813d097a4d321bac1eb03ce03741ba889909a222923f9ccb5005207ac0f387f9050e0d9c1b987ed0fee204432688390fe603741ba880109a2203241cccb506b200a417d82a5128a1d6241bc02904d20a24529483588fe04d425b4833934242fc553483180d22a520b9c1730cc24b0c2458352905f14545eb48298f4a065a413c1ef00ae45ca412c0d30055208605b80b10ab5207e22f81d522b118be2618b170c5e0ae240ec56d0b061ebc366844d077509d62d682749037145456a481986e606722c6c04d023e12ac09c458b8bea12a48b6452f8b1a14bc2c545938062164a3b3c57328091c7e38f8c12890312042fb812a802f005c3b34813802e2bb2407c01724c103be00b80ee900f005ca264803802e50823fdc01728711fd600b942687d7005c1f547f1802e2c420b8c01702e11fbe00b94028fd7005ca044165802e0592328c0170ca1189e00b86268fd3005c8f347e5802e50523eec01723151f5e00b92368fa3005c9b4475f802e1d7a3e6c01717951ec600b92c08f57005c5e247a7802e455a3d2c017248d1e4e00b91e08f23005c8c84777802e1f923b0c01717991d4600b913e8e97005c896419f802e067a3a3c01722511d0e00b90ca8ab7005c8664079802e01e2015c0170055143e00b855a804b143c2d485a30d56192c01287db0cd11cfe1af9106814b2e24052473d85923d4a327c36d1969007610881e7043a005400e864f010d1cc60068b8104462d92286c62b188d06ee0dd850c8e3b07ac0f3874a8c4b1aac3124467808a119a16dc2db10711c6600687908db7112c61346d780822be2357c289280d121603789f481f7025c07d438d83a60e320b6c16d09091a1635d938c8cfb005c1348029215119ae0ea90d08c4b0a4488945a78aea4672036c0d300d9139e8c29310897b1454454442f85923d42216c029085a0a3414888a0885b4eec01444219f92022c6b843c18a3a51221ccc45b07310b6e0148287051622820d5c7330e6206ac16d8684872f1924325864d11390de61ad82fb1f510dd60f581e7064e108219ec45b24fe14b219cc6bb005202d4408845b17610b661948396811f076c91840298052079c0f48c1f011d0b5e6ee82c31d45050e25e8800811f023c014866b0d5e11a2047c029011e4d9433e873d08aa1abc404408f811e00a40a181eb03ce07a49b292d321d209f43f686990b4e1a4c40480b9037206c40df927706ae0b5c95887e909ba203216bc6b70ff2075c3fb87f30dae0b5c1b9881107820bec999850b0a261ffc93d880485af0de40f581e703d23ed479e82d71e25050e0a1808f00524b4c34582d9161a210216cc02902864b4c34c927703d2079c13e81b105b221cc958881d09ba220216cc029011e050c0f592d30d2607a40f3827d03720d5c16c8887054a3c2474d882309ba3f842b0856f0b121c645f142d9a5a607a40f3827d03621a2c1cd92b10ab2151c1b7861282870754014866b03ce07a438e814305320ce48db86db25a609f434c85a7017249dc16c8876867300a438e8143053207ac0f48f4f06723ce20a1c1e90e7a1abc19e80bd03aa079c0f492d304fa1a642d38693037206fc93b887d02860c1441841438d760dd43ac93330eaa141c3be842f085a0ee41f084c90a06230c46586250286139a38ec0290e3a07ac0f381e925a643a413e869323f6223239ec66b03ce07a487488b08e3b075433581eb05321b5c8da91b70db6222c22788af0a1645bc45b46db8eaa1df4379829921fa) (q (ReplayFast.packedGroup 6 0x65a450cae1057108361c1827f21c6018c106485d8032217244fd25b08d122761958d9490f73ac443d8e1e8d4b1af4352489b860a274a44cc01f07ad0836413820c868344041a04897825600aa44ac92511ca0c1448b485d801e21723bdc77b0c66143a449cfc9059238f2447c1c7111b29e426983e8838f13640e3488b87b60f7c23091928a231444999488983a22382443d1b90d16313232fc65f0a1d22169db8e50910734a469b84011a5918c631a86310a1d140e0b885029103116437a45b984d200a42de85b9100d21fe35e82690052190c36c801690fb16641b8487b85923ec243cc6430c8a0dc20a7c021029d216e2c1818302ee216a43bc0d508d121ae0ac886a8137026c06b48758d1e1a842ef48739b2a4b42438c1ad17e921be2f3911a908f15e4423486d8942324a435c1571925219e7078cea90cb4a1c1ed486383de00340e487430d612186106816510bf1d0c0e4485d80361fba2a2c1b9036206620d2c18902fa0722005c4a102aa2cfc2a287630016069242dc14f03910ace159850e90b308ac1148d0490af189c1bb4855889211a2428c5f30a1d213e11e91ca820b0774082484b85c64a1a424c827041d210608e802a9077016c99e47e78ad212a43f348399072353c2ae8d4c907315842b28dc4906f06e40df812a90630b3c743450182e214023d6c1b3038a04120afc7ad14be057a414d2c31309208e2ad84c490230a344e1480d9dce3b8c3338eb8869f0d3c12e480985120a4c50f4805a18e46fc902480190020b3c1608e049003385c1648fac8fff357c7bb83fd1ee91ff689092011f260fdc7bf4145828a04aa3fcc4d109ba26aa3fbc43123251fce033806303911fb60dc912f216a16dc22346018252180459c47e3894e4fda3e7c56927151ece26489c5240d1e96263814702711d9e2ad813715351d861f883ef0b3214023a8c16503911d3e3a7815902aa372a3a7ccab02ae322a02bc05710611cc602b92448a7b015c29e472b80ae1d9a385c057105117ee02b85fa8dd3015c4f546e180ae2ada176c05705d91b6602b944a812b015c04a45f980ae17e22f9c0570be51ac602b90a28d4b015ca09469f80ae25722e2c0572171160e02b92888a9b015c949412780ae049a295c0570f49149e02b921a8a4b015c89e446f80ae1f3a233c0570fc5101e02b876086ef015c3a8411b80ae046a1b8c0570d49072602b81c884930be44cd82331cd108961438289124d071e26689908387070c26c84d313d9070e4ac84cd12b506f638881b58da22c020d2c6e90b2504361b68334817f1b640d24091842e07b202bc225036a1c2c926867906ee071c1b8810d017e015c0488b7b16d6126c01f855f07621d6c3b1875d0d9a1ba4368852316de06f4955853f049106f60de8acf0386164a086c10d16c6071e20381c700ae02fc10c8561044a06d438586790322043425785690c3217dc2e28ad6880f071c02b80bf08ce0ddc11281b50e160644926810d043215842378407158e055459f913900e9101e2b0841b080e2bdc59081550a9911be56f8b13186a05549a890f700e9071e02b80bf0432119c0da870b249a071c2928b131856149c29f92ab186a30949a8846f0a45149e0e3810d0a4a2f842338b13044a06d438580bf00ae08642b080910cf2122431d85890f6e1c5c9828bbe8a4b08940da870b017e015c10c8561012219e40c8924d021a510c257856907a218ec30c85890bee1ebc5f685270d9a148a0e3c3af00ae02fc10c8377038e24ca233c73104490dde3708225821a06d4385822506ee14941688afb0a56119c08e818f1611149602b80bf06ee08643a78c1d0d62125c1b88933182d0dde1bb8b868493122431d824886ef089402b874f16f602fc0da870b06ee12bc5b5855f0e5600fc24b83b10eb61b342918b6f07a610345bb4377844a04345b1872b0e9e015c05f8371170e15745bd849701222dac1bb803f07624aac3ae853f07a61b449408b770c76172c2c1437796f62dbc5c38b6b0a46158c01f8376844b06d4385822515b62b3c1688acb031e14ac5634225817e015c11287b30a4a1cac09685c50aba2e1a292c7b3017e015c11280910ac2149434f85888a4b14944d045c5817e070c048852515f6164c4d085c48f6702fc02b8225038606d43858491096612bc57d85930dd21d8c3e98b6b05a2305a3bec495126501d60198053042e01d23a7c1b5249a1c2a086c10d058e0b14395c1b50e162bec295818f15fd043639582c9021a06d438580bf249a015c5bd84970d461d3c56781bd0062014c346c1550d191d3e5b7801f16bd0dc60da83710e151cc60da81930e151cae35886e195f606d40c8870a8d632cec0da870b0a56063c58746af91ba0bec47046a38976148c5a092f68d1b01d437081328a4f2d0c1648be4849309242c44523897643fa203c5250a462fe49028c688493087c10c8b5e837b07bc9868225159d06d60da824907fe101434681bd0d4630d459583cf18922bdc292852321b24a7457d8c69260e055425d89aa849309242038c56849302fc346852704921abc23483cf07aa30dc57380d926422dca357cc4b0ba62f1a124c2490e562b9a124c0bf01222dcc2b0823104911a7ea0c87b68387014c02a81c28d1b1a7c34685de880f105c2028c28837b06f4594840718ad06f620e8405163506d629185272262) (ReplayFast.packedGroup 6 0x294a12cc259158e0ff607888d726a64d52052c7df0a2e011c54c801f06f64dd456a807b014a0414062825911624e7401542599e5e1bb41fe86de814b4ecc9ba82db1232114c1d9940f115e11e4015825901491f7e54c801f06f64ecc9ba801f0fbe2b54229914f020a472c06285490e811f7e58b87de88a70cd44fc80f3062e0a549078acf1d550dee28b8047010e20ec54c90d9003e011c00e8ad5010e017c3ff8b0300b62c4c2b492b9076e18143058b3b16be1cec15c84531e5e235c28a837a88a7114c96347ff95aa2174023808700be1ffa42ec047010e017400f84c90d3221722e0c44308824a3c0d881bf0b812e0e1a182ba8b2f166c2cb887896ff0d0c4c34b63a5d221e254ccb6316fe2a646b64b7f882a0fec6b14b639aca3e342048f9a95330ff47c9490993261164484499d927e11740794909889a2a6242ec047010e217447b8909133926060208b6287171a041c54919955a474c14a842c90df0eb4437826286074a9c2d1891906360c0c4c0486fa51e21ba37ac69916b1114e22986f4933b267499a47838f061bfc20d86de96ef2ddc9118d6c96fb329426c91db24c52dde2008b7696f74e541f883ef0cba21e2568cad1251d2b1e963920f158e11349c24b778812357a44dc89b12312c6e1298b1a92f7028c13248f192f623c2446c3a909ba33920e3c1c711192dce4c9920f06364b1a4bdc88f03860c6c18184cd12f52dbe94785e6838f12440e381c3052a13648c44b6b89b20ea2446c869111a0a540e1472d8e5a329246ac03b11a92d8e01c803d1a5127360b389cc960718ac4e292a126ea155a537cbf328662612478c8f114de293c18483e885b72c0c16d495b803a021c4ad850e96bf0eb43d38b598aae2c4c3f783ac96a33bfc7c18f4f0d463e52594cb291ef923de4a488f6921324244a4c94905160a5c4884949948e0a244a4490996a20a2c14b909a88a70a2c14b845312112d46864828922952d0e14b80f291ef2fdc500439391ee0e4c22f88f696831d7c2234b3b8f4e0a0a59acd5f006e37ba595d27d0f992ca677d82191d010a06971805f25c203241404b1b840a143a589c01322f9139e8ee857b09cd2b56878855704c62b54363945323364f749d44ad5a1e2178423082630bce0f541e9855715aa1b0c8cd85df27c24ea256ac3351afa295418b8ad496232c4416882c51c152c467dc82c91c592c3e74a8dcf058e3aca39ecdfb0e7a3a32454c55f11512c262b0822b0e6d22a65a883b0906b4b2c3f44195835e06521d3cb03074d203e2d888a88f57146c41a4777a5a6203a32ccb030f5517fe5818776868f17fc1a3445788ae46ca0b6c65902d92c0e9b2801c95ff13cc252854107e600842a1848c95f7020c03e8085003a00aa413c1ef104d2b1e14a8f1486d70a341b542ed87020bb23ebc1eb0fad23060c4817d0a791ffe4fc893f08b64f0228bc3d7003e23043ff8f8d080635921fbc0d703910ace159840d0a2d0ace80a83f7203505ae0b582b292b32b1c4ac4af99bbe0b247824af79bde3a041648f4a95c327e449f829305122b824eec71b13ba23e414689c095df0c3c18a899895db105c7cb4ae785e64dbc3a14ae192d2137451247719eda3ae41159044814b00ac3d880a4883f107c3b8852c95bf098c1a1825c95b72b6c6b691af1ac92b6e56d8f7708363e6a56dc415081e3dfa55bcab71ebd2b1e563840b0822401256bc3ed07de152400c820a8687098c1a1826695ab2c5c4fc4acf845640623f4d36f0fd129f618c8a7c95970c4c18889a6958f406c7fe8417202d2ade7b3840d1eb1096612c850e86ab100480942b3996a0acc1aa4aa793f210b495084c70796487a4acd0232002103480b4125824a0722478c8f112b12a565ea841b160929be18d830312f1297e2b68b4c94a7031412e4a3793ca272c4ea8c5913cd27ee26489f893eb33b420d8cfa93e34a7c660421b84363be41118f7093df4b2c32349199232266244dc89b12c5190635486408567095c159835293db4a1c12049eb8ab6131a4e9c9d31906100464449d38836100c68949cd813e09724e1c6c3113a177a3b7c6ad0ede14b24d5c62b0aa9268e63288138d7e21d4965881308de005a4d0c0fd01ea07223bdc77b06e1266e3618812868f0d1c15b40a181420fba4c4c7f304152576108833492b7017c2a9420983de0824413c00d104d037606e91dd166925161a880dc833b12a4089419b996a066c0ce804502c924c60b884fe8e6b0e043a1802b0392049417b40c381861cd248cc9e70612295a451cc3b1145245e4d1850b135123c64ee83051399235e4fd84d312c5092612492a491ab00fc68e4317862a0c3c18b8996915f051c45748d39aa234ea468ce871bea233e1678f5e8d2732d400b42398d7e17743498238919b0fec6d948cb8e860cca464c3cb0055231e60c8409216123164aa831312c1230e73f8f7104623322460c7ff081e0fdc6b148bf807e371a45eccbf19a503de6ad808b1ea901e607b80789173055c0ac8c8c916f18c417b48b583b62e42459c599089122c64fc842d115f11ec26240f192aa134c4ef407981e2046c03c465f92fa26e44db8c5913110d5e1ab865b0cbd22b604c8448888b111487748ab8cb60d5a454c5af100d229e26c88d8829f00640a748a5a32a083a31cc1b3038a03fa30bc5f30c2e14fc31c48a383b2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x118c13185e71afa096e56682cf0e190816102825b100d020623385a10c3e02020b1c597100d0206233808100f62b5401d82db014a03d407e832b0b42182c0b1802b08c6007c58b883104c60cac1c0844b0bce027c4d082e9150e0ff2418c5b90f99058e01081628e3b09448d145a18b42310438e476784c6179c397471d814a119c2d08463062e42cc13145a188ce029419a836d27ad119e01d8ad50b421c7444287a90ece1cec362827308ce123c0e1476796d60d2a38ec5a1014a155c01d801f15aa22143d48d950ece1cec362911f08ce06c4141871d10a91d9e44285a11b2a18ec2488b130aae007401d801f15aa0eb41d48b5904c62dfc0168253100e15ac4188767110621ec44f85cd113639c244fce1d1d5e0b247d7489b8b9a08ac4548ea68ecf513c4e284a70ecd22162d08c4100762b544464883862a29d2386c883110a102420d8e328b4316846d8870c8b43226c2d0803b15aa071a44dc5a10e1a02942ab803b003e2b5458b944f138a0cac0d781c10d8a0e6c2fa826306c60dbc2cb825d0c3214fc8bb889e8b4302943868ad50076007c2ab85a0906308142a945a18c0a183400e84690ebe2d8c2d08beb07591d4e2b092128e470dbc133470d95aa0cc401d801f162e24fc5a189f889f708ac499403b814a00ec2ab846307aa13ea01dc0a507aa00ec052826308c60c0a37bc5f706860ada219cb1f0aa21bda1cfd2e916c610cc5bd41cba5d217920b1c3810e86058c0e4403b803a2c4c0e5837d007601148c6808703b6017402d852b0a9a05dc8ae839b0d121b1452c83308077072c05283d500760e7c38686c5075605744ab917708ce14fc2a586710c311c3619886c10c290e7e589803b276a072c1be80a507a60f5400e839f0d8a0eac8a1860d0c0a190c5bd85950ebe201c43c855325c216865998141077a22c22bfc59507e50e7e198839e87cb0c5417f89d0873f03dc8a482c30582371a11dc2d1047507967418e8907ca39ea01dc0a507a62c5c0e5873b106602941e98b1703961cec05283d307aa2c4c56a89f901e6263c418857f16fe124401d80f715ee07941cf87230762129c3ad87810ea617bc1f2870d0b423e2a3a9ce89059237da0aec7231abe05747bd47238e46105c20c8d6c8e473e9420d8d688397029456a897703964c04234918d07a61c8c6ca8a530aa61834302918304c51c8e022808700b64c0400e92e90c1a18143af895b116621e227dc2630607179c1d541cb814a25dc0e583d307aa2c4c56a872309f62dfc8a483ab01ee23c43818273289e1af437e8303113614541618df889f72c5c5bf914909f6070a391c0a512ee072c1e983d516260074225860d0c16181452987530572098c2ce8bf30c4e4a6439182668ea7072c05289770c160f4c1ea8b1308962c5c1338b7f0e470d648a484fb11ae07c407844fb81ee4a9c57b82c3070f106c690423b85923d220e5c977065602941e98b1707020be41ea8b13003a2b540378a5308d210cc131826717e60d6455580f710f20ef427a84fb09f2496c25b870b03de070c44781cb070e1d4c391823b15ee0b2469084191bf12aae131859d05c6169456f4a53814a0f541d5cb77075525de05283d5066a0c5c8a442fd862a0c3c17e89769057235c1b080f08f5b39fc4998f688ddb12742508df8820b128424a8df6814b02945bc80a5020a20ac9ba8b890f5a4cec1f84105814a2b3c56a81050aae011c131859d010e017c37689578b4a1c72082c1051f362b3c6b28047083a4ae47cb48fd9d8e2f3c6a346ed8aae23f41f84105814a2b543768acf008e0414529895715aa1bb456783d1008e04145298aab251e509434c868b22aa1164323848f123d2aae56a80a50dda2b3c1e88047020a294c3d685e7258e483c563848f052a03248dc8dc30d321a2c58b864701e5294e043805f091e1b7a082cacf0dda2b545558ad114a6041496383151325294e1e88a5316e52b466ae84151ecd2aae56780470dda2b54043805f03461b7a529d4251b2a0c5a4abd14f287a294c13148d392ae257a437c5f70c31217616782c31cf520ae2ce82628f073d642508dea8e8339f46f582c91e8d1c76131859d0e811bb60528aab0dda0df438e885d008e0f44052801d010e1a6c02d8b028e3b2aac376832506fa2b5438e8b8926ea453c0ee92e110564b1c3c18ada8e3b2aac3768325014a2b5436f869b15a24b841eb801f11a6103c59446ed95560294195886f26ea020438e8acf07a21bb40658b03888e231491f4acf91322b6a437caab014a2b5434d886f11fa4bb456d48fd803e4a3c1d6486f803a029443783d1008e231447e486f95aa2b6c00f886e9557029419a837d10ba0cc456a8aab07a22c5c4ce4aab95aa2b6c4ce801f162d21f643e861894a70d8c4c2487da6fa17ca2cac59510f923f68d88446918b16542ddc5bb100d22c627c84b690bb4dd45c481dd10561a6a082c0cb020920c65bf873c8fff120c08942b185620bda3efc04725711bb634d80a480772cd401f803b1a411b7e22d845911f9145e0ec8aaa88f31844229c56117c50dee4188df4862f0c5c462825986220c644f240a5814a0dec3d68259229e098c9f28105018a165c3a0425995320dec9ba80a50a2e0f444e28ad504b2182c0e3425995322b541bd851704c6099c8e69375014a0f444e293b304b2472c2a4915f06ce) (ReplayFast.packedGroup 6 0x1d4436384190836408a363cd87082e360a1aac6c70eb6105c1aa475f826a05d402b802a8d8f401481183ff202911fe23f8ab08af327541af89e68603090c180450d936213444dd430186020f6c44591dd0a1a466c36383170ebd0c069658c4704921d7c4fc857906011d7e12492cb188e27e421683db0792178423092cb188e43c400e87ef09221dfc3ea8d7d0ebe208492a47ef90ea4b2c878801d08de181c307850e8fab454c89182628f0702dc05887e88ebf30c449990050eb740042028ffa8ea34014800841d1af11c2638488d8863f0c7c17e45f99022277a243c5f9090d1cc612b850e8e3b10d406b470992aa0a344a746ff93ca0a344e346f5826a1f321fec5b50eed0bf617e83fc8db72d5c0f642b3856640149ef8ffc8cc733cc0aa8e168cc322e4862463187fe3e4a2d0c3490b36198a2c7c5cb0a5d0a162df80d50509162e905850e8af349b4873943714a9153689989b087cb00d401f8c90860327e45d383e512c20c044a843e586320f921fec88307f90aee8768623098613142bc92ac81fb03f415d44db8572440473a44c1a5864404a1944ad8ebe1102251c2c91f65078e24b905708123672060ce5903c6127c06042818c8a17cc14040f581ea245a247c41b1a6503d626980f488cf3f841648ee487cf34d41648d74873f3ed41648e2685cb1f5436d82e48727116c491434588b624fa172cc2f20d610546cf42db84a618c20b8c17101410a06331887884db0b941a281c8840b134c47241a383a2469c5eb419ba2662aa20cacb111d7d05fe91a88fc82e72644268899681eb2aa42858aa281e306dc0ca40af831605fc0e440a58c56513c2aa87e6807709b401d40818b9637f201dc03b1b62020201dc03b0102029497d80f10102029497d8d950076010c043806100ba271402d819b038e02bc1ea85690bc2111c9758b5901ea182c0d1882a815f00ec0218081014a4bec460808700ba066c0308d950aa60c7c3d489c516260f5c05781a3038502be00e858f100e471c1f389c308d1029601d80a501e20e0419540a5865600ec2ab8043010202941ea80a70d2e2304043806100ba271402d8b13033618b417b8205091602bc4c38b9d13ba070c72c86fe815f066c040862d0076010c043805d05ee01844e28557162602941ea80a70d2e2304102848b00b602bc4c3816702e6502c65c81c316524e242b88e59007e0ec43ad86cd05a23a0c73285231d11081625b858f100a431c330839e815f029c34b81c6814b0cac01d8043010e020402e819b070218b417b85e10076010c043805b00ba018404088c1038e02945ac80af0759029601d8043010e01841eb80a5010200ec02185e1010e01841eb805d138a2c4c0cd860b130e162c0b392c3281620ec48493c110563db20e3c18702f607220cdc03b0086017c05a8086815f0f5c2dc80a58ad24baa040c26d015e0f5404085e10076010c043805f0aae00741e88b0d0d124a840cd40818076010c043805f0aae007405783d507a2071c04092a10bc20cd4052848f09b5071e01d8043010e017c05783d5066a0c5c0d18f5f0bc21b7a0cdc9f9133a4f02057c19b015e0cc462040f98a7e467a057c0af007603e444c8317007602bc07c819b06622ada057c19b066231040cd8331062e071c102803b008602bc5ac8c45075902be01d804303360cc418b81c7040a021c02d805f00ba439c96580ae840b00ec021808700be016c58985e1075a09f4127825f056a068c85d89cf13c60de44eb41c7862e00ec0cd83311eca08147ab8f590076010c043805f1dee01847ad8bb901e237ac3c18ba90eb61b342918f612202071a102cf591ece105c0c98f62833700ec0cd801f0982066c01d8043003a155c58980870e860a04102819b06da0a0619a80a48337066c136c0b50075071e1638f468337066c01d8043010e00742ab87431626071c102421b926637ba102c05b0086076c586854d0d121a2c6a287ef0576154456941c786da066e1c08335062e3d6401d8043010e017c07888c11bd63d8c25181a3126639f2092c02b01fb048409240f59eda3d5c10d839281e3010c0ba81810e6102be6c68ae0814b00ec021808700be01742ab82f5106a1bd2040c03b00861a641d28b5880f7046c09c403b97d602941ea8081008a00ec00f8ad5015e01ec09c8119138a071a03dc0af014a119c07e80f515aa00ec16d8081008a007c03d846301e236543d484ad0966513c102826d0aa6201c97d811b0ea200ac0cd814f06ce18b46194205810212cc25680a508ce03f407a8ad500760b6c02292e302361d440158ab1029e081456b872e81e3119c03d80a5015e03f407a8ad500760b6c0408045003e112c17c92e906561d4458b82e90c1609b4140882b01e212f446b428185020a1c14a935d14910a068d0828b0e1109b62dc826c815f00ec56a891900760cd4233807b15aa0b6c0408045003e02bc0d189f9115e00ac38e935509ba2a92057c03b014a119c03d80fd01ea2b5416d8081008a007c971811b00560a0458b80af25e9119e56a803b0102011498083ad16b216e44464081814a0f5423380810c3e1682040c8310b420204233832b1b2a00ec00f8ad5038e18aca2785550bea186429f9177034609b45be48318b420204233803b003e2b545618b17038d0a06970825105010ff64a882fb12a902062338081014a)) (q (ReplayFast.packedGroup 6 0x5f44c4853d0601035e1b985af22f216cc2da90f104c2099c236825d031205f48b78245047e035c17685a68db7159436d4b398cae4c722fec5fd179238e42028e32964f380c2008dfe916308fc01d4149842205222a1d1310142065a22bc5430a7e22c459c43e38dde1dd422b40dd87c6115a063d1d50076040a056c36d163207741be80c7023602b409c40c7996a2c640ee80c5018e03243d88841023e0e6c362833101ba27e2083c03b020d02b665a803b16320774056813506621ec436280ff031a0e6a58cc04917d52956959861490bf00540138138815b04d409b81dd06fa1ec407f8175015a217a2c8c37d07022952126c591049923564c088d4953b2a745938b18980f418c82a840520bd301620b8c04980742f480084952039229e8788c03114e23fa601d0f12685229e878801d0d86153c2ef85af100e229a5fcc1270df917ee1b882e70bf52d160198b4481af016c06b4bf78372033a54bcd3b18f208c46b5484986e20bac42448a197d2042c0628a968ae714fc2a188a0887b15cc21e4bf58b9a345a5f6c34f02aa1c320f0c56f03c12f9663d808b19d12f1e2328832952f145c8e7444d889a2a5a4e9cc0b27e521462b486450b2e21422cdd1251d8d0d3e4e98bc683774fdc095409f813e06ec2cd834e979f2f3c2e6910a97c7079c035802a97c33fb441d8d7497bb1a3c92544a389463aca400ccaf196d1a1e40086868e0b4a9c7b3902504563ac20cacb110e0a065241dc83b0812416a463c8c7180523064608da11b8a105c6e048c1918241b420c90989183107420d9068873f0e7c74d88c11d712f568218e5305a23b8a5e7ceef1cc20b247f5488983ae2222067c1bf0256033a12bc25704c1102e2058f7e8ff711f43fd4bcd9cc6106c69a4bcb9bc6106c68f4bc9882e10047264bc79a1a34242048c808ae315c474085611ef92f16010847b13d50d0658b834097830b146f44bbf83ee496a55ec50b15791f6628a87d8911307544444bbb9bda08ec73f4bb58ec213fa5d8d10317e52eb622d864e8127024c06b4ba590022e946ea4ba99eee12846fa4ba7970e09025d2c2c31d352e6e146896e914b2e6c4524ba1851228925cec04902712e6e9af83b69727091411f807d1723209c1074b899d0e3db41688df482d700840b5825c915b07ec11f40e7839a039a3f7c3d504891c6634487ee8d5319140f7823d0e320f7413c898287830f0445646698d5219a25c3c57b07b5225e0b28896921b0f4c12047d98a122a323b9c4d3147d19be112890c8847108c33787730fb1107e0ea841e96fb1f5c4f64b79826a101a5bbc0df1a5d251e28a8509128d2dce115823719152dae7ef9043058a3b8a5b1c6270c8d2c0e04e8b4095ab0ab456a43c189b22362125c21f04950c560b483c084b30c5412c499b8c662c0a23fc51b08fd23e625993608a2f02d428b47ff828e1ffa2a7c54f133521060f58840909b0074878884c90c3079c43046178d12185a431c1e710c5229e45388f895672acc1214b5f8d12465a5acc137026a00aa5abc23d07bd2d0e22d935882af055c0ac8c9a967707dc9364b3585222472203c1ef001a101a594c1ef047d052601d824880db01f40fe814900d90ae615c816b056d221644290ee963f4f3c84f4b038792130a570c54521c52b5e193824104f24e4a56ac16f00552b465688ad3806e00f46a34ad19baa00e469747c7a8ae1f1c5014ac7958e3e8a4e8c1f913a12b3e0fc87cc958f334c74594551f0d21561e7885495871f3410746a39ed63be47b786a31e91208e08f8822956f00345e0852317912aae22c845b12952a96067844695473df44998e8c84fb020c57d825104f92a1e4b7893f052203ca53ace3b05923f1a536caf526ee133c5724085810a00ea52cc23d0075294e1c886c8926b24d49cd475f83021d7a4b7d37312de25ca19dc33b056d17064c285c094230aa449982a693db337c4c2439f873e0b441628e048baf1a042eb427d8cfa09f24e8c2790f99175614b85d4939f0c8c4f6496f89a213744b749c3846232341648cc4934f2694472829907d126868c28bf31665262e01a803f1915215e0f481fb04f2215a4c1c241064e4a1a37ac1370de904960f7800d03d209dc0fc8251024925de05880b70055256e163823b1cf5255e1ad8a1092ab0bac19743f78fe60ba41fb495183ee090240cc51f103122de10783270415132e3bf88b7065d0ac626582b08d63090419386b08927124c7bc494fa3a62ab4147842e92470f7c21c83da9233090419a49178b7209fa47eccb31d0e3e641188cce91e316e433e90e28bff3a2c7d1823119a50bde45981390e86047417b42b18bfe09f40df82b10cf923664c1835b06c2262a460c2c71ba922e63b59101096d209635986ad0d6e2b02067c0cf10491fbe345857c830b0fe43f7416d82da0ad20bcc18502f20722442c88521d922ce0088b929163006c5a948ada7f629fc1ad8a6c911b1a2444648a986c2066a44dd0ed1065223634886990ef52216442928491174f342344885a15e431a441c4cd09b2239a41dc4030836421a418c59922451cc6512831912d1162e0c4817d0dd1126e24d8401083636ba293c5270e62149c2c5482b934e0c4c1f44811930a0992402d11706a91fbe21a81c88fab024c45640e19a4203846fa471f8e3e05423adc9f518f91d4628a876e8d8f) (ReplayFast.packedGroup 6 0x36ec2088dc10aca4ae40098047190e05541678d85042e355c16485391ae91db63b68401081204cc6d0878310761be62b286f921b234d237cc3d5079e321c6d4815500aa20145a243bf8c8a1b22099c76d08020efc099883b031e38ec168819320610efe5cb81338eda1014200906921b21db4200840520d210246e0804b247e20ec3b684051cbe00f4200906907f6423424884a907aa0f3c8498d1720ea043c25d8155077e1be4099483b8eda1014776876d080220ec766495b8bea129c30c483b90761db2466ce7516cd20ee2048b971a991db64668db3107643644668db310761db483e8edd0aca393c76e83d51a22055403b8f90919b233482d84172106063c7278193207e0b4476e48cd919a393c25a853a87d71c1c1f589b0919b3b743b6907d119a0f5468848cd8eda41f42b283cf20de055402a88cd16891db6225876d0f0523361148f908edb0fec3b68411172e420a3c1c783082a23323c1c7831b75185e34c861680f3084c03c493183d2296a46ac40d180923260098bc4918f0c9c01d419f85f2067a44ac3af11a90c561b98314911b0ebc3fe44cb8912132a358c6b10489221656b824487ef0e041fb485f939e09123afc0490ebd215e1c1885685ef217c17b48839306091230bc69d0c2d218e1ac895a904307a458d44eb8c96142c275481990422a6a402cc87152e08a46a643ed87e62c0c1f647f9a1b20582226c4590899167e1978951066915460f492c3130a24c21cbc0ed22220e5a279c7a91b2a167a246cba309e6154408b848d0312049a3f1c2e314dd1f863d786cd000d112602a8448837b01042b0822b037a31b215ec231057908b60ac822d168910fe108803a867710fc0d2416da2020cec8f1816c8f07102483e474783de0034031806703491cc65808ea88c63105c3184719942e13744b347078a2a26d2249c49d09251b8623487fc8d73203c96841cb8422072a2c8c68f07021a741be8bb280eb18448b4807484271b842c886b925d2303c5b2800d15b22ee410993668b231ae497492fb0b211b8601d86b9a1b2029c10886b90552284424e84950092063c9778c608d73124425a8a108ca72d2412e448b8682122a307c2c91ab517c62578cd88aff34fc63e82291ab915562aa8cab1d5e3a9c5748e668aab2f7c4998ced0fc23c2a293c0390433086423c446f911a130a224c229275d0e961348b0886f3114c59b42f581c64eba109c56f0dae1c44368870f21ae159c10990f517b21f82179c561046206f45c742ed8ac206f498b42b98ac208c402a8b44840b13cc5f940d78afe008437040cf833e1b0411c837305ea02d405b80b1019e26ac102844b0572141c28f851d2482474c88b80d708d20f0c5998d9909610ae665a9229254227ac464848308f649044024205819e26ac17a819f0472256428f851d2482445c15940cf833e1b041b9846f2452141c28f888f03ae033c1d288690d7242ec88487550f3e2f5a067c46f06e648a428f88330c521a7434482f5016a08e406784691346466c17640cf88de1a2434c83732452147c419860905ea05f465a86290a4e1a442f886a50572189c0cf80b722e21f8c11c818f0c3a02d405386c1019e08141798449250e0f4c4f8824503850816225888f08c207fc434806f01d208141bc446f85ea02c405a80a7033e08e41b98555106624fc28f860f17ba0d544ac846f08c210c40ff80f300de194c3fc90212046173486946538a3e02c405b823906e632d432a8169223a11fc3fd802b232a1c62074c29901d20e32237c46908de0fc217ac19f04721b1c0cf823906e629a2139d26d23ba4f6a0ffc3db08620f7a0cfc3730d8207fc4bf86030c12067c2a4865305721af433d82fd05ea182c4d1870322e208e413982650f0e231c1d582bf17c217347ed8d7708063f22139c5070a920ae4381897f05fa32d405380b5016e02c40be8189031e26cc22c870704e6274c1668df484e726cc381897f05fa045c1398863048601bc869888311291c1e2a487fd08d209cc3f180cf10c608fa0cfc6c103fe25fc30483730c1632d40cf42f58c06182432c80cd06e632d43d3860b0d7a45c40a082f3033f067c2aa42f38ca647a20ffc6c104720dcc65a87070a3e183c914860b062e27f417a81ff0e8e19ec17980b701622de4573931300550c4e3988313062225ca179c3730a3e48a465a8819216e04dc1798ad515e50bd63c190b705e920ae05a858a8e0f1c1c3608373062e20ac41984d709b24f344428b3b24da2c5c8fb899f12e6091c0f783b904ea4fbc8f2482b90562b2c53e4a699afa1e1c1324721898e1a5665a882101e1181e2368afa84730dcc05985690c0e0f3c11c90d9172e151484e84a9171630b491484c70c1602c405a83cf22f2029c534872102821a52534d19305061a52303c37321b202cc5cb85450ad242742548b8b185a48a4263860b0c0e45e405a8ae107ba08e4223913106e6453401d865914d12b862b480b3213a12a45c5837321b22e5c6169229098e182c5ee9179016a029c5e4911717e611bc570869581e624fc4b786950ff314243fc925d25fd2f26059837321b22e5c2a29179016a489442a4a69888222046d18b8894b71e9c9d4498991360cba2d3c085274d14f69508bc511910de652d837914d1085e02982171689035e1b992250d4216d48bc85b101ae099c176d0f10312))) (q (q (ReplayFast.packedGroup 6 0x242c22d83eb143a11548a68a3888ab0fac50e80ff121625b40e6842f0d5a1454296879b0f3a1c048678455138201c486a84d321fa03b40538a31145206a4882815b06da04b407844558d9610ba227c42f01fe242c22f8455146a0bbc51443eb81fe242c2178029089e28c41f58a390d7a0dcc328867b0a0e116c25843eb81fe242c1f58142889f134c4b643eb81fe242c2178359235a1d543cf895706c228e40b386bd22de195c0679249223a2ce42fb92850d261a7c28388cd0b62451c434433fa13a0f6a18ac0c900764e9a183c02b0906140217dc31105f625e2117cd1917ea334a07fc4a5062a03fc1c290f1060e25b40e78a3506221ad43aa879f105e18bc1178bd2862b0d6419f4307862a43c451a845912da03fc4ab831106c212c451c8507060d0c5607f896d039e43c451a91bd0eaa1e7c417862f147208be18a8a3281ff03fc1f4844f0c3e08ba07fc22f1b6208bc06481dd0052021407f83eb110e097ca1e43eb83ba032407f876514aa0cc41f58793024e226a117c4a51439088e1718346842b088c10a822f1e69088e77882231ce50036006848c8eef003499d407b801a01ea19dc00d06751d7e006882a88df003423740d7801a035a2fdc00d0bf509b6006826c8e9700345fc472b801a2122385c00d10a1058e00681628df300343af4179801a05e20c2c00d03091ac600686b0890f0034243458b801a162a0d2c00d034903f600680fc815f00340574597801a165a0e3c00d038d165600685948dd300345bd46d7801a1dea350c00d10b51a7e00688788d3b00343f94697801a218202bc00d00ad1a3e006872a8cb700343854639801a1ba204ac00d012917ce00685f28bff003434f45c5801a17122c1c00d0b05049e00681268a5700342954525801a14921bbc00d06ed1796006874a86e300341b841c9801a07222f1d27b08ee4f422d3cfef1d4a1df47f940ad86da02d4a1e803b015a21c22c8c2c1059e382a298c2c1059e37fa293cdc71be237ec64681b3057901e603c803a8a1f0044010840e8957120c29844a58192169a207cacf0eed100e972868687d7077406882030d16307c12f839a876f18ac93d43838c061824410832a8703153c2ef85af0d250dfe1ed84c909861294255881886fb004c1568ae6865b003443e42cda68a32820f3c1e70eda3e9a0f3ce8d043a079c1668f7d079e3e9c1ea8cd5065a0df42ff841d0df2012c11c8cd502aa3e242b483b709523e7c25d851507d50df61e78f8908663e7c29b8b970df10cb61668f7d21b237ea166cfa7001a3a3410e82110836105c6b58fa30e8e02645f8818f077a37ec01d8249108e21e41b8867505923d4c22b8488857f178444042a982ca4ffa10ec2110076087208dc00d030226144f682770236101a153d28721da464a140c8d520fe0ffc847426b96d60e7c3fc8c31058a3f0420b8fe2848700341408614842738b412182131c4d090e7178243082238aa121ce2f0426389c13584151a4d084e7178243042509ae10f8b971c41084e1098c931b9a087c71083cf05e6388a109c21f1c420f5410942438b9a37b2109ce271c5e087c71084150822084c693421f9c5e087c6e68ded1c5a090c6498e2f0b9a06f41e98e2284971c9486b824a82d732d4287825d0cb605aa121cdcd1bda08a40068e2f0efa24cc20d84170802103471484911a4e38ac712848d1c4d087e2068e2684272e5c71541f385960afc1668dc8839729fc2d18a7a838b24ec2d18938838337746e385cd1bb506ce2b285611f4d03ae14880bb01d506764668436820f16d4622400d83e600340f781b3020e0f5412092e8820f084c0e5800d03de1a84347838306fa041c2f18241010a06749cb41b3801a07bc0e0823f020f072c35081c50d1e06cc1c1837d020e178c1d641c18bca07cc00681ef03821a3c34e823f079e191c4fd421390ea072c0f9800d03de070434e838306fa084c120928d010a1324536421390ea072c0f9838306fa0eb401d853b0c7106760f981c107060df40ce8ce68397072c5988b5d25ce0b245db41cb96ba072c1098243160a00e45e88c6d0e1e1b3410f8bb903e600340f7838106fa15a44d5832d251a2ada121c00d17a2084c582863b0a4d087e17c859083e71a5c0f98a95055107ce34b838306fe07cc4c28a9d055107ce00681ef07020df40f9821f04820caa10fc403001a087c1548243054e2d6c13586d70f5e435c609840f16da0f4c5ba46d7801a07cc201821f0ade0aa41c0837d15ba0cba121c1f307020df4197800d080615bc15486d70e221b4410f8adc83e72044201800d043e090c5d58b0b16ca007c13581f290230be440841f383e601646004811801a07bc4588243801a07bc1c1837d04860c0431c83ac88070aa41bf838313e21a5c59184031022314234bc0a70d2d27c615489f11422064420c8c6a94232e045a792e7162927c6591869784261a5a4e7c6710cea209a4dac47528a526ae25493628d1b00c434649a383fe179a4cfd3270669260e878895e886310c4891483b944e279c144892c900b20942964087810a021a3c1c537209101de10b841521b21e0c402907307aa343c0aa8ed50aca01dc7c44805842e105486c8783083a0f3c84692b9008e345477281550aca01dc7cc47839caa0f3c7224217842e3532219caff094a0edc00880130865085e86c8d350df2) (ReplayFast.packedGroup 6 0x17d499c40e58b620f646f2806521e20074177860907aa4b449f88813081e203c0728b8517b6122c07d826081cb16bc9f8826108da4ea44e683530ed6039230bc8a9111d182603285fba5a243c400e880f0b79176689787608b634b4403290f1003a16bc2d88807007616f61ed8569067d162e0258300893f1bb424f8dee8aab0b247e2454988a20cba203c065080e4c9c4ae90f1080e02dc05883d3264e1184032801d0a920904965801723262f8c46486148a930ccc46589f90c6e2a9a222cca1192a13ec645440788c20f3c1e98301232a464c878801d12ee1114122862280cb118487886c300ca012400e818102ea015c20381bf0d7201ea203d0f1233618e2032c06507971b0c878801d101e177a032c06507a60f2c6f288828797153c00d93270d8611848cd85df079a4774232889c80cb019487881a5803a25da032c3cf0d8601a4032806100d6071c0d283010796190c2a48241080e070a2a4c595086114ae6a08d29059235c228fc26704c60d9c0c889850e5d120624086128a3b05545a244bf964e3832243c417081a3b8a207c5e704c1102e019926e870702dc02740e181c2038c5bb405b80b6071a140c281180d0e060fb80b7016200740fe874302ca18e21b9c6ff05262e821b8c3ad05a7093c13042ada156246212ec021055a097215fce391c7a1074694422184421552141c5231a6109ee413820a84d743c400e8790805309a401487a684774e84169417382e6134c26e8a8483773d5474782c91bf906ae33b867306e1067e12282410d3e25520b0c44b057d046e08d88bf1d01046e020803d1bdd034e5dd88631782371a00bc017019d01b634783da802f01b433886750a3e147400b83730fc600748a6826708da02dc0c7817d01a6046c0b0853f0a92152c3f883ad10fe1b642ec88cb250218cc0dd416186e609840cf914d066a046e1b9826100da147c00b87e3229a046c0b0819f00fe48946cc419f8b2e1a4a0b0c11b06e611b43f1801d04ce02dc036817d0312034c120852500560984338851f0a7e15242a5825d22de0ab45fd92810cf61f9434f411b81a60904036837304ce063c05b82610ce219d428f851d0fc60074129887f023614fc2a585bd0dae4a049fb840e823701b411c92030fc6034c92d846906e60984338836908da007413380b702fa0624292802b031e19d428f851d023606fc13d83710bf604ac24384bf07ad046e92d801d0a4a179458340d380da0dcc133818902fa02dc130846d0ce219d428f80170fc600744e7874701a6094c13b827910fe1a5c2f2837103ee185a069c20b109e1cac358807e80db08e41b9914d0236099c1308a5900da0cd485581ab265e45bc5bc80d280db08e408d837304c205848a686090b2e067c03641ab94b20cd4197865701c9046e0d5837322f2489411c87e306d209fc92d8283215a151408d8af308d2220413541ab86e608e400b816122f248943f1914d04c201b49cb4161816225ec39740e5986217f4168816080db1af42cb8b3904b9005e1b987e3229a033c00b826704c202dc3c38bf322f219548b8869f0bce007419a832f177e2614537806d15a902ce0598f9b08163e92059c0b31eee10447bd40b3881a2bb200bc0e5019e02cc8a68017065e0cd41b987e3003a099c2368241031e060405b81750a5648a491582f681cb033c059914d002e0cbc19a83731176099c0fb916f16f20984069d2411591005e05983730c1622cc069801704c1034e1b980cf0d7a0e0405982390fc6099c130818f0b2e2ce4564925b0dc102ce0678373016602c413080e50d7a180c00b81ab06d245bc59c8bff01a506ae2cb86030c1224c4564869f050619c42a240178fc600740678597002e182435e914d139e209c59c920d033f215c1c140e5819e039452c837304c202cc11c914d066a42ac997916f1592490428f87f3047630c2072c0b3016202dc06783730fc600748a680e50d7e466c9128335065e06ac8bc82410e8619ea072c37304c2091c05980b1016e029c0cf82390fc64534370858b0896496c3fc83db00de00ec57d8889003a039495088af2452474c28384b081cb03cc49f896f22a202ec8f680e48ff308741e983c3048227e22c5c2390ff9034e1b980cf0d7a0e0405982390fc6007433881a50d3e034c3f2858a8fe737bc6f984011bf9034e06986e08e3b2104573440f8cb220dc207409d813a1a74120409da65e4ef40e4809d0e391a5e13b86968fc702d43f18c15010a2fa41b990ac8fc702141b988708ef70ca4122475f8ada3bf2396cdbb0b9a36f2203c8450bfa0b44618420985c6082208fc11f080d0246019809088df11bca278be68d6b199430a455f8abe0ec21d1c55d043a0e8a355c22903d906f62e681bc8cf706240be85250ebd195e4a887e28ca333ec679841518f9187e7558d3f082a3ac217ac05505e912668a48d7d0d8e12646bc8d3f12661df42508d812442349224cc9f5094a037c24c856708364ec480644a59d4e106c7584499a00a3fe42b28448891b13fc21a8bb489070e349bf849888ab074c9fc4243a882090a227c4a1092a396a217c79504c50d2e396834b04d203fa1f5c3eb085e03fc014845515ca204c51c842f07d603fc22a8ae50d56311c22a8a1d05f20d8422784bc88ab36c421743eb92da0fac22a83111439115621786c507d60be48a143eb81fe)) (q (ReplayFast.packedGroup 6 0xce44e3428f82960a3c05688f70b6f005c50291f913b20d7c326814b1402051c4b081d1062b1454938428f94022794672828f062a271a0a5c147002e281499389e502960c0425e414b93ca0d845024147828e116c47f4147a1e2116450041018d5a4432065c0850196176c0a3814b0201152e3ea846889eb1bbc33f91c08933124c499437986f22dc421387e0892712840de421f859e0b2c10f439d89263e7424a8f7a827f04fc8a34185830a0572178c04904c6011402689a30092004402683aa80db1bc403641c98c761d4a0c2cadb030a0eaa00ac8f313aa0a644eb4011802a0044026804904ce098c28f836702ee06440c1872f13da0ba413b81c8802b00540248011008a0134009854b0c6a2e0c5c382f0802b0054024801316fd005602482630b76004400a90ef073a18b49bc8253100e011411985bb03850e760228233073a16ec18b85b6873b004487785bb073a27e2215c9b5065d004602480110bf62fac1974429853229e2008c04904c6011424c804d002208ee44183da8023005c00a8011001e2d6412780450932090413b88850bf60ca427a82f9009a0124096869f1bca1924133835903221a841ef83db0e5e0f0c22583b907c210a432a823b149e29cc5318779085508ee14c875914d608ec52e465589b219544ca91671331195614c93330a2626e2214c42909b223bc4708513266510a6492892f127224ec47292970b524dfc21444f5893201140248011001e099c58c8263065e221434f810b09e917ee24c85bb808a091224cc04917d60cac17e804d0092098c02284988b6f0124133804d11f21b1a153c463054e0f6a01cc017288100de2db85ba805b22542fa8c77000218ec01683d507a22b4401b85fb007234c469a8d2b1a6e20e425d86728bf7000432a86570ce217ec25d855d0ce7172c2b6930905c100de0168c77112a17d41e883d515a218ec01e80370caa195c33885fb107212ec2e5881c805b22542fa802d0f9d19c66a780371bb9195e6eb80371a9119566ed80371a9917ee6a180371ba117d64c08d41006e373a299c62316564772271c491247d13860aa8dfc830b179c2ce818488f7021497684b5042611ec1ea83d113a6058475c9045206e1dc417644df826a2bea23dc047196a4bb41ea83d108f613840d884df007601f415444e188862314223447b87aa178465a804725da0f541e883b308f64a3c0428a87133a01d223dd42d0fa211ec55244df896a4bb21f6c4ad088617d42fb8bf686f7084c9e182cf05863a4a03ac3ed0cae19c42b484e1002e122431d84e309523e542488f991d0e15842998075199e0f447c184df0f162cf203ac6710ad2138432a8017091218ec1bd8f5f1f323a1c2b08df5007a14cc1f6916b1f0644d403a8efe8a670fb432a8df502aa17ea271c4e309c33a1c32a84e11be9138e338856908e50fb674383ed0ce215a432a8df508e613861648f4e88e717dc00b861887db11cc1f6824088e70fb41ee86551bea19c42b484731d0e0b247a78b890bee212c171834700521a7c31b4473848a0fb632a8df50ce2084404283d1003a0fb4743823d119d0fb633884a91f2a3e0c25d86551bea043c2578f9709223e642b48eff16a2148c2fb87690d9a1b4c3d7847308e214cc27084e3167a3e3431d83ed002e1dfa338c65511a23a1c7bb8ba907be296410e89328cab436433186551d0e24cc7bb46638422195e01d88fc8cab195c7bb849d092a3e5c32a8f948caf1244026923e8cab4884446415782ae198a31cc40707b504063c981008aff15fc4d2828f07d118de00b84888aff03fc4d34499a29235f49f19153093215fc4fa8229094918ce04c82b28c1305dc0c181c8826704cc73145fd8082262a050c03f007a319a011c02301420fbc82e8e6d03910d564bf832f0d8e44c41aa45fb8076333a2e0c62d1b2a494a13dc415042d09b613d821c81fb09b407e45b185c605120a7c095277a053a2aac5090a2a27fa281c76d213113e622d81c487cb05cc0798299127d0e5e94785c08703010c1334353809206045bc807a8627258c2d1895e860f07541cb41bd9c3e372c2b281bd1c220d4c70b83d5060e32420dece1f0ac606f464883e506261d8c38b8dcb0d5637aa0dec353037a385a183c30706a70e04708844b06a50e062068e1e837b0f4c70983d51c22387c70e8dcb037a37aa1a9ce1f1c2e104420a8e1b172e3492189c563076212441898e110836100420b840d1a4a385470d8e17001a1872189c569247e372c84e80470aca34946488415060f385c1e78e13057a3872166cb7305990c0687882f9116a0c0418385e108c24b2c1a991f1278e0c4c11f82450fde020c1e98b1709f20d9c1c08263130a0eac14681728703061c1c044f993fa0074133846d070225dc38e8ae7031204a425b889a86a70be445a897f060f0be4439430185f222d4878801d0076069436185e125964fc42a7919b0bbe017417e85af26f217dc3c88569060209ec00c939e85df00449cf41a5a64e0c5a06bc4f901ad03ee29f8541100d03d67bf87851ee903968c9806b060d024e4e78c6e80cb089c03f405d80ca17ec072805b0326024a02dc05d00b5024e07285b104223794878801d10264b442a785af100e0f542d9939127e24b2c021818d00ca024c28180fb27ee069401081870fba30c42fe80c1126603d42aa40fba89e) (ReplayFast.packedGroup 6 0x15320e7c08521b2073c257819683b33a141188ccc832f07649d380b50372065a0e7c1cf21b215a41e78085213a317413187b31066165c2dd41cf8ad20f3c04287ef0292073c84e8c5d0386271421641cf8fde052407d84af0292021487880cb045e152c0ac8815039d152e8108f630b9a408a03dc07b255d10667778d4f08323b3a29fc76d22c913862708cd68a6b157486f86da8747274c065434980ea17342c2429d8e221b4459e83d12011092e86c8004846b31cc03a415f8aba3b9a0abc157075100162f08075105a0d2483080051b36057c830855d20c5057e29f80751d8e08441349305053a1c4c38883850e721b4414f8c5f0b0e14bc06f8f1b0ad618ec68581f7261e057c7fe4005869209a4830807520c620b411a853f04223b1c125823d1e3615bc1d187af0f6e435c38b800518d9092e125825f20563b1c1a4824f20c201d4416853f0422418c2ae82691a1600cc2fd87370e221b442c38385042214d49d186da8497418403a882d0a7e08d4831824b04c114fe1eb8075003e032c11b8d0a846b3ff47638235059e38d211acec700ea41847fe823506920b047e085f7218220b499f80ca86933b1c1a4902b0a7e0b2c7fe453f869240ac763853f05a238d229fc349087b012413343499d8e0f5c29f82e52236098c21e898506860d247e082c9058238d47fe869f11f114fe831853f0aaa092e5ab825f1e823b1c830855d042201d478d824b0e1e4c5c2a545559d8e3ff4167854b831a38d229fc3d700ea477410e882d0195104e29f84150826408a29fcd870822360a292c36112c50b6e16d8a0f166a0b6c53242d785ae3ac228cc2cf05823832252c4a51a7d01a6304806916b1015e5b78056860f16ac05d845f060d0dde301802906ed13a6499842089bf246c22f92cc814302846e7444d97ee2d0221dc3ad00e910e664a82c919b50e76440912305010036253800c81ff269407f8db1155903fe53d843b01fe116c49c433d8d5a145419e40ff81fe09a41ce80850eca10e21cec1d9016a0e7453d89a5089a10ee9a9843a893f0ca4a23443b802e2aba1abc0bb0a310abe87282af095a15ec4258356855f0abc4554439a74e02d4a2080c5273d0e760428c3c873703d4891815c867f18e41ef42df8dda127c7bd40f581ea0b7a18fcd7301163f8a101c0bd0b520c1a07ac63101e9077699380cba4c6247c6d889e301961b7c0ee8a0326a6257a0eec60b123d032e06589e306da032c4f181dd13060e6c3628094839f076405a926b007606b49d38197026e1ec2065c98309ba02b493186bb1306073c426820313ee032c07d852d0f46182c3ab92971405032e22580cb258d080e2698982801f003c00c82030fd10b6e8538a15051a248210bd25305b649420ccc86b10cd060610b8dc482eb18ac9b84169820e01fa0a7c475244903ee00b80ee811f076c0b4808f00920662077c9f30aaa1454429896309ba235c0568477156a266c07d87f481932c4c2ab804700be00aa04ac4dd015901ee3e28237045632da03cc31f062d015e4148bf280930e7402b80ef030205d434e823d016a01e40c68cb5009202545ac807b029e032419788771106083c29f833e819306040ba80ef0d3a063465a809500922d6402b83270191053e0c0817501de1a740c68cb5012a01245ac839d00f201742744095873a015c077818102ea1a7411e80b500f202540a793bd087201741974439812e11a48c283c32726152a1cec079016a03bc02b818d24320c8c0c081750d3a063402480b106a6210423480d5107a194c13040ef80ae0e740778240873b015c03c890d016202d402b8079031a32d40ba818108720174234925b073a00dc26f85530d610e760c7818d087202d403c805d002e11a492d8cb503020124921807b173a4bbc21d86350aa6339c292839d0c2e1a8a292c07900ae05d40c083d50d6110e621c804909d303241974439816210e402b44e7a7aa4994549443989be0902077c05702ea060429280b5009201e41e9818d196a4864194839b0d121a2c2a58b5901de27ac41940c9a5de226a02bc0b500ae267c0588181007601e40c68cb5009211a486c83db12461be403d4057807613a40588079031a32d40ba818100921be402b8b9d00f64bbc21c8e75079a005c637407980f200ec06483dc80f306340c0818f00f248ac65a817509ce14944bb44e780f22de412042f78d861774135c6050c1a09aa064c079031a32d405886f880f3195c03c818d0f1d01e60c080790076195c024801718de190c977807b0dca0cac3d282f7116e09dc27385bc80f3195c2f0818f03020124977807b116604e473a801718de01e486c83d7226e339c0594079831a32d40ba818100f20324358466f91060f7232bc04925de195c4c4466d802e185232bc833031a01245af87a48cab01742f046358042208a312c261031a098a2a3c1d703aa24aa07dc54701f503ae22f80ea8beb22542fa45fb80661aaa205c04108150df6010837c8bb715a44d54027804e23222ddc0b51141107e22d841e842b0854336433b8676448a0f4c1e90e1516de17c8ba4871718345b14339901219ba17ac22905e9058e0f48162851f26b414c899084b3371410b88c08297044431287bd014e48220a3c38b0f8502b60a38017140a0a3c05689e512c2096432740ad851e052c5008017140a02b447f81d50b6e)))) (q (q (q (ReplayFast.packedGroup 6 0x140219cc06d06711b1e0368b428d7f01b442a46bd80da2c7a35cc06d12691aae0368a868d4701b446946a180da2aaa265c01d09950fde03683f6813701b404d469380da1c22256c01d09591a46036929482e300740b8468f80da22021c9c06d072519fe03689dc8cf701b44a4467780da23da33ac01d0e6919ce036893e844b01b4112465b803a196a338c06d2191199e0368ce48caf01b436a465380da1c6a1d4c06d075118e600e88068c6300744014629803a1faa0b2c01d02c9189e00e8626875b01b41d6461b80da4e1a30bc06d15c9180e03693c68bff01b49bb45f180da2bd22f2c01d25411776036909e8b8b00742e245d7803a17922ddc01d0e85156e00e855a8b5301b4472459580da23aa2c2c06d120900ae00e802a8ae301b447d455980da23d22abc06d1239155603688f28a8301b446f452180da240a28cc06d1225145e03689068a0b01b447144f180da23ba275c06d1275131e036893688f301b449e446980da24a2233c06d11b5118e0368910882701b447343f180da23721f7c06d11d90efe0368900874701b44a6437b80da24521bac06d12950d5e036890e86ab01b4470434980da249a1a2c06d12550cb60368940820701b449640b580da250a047c06d11d10076036801c810b146c047406d80da021405a8102863f172c13d42fb87c213aa17ac459019506b66118a22818f0bd4a2180c70ad218dc86c831f075e06b417d8e530592031217dc41d1dce0b2472b42f5818e15a424490d9073d031e30a84af04ce104c2f085690c26156452985f305ea031c3e8899c85eb12bc86c8881010a228a16bc87b0a320b5a163c2a10426025c23d90331d82128427d8f728543341c06cc0970aba0b1c67e80d918fe0a8466485cd195a08ac98287110da20f3c5808cfe858f036463f841b1a0d036604b8cad199208ac06c8d03058e33f457e87150e52063c4368a4c858f03645cb8d0281b3341c04b8cc90b9a32b411582a1058e33f407d8245079e012406c8cfe858f105c68342bb80da11a2150cd01054233f42068d0685430a8468342af8592084a150cd01082210546818b9718fd09b69f8826c810f010c043429f8ac21574760422185f60fa417f8a4e81c73b04133804b01c60f3c75a923f21b2124404b847b195a084c018815509522d8475d40e3972e3ae42088ebc812f413c071822121b2413c3b6829f042611ec68280e3012e0f3c81c84330f050a7e07182a1209d038e14f8ff51b26025c024821301c611ec682815504720f3c81c804b257248fc8258c2d0952131482484bb0a2a26c2071c0e31b250a7e14f82af04250a8620e904a853f099c86c80e28443106c81840e3a062088404bc09708f60aec8184097a09e025c1208344812f34141a282110692098404b8ebf0aca00cc0f687130e720cb402585e1208a0b1c65a8f71048a274c17a80e3054240e414f838500d615ec134820f116e0bac6d1853d1b310d162f0834507450d2682284151b250d1675f88591ee10cb6822840d20610b1e163832d209e012c036904508224ae4825432d858e01b4822827b209d0b1e818806d05774114206904e8443413c20b904b031e084c1108ff5055f0b3c75f4221a09e105c825876d01320ef45f8869f002e18543bf8374835f261c0cb414190e6178418083d52592033c99390f100de00ec03e8083035e05cc419822f04420d842da87cd2336186c8f987ab02820d546be81931fe108860b9893f12de0a3411041af80764b2c04185e106020f541e990f1003a4a8426184c9016206bc0df8d7d0e961b1a153c1d5247a43f2110c93f02e608bc1a2835712dd07ce463910083d715a431b415f8ac2057a0e7c1cf042206b46a383af12661df42508dad05ca36dc9108d2e839f01d46dd81ad075e073c11b88991909073e03a85e10e5a032a0d6cdbb1a8e06b469781f3039e19946de8d9b0bee07ac6c786670be236e20f5c5f703d6351c6cd8569035a34bc569866308e618dc254863b119a2c743a98479059e15ac2b68d551afe201c0b18da700d62d1c8c986450c86165415741f39b7a351c6dd85611b3615a40d68d2f0cc60b246b986370c764c5c38987110f721b442b086630691073e1648d72835b43646cd419f8ae22a8c2c387b50f6e1ca438b83b118da3a020cbc37b03e606f416882c71d21042e2338e5481b30bb410940c59a8e3b9c20e8ee280f3175c3b7406d80da1a6434884f1010a067c036801709e2073c04280d900f2042c24880c50c5a18a417e87270441031600b84f1010a01b4085814900f2124406281cf01b20c5c4fc82bb0441031605a808509e201b408580c5048a0bf4316831682171a643488643033e0cd2062c08509e2005c0368079094e118a03cc6990d221854321862b033e05240e1406d802e021405a8197274e042c062832d12b6021405a8c5d032e06b49ce93a7018a042c19683bf098e1ddc28d83ef00da13c40e782a700f235f21dfc0170a4231bca2087f507e21412036c085274e031405a81ad18ba17fc3bb810b032e4e7400b84f121e20cb41df806c865b15049cf406d810a042c00b81cf21e20cb45ac851b094e0f6c28b84c700da0f3203cc2f9156601e2231c1cf0d8d0fc623183f0832f02d404281cf032e042c28f4197810a065a2a6ca7f09b22662286ceef1a96106c765422fa54614320cdc19b09b2) (ReplayFast.packedGroup 6 0x24e033846280d3003c19a406789ba119a00ac01500c70db41d64015802e0d9c00793270d260cd401480190c9a003c05680fb165e28dc13984d5002900a64f389c9051a0efa00cc9d5137a0a342aa40158bf215c2007c063001e36c41d6400f8052018c007836706e1003e0318029002e1bb400a80670076003c00c83db00c6010c131802907be454c1d4872f03222fb200ad3a306be0d8400a82970aad019e130803b012500a600c803b07b60f7c00783250c46496c0144019801e0064192806700c6005c06583a90fce43b4269806880cf003c00c832500c60ea431680a5043a0ba42bd856906ee1f9c269811300cd02960078019064a018c1d48b17014900666d88018814b134c033406993be0a642b8402980c60aea00cc32b001f018c05281c3001e12d400c862324b6245c15d868f049e100a00cc00f0292070c25a80a50076018c39d83cf05ea055a007c7a90386183400786c50e760772007c1c30c0a183401484910076018c1d4801905fa18b400781870e9e0b3c0ac84448033018c1d481c3092200ec00c81bd02aa33b467c84fb0e9d006603181c30c161bb43d486050c1a00a4052801125e2499c0a4801506be169c31486f5003201a20e1c06303860d2c26c83a883870294362911f0362365439d8ca8814b1ea401d80631b2a0f6c1ee80a50292032c0f2862d001e1a943f381c3095e0ed415d8501134107962b4814903ba1b1417e81c3095e03ec2a541dd9b2a191c10682530c4d024e0e3809282630ad415b801b17f9019e0338349052a11e2033c293052e2a0a031c0671bca018c2e181dd0d25019e2f0805d1bca1b0c2ef85af00ce2b7c0108b7e80cf1b0c4f7854f0d86177c2d7863900c6229c0f28de50b860774195867f128a133c4ef40638bc201742a786c31b6208dc6f293f10bbe087413691cb0b5e019c031826b041209fc13286390ca604c416642658032182413289cd273109fe1aa828912d109ae10e854f1bca472c119423785260a1c2f0844b1bca119c9a9821f802e14620f2c5e11bca112c14686c30bbe4b2c13583eb188e079417c851083cb0d8400b89c881270eb412780150196025c2e985cd0ba20a841d6826904ce0a7c76080a70bf61c3c38a90d70e5243d478b8093075e005c07d86ed0c9a108a049cec10542025c81987d301f61244826818f0e8e084c10f82c901263fdc5a98fba838f0a8411b80968337010c130418785e21f34010871c82f70644172412784622e3c9088534822f1bec2cd4081810201d2077c2770cb102862fe840b0141039664f82bd1c85035e26e86a2816f0b146ff404381de02dc1b6817b030e010c02dc0b107ed010e05b865501ca035c077816908c24b2c1b6804300b608f4197818701621be409386ff0ce903be3a180b681cb178405bc36d01ae005c0bd81930092061c08b83ad04be02dc058918501de1c9c34780e50e5615a43f3832b0b620ac2093c25f264609fa08bc36d01ae005c1ac82f904be0d9c0778327022e112c22682db0d7217c430d864d027a0a9436f8515097a04048e4934b0359045e07781170cde035c08b836d01de17c426c861701622bec74c84d30bfd045e0c380ef032602c405b825f0092461434780e5022e245c29d4117830e01240c980b70162097c8c280e5002e05ec11e869d03f61be41ee83cd0fce39d2072c28107ae150c41880e50b4903be12f836d01ae03bc15d91850db103be00b8615016202dc12f836d01ae05ec0c98049022e071c36c877f230a19f41ce85690901035e06b8655002e03bc30a411786da02dc2dd832e81af035c077c04901de064c25b8017030e03d40598099022e07940ff86e90efe0e6a08bc7ab022e049a06bc0ef0326012416f801706b203fc07a80b317e2112ca2086150c8a190c34f8db10862192406b86df09860c540cd41e580b618c2077c0490096138c00b80ef07aa0f4403a85e10d1e079422084f907660fb43bf861308fa445a220c1eb0375079629d80ef07aa178452c819300ea0f44347817b076600dc22085530dca445c2cc869e81df012402584e302f6061c077821104821a741b6825f06ce1be429d84a90b620cbc972863b02561d2c0df8527074e1ac42b581bb0e7a15742c487af0f6e1e0438b873503c90fde12085e10caa11842cf83f7065d1d4e02a81b30a391d2e1e7928700ea46140b040ef8e8614ec3a582f500ea0f3c00b8193021a18ec0778ac68e9705ec0248187043a1a741b686f90656087425485b08e871954086421b8436371a39ac1b3262d1cb631d852e84fb08f413e472b809623c429d4727875a11368c282ba88774fd466b401d803a1132036c06d08750dde00e83768e3701b489d4069803a01a2385c01d112d1abe03686ae8a7b007429e42db80da0b6a1f2c06d07c9055e036815689bf01b426f439d80da0e722a3c06d0a8d18d600e863482d301b40b44217803a085a384c06d11150326036801d01910056036801487db00741f64037803a00da37fc06d269d13e603684f886e301b41b846f9803a25da072c01d01c91bc6036899c813b01b404e446f803a11ba0b0c06d02c10dfe00e837e838b01b40e242a9803a0aa2083c06d020d1bbe036883a8ddb01b43e346e5803a1fea370c06d13651b7e03688888db700745fb46d980da4e5a36bc01d16b11b560368946871700741c54501803a)) (q (ReplayFast.packedGroup 6 0x10c90c818902fa016a044c33f00bf017c22880891bca4cba044c14100be37942f0844b0152099c1ac823d21ce06fc05c925b21d2022417c806f23361a9c22892cb005e08442e185e70ece0f4c6c68acd032242fc33981730e1a13ec1c482ed20a6102482840a980be050411e90e7037e06c48748185011317843f7805f1bca02244a8854881130f542f0405f805e170c044805f015202ac66b80c91f160bcc74740ab815602a402f85e1005e030c2b690db005e15b406484091f0103261e785e081870844017855d0b86161c3da86e70f5e1b342f080a9079e017c04480c318f23584a2c80551ace164c2c68d2081870844017855d0b86161c3db87170156017c9a884091d0902be2b7875e815302a4055d2c90d3502a602f83aa81373d9c6ae84091eb9017e0448245013626d4046805f011226d419790ed08ea489430a84a704ce02a4397409b811208ec02fc5e1079e017c4da809b162e023204dc089048a10ac02fc3d900bd022613185e101124b241ea830281130504044826304ce4b44a2985e125920f5403e8767013602bc197814d011b05cc5cd86728113098c13385e10b6600bc10885c318720f5404481690ece2b3431d81910a5e2604229408984c6178461c83aa80e702ec5cc84f508a900be052802f064e017c2f0805d02a1017e2a783cb1bca17841ea82410ad22292017d2c900be1a6c06480c300be06042f083cf04221db4044908720ee00bc06f8055011a01cc37186eb0155017e2f080c907aa0f3c02f80a4819308440a7906d02a2032484383ff0a063bc40c7857712650546964869b0a7d053e964876d0bce098c064d2c90186053c3bf912281874b240618fa70d361db2061cfa725920294021840f0ed902a602185e104c64c9c1b38c39130a4b4499740a582820912044c53f0eda02945de818080bf010c04b83db0096178402e8017259611b490c85e502e60d84117405980760022026c00d00123d6402682b320063a9c11590050b9a01342f080cb047e017c00284151af218c40029005082a35e431985cd12b210bc0c783bd17e6081423f861d01fd01367539003045640142e68bdf20060f4c7fc856d16020bb43d787b7037a1b3438b8c6d00020b8425c84bb158a3ffa006c009009a003402c8009007601340068089042202a42e585cf1ec902a6004804707a2104495c90d92016408417681bc8113104430f8b971d59016680c855d1d56198c86c81bd262e016414e901880b315a431d86370d0d013600483d50012011c02680c9042a4ae407d9022809b0844004901b204a013480a8eb107a201f4806856d00b23d9c2f090bb169a0bb46c381bd0c622de40ee886880b300241e8900d204a013480a8eb1008e3c3c2b490d900b210940a886cd0f5e184416b863b0c6d016675881bd007a403478780590742077c91f84af095205c480f87610a46043c04486ce809b4094006901b009a084475885611ece4a2c806856d06f10136004800d0e0a406c1e8900d084e0324787871f04d200547b3400d87aa002667d8cab049233e42b2828119e60034676804d198609d463e804b21b248fc0de83cf09524c5c6778cf505da1c3c1d0856d097617242e687250d9a02a417090ff077617b42f5800901862d5213ac27f19f101360068ced050a0a841438275009a0b440de427584ea31f2143c00d19da012c12280fb257233da142c27f04be31f213fc27f04eb003467692b904e909fe13f800d19da01340de828119e60f3c1768cee850300346768cfb089610443288b9719ed003667d83af0eb633b4006841719ed00366768401081a33c4679800d19ea32ac67682490ef909fe2e68cc684eb107467b427387864a62136c2bf093a123c730426b8772461a132c3270b8108de26c85f0844b0c44258420d801e48ec065420b85220c1a104c4910d69079602e82f680db178403641dd802618d20e3c5691b69070e007866680ff01fc00a416b8d2e082a010c02102d506e61478412830f071c461416d88b20c520acc6650fb1055e0dc848c8227168c4ca40e3957a2b0206bc2f1027102062df939280d31abc18882ff06f5019e0718eb280c707bc14240298c56179200cd02f010237ea00ac015264e003c33b806301ae0a2c1448670802b01a4031806705120a44065828d002a489c00780ad2592276c07d86b30032178422581d50a5a1e5c89580bb04c211b41338247014e09d433581ef00de162c41a4019802e003c0318067051202b414680150522032c91389cb0c42178422592c913b603ec0ea86b30a5a1e5c3ba8b9f13c24dac1f085ad00524b7400c816d2865019e00a800f00ce044c056867b244e0d12089c113114e035a089c063002a0a2c08992270ce1044e32b81410465019e0318385050e229c1d6406380c6003c049406380ce4c9c0318293022601c44b4411380c60a4c03392c9143602f400783730d6617842258015002e1bbc28a92750cd5029668d83d50a7d019e0338063052e25c400784dd0ced019e00780670ced018e00789e8802b003c00a8063264e005c1b380a5050e0a243778557068a31641bd929b002a02941438063264e003c1448345044a135413f40a586ce005c0319327002a02940319327002a0d9c00b800f0a32161423184d118b20ce494d8520814b003c19a829306e61bbc507827f18b2281c26a82730671) (ReplayFast.packedGroup 6 0x836013820c846f009c11b41ad804e06b2146c0270e350a2e01382da8513009c1f24287804e137a07fc02701fd032e01380ca850b009c3844281804e253a13fc0270d4109d6013865e84df009c18941c5804e07120e5c0270395096601388048477009c3764233804e1b82118c0270db108b601386c6842b009c35f4205804e1af20fcc0270d71079e01386aa83cb009c4c941df804e20920eec0271211076601382f48393009c38141c7804e0c720e1c0270ce106ee01381c28373009c1d441b3804e1a120d2c02710d1067e01391fc8313009c30b40f3804e03ca0c2c0270bfd060e01385f08303009c2ee417d804e4b320bbc0270d9105c6013859482a3009c511414f804e25c20a6c0271455050601389b6826b009c51d4131804e11e2091c02708d1047e0138a8e8227009c4d6410f804e25f2086c027151103660138a468193009c1ba40c3804e0d5a05ac027141102ce0138994815f009c54140ab804e26e2054c027152102960138abe813b009c55c409b804e2a7a048c027149102360138ac08103009c05a4055804e2902028ca5904c62b6c1d5815d002608142ce80a313da30e413383f9077a0d8c1a1869f066a0cbc0a28afa805f263c10e81ed0e1e435c49982411546332c77d80510431004e00984b3096a0124017815d096a003c28f8629074d00be0248267030605dc3128beb002604d425984b5065e0434172872f0146196c04e4013805e0124009402f802e1854321800f00221b2c97887a5005e009c26c84cd037100be01380ff0afe134c21484c68027305486c815c801b00c400687df21b22e5c04680131b8e3484646841508122e3c03a8df30e1e0f3c21986cd1be251646fb40138ad2003425792b900261f7c5cb808d0aba024404d83b925d6020420480a5005e10cc668805502aa08c45a2402f881200bc66680550a39029674486fd1d09026e00692b900262e5c04d8d611ace0f3c37e8a988137003495c8013082a102403a83cf1f0a1bf47c04091804e15a400684af0fbe2e5c046849701fe0c7c2d18075079e024474182c908e603da048c49708d612ec0408537194e0b44150867908de2aa2040cc79010234ea046c00d00ee35ac3b684331f3e43643ef8dfb0a6e3352006c0270122012c91f90d90952003403a841107f637e47c7868f1d1650bc1678f63008609842a2859d0de250ac31c400da1b20f3c1ea800d19aa37ec74681e70ea63e22006c091079e43640068e831be20b3c1688f5b00863daa006c09100960f5491f84a9092243640068ca71d16371c744810f28b212ec3b485090da611c2006c09100960f5486c923f0952003421d80a7011a4c8415c82f30bd210140e683e32471003604c85d9084a17a464682cf001a010c16880d88123024469d82591ad2104403a83cf1ac2436469083d5010231e2048c415083a01d47458fa3079e3e1c046d0d907aa334c45e82b88103055415c407b8b9600c2039c3c30681017e1a182e30261017601381131331014e01382ba806b009c60d40318062014c7bf40319d1e00d466b803100764bcc108877d1f41014e86c8030806b00c486c8034806300c402e803519ad014662d8b4a8063017c6fe805d19ae00c47478fa7036601ec03982d103763dcc2fb801703d615a430c87e70c7612447d088cd22d6043c7c5868d00a2014c78182e30446464c040869e80e70174270405f9bfa3d9c1678e8e80bb06ec02e83d11bfa00ec1088fa71f160d04747803d0ada0f5403a81c9004e1bc202ecdfd1efe128401d821112663a3a01acf7f1d1e159c02e8dfd167e1d8c38b8e8f0ace00d40378cbd03d90176747805f00ba3e2c039818f01e901ce0c7862522a602ca02fcf7f1d1e159c1d5815d00be29343b1871703223dcc162809105963d5478188bb1ecd017e24a92211f4101767bf856700aa01241168f66805f079c20481d8804f0174013805f04c600bc6f283cb247e165c177402f80ba009c133802f0219017e0468027005e0eac00a800f08a201cc02ec08d014a17840138d7d00ba00bc965809b002a003c22883cf00be0dfc119842c814b21cc01781a4811b4b242f3802704c50226249804c804f009c02ec02f0075009e19f805d005e009c19a802700864862039c02f066901760f2853a804f009c02e826e80b7026408f85d9086a0d4a013c33f0cda00bc025805b002a16d42288ae32596017c01385e50a660ff202fc1730ce60a4c4fc405b860200bc0a480fb172e3d8a017c0a50bc2017c2038049008600bc02e92cb00b630b4264883280b7017c02d805f008600bc00b93f12592103c0448b8500e6048c30340738bc200bc02f805d259601ca044c05f00861784017804900ba4b2c61680739b1a20ca017c05f005e01cc024824480e7017c0178049028100be03980890922017c2f0802f0422170c20383d5023605040cf823d015d02262f0844b00be01cc044807d259608f417c805d08ea177c35389b500de005c05386f9004e023487380b902e619cc1178361071102362f0805f00ba26d40464089828201ce12280a90bc2017c1228043080e01cc9658c2d0992017c2f0805d136a4cbc04640738bc202243f780a90bc2017c04484070766017c2f092cb008630b4264921905f2012c02e8017014e112c12080b104c2091c0b9867300e625bc0e3848903f21c2a054c05f00b7))) (q (q (ReplayFast.packedGroup 6 0x902013c0ff00c6032c02e86bb004e070c012828d03760c6c00b910901921d543a6864f089605840ba81bd08ee0202013c0cb00ba023402e80cb0526018c35d81d709ba0c6c038910900121d543cf809b0666493c9e68017004e067a04dc05d01960a4c18d8071002e116c258864f054e142404d81730149018e065805d01e6003c00b8063011a134c18d8bad0139023600b84fd0155018e01284d30261017602e813f00ba005c07b854c80bb005c02e878902ba040c0ea81b3019e003c088822d0fb20684080879d219e018c03884d321aa03b454080af014e048c05c80bb0b46107c50f83e102e1018e067800f002e01743c480e3016501760ae810303aa005c067800f022208b43ec81a100c62664059805d00f1018e08181d5002e1f640d9822d0a5a1e743df90cf0f2e1e343cd8745019e003c088807121aa03b405380b9034e06a405d80a908d60234546810d14424f3440d817114a21a0c5f9830900c607d2054c175019d02368c084ef09da023405441a1845a014c33141738c5609ca0aec0cf001e005c116810303aa06cc0888173020214540ae80b300ba206c88c868112d245fc57888d882bb040c0b985150222033c00780170a3606cc86a80a702b905ce081801702221e244cc8aef249e01c419580088207005c081413f81fe136405941238c96106c3a8411f86be05b2081c103024603de09f80cf823e044407b8581019e068401281b9131a05cc10341a189ba03da067c0f709ba03dc08f81110b0200940b980cf0ba905ce28a80171331033e02e8173279a0ccc06740f78dbe047c116811103760d144cb807101ee2a2c35b834507ea14243cb911921a6207c3c68a25014e02e40d380bd14ee05c41f091c323a22a4c1b48a6682e316fc8728b33042a0f4c1a7411f823e048c08881c7016601c419a8008827f003c071411181f6005c4f3811113c2192c065855908be07542d1876e8223279c0658559228e1e743df813f06b204444df8aeb0af104fe0d080cb0ab20754130813f02e2275209fc83f10861564065824f137e03ec09f41a186ce2754065855903aa05c600b81e513cd04ee1678212811f13cc31c402582e2023c00b84f1004a0d5436f836102762bc40f285408277005c278802503fd023e10581710b4605c422c808f0a16192c3b786df004b36c40b886b707de005c27885a308b21454112808f0c9600943a886690a0a06843ed874d258a46041f0867308d60f0c9b884c50d3204ea112c01709e214540b885a307de135c2d4847d0a36184c84c83b31dde1604499906a83e30d840f8420b802e13c20ffc17108ce16ac0c186df10350796326816c83c7005407141df852216ac3998b290f9506de315927b08ee178c0db90b726e220c20c7c1ff031d002601f8008836f11dc1db81b709fd06f6882942f078606fc23582fb0885063e00683aa83131c34590849b03c5057e71e877d1cb904be007800c821f08dc0c441078a1a10748e240f7823e0d1400b8a930a8e20bc3ce87bf022228943cc87bb0a2a2bc453384e721f503d607b836f01e903de248803f04220034018807507ae2a8c2e5863f01e60f0c34840f586c603d49b688b103ee079a07ac491007e08440be828701ea31cc499824b080503d601f817d00ea00c41e980f50c2a22bc2d1822e81eb08fc03e808301f2083c0838ac281130b3c00c4059803e05fa01fc03f01ea01bc026843f093100fe02c821100de013407a81bd007e0224758856307621d743688e7d081a3aac75783d30b9a1cc202cc06f00b103d601d806f009a0224108893300de013407a83af094a105c0c78eac81eb0224037804d1d6200ec1088932811301bc044804d092a0ebc979901f18064bcc037804d031e106c6c040eb821e0fc410589648133060c2698184810f0794188839280f7014c58340618ba601ea00fc0871dca3754030863f1d5618ec021801f07ae2e5c29d880d185a12a42628239045d007e00f8074810f3b9c86c80eb000901860968099000a4f24250855f0eba1b440308ed3087e4be2030c061025a026400293c90942157c3ae86d1010e084411a852e81332e5c77380991dc6101476b409982be198c2b48b97013246ac1e884a91da61fb477087610ada2cf425d8425287e1eba075c18f090d03a65d1859d0f2902b60aa80e8811b1a048614073889603a4037850700e6003407a407380a600340ff405b852a08940188017011a117c03a80ad045e01cc54991ad09621d5428386f3065e107495b80eb01d235745508a4b00de0f0c92d8b3300b61982039c017045e0894046845f00ea01cc00b80ad14c20a5453882a525ca3d1c198812f1bd2012407b412f82aa04bc662823d1ea639ec10c8ef480e720f40398052815b089400b808d08be0a540e681df051e2a4c3d080ad00e2134c55d808d279a09aa147c08d045e4f3458b828f1541077e1128017011a117c0ef82950062292c05d829d052e2a4c258841d08a90a7605684d315760d4410e429783b6005c191839506ca4db41174295802e0be414a831118822a4a135caa104d62c5a14ac2f91122089400b83110152117c03a8295050a1e2214ac311002e0be444882ff14ad089600b83a3044a13642754225802e09fc00b8db1020601d411284d3065a18ac02982730da90a3e1dc848282bb00340ae40e38b4600c2013c02701c5) (ReplayFast.packedGroup 6 0x36543f388cd07aa0064065800d06ce310497282170131000e028801300a210fc0018933092206349798045032204e4459803902f61cbc2c1815707e5000e028818d000601bc00482c10841014603c804300f2000c4c78051087e17d40f687110da2022449984910126032c00780fb26c22f3a049c43f000601e402885f5131e07b438886d1011224cc248823d012618ec3364093887e24cc2fa84a1179a08645e54089931e10fc4498a750b9a032c62f823d15f101e6001806f00120b5c05282c1059e106c20b8d2303263822001c9af087e000c499849100f2010c00b80a90c2901e621f800315fa1c443688933092202540378009059e005c30a863b001e01f403c80890a5e113c09981290c610226167843f1266124404483d30efa122c72e85cd089d01e6248825b04da2f3406d852f0b9a2c82001c093008601bc00482cf1c7a024c04a843f00f238ec2e6852f04be1ebc3db8de70e4a1c5c636800321ba093413483371882064c1e3810e812710fc053801701521dfc30a802501060d0c1318b7f25ca0f1c12e818b177e024a054c8c70ded029e04a843f00de00241678e3d1a5215945d787110da238ec03c8b2c812b10fc028804524861244499811d00622bcc27283371e6e02540c68d5e812b159421f8baf22822e32028c0950086014404ac031087e01bc0048095059e24cc20d82df03263482052c06f0a62013204ec74105820b3c6f4409580de01341678dee8127005c2fb82e70c2a03e407e80cd0a7a01ea048c77d1f6d021603e811d0df101e631f8e3a80e701bc02682cb05823eca038c2cb027501b62c8889e80bb017416884a280bb02dc1094055843a009602a80251b62025202dd1f9004d01560ec8025002e03ec02e831109624d4c11d4025804a0044065806d23f2005c4a989630c9a047a012c01703720174292802503a6258c065826f01f611740a34011802e004400a80cb00da009c2d5881b12c500460138017004a02ec02a80ab00b60db41308c41070a0b640a084d707d20c8c268827502260954586883d0d12440429e80110e41016e012845b00da04043ce90cf001a0cf403a80ed014e014c037818e80ab009405d85ab08ba0a4401885a300da1b2c620836d1376098426b8247135209c404287330e0e1e7c12c4027802e01e4013809d00e6016c16c826700e601544b480550a2e0754332807100b6009c04e80910c5a0c9c4fe837d0df102460488a2100aa145c0a8845f0c96142c33281ad0edd024626c83eb0cca01c428d84c080e701540398017144d01ce013809d05b201ca02ac07300aa024c14c81d30122005c038845f01520e3425887550a0e1e7c05284c100aa193c3178a44814b02a4048801700e2009c04e80a50c5a0c9c4fe864706fa00fc0b7802b076a04dc1c140a98126015422f801705320c440f88974814b015404983eb014a144c1b08b94814b005c1f584d912e9024e0eb80170a32015401292970eaa1e7c417409181220fac1ac805501262e5428984d9002e25d2049c09107d6136401240918c1601e61b3807080ab015400b809080ab053c02a84d907d501561b0866500e20d9c0b3924900b6053c013809d00aa02d4193862d13fa0c4401f838b033205bc36b405580b619940388367029e030c0e983050f821d543cf84d3026a116c8ff92bd0a0e06dc02a4071814a01c40498a2706b6024c05281f9144e024428c8079236e1d543cf89750ee6136431583eb07ea291494c8ab50792197431c409380e2193405280930186145c036835d02d9024e05281d50126054422d81010f461d5c94b814e81270754038864d014a024c9e9816c81270d7414c814280f301e404940a59b6201ce0398017012501c638c8071002e2862038c585014a283c1458070814b259c013809d09a6127c509409380b6292a03cc05b015101ce02d80170151016e0498027013a075402d80d908be01cc4b98c41161a0db417c83230d12282c26c83eb010a290c95e879b0f2e1d143a487750e7e285c41e82a32202496406e8a3d26e228b2039c05b03022894038c3610285016e02d80e3015d016e05782dd0f361e5c3e4805b0b8e1ab4013809d09ba135c31e823107d64b744b3896f06ca1b740b786890a7a0ed400880830705016e013809d09ba08c462082f9064619043108964804f0844013801500f2016c00b8071012201cc4ba86b711220db417c832509a6283451f813d09b20fac0428a450a12068c86a881f025a029c05e80f1220a28ba038c0710166053a038c211002a016c03c807101c60734013801508b604043cd879d11220db438090cf05f2083487e84d30352053409a815b220a04b434a405b8422029405c8973002a016a05cc0a501b202ce10881e280f301b410880170a32030c00a84590b46145403c40a58422005405980a50062168c00b8072816718ec10880b9015e16044b793cd01660cc400440b9815e1604108801509ba1164012820312d502ce190830b01d502be26e814e814b030c038814e80e71464038897480db07540e88024804f017404e830f014a01b402e80150732009a036c0150062168c00b805d002a029404e827f00da01cc18d897480e709fc01884b1083a01ca054c4dd12e9029600a80c30062168c10f409d8196005401880170b46272204dc6db088d02360248c40810331040434063844e)) (q (ReplayFast.packedGroup 6 0x1400981948033004c0198043000e001453a801b08360062022c0050e7900ce0098043000e006c2b2800500821cf400c80df089201da00dc0052635006600283e6800f0844003801b00920e1400c808d04cd006600280d3003201b4019806b04ce098402f85cd0749006e00980430422000400d80a118da1c4c39c87150e52001c1c28561000a01341ed885f04d21cdc14d85cd1126011459f8c3e809b00040508c6d0e2a1ca42b0800515ee00c420d804d18f1006e00383910086001c2b480010ef6090400680650e46006a003c211000e015c024c2670092001400080d300ba0064050806d15fa01ac38889330b9a1b44248812718c614ba02bc0570092001c00c800500ae08445c787110da2034c036806b0b9a14bc31d800104c24c9402f406d858a0aba035c0051f760b44706405f80322e3c38886d1000a034c01985690b9a14bc093863b0cca01fc309877f0be6202c564405784ce001e00980430422000400380a118da1c54394805f00ae01142af841b094231d202fc0010482001c1088561014231b438a8729009a0f6c2bd806b07be013c131807104a609dc12889d100be0b24036818b0bae1fdc386406d8002013c002872f102e0fcc2ad84aa80bf09dc0008561014231b438a8729000a0f6c03583df009e017c0368165031617142eb87f7031213a2036cb3f00d901c600083db04824a1c44182eb0306060403281ab0c2a13540c290ed279a129c3b3404d800a2bdc0188b3f070d001e009804300020904131800712a207ec13c81e9065d001e108800118ee31b438886d10e1e042401682410ac201c41648073008a323463a804d0b9a10242f781151932261419b82ab05aa4a1c580800680e708440008c7718da1c44368802d0ac20af403980811c8e01e42e6872d288502060008241250e0f3c44190ed205e03840c1818109aa04c203cc561057a00046958e47083a0392039c0010062149c69083cf082a01d2038c001000a2f94108800118ee31b438886d1000a01c4a21863b110651542978f4d0b9a3f4a038c00500e2017c0aa818280bf001402f8e0c80e300c46ad841d1ea101b600288930a5610747e2405f8116348a02bc005000210e2026c005000232741648ce2808b00140008ca2808300140009314803717cc3094019800a000415082d1058a323a003c0050002325c1648cdc800b006c00080050036001c00d8040800f001c021801900a900e601c832a8083017c02a401b808200041228241003314e400d801905c64b9413082d3069a4e4c107869f047203e2020c01900020914120822305c617dc2b4801703d614e430c86450d3e006c2dc8b90805f08bc339814b01e5006600080190006004c0178211043a061c89a82d1059a149a017c025005e0064000895105a64b9201ec5cd019500be01e8003005e010402a402f8006004c01e801500060004050802f164a006c29c403d800600f402080010481010624882e30ae611ca01ec003003210f400080a10422000c00c8241131e212c0f6871112661b4401e82d11bde11147188e3d178638ea01ec0010542025c3d690331786409a00cc003003200f431b845700a900f600c80030bee000401c93b5068e136c00d84370d3d00e617180548033000c2fb80010482088c5a3801906c60ab200cc001048214e400d86010bee067434f40038006001e000800584920092001c245000301bc0018001000a004c0038073009a0b2c23d4007800a4bcc0098001000610fc037800905960b040484005800e0004001800508f60f545cb82d1058a0e7c70684111c1100160018001032e2c440698007087e017401e89330efa084c248849d058a382425f8e0700722e8a000c003087e01bc00080452486004c24884b5001224cc1658f692066099c04b85cd010a032a000c001000611ec16883d504ce2e5c13083d1068200b42b485f7000a015c25681dd17aa101472440059cc214a472b4001800610fc0038001012e0b4471d806d1266105c227876d01d2397a000c019000601c40378009087e00f403685cd0002010457e89330e221b4429785350c760822000c019000601c40378009007a01b421f85cd0196181c0948121047a001c4c78ddf1c6e317c3d787b70d9a435c38b852303da38c400083d303c2001416a83fb25ca38cc12b833b1172030407f406d800601c40378009087e38f40af893322021244463866c807b263c001843f00de00f416893170e2a1c4439486d1058e17340658c5f047a3c44250855e8033000c038806f001210fc00c89330922005c30a81f3020900660018def05a23da2003c267000701bc00183af000e0f541e8824b002601341b38625072e0202003c00700860062016c0170fcd0066001800700a210fc1ea83d100da01e400c80cb047a00b4731827b021500b600c843f0ac202240169305082a1c440da8e40805b158400c843f039e347c6958c5f17de1ebc01686cd0bb60a0a044cd371cae297c723407980da0b2403c8d7501163fb203cc2c9007a10fc2b08c6d0e221b4403c85cd01960bb462f823d1e0d01e67f18b711fa501b60188075082a183c690405183d6231c97280430685001e00183af087e01bc02682c1059e014403682d7013a18fc2e683d507a214bc3438e010f5e2fbc3668007084a0582028c00300de0ebc0268569059e10fc0f580170bee) (q (ReplayFast.packedGroup 6 0x4cac004803d04c100260018005000200ec11f807d000e1b0407c932b0c2a00fc108801106320d8c07a936d07aa02bc00c40078006001401f800100b600ec04492e5006e0b5c003817d2562127c0d8809d0349001e06585cd058601ca002c003048a000c0a480248007000c0008db10cd9000e24880010006001400382110652002452c8083161a005c058836d0d1214f407c807b01260044057821b02a600ba004c0070482000410880050006263c1ef83db0166010c130838303b6454c05580df014e002c06d4007804a0874002803b000600041ed91950af6010c130846d0706076c0b5400580060004133836304c6001452c89ed012d0016001826307be0f6c8a98096800700041da80030086098458680171b62076c34582a927fe1dfc061807e80070ecc17c800104ce1c8c1c78391001a000c9588613009a031a001c025001e005410e8613014217ca000c0350002000c00b800518de0154003919505e2490c06b811916d24cac978812d00121894110806b00f205e404c40058002000c02a8b79000212cc00380048007004c000c01f000201640018035003e003c1228d950106002400080550036033400e806903920f4c14c8029111d000601a801f001e000c1228009000e008c04680c1062208b400082850041008e01a801f001e000c1228083000e01548ca8d950c0a183404e80bd010203940d881bf006618e43d58023011d007e01a863b000e000c00cc0310292263c03b805f00ce046c01282450942157c3ae86d10b1e2cf402240038056000c016801f000e010c23680590126025402980e8800700b400f80350056003c193800714b2006400b800f0422010c01383c1000500b601a86430c8a001c131802d0152025c61c8bb113d900b60038263003e00d400b8c6f0056003c1938a59232a006402788850102010412187ff102e025a015c031003e0be4003807700be019c00b84a101fe01842d1841b038a072c05689a8803f001c01a802b07be0f5c054801f0336058c1e28160805700d4016800f000e190c01c804304c211b40b18ba7070229641e9853d0afa00ac0524039806a190c003826302c6025c61c89a322a629642be402d8922001c01a863b131e01dc033811b07621d74368802d0086098406981630ad6456c1088038805b001c03380490061001e86c8006803b002404281c8800f00d400e8569005a365400b800d001e001c437800925161fbc12285b7008e026c0434007806a003400e802d0f52005c2578ab1006a003c00487ef010a0724070808d016a0c440ac822d000d00de004885d00bd00ae046802189a6024200ec035025e0074133802b14b20f441ea8607003e14ec1308035076605840498397006e095c2a98020805700741338035002e09840978241005615a430c85bd079e1aa2015c035025e090400e8267009611b413086450c8600b40b184af0b2e15d40368201104e30b4045809f00560d34095401d803a4bb400e8043006a191400b85690c3217cc637812f04820c9c05c8062803b00d41d983b50086015c1e883d5005a18142578051003a058406240578086098c1da8035025e09043228017005a058c30284af00da080441380c90b4100f60cb87d701b206ba01ac03d00ae02dc018803d00ae0be402a81ef062e091403b806f0c7e180c01a80bb0b56172c03a81df06d60f54379899700ce106c0734057807a0be402a8317003625fa02ac23f00a900f60048057066a0cbc01e80dd019e006c5e380e280af004c01e805700ba098419a832f00ca296430384650511019615680d11346029c04680df02aa036a02ec46d066a0cbc1da83b3047216ec0168489099607f438540578086015c19a832f04c6001404b84a70146268c5f984f715f601f40418a5916fa051202bc335007a0ecc02180170c26031c0bb804d82d217ca01ec03d0cd9012620d804c807b015c009803100ee0cd4108832f05aa124402f803d14b201240068067081a02fc022c07507a6011201ec33500ee084402e805f00621574006800b00cd0026004803f00ae01940388485048a00f2013c2d3004d018e0318026802309a4008405984d2043a000c00100b1007e000801e802b09a400a40e98002045a072c0ef004d038e13e802681c3099401340df8002374a062c00101890376134828081b7000440040d984d2097206ac269172503462cf8026819f4cbc01340cd8a1e009a065c001038100861348020819309a42a840c384d22732060c2690465027e134809e817b22b401340b984d2229205bc269040902d613481f8816709a442f40af84d2079a055c125004d02a6000817e814f000458740a58b72009a050c227004d02761d3802681330004186409780022b3204ac5a5004d024e92d8026812309a40c2408d84d2060a045c269159102263d08026810b000463940818f9a009a03fc0d1004d01e6000917a80ef0004746407380023a82038c0011d5d01b60fd802680d709dc013406780023a02032c0011d61017e0008dc680bb00046534057800239f2026c0011a7501260008e64808b00047414041849e009a019c0d5004d006e0fb8026800f000477140058002041c20c40038002019c04b82a104260a7c0054001800600140098000800b001c0124001800208a411580408003001400089c3008900661348864800f000412280070032) (ReplayFast.packedGroup 1 0x23104009800300020014003803b00121b1439d87a901a900260028001000600ec041807d047e1b0400380f90efe)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30814 : (runProg 6 (evenMask 217) (s30814,get4 s30814 0) p30814).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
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
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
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
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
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
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6117 := (m.poolC false [9, 24] [30] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6409 := (m.poolC false [24, 33] [30] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  intro h26 h38 h44 h48 h76 h78 h82 h86 h88 h90 h100 h102 h108 h112 h116 h118 h122
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u36 := (R u100 Z1818 100)
  have u49 := Z2507
  have u113 := Z2508
  have u58 := (R u122 Z2965 122)
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s30814 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4026,Z7648,(R u1 Z3 1)⟩,⟨Z953,Z5310,Z953,Z953⟩,⟨(R u38 Z1930 38),Z6458,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u113 Z2958 113),Z7098,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u100 Z180 100),Z4462,(R Z7806 u118 118),(R u100 Z180 100)⟩,⟨(R Z1179 u88 88),Z5738,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2119,Z6721,Z2119,Z2119⟩,⟨(R u63 Z3238 63),(R (R Z7205 u82 82) u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z401,Z4783,Z401,Z401⟩,⟨(R u26 Z1398 26),Z6038,(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨Z2344,Z6832,Z2344,Z2344⟩,⟨Z3434,(R (R Z7317 u88 88) u116 116),Z3434,Z3434⟩⟩,⟨⟨(R u78 Z708 78),(R Z4990 u76 76),(R u78 Z708 78),(R u78 Z708 78)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z6222 u82 82) u116 116),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2665,Z6976,Z2665,Z2665⟩,⟨Z3697,(R Z7531 u88 88),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4076 u76 76),(R Z7682 u116 116),(R u65 Z28 65)⟩,⟨Z978,Z5459,Z978,Z978⟩,⟨(R u38 Z1946 38),(R Z6524 u116 116),(R u38 Z1946 38),(R u38 Z1946 38)⟩,⟨(R u63 Z3025 63),Z7118,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z238 65),Z4542,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1208 u22 22),Z5837,(R Z1208 u22 22),(R Z1208 u22 22)⟩,⟨(R u44 Z2151 44),(R Z6745 u116 116),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u127 Z3261 127),(R (R Z7224 u82 82) u116 116),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4846,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1414,Z6088,Z1414,Z1414⟩,⟨(R (R Z2395 u102 102) u112 112),(R Z6887 u88 88),(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩,⟨Z3506,(R Z7359 u116 116),Z3506,Z3506⟩⟩,⟨⟨(R u15 Z726 15),(R Z5036 u76 76),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6272,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u38 Z2756 38),(R Z6998 u116 116),(R u38 Z2756 38),(R u38 Z2756 38)⟩,⟨Z3763,(R (R Z7555 u88 88) u118 118),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4210,(R Z7710 u118 118),(R u1 Z45 1)⟩,⟨(R (R (R Z1019 u82 82) u88 88) u116 116),Z5500,(R (R (R Z1019 u82 82) u88 88) u116 116),(R (R (R Z1019 u82 82) u88 88) u116 116)⟩,⟨Z2024,Z6588,Z2024,Z2024⟩,⟨(R Z3093 u58 58),Z7138,(R Z3093 u58 58),(R Z3093 u58 58)⟩⟩,⟨⟨(R u15 Z318 15),Z4676,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u26 Z1290 26),Z5872,(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2230,(R Z6776 u116 116),Z2230,Z2230⟩,⟨(R u127 Z3294 127),(R (R Z7246 u82 82) u118 118),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u15 Z525 15),Z4893,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1470,Z6134,Z1470,Z1470⟩,⟨(R u113 Z2526 113),(R Z6907 u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3572,Z7446,Z3572,Z3572⟩⟩,⟨⟨(R u79 Z752 79),Z5215,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1789 u36 36),(R Z6366 u88 88),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2855,(R Z7031 u116 116),Z2855,Z2855⟩,⟨Z3830,Z7590,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4346,(R Z7751 u116 116),(R u65 Z118 65)⟩,⟨(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118),Z5652,(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118)⟩,⟨(R u100 Z2062 100),Z6658,(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R u127 Z3166 127),(R Z7168 u118 118),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z366,(R Z4740 u76 76),Z366,Z366⟩,⟨Z1366,Z5994,Z1366,Z1366⟩,⟨Z2295,Z6811,Z2295,Z2295⟩,⟨Z3352,(R Z7272 u82 82),Z3352,Z3352⟩⟩,⟨⟨(R u15 Z634 15),(R Z4935 u76 76),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u26 Z1513 26),(R Z6182 u82 82),(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u49 Z2545 49),(R Z6950 u88 88),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3639,(R Z7506 u88 88),Z3639,Z3639⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5263,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1871,Z6412,Z1871,Z1871⟩,⟨(R (R (R Z2908 u88 88) u116 116) u118 118),Z7061,(R (R (R Z2908 u88 88) u116 116) u118 118),(R (R (R Z2908 u88 88) u116 116) u118 118)⟩,⟨Z3883,(R Z7615 u116 116),Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z4038,Z7653,(R u1 Z8 1)⟩,⟨Z965,Z5440,Z965,Z965⟩,⟨(R u38 Z1934 38),Z6470,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u122 Z3002 122),Z7103,(R u122 Z3002 122),(R u122 Z3002 122)⟩⟩,⟨⟨Z194,Z4472,(R Z7820 u116 116),Z194⟩,⟨Z1188,Z5744,Z1188,Z1188⟩,⟨Z2131,(R Z6729 u118 118),Z2131,Z2131⟩,⟨(R u127 Z3249 127),(R (R Z7209 u82 82) u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R Z405 u88 88),Z4805,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1402,Z6052,Z1402,Z1402⟩,⟨(R u48 (R u38 Z2350 38) 48),Z6840,(R u48 (R u38 Z2350 38) 48),(R u48 (R u38 Z2350 38) 48)⟩,⟨Z3463,Z7325,Z3463,Z3463⟩⟩,⟨⟨(R u78 Z712 78),(R Z4999 u76 76),(R u78 Z712 78),(R u78 Z712 78)⟩,⟨Z1629,Z6236,Z1629,Z1629⟩,⟨(R Z2671 u36 36),Z6982,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3706,(R (R Z7536 u88 88) u116 116),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4096 u76 76),Z7689,(R u65 Z32 65)⟩,⟨Z982,Z5481,Z982,Z982⟩,⟨(R Z1998 u47 47),Z6540,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u127 Z3049 127),Z7122,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u38 Z251 38),Z4550,(R u38 Z251 38),(R u38 Z251 38)⟩,⟨(R u26 Z1242 26),Z5842,(R u26 Z1242 26),(R u26 Z1242 26)⟩,⟨(R u122 Z2170 122),(R Z6751 u82 82),(R u122 Z2170 122),(R u122 Z2170 122)⟩,⟨(R u63 Z3265 63),(R Z7229 u82 82),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u65 Z452 65),Z4856,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1438,(R Z6096 u118 118),Z1438,Z1438⟩,⟨(R u48 (R u44 Z2465 44) 48),Z6891,(R u48 (R u44 Z2465 44) 48),(R u48 (R u44 Z2465 44) 48)⟩,⟨Z3521,(R Z7375 u118 118),Z3521,Z3521⟩⟩,⟨⟨(R u15 Z735 15),(R Z5041 u76 76),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6288 u118 118),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u63 Z2814 63),(R Z7006 u116 116),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3769,Z7567,Z3769,Z3769⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4232,(R Z7720 u116 116),(R u65 Z66 65)⟩,⟨Z1037,Z5507,Z1037,Z1037⟩,⟨Z2029,(R Z6596 u118 118),Z2029,Z2029⟩,⟨Z3124,Z7145,Z3124,Z3124⟩⟩,⟨⟨(R u79 Z334 79),Z4692,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u26 Z1296 26),Z5958,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R Z2240 u108 108),(R Z6795 u88 88),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R Z3316 u112 112),(R Z7251 u82 82),(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩,⟨⟨(R u79 Z555 79),Z4901,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1482,Z6146,Z1482,Z1482⟩,⟨(R u113 Z2530 113),(R Z6911 u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3589,(R Z7490 u88 88),Z3589,Z3589⟩⟩,⟨⟨(R u79 Z757 79),Z5221,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u100 Z1799 100),(R Z6378 u88 88),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2870,(R Z7040 u82 82),Z2870,Z2870⟩,⟨Z3860,(R Z7595 u118 118),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4360,(R Z7763 u116 116),(R u65 Z129 65)⟩,⟨Z1129,Z5687,Z1129,Z1129⟩,⟨(R (R Z2080 u102 102) u112 112),(R Z6668 u118 118),(R (R Z2080 u102 102) u112 112),(R (R Z2080 u102 102) u112 112)⟩,⟨(R Z3198 u58 58),(R Z7177 u82 82),(R Z3198 u58 58),(R Z3198 u58 58)⟩⟩,⟨⟨Z376,(R Z4746 u76 76),Z376,Z376⟩,⟨Z1375,Z6006,Z1375,Z1375⟩,⟨Z2304,(R Z6816 u118 118),Z2304,Z2304⟩,⟨Z3359,(R Z7279 u82 82),Z3359,Z3359⟩⟩,⟨⟨(R u79 (R u78 Z648 78) 79),(R Z4955 u76 76),(R u79 (R u78 Z648 78) 79),(R u79 (R u78 Z648 78) 79)⟩,⟨(R u86 Z1535 86),(R Z6194 u82 82),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u122 (R u113 Z2575 113) 122),(R Z6955 u88 88),(R u122 (R u113 Z2575 113) 122),(R u122 (R u113 Z2575 113) 122)⟩,⟨Z3647,(R Z7512 u88 88),Z3647,Z3647⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z5285,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1913,Z6424,Z1913,Z1913⟩,⟨Z2912,(R Z7082 u88 88),Z2912,Z2912⟩,⟨(R Z3974 u76 76),(R Z7627 u116 116),(R Z3974 u76 76),(R Z3974 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4046,Z7661,(R u65 Z20 65)⟩,⟨Z970,Z5447,Z970,Z970⟩,⟨(R u38 Z1938 38),(R Z6484 u116 116),(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨(R u122 Z3012 122),Z7108,(R u122 Z3012 122),(R u122 Z3012 122)⟩⟩,⟨⟨(R u1 Z213 1),Z4512,(R (R Z7830 u116 116) u118 118),(R u1 Z213 1)⟩,⟨Z1192,Z5751,Z1192,Z1192⟩,⟨Z2136,Z6736,Z2136,Z2136⟩,⟨(R u127 Z3253 127),(R Z7215 u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u1 Z421 1),Z4811,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u26 Z1406 26),Z6062,(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨(R u48 (R u38 Z2359 38) 48),(R Z6860 u116 116),(R u48 (R u38 Z2359 38) 48),(R u48 (R u38 Z2359 38) 48)⟩,⟨Z3489,Z7343,Z3489,Z3489⟩⟩,⟨⟨(R u78 Z716 78),(R Z5006 u76 76),(R u78 Z716 78),(R u78 Z716 78)⟩,⟨Z1645,Z6248,Z1645,Z1645⟩,⟨(R u49 Z2707 49),Z6986,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3738,(R (R Z7543 u88 88) u116 116),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4110 u76 76),(R Z7694 u116 116),(R u1 Z37 1)⟩,⟨Z986,Z5488,Z986,Z986⟩,⟨Z2004,(R Z6560 u116 116),Z2004,Z2004⟩,⟨(R u127 Z3057 127),Z7128,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u86 (R u78 Z281 78) 86),Z4638,(R u86 (R u78 Z281 78) 86),(R u86 (R u78 Z281 78) 86)⟩,⟨Z1277,Z5854,Z1277,Z1277⟩,⟨Z2180,(R Z6756 u82 82),Z2180,Z2180⟩,⟨(R u63 Z3269 63),(R (R Z7236 u82 82) u118 118),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u26 Z475 26),Z4877,(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R (R Z1444 u76 76) u90 90),(R Z6114 u88 88),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u49 Z2510 49),Z6895,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3540,(R Z7386 u118 118),Z3540,Z3540⟩⟩,⟨⟨(R u79 Z744 79),(R Z5046 u76 76),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1736 u36 36),Z6316,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u127 Z2837 127),Z7012,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3794,(R Z7576 u118 118),Z3794,Z3794⟩⟩⟩,⟨⟨⟨Z88,Z4248,Z7733,Z88⟩,⟨(R u86 Z1052 86),Z5603,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R u38 Z2034 38),(R Z6618 u116 116),(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R u127 Z3151 127),(R Z7150 u118 118),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z343 79),Z4708,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u26 Z1305 26),Z5968,(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨(R u48 (R u44 Z2248 44) 48),(R Z6800 u88 88),(R u48 (R u44 Z2248 44) 48),(R u48 (R u44 Z2248 44) 48)⟩,⟨Z3320,(R Z7257 u82 82),Z3320,Z3320⟩⟩,⟨⟨(R u44 Z569 44),(R Z4924 u76 76),(R u44 Z569 44),(R u44 Z569 44)⟩,⟨Z1494,(R Z6160 u116 116),Z1494,Z1494⟩,⟨(R u113 Z2534 113),(R Z6918 u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3615,(R Z7497 u88 88),Z3615,Z3615⟩⟩,⟨⟨(R u48 (R u15 Z765 15) 48),Z5245,(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨(R u100 Z1848 100),(R (R Z6390 u88 88) u116 116),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2877,(R Z7044 u82 82),Z2877,Z2877⟩,⟨Z3873,(R Z7602 u116 116),Z3873,Z3873⟩⟩⟩,⟨⟨⟨Z158,Z4424,(R Z7774 u118 118),Z158⟩,⟨Z1153,Z5707,Z1153,Z1153⟩,⟨Z2105,(R (R Z6702 u116 116) u118 118),Z2105,Z2105⟩,⟨(R u122 Z3209 122),(R (R Z7185 u82 82) u116 116),(R u122 Z3209 122),(R u122 Z3209 122)⟩⟩,⟨⟨Z380,Z4769,Z380,Z380⟩,⟨Z1389,(R Z6018 u116 116),Z1389,Z1389⟩,⟨(R Z2319 u47 47),Z6821,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨Z3395,(R (R (R Z7290 u82 82) u116 116) u118 118),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z659 79),(R Z4963 u76 76),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u78 Z1542 78),(R Z6202 u82 82),(R u78 Z1542 78),(R u78 Z1542 78)⟩,⟨(R u49 Z2610 49),Z6961,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3672,(R (R Z7519 u88 88) u116 116),Z3672,Z3672⟩⟩,⟨⟨Z922,Z5296,Z922,Z922⟩,⟨(R Z1920 u102 102),Z6436,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u122 (R u113 Z2940 113) 122),(R Z7086 u88 88),(R u122 (R u113 Z2940 113) 122),(R u122 (R u113 Z2940 113) 122)⟩,⟨Z3992,Z7635,Z3992,Z3992⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4062 u76 76),(R Z7670 u116 116),(R u65 Z24 65)⟩,⟨Z974,Z5453,Z974,Z974⟩,⟨(R u38 Z1942 38),Z6500,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u122 (R Z3016 u90 90) 122),Z7112,(R u122 (R Z3016 u90 90) 122),(R u122 (R Z3016 u90 90) 122)⟩⟩,⟨⟨(R u65 Z227 65),Z4530,(R (R Z7849 u116 116) u118 118),(R u65 Z227 65)⟩,⟨Z1202,Z5825,Z1202,Z1202⟩,⟨Z2141,Z6740,Z2141,Z2141⟩,⟨(R u127 Z3257 127),(R Z7219 u82 82),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4835,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u26 Z1410 26),Z6070,(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨Z2380,(R Z6879 u118 118),Z2380,Z2380⟩,⟨Z3498,Z7354,Z3498,Z3498⟩⟩,⟨⟨(R u78 Z720 78),(R Z5011 u76 76),(R u78 Z720 78),(R u78 Z720 78)⟩,⟨Z1655,Z6256,Z1655,Z1655⟩,⟨(R u113 Z2743 113),Z6993,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3759,(R (R Z7549 u88 88) u116 116),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4194,(R Z7702 u116 116),(R u1 Z41 1)⟩,⟨Z990,Z5493,Z990,Z990⟩,⟨Z2010,Z6576,Z2010,Z2010⟩,⟨Z3068,Z7133,Z3068,Z3068⟩⟩,⟨⟨Z300,Z4648,Z300,Z300⟩,⟨(R Z1285 u90 90),Z5861,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2189,(R Z6765 u88 88),Z2189,Z2189⟩,⟨(R u63 Z3273 63),(R Z7241 u82 82),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z4886,(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1452,Z6126,Z1452,Z1452⟩,⟨(R u49 Z2516 49),(R Z6901 u82 82),(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3547,(R Z7404 u88 88),Z3547,Z3547⟩⟩,⟨⟨(R u79 Z748 79),(R Z5055 u76 76),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1765,(R Z6354 u88 88),Z1765,Z1765⟩,⟨(R u127 Z2847 127),Z7018,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3813,(R Z7585 u116 116),Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4322,Z7744,(R u1 Z104 1)⟩,⟨(R u86 Z1059 86),Z5629,(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨(R u48 (R u38 Z2044 38) 48),Z6632,(R u48 (R u38 Z2044 38) 48),(R u48 (R u38 Z2044 38) 48)⟩,⟨(R u127 Z3162 127),Z7159,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z353,(R Z4734 u76 76),Z353,Z353⟩,⟨Z1356,Z5982,Z1356,Z1356⟩,⟨(R u48 (R u44 Z2255 44) 48),Z6807,(R u48 (R u44 Z2255 44) 48),(R u48 (R u44 Z2255 44) 48)⟩,⟨Z3328,(R Z7266 u82 82),Z3328,Z3328⟩⟩,⟨⟨(R u44 Z585 44),(R Z4930 u76 76),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1500,(R Z6172 u82 82),Z1500,Z1500⟩,⟨(R u113 Z2538 113),Z6936,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3620,(R Z7502 u88 88),Z3620,Z3620⟩⟩,⟨⟨(R u79 (R u78 Z786 78) 79),Z5256,(R u79 (R u78 Z786 78) 79),(R u79 (R u78 Z786 78) 79)⟩,⟨(R (R u100 Z1867 100) u116 116),Z6404,(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩,⟨Z2884,(R Z7049 u82 82),Z2884,Z2884⟩,⟨Z3877,(R Z7609 u116 116),Z3877,Z3877⟩⟩⟩,⟨⟨⟨Z173,Z4440,Z7797,Z173⟩,⟨Z1168,Z5732,Z1168,Z1168⟩,⟨Z2112,(R Z6717 u88 88),Z2112,Z2112⟩,⟨(R u122 Z3222 122),(R (R Z7200 u82 82) u118 118),(R u122 Z3222 122),(R u122 Z3222 122)⟩⟩,⟨⟨Z392,Z4777,Z392,Z392⟩,⟨Z1394,Z6030,Z1394,Z1394⟩,⟨Z2338,(R Z6826 u116 116),Z2338,Z2338⟩,⟨Z3412,(R Z7309 u88 88),Z3412,Z3412⟩⟩,⟨⟨(R u78 Z704 78),(R Z4984 u76 76),(R u78 Z704 78),(R u78 Z704 78)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6210 u82 82),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2635 113),Z6972,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3683,(R Z7525 u88 88),Z3683,Z3683⟩⟩,⟨⟨Z949,Z5301,Z949,Z949⟩,⟨(R u38 Z1926 38),(R Z6444 u118 118),(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R u113 Z2952 113),(R Z7091 u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z4006,Z7643,Z4006,Z4006⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4028,(R Z7649 u116 116),(R u1 Z4 1)⟩,⟨Z960,Z5311,Z960,Z960⟩,⟨(R u38 Z1931 38),Z6460,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u122 Z2992 122),Z7099,(R u122 Z2992 122),(R u122 Z2992 122)⟩⟩,⟨⟨(R u100 Z183 100),Z4464,(R Z7812 u116 116),(R u100 Z183 100)⟩,⟨(R Z1180 u88 88),Z5740,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2122,Z6723,Z2122,Z2122⟩,⟨(R u63 Z3241 63),(R (R Z7206 u82 82) u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R Z402 u88 88),Z4800,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1399,Z6040,Z1399,Z1399⟩,⟨Z2345,Z6835,Z2345,Z2345⟩,⟨Z3437,(R (R Z7318 u88 88) u118 118),Z3437,Z3437⟩⟩,⟨⟨(R u78 Z709 78),(R Z4991 u76 76),(R u78 Z709 78),(R u78 Z709 78)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z6224 u82 82) u116 116),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2668 u36 36),Z6978,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3699,(R Z7532 u88 88),Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4078 u76 76),(R Z7683 u118 118),(R u65 Z29 65)⟩,⟨Z979,Z5461,Z979,Z979⟩,⟨(R u38 Z1950 38),Z6534,(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨(R u63 Z3031 63),Z7119,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u65 Z239 65),Z4544,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1235,Z5838,Z1235,Z1235⟩,⟨Z2154,(R Z6746 u118 118),Z2154,Z2154⟩,⟨(R u127 Z3262 127),(R (R Z7225 u82 82) u118 118),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u65 Z447 65),Z4851,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1425,(R Z6090 u116 116),Z1425,Z1425⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6888,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3510,(R Z7360 u118 118),Z3510,Z3510⟩⟩,⟨⟨(R u15 Z728 15),(R Z5037 u76 76),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6278,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u38 Z2767 38),(R Z6999 u118 118),(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3764,(R (R Z7561 u88 88) u116 116),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4211,Z7714,(R u65 Z62 65)⟩,⟨(R (R Z1021 u88 88) u116 116),Z5501,(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨Z2025,(R Z6590 u116 116),Z2025,Z2025⟩,⟨(R u122 Z3101 122),Z7141,(R u122 Z3101 122),(R u122 Z3101 122)⟩⟩,⟨⟨(R u15 Z320 15),Z4682,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u26 Z1291 26),(R Z5942 u116 116),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨(R Z2236 u108 108),Z6781,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3295 127),(R Z7248 u82 82),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4895,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1478,Z6136,Z1478,Z1478⟩,⟨(R u113 Z2527 113),(R Z6908 u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3574,(R Z7450 u116 116),Z3574,Z3574⟩⟩,⟨⟨(R u79 Z753 79),Z5216,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u100 Z1796 100),(R Z6368 u88 88),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2859,(R Z7032 u118 118),Z2859,Z2859⟩,⟨Z3831,Z7591,Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4348,(R Z7752 u118 118),(R u65 Z126 65)⟩,⟨(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118),Z5656,(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118)⟩,⟨(R u100 Z2063 100),Z6660,(R u100 Z2063 100),(R u100 Z2063 100)⟩,⟨Z3175,(R (R Z7170 u116 116) u118 118),Z3175,Z3175⟩⟩,⟨⟨Z372,(R Z4743 u76 76),Z372,Z372⟩,⟨Z1369,Z5996,Z1369,Z1369⟩,⟨Z2300,Z6812,Z2300,Z2300⟩,⟨Z3353,(R Z7274 u82 82),Z3353,Z3353⟩⟩,⟨⟨(R u79 (R u78 Z645 78) 79),(R Z4936 u76 76),(R u79 (R u78 Z645 78) 79),(R u79 (R u78 Z645 78) 79)⟩,⟨(R u86 Z1528 86),(R Z6184 u82 82),(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u49 Z2547 49),(R Z6951 u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3641,(R Z7508 u88 88),Z3641,Z3641⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5265,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u38 Z1873 38),Z6414,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R (R Z2909 u88 88) u118 118),(R Z7066 u118 118),(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩,⟨Z3884,(R Z7616 u118 118),Z3884,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4040,Z7656,(R u1 Z9 1)⟩,⟨Z966,Z5441,Z966,Z966⟩,⟨(R u38 Z1935 38),Z6478,(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R u122 Z3003 122),(R Z7104 u116 116),(R u122 Z3003 122),(R u122 Z3003 122)⟩⟩,⟨⟨(R u1 Z200 1),Z4482,(R Z7821 u118 118),(R u1 Z200 1)⟩,⟨Z1189,Z5745,Z1189,Z1189⟩,⟨Z2133,(R Z6731 u82 82),Z2133,Z2133⟩,⟨(R u127 Z3250 127),(R (R Z7211 u82 82) u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z406,Z4806,Z406,Z406⟩,⟨Z1403,Z6054,Z1403,Z1403⟩,⟨(R u48 Z2351 48),Z6841,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3465,Z7333,Z3465,Z3465⟩⟩,⟨⟨(R u78 Z713 78),(R Z5001 u76 76),(R u78 Z713 78),(R u78 Z713 78)⟩,⟨Z1630,(R Z6240 u88 88),Z1630,Z1630⟩,⟨(R Z2672 u36 36),Z6983,(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3729,(R (R Z7537 u88 88) u118 118),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4098 u76 76),Z7690,(R u65 Z34 65)⟩,⟨Z983,Z5485,Z983,Z983⟩,⟨(R Z1999 u47 47),Z6548,(R Z1999 u47 47),(R Z1999 u47 47)⟩,⟨(R u127 Z3050 127),Z7124,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R (R Z268 u14 14) u22 22),Z4552,(R (R Z268 u14 14) u22 22),(R (R Z268 u14 14) u22 22)⟩,⟨Z1261,Z5844,Z1261,Z1261⟩,⟨Z2171,(R Z6752 u82 82),Z2171,Z2171⟩,⟨(R u63 Z3266 63),(R Z7231 u82 82),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z455,Z4857,Z455,Z455⟩,⟨(R (R Z1441 u76 76) u90 90),(R Z6102 u82 82),(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨(R u48 (R u44 Z2466 44) 48),Z6892,(R u48 (R u44 Z2466 44) 48),(R u48 (R u44 Z2466 44) 48)⟩,⟨Z3524,Z7377,Z3524,Z3524⟩⟩,⟨⟨(R (R u15 Z741 15) u47 47),(R Z5042 u76 76),(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6302,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u63 Z2815 63),(R Z7007 u118 118),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3773,Z7568,Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4236,(R Z7727 u116 116),(R u65 Z68 65)⟩,⟨(R Z1046 u22 22),Z5508,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2030,Z6604,Z2030,Z2030⟩,⟨(R u63 Z3127 63),Z7146,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z335 79),Z4698,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u26 Z1299 26),Z5960,(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨Z2241,(R Z6796 u88 88),Z2241,Z2241⟩,⟨Z3317,(R Z7253 u82 82),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z556 79),Z4902,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1490,Z6154,Z1490,Z1490⟩,⟨(R u113 Z2531 113),(R Z6913 u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3593,(R Z7491 u88 88),Z3593,Z3593⟩⟩,⟨⟨Z758,Z5236,Z758,Z758⟩,⟨(R u100 Z1800 100),(R Z6380 u88 88),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨Z2871,(R Z7041 u82 82),Z2871,Z2871⟩,⟨Z3861,Z7597,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4362,(R Z7764 u118 118),(R u65 Z130 65)⟩,⟨Z1130,Z5690,Z1130,Z1130⟩,⟨Z2083,(R Z6690 u116 116),Z2083,Z2083⟩,⟨(R Z3199 u58 58),(R Z7178 u82 82),(R Z3199 u58 58),(R Z3199 u58 58)⟩⟩,⟨⟨Z377,(R Z4748 u76 76),Z377,Z377⟩,⟨Z1376,Z6008,Z1376,Z1376⟩,⟨(R Z2316 u47 47),Z6818,(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨Z3375,(R (R Z7281 u82 82) u118 118),Z3375,Z3375⟩⟩,⟨⟨(R u79 Z656 79),(R Z4958 u76 76),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u78 Z1536 78),(R Z6196 u82 82),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2594,(R (R Z6956 u88 88) u116 116),Z2594,Z2594⟩,⟨Z3649,(R Z7513 u88 88),Z3649,Z3649⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5289,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1917,Z6426,Z1917,Z1917⟩,⟨(R u49 Z2926 49),(R Z7083 u88 88),(R u49 Z2926 49),(R u49 Z2926 49)⟩,⟨(R Z3976 u76 76),(R Z7628 u118 118),(R Z3976 u76 76),(R Z3976 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4048,Z7663,(R u65 Z21 65)⟩,⟨Z971,Z5448,Z971,Z971⟩,⟨(R u38 Z1939 38),(R Z6486 u118 118),(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R u122 (R Z3013 u90 90) 122),Z7109,(R u122 (R Z3013 u90 90) 122),(R u122 (R Z3013 u90 90) 122)⟩⟩,⟨⟨(R u65 Z221 65),Z4522,(R Z7837 u116 116),(R u65 Z221 65)⟩,⟨Z1199,Z5752,Z1199,Z1199⟩,⟨(R u44 Z2137 44),Z6737,(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R u127 Z3254 127),(R Z7216 u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u1 Z424 1),Z4812,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u26 Z1407 26),Z6064,(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨(R u48 Z2360 48),(R Z6861 u118 118),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3491,Z7346,Z3491,Z3491⟩⟩,⟨⟨(R u78 Z717 78),(R Z5007 u76 76),(R u78 Z717 78),(R u78 Z717 78)⟩,⟨Z1648,Z6250,Z1648,Z1648⟩,⟨(R u49 Z2719 49),(R Z6989 u116 116),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3739,(R (R Z7544 u88 88) u118 118),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4112 u76 76),(R Z7695 u118 118),(R u1 Z38 1)⟩,⟨Z987,Z5489,Z987,Z987⟩,⟨Z2006,(R Z6562 u118 118),Z2006,Z2006⟩,⟨(R u127 Z3061 127),Z7129,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u86 Z285 86),Z4640,(R u86 Z285 86),(R u86 Z285 86)⟩,⟨Z1280,Z5855,Z1280,Z1280⟩,⟨(R u122 Z2181 122),(R Z6757 u82 82),(R u122 Z2181 122),(R u122 Z2181 122)⟩,⟨(R u63 (R u48 Z3270 48) 63),(R Z7238 u82 82),(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩,⟨⟨(R Z481 u14 14),Z4880,(R Z481 u14 14),(R Z481 u14 14)⟩,⟨(R Z1445 u76 76),Z6117,(R Z1445 u76 76),(R Z1445 u76 76)⟩,⟨(R u49 Z2511 49),Z6897,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3542,(R Z7393 u118 118),Z3542,Z3542⟩⟩,⟨⟨(R u79 Z745 79),(R Z5049 u76 76),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u100 Z1752 100),Z6326,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u127 Z2840 127),(R Z7013 u116 116),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3797,Z7578,Z3797,Z3797⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4250,(R Z7739 u118 118),(R u1 Z91 1)⟩,⟨(R u86 Z1053 86),Z5605,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R u48 Z2038 48),(R Z6620 u116 116),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u127 Z3152 127),Z7154,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z344 79),Z4724,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R (R u26 Z1311 26) u58 58),Z5970,(R (R u26 Z1311 26) u58 58),(R (R u26 Z1311 26) u58 58)⟩,⟨(R u48 (R u44 Z2249 44) 48),(R Z6802 u88 88),(R u48 (R u44 Z2249 44) 48),(R u48 (R u44 Z2249 44) 48)⟩,⟨Z3324,(R Z7258 u82 82),Z3324,Z3324⟩⟩,⟨⟨(R u44 Z578 44),(R Z4925 u76 76),(R u44 Z578 44),(R u44 Z578 44)⟩,⟨Z1496,(R Z6162 u118 118),Z1496,Z1496⟩,⟨(R u113 Z2535 113),Z6922,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3616,(R (R Z7498 u88 88) u116 116),Z3616,Z3616⟩⟩,⟨⟨(R u15 Z766 15),Z5246,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u100 Z1851 100),(R (R Z6392 u88 88) u116 116),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2878,(R Z7045 u82 82),Z2878,Z2878⟩,⟨Z3874,(R Z7603 u118 118),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4426,(R Z7779 u116 116),(R Z164 u36 36)⟩,⟨Z1154,Z5725,Z1154,Z1154⟩,⟨Z2107,(R (R Z6704 u116 116) u118 118),Z2107,Z2107⟩,⟨(R u122 Z3210 122),(R (R Z7186 u82 82) u118 118),(R u122 Z3210 122),(R u122 Z3210 122)⟩⟩,⟨⟨Z383,Z4772,Z383,Z383⟩,⟨Z1390,(R Z6020 u116 116),Z1390,Z1390⟩,⟨Z2326,Z6822,Z2326,Z2326⟩,⟨Z3397,(R Z7293 u88 88),Z3397,Z3397⟩⟩,⟨⟨(R u79 Z660 79),(R Z4964 u76 76),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u86 (R u78 Z1546 78) 86),(R Z6204 u82 82),(R u86 (R u78 Z1546 78) 86),(R u86 (R u78 Z1546 78) 86)⟩,⟨(R u113 Z2632 113),Z6964,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3675,(R (R Z7520 u88 88) u118 118),Z3675,Z3675⟩⟩,⟨⟨Z940,Z5297,Z940,Z940⟩,⟨(R Z1922 u102 102),(R Z6438 u116 116),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u122 (R u113 Z2943 113) 122),(R Z7087 u88 88),(R u122 (R u113 Z2943 113) 122),(R u122 (R u113 Z2943 113) 122)⟩,⟨Z3998,Z7637,Z3998,Z3998⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4064 u76 76),(R Z7671 u118 118),(R u65 Z25 65)⟩,⟨Z975,Z5456,Z975,Z975⟩,⟨(R u38 Z1943 38),Z6504,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u122 (R Z3017 u90 90) 122),Z7114,(R u122 (R Z3017 u90 90) 122),(R u122 (R Z3017 u90 90) 122)⟩⟩,⟨⟨(R u65 Z232 65),Z4532,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1203 u22 22),Z5826,(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨Z2145,Z6741,Z2145,Z2145⟩,⟨(R u127 Z3258 127),(R Z7220 u82 82),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u65 Z437 65),Z4836,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1411,Z6072,Z1411,Z1411⟩,⟨(R u78 Z2381 78),(R (R Z6881 u116 116) u118 118),(R u78 Z2381 78),(R u78 Z2381 78)⟩,⟨Z3500,Z7355,Z3500,Z3500⟩⟩,⟨⟨(R u78 Z721 78),(R Z5030 u76 76),(R u78 Z721 78),(R u78 Z721 78)⟩,⟨(R Z1656 u88 88),Z6260,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2744 113),Z6994,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3760,(R (R Z7550 u88 88) u118 118),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4196,Z7706,(R u1 Z42 1)⟩,⟨Z991,Z5496,Z991,Z991⟩,⟨Z2013,Z6578,Z2013,Z2013⟩,⟨Z3071,(R Z7134 u116 116),Z3071,Z3071⟩⟩,⟨⟨(R u15 Z308 15),Z4649,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1286 u90 90),Z5862,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u44 Z2191 44),Z6766,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u63 (R u48 Z3274 48) 63),(R Z7242 u82 82),(R u63 (R u48 Z3274 48) 63),(R u63 (R u48 Z3274 48) 63)⟩⟩,⟨⟨Z512,Z4888,Z512,Z512⟩,⟨Z1464,Z6128,Z1464,Z1464⟩,⟨(R u49 Z2517 49),(R (R Z6903 u82 82) u88 88),(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3553,Z7413,Z3553,Z3553⟩⟩,⟨⟨(R u79 Z749 79),(R Z5056 u76 76),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1786 u36 36),(R Z6360 u88 88),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u127 Z2849 127),(R Z7019 u116 116),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3823,(R Z7586 u118 118),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4326,(R Z7745 u116 116),(R u65 Z115 65)⟩,⟨Z1065,Z5632,Z1065,Z1065⟩,⟨(R u48 (R u38 Z2045 38) 48),Z6640,(R u48 (R u38 Z2045 38) 48),(R u48 (R u38 Z2045 38) 48)⟩,⟨(R u127 Z3163 127),(R Z7160 u116 116),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z354,(R Z4736 u76 76),Z354,Z354⟩,⟨Z1357,Z5988,Z1357,Z1357⟩,⟨(R u44 Z2258 44),Z6808,(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨Z3335,(R Z7268 u82 82),Z3335,Z3335⟩⟩,⟨⟨Z586,(R Z4931 u76 76),Z586,Z586⟩,⟨(R u26 Z1501 26),(R Z6174 u82 82),(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R u113 Z2540 113),(R Z6946 u88 88),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3632,(R Z7503 u88 88),Z3632,Z3632⟩⟩,⟨⟨(R u79 (R u78 Z787 78) 79),Z5260,(R u79 (R u78 Z787 78) 79),(R u79 (R u78 Z787 78) 79)⟩,⟨(R (R (R u100 Z1868 100) u108 108) u116 116),Z6406,(R (R (R u100 Z1868 100) u108 108) u116 116),(R (R (R u100 Z1868 100) u108 108) u116 116)⟩,⟨Z2885,(R (R Z7050 u82 82) u116 116),Z2885,Z2885⟩,⟨Z3878,(R Z7610 u118 118),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4452,Z7799,(R u100 Z174 100)⟩,⟨Z1171,Z5735,Z1171,Z1171⟩,⟨Z2113,Z6718,Z2113,Z2113⟩,⟨(R Z3227 u118 118),(R (R Z7202 u82 82) u88 88),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨Z394,Z4778,Z394,Z394⟩,⟨(R u26 Z1395 26),Z6032,(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨Z2341,(R Z6827 u118 118),Z2341,Z2341⟩,⟨Z3413,(R Z7310 u88 88),Z3413,Z3413⟩⟩,⟨⟨(R u78 Z705 78),(R Z4985 u76 76),(R u78 Z705 78),(R u78 Z705 78)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6212 u82 82),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2636 113),Z6973,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3684,(R Z7527 u88 88),Z3684,Z3684⟩⟩,⟨⟨Z950,Z5302,Z950,Z950⟩,⟨(R u38 Z1927 38),Z6452,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u113 Z2953 113),(R (R Z7092 u88 88) u116 116),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z4008,Z7644,Z4008,Z4008⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4030,(R Z7650 u118 118),(R u1 Z6 1)⟩,⟨Z961,Z5312,Z961,Z961⟩,⟨(R u38 Z1932 38),Z6466,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u122 Z2994 122),Z7100,(R u122 Z2994 122),(R u122 Z2994 122)⟩⟩,⟨⟨(R u100 Z186 100),Z4468,(R Z7813 u118 118),(R u100 Z186 100)⟩,⟨Z1181,Z5741,Z1181,Z1181⟩,⟨Z2128,Z6724,Z2128,Z2128⟩,⟨(R u63 (R Z3247 u47 47) 63),(R (R Z7207 u82 82) u88 88),(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨(R Z403 u88 88),Z4801,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1400,(R Z6046 u88 88),Z1400,Z1400⟩,⟨Z2347,(R Z6836 u116 116),Z2347,Z2347⟩,⟨Z3460,Z7322,Z3460,Z3460⟩⟩,⟨⟨(R u78 Z710 78),(R Z4996 u76 76),(R u78 Z710 78),(R u78 Z710 78)⟩,⟨Z1606,(R (R Z6226 u82 82) u118 118),Z1606,Z1606⟩,⟨Z2669,(R Z6979 u116 116),Z2669,Z2669⟩,⟨Z3703,(R Z7533 u88 88),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4080 u76 76),(R (R Z7685 u116 116) u118 118),(R u65 Z30 65)⟩,⟨Z980,Z5462,Z980,Z980⟩,⟨Z1977,Z6536,Z1977,Z1977⟩,⟨(R u63 Z3037 63),Z7120,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z244,Z4546,Z244,Z244⟩,⟨(R u26 Z1236 26),Z5840,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2167,(R Z6748 u82 82),Z2167,Z2167⟩,⟨(R u127 Z3263 127),(R Z7227 u82 82),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4852,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1427,(R Z6092 u116 116),Z1427,Z1427⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6889,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3517,Z7370,Z3517,Z3517⟩⟩,⟨⟨(R u15 Z731 15),(R Z5039 u76 76),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6280,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2775 u22 22),Z7001,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3765,(R (R Z7562 u88 88) u118 118),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4212,(R Z7715 u116 116),(R u65 Z63 65)⟩,⟨(R (R (R Z1022 u82 82) u88 88) u116 116),Z5502,(R (R (R Z1022 u82 82) u88 88) u116 116),(R (R (R Z1022 u82 82) u88 88) u116 116)⟩,⟨Z2027,(R Z6592 u116 116),Z2027,Z2027⟩,⟨(R u122 Z3110 122),(R Z7142 u116 116),(R u122 Z3110 122),(R u122 Z3110 122)⟩⟩,⟨⟨(R u79 Z328 79),Z4684,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u26 Z1293 26),Z5954,(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨(R Z2237 u108 108),(R Z6793 u88 88),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3297 127),(R Z7249 u82 82),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4896,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1479,Z6138,Z1479,Z1479⟩,⟨(R u113 Z2528 113),(R Z6909 u82 82),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3575,(R Z7451 u118 118),Z3575,Z3575⟩⟩,⟨⟨(R u79 Z754 79),Z5219,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u100 Z1797 100),(R Z6370 u88 88),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2860,(R (R Z7034 u116 116) u118 118),Z2860,Z2860⟩,⟨Z3832,Z7593,Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4350,Z7755,(R u65 Z127 65)⟩,⟨(R (R (R u86 Z1126 86) u88 88) u118 118),Z5660,(R (R (R u86 Z1126 86) u88 88) u118 118),(R (R (R u86 Z1126 86) u88 88) u118 118)⟩,⟨Z2066,(R Z6662 u116 116),Z2066,Z2066⟩,⟨Z3177,(R (R Z7174 u82 82) u88 88),Z3177,Z3177⟩⟩,⟨⟨Z374,(R Z4744 u76 76),Z374,Z374⟩,⟨Z1370,Z5998,Z1370,Z1370⟩,⟨Z2302,Z6814,Z2302,Z2302⟩,⟨Z3355,(R (R Z7275 u82 82) u116 116),Z3355,Z3355⟩⟩,⟨⟨(R u79 (R u78 Z646 78) 79),(R Z4953 u76 76),(R u79 (R u78 Z646 78) 79),(R u79 (R u78 Z646 78) 79)⟩,⟨(R u78 Z1529 78),(R Z6186 u82 82),(R u78 Z1529 78),(R u78 Z1529 78)⟩,⟨(R u49 Z2548 49),(R Z6952 u88 88),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3642,(R (R Z7509 u88 88) u116 116),Z3642,Z3642⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5266,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1885,Z6416,Z1885,Z1885⟩,⟨(R (R Z2910 u88 88) u116 116),Z7069,(R (R Z2910 u88 88) u116 116),(R (R Z2910 u88 88) u116 116)⟩,⟨Z3885,Z7619,Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4042,(R Z7658 u118 118),(R u1 Z18 1)⟩,⟨Z967,Z5442,Z967,Z967⟩,⟨(R u38 Z1936 38),Z6480,(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u122 Z3005 122),(R Z7105 u118 118),(R u122 Z3005 122),(R u122 Z3005 122)⟩⟩,⟨⟨(R u1 Z201 1),Z4502,(R Z7827 u116 116),(R u1 Z201 1)⟩,⟨Z1190,Z5746,Z1190,Z1190⟩,⟨Z2134,(R Z6734 u88 88),Z2134,Z2134⟩,⟨(R u127 Z3251 127),(R (R (R Z7212 u82 82) u88 88) u116 116),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4807,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1404,Z6056,Z1404,Z1404⟩,⟨(R u38 Z2353 38),(R Z6846 u118 118),(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨Z3467,(R Z7340 u116 116),Z3467,Z3467⟩⟩,⟨⟨(R u78 Z714 78),(R Z5004 u76 76),(R u78 Z714 78),(R u78 Z714 78)⟩,⟨Z1631,Z6242,Z1631,Z1631⟩,⟨(R Z2673 u36 36),Z6984,(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3733,(R Z7539 u88 88),Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z35,(R Z4100 u76 76),Z7691,Z35⟩,⟨Z984,Z5486,Z984,Z984⟩,⟨(R Z2001 u47 47),Z6556,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u127 Z3051 127),(R Z7125 u116 116),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u78 Z275 78),Z4628,(R u78 Z275 78),(R u78 Z275 78)⟩,⟨Z1273,Z5850,Z1273,Z1273⟩,⟨(R u122 Z2172 122),(R Z6753 u82 82),(R u122 Z2172 122),(R u122 Z2172 122)⟩,⟨(R u63 (R u48 Z3267 48) 63),(R Z7234 u82 82),(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩,⟨⟨Z459,Z4858,Z459,Z459⟩,⟨(R Z1442 u90 90),Z6106,(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨(R u48 (R Z2478 u47 47) 48),Z6893,(R u48 (R Z2478 u47 47) 48),(R u48 (R Z2478 u47 47) 48)⟩,⟨Z3525,Z7379,Z3525,Z3525⟩⟩,⟨⟨(R u79 Z742 79),(R Z5044 u76 76),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6310,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u63 Z2826 63),Z7009,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3774,Z7571,Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4242,(R Z7728 u118 118),(R u65 Z70 65)⟩,⟨(R Z1048 u22 22),Z5591,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u48 (R u38 Z2032 38) 48),Z6608,(R u48 (R u38 Z2032 38) 48),(R u48 (R u38 Z2032 38) 48)⟩,⟨(R u63 Z3128 63),Z7148,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z340 79),Z4700,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u26 Z1300 26),(R Z5962 u82 82),(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨(R u48 (R u44 Z2243 44) 48),(R Z6798 u88 88),(R u48 (R u44 Z2243 44) 48),(R u48 (R u44 Z2243 44) 48)⟩,⟨Z3318,(R (R Z7254 u82 82) u116 116),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z557 79),Z4903,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1491,Z6156,Z1491,Z1491⟩,⟨(R u113 Z2532 113),(R (R Z6914 u82 82) u116 116),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3613,(R Z7492 u88 88),Z3613,Z3613⟩⟩,⟨⟨(R u15 Z763 15),Z5240,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1817,(R Z6386 u88 88),Z1817,Z1817⟩,⟨Z2872,(R Z7042 u82 82),Z2872,Z2872⟩,⟨Z3866,Z7599,Z3866,Z3866⟩⟩⟩,⟨⟨⟨Z139,Z4364,(R (R Z7766 u116 116) u118 118),Z139⟩,⟨Z1141,Z5692,Z1141,Z1141⟩,⟨Z2093,(R Z6692 u116 116),Z2093,Z2093⟩,⟨(R Z3200 u58 58),(R Z7180 u82 82),(R Z3200 u58 58),(R Z3200 u58 58)⟩⟩,⟨⟨Z378,(R Z4749 u76 76),Z378,Z378⟩,⟨Z1381,Z6014,Z1381,Z1381⟩,⟨(R Z2317 u47 47),Z6819,(R Z2317 u47 47),(R Z2317 u47 47)⟩,⟨Z3378,(R (R Z7287 u82 82) u116 116),Z3378,Z3378⟩⟩,⟨⟨(R u79 Z657 79),(R Z4959 u76 76),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u86 (R u78 Z1540 78) 86),(R Z6198 u82 82),(R u86 (R u78 Z1540 78) 86),(R u86 (R u78 Z1540 78) 86)⟩,⟨(R u49 Z2597 49),(R (R Z6957 u88 88) u118 118),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3651,(R Z7515 u88 88),Z3651,Z3651⟩⟩,⟨⟨(R Z887 u22 22),Z5292,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R Z1918 u102 102),Z6428,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u49 Z2929 49),(R Z7084 u88 88),(R u49 Z2929 49),(R u49 Z2929 49)⟩,⟨Z3982,(R (R Z7630 u116 116) u118 118),Z3982,Z3982⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4054 u76 76),(R Z7665 u118 118),(R u65 Z22 65)⟩,⟨Z972,Z5451,Z972,Z972⟩,⟨(R u38 Z1940 38),Z6494,(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R u122 (R Z3014 u90 90) 122),Z7110,(R u122 (R Z3014 u90 90) 122),(R u122 (R Z3014 u90 90) 122)⟩⟩,⟨⟨(R u65 Z225 65),Z4524,(R Z7838 u118 118),(R u65 Z225 65)⟩,⟨Z1200,Z5817,Z1200,Z1200⟩,⟨(R u44 Z2138 44),Z6738,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u127 Z3255 127),(R Z7217 u82 82),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u1 Z426 1),Z4827,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u26 Z1408 26),Z6066,(R u26 Z1408 26),(R u26 Z1408 26)⟩,⟨(R u48 (R u38 Z2362 38) 48),(R Z6866 u116 116),(R u48 (R u38 Z2362 38) 48),(R u48 (R u38 Z2362 38) 48)⟩,⟨Z3495,(R Z7350 u116 116),Z3495,Z3495⟩⟩,⟨⟨(R u78 Z718 78),(R Z5009 u76 76),(R u78 Z718 78),(R u78 Z718 78)⟩,⟨(R Z1653 u88 88),Z6252,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u113 Z2738 113),(R Z6990 u118 118),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3756,(R Z7546 u88 88),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4116 u76 76),Z7697,(R u1 Z39 1)⟩,⟨Z988,Z5491,Z988,Z988⟩,⟨Z2007,(R Z6564 u118 118),Z2007,Z2007⟩,⟨(R u127 Z3062 127),Z7130,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u86 (R u78 Z287 78) 86),Z4644,(R u86 (R u78 Z287 78) 86),(R u86 (R u78 Z287 78) 86)⟩,⟨(R Z1282 u90 90),Z5856,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u122 Z2182 122),(R (R Z6761 u82 82) u116 116),(R u122 Z2182 122),(R u122 Z2182 122)⟩,⟨(R u63 Z3271 63),(R Z7239 u82 82),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u78 Z492 78),Z4881,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R (R Z1446 u76 76) u90 90),Z6118,(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨(R u49 Z2514 49),(R Z6898 u116 116),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3543,(R (R Z7395 u116 116) u118 118),Z3543,Z3543⟩⟩,⟨⟨(R u79 Z746 79),(R Z5050 u76 76),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u100 Z1753 100),Z6336,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u127 Z2841 127),(R Z7014 u118 118),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3799,Z7581,Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4252,Z7741,(R u1 Z92 1)⟩,⟨(R u86 Z1057 86),Z5606,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R u48 Z2039 48),(R Z6622 u118 118),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u127 Z3153 127),(R Z7155 u116 116),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z346 79),Z4728,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1341,Z5978,Z1341,Z1341⟩,⟨(R u44 Z2252 44),(R (R Z6803 u88 88) u116 116),(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3325,(R (R Z7262 u82 82) u116 116),Z3325,Z3325⟩⟩,⟨⟨(R u44 Z580 44),(R Z4926 u76 76),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z1497,(R Z6164 u118 118),Z1497,Z1497⟩,⟨(R u113 Z2536 113),Z6925,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3618,(R (R Z7499 u88 88) u118 118),Z3618,Z3618⟩⟩,⟨⟨(R u48 (R u15 Z767 15) 48),Z5247,(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨(R u100 Z1857 100),(R (R Z6394 u88 88) u118 118),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2882,(R Z7046 u82 82),Z2882,Z2882⟩,⟨Z3875,Z7605,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z4428,(R Z7791 u116 116),(R Z165 u36 36)⟩,⟨Z1155,Z5729,Z1155,Z1155⟩,⟨Z2108,Z6713,Z2108,Z2108⟩,⟨(R u122 Z3215 122),(R Z7192 u82 82),(R u122 Z3215 122),(R u122 Z3215 122)⟩⟩,⟨⟨Z386,Z4773,Z386,Z386⟩,⟨Z1392,(R Z6022 u118 118),Z1392,Z1392⟩,⟨Z2329,Z6823,Z2329,Z2329⟩,⟨Z3399,(R Z7307 u88 88),Z3399,Z3399⟩⟩,⟨⟨(R u78 Z702 78),(R Z4965 u76 76),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z6206 u82 82),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2633 113),(R Z6968 u116 116),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3680,(R Z7523 u88 88),Z3680,Z3680⟩⟩,⟨⟨Z941,Z5298,Z941,Z941⟩,⟨Z1923,(R Z6440 u116 116),Z1923,Z1923⟩,⟨(R u122 (R u113 Z2946 113) 122),(R Z7088 u88 88),(R u122 (R u113 Z2946 113) 122),(R u122 (R u113 Z2946 113) 122)⟩,⟨Z4000,(R Z7640 u116 116),Z4000,Z4000⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4070 u76 76),Z7674,(R u65 Z26 65)⟩,⟨Z976,Z5457,Z976,Z976⟩,⟨(R u38 Z1944 38),Z6512,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨Z3018,(R Z7115 u116 116),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z233 65),Z4534,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1204 u22 22),Z5835,(R Z1204 u22 22),(R Z1204 u22 22)⟩,⟨(R u44 Z2147 44),Z6742,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u127 Z3259 127),(R Z7221 u82 82),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u65 Z440 65),Z4838,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1412,Z6078,Z1412,Z1412⟩,⟨(R u78 Z2384 78),(R Z6884 u82 82),(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨Z3501,Z7356,Z3501,Z3501⟩⟩,⟨⟨(R u78 Z722 78),(R Z5033 u76 76),(R u78 Z722 78),(R u78 Z722 78)⟩,⟨(R Z1657 u88 88),Z6264,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2745 113),Z6995,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3761,(R Z7553 u88 88),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4208,Z7708,(R u1 Z43 1)⟩,⟨Z1004,Z5497,Z1004,Z1004⟩,⟨Z2015,Z6580,Z2015,Z2015⟩,⟨(R u44 Z3079 44),(R Z7135 u118 118),(R u44 Z3079 44),(R u44 Z3079 44)⟩⟩,⟨⟨(R u15 Z309 15),Z4652,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1287,Z5866,Z1287,Z1287⟩,⟨(R u44 Z2197 44),Z6767,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u127 Z3291 127),(R Z7244 u82 82),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z518 15),Z4891,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1465,Z6130,Z1465,Z1465⟩,⟨(R u49 Z2524 49),(R Z6904 u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3564,Z7437,Z3564,Z3564⟩⟩,⟨⟨(R u79 Z750 79),Z5210,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1787 u36 36),(R Z6362 u88 88),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u127 Z2850 127),(R Z7020 u118 118),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3826,Z7588,Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4328,(R Z7746 u118 118),(R u65 Z116 65)⟩,⟨Z1075,Z5635,Z1075,Z1075⟩,⟨(R u38 Z2046 38),(R Z6644 u116 116),(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R u127 Z3164 127),(R Z7161 u118 118),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z364,(R Z4738 u76 76),Z364,Z364⟩,⟨Z1362,Z5990,Z1362,Z1362⟩,⟨(R u48 (R u44 Z2261 44) 48),Z6809,(R u48 (R u44 Z2261 44) 48),(R u48 (R u44 Z2261 44) 48)⟩,⟨Z3341,(R (R Z7269 u82 82) u116 116),Z3341,Z3341⟩⟩,⟨⟨Z618,(R Z4932 u76 76),Z618,Z618⟩,⟨Z1504,(R (R Z6178 u82 82) u88 88),Z1504,Z1504⟩,⟨(R u49 Z2542 49),(R Z6947 u88 88),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3633,(R Z7504 u88 88),Z3633,Z3633⟩⟩,⟨⟨(R u79 Z792 79),Z5261,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R (R (R u100 Z1869 100) u108 108) u116 116),Z6409,(R (R (R u100 Z1869 100) u108 108) u116 116),(R (R (R u100 Z1869 100) u108 108) u116 116)⟩,⟨(R (R Z2906 u116 116) u118 118),(R (R Z7051 u82 82) u118 118),(R (R Z2906 u116 116) u118 118),(R (R Z2906 u116 116) u118 118)⟩,⟨Z3880,Z7612,Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4458,(R Z7800 u116 116),(R u100 Z177 100)⟩,⟨(R Z1176 u88 88),Z5736,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2115,Z6719,Z2115,Z2115⟩,⟨(R u63 Z3232 63),(R (R Z7203 u82 82) u88 88),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z397,Z4781,Z397,Z397⟩,⟨(R u26 Z1396 26),(R Z6034 u82 82),(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨Z2342,Z6829,Z2342,Z2342⟩,⟨Z3418,(R Z7311 u88 88),Z3418,Z3418⟩⟩,⟨⟨(R u78 Z706 78),(R Z4988 u76 76),(R u78 Z706 78),(R u78 Z706 78)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z6218 u82 82),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R Z2645 u116 116),Z6974,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3686,(R (R Z7528 u88 88) u116 116),Z3686,Z3686⟩⟩,⟨⟨Z951,Z5304,Z951,Z951⟩,⟨(R u38 Z1928 38),Z6454,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u113 Z2955 113),(R (R Z7093 u88 88) u118 118),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z4018,Z7645,Z4018,Z4018⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4032,Z7652,(R u1 Z7 1)⟩,⟨Z964,Z5432,Z964,Z964⟩,⟨(R u38 Z1933 38),Z6468,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u122 Z2997 122),Z7101,(R u122 Z2997 122),(R u122 Z2997 122)⟩⟩,⟨⟨(R Z188 u76 76),Z4470,(R (R Z7815 u116 116) u118 118),(R Z188 u76 76)⟩,⟨Z1187,Z5742,Z1187,Z1187⟩,⟨Z2130,(R Z6728 u116 116),Z2130,Z2130⟩,⟨(R u127 Z3248 127),(R (R Z7208 u82 82) u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R Z404 u88 88),Z4802,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1401,Z6050,Z1401,Z1401⟩,⟨Z2348,(R Z6837 u118 118),Z2348,Z2348⟩,⟨Z3462,Z7323,Z3462,Z3462⟩⟩,⟨⟨(R u78 Z711 78),(R Z4997 u76 76),(R u78 Z711 78),(R u78 Z711 78)⟩,⟨Z1627,(R (R Z6228 u82 82) u118 118),Z1627,Z1627⟩,⟨(R Z2670 u36 36),(R Z6980 u118 118),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3704,(R Z7535 u88 88),Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4092 u76 76),Z7688,(R u65 Z31 65)⟩,⟨Z981,Z5463,Z981,Z981⟩,⟨Z1978,Z6538,Z1978,Z1978⟩,⟨(R u127 Z3045 127),Z7121,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z247,Z4548,Z247,Z247⟩,⟨(R u26 Z1239 26),Z5841,(R u26 Z1239 26),(R u26 Z1239 26)⟩,⟨(R u122 Z2168 122),(R (R Z6750 u82 82) u88 88),(R u122 Z2168 122),(R u122 Z2168 122)⟩,⟨Z3264,(R Z7228 u82 82),Z3264,Z3264⟩⟩,⟨⟨(R u65 Z450 65),Z4853,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1429,(R Z6094 u118 118),Z1429,Z1429⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6890,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3519,(R Z7374 u116 116),Z3519,Z3519⟩⟩,⟨⟨(R u15 Z732 15),(R Z5040 u76 76),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6284 u116 116),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2806,Z7002,Z2806,Z2806⟩,⟨Z3767,(R (R (R Z7564 u88 88) u116 116) u118 118),Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4224,(R Z7716 u118 118),(R u65 Z65 65)⟩,⟨Z1023,Z5506,Z1023,Z1023⟩,⟨Z2028,(R Z6594 u118 118),Z2028,Z2028⟩,⟨(R (R Z3122 u108 108) u116 116),(R Z7143 u118 118),(R (R Z3122 u108 108) u116 116),(R (R Z3122 u108 108) u116 116)⟩⟩,⟨⟨(R u79 Z331 79),Z4688,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u26 Z1294 26),Z5956,(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨(R Z2238 u108 108),(R Z6794 u88 88),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3299 127),(R Z7250 u82 82),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4897,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1480,Z6140,Z1480,Z1480⟩,⟨(R u113 Z2529 113),(R Z6910 u82 82),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3578,(R Z7489 u88 88),Z3578,Z3578⟩⟩,⟨⟨(R u79 Z755 79),Z5220,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u100 Z1798 100),(R Z6372 u88 88),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨Z2866,(R (R Z7039 u82 82) u88 88),Z2866,Z2866⟩,⟨Z3854,(R Z7594 u116 116),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4358,(R Z7757 u118 118),(R u65 Z128 65)⟩,⟨(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118),Z5661,(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118)⟩,⟨(R u100 Z2075 100),(R Z6664 u116 116),(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨Z3197,(R Z7176 u82 82),Z3197,Z3197⟩⟩,⟨⟨Z375,(R Z4745 u76 76),Z375,Z375⟩,⟨Z1371,Z6000,Z1371,Z1371⟩,⟨Z2303,(R Z6815 u116 116),Z2303,Z2303⟩,⟨Z3357,(R (R Z7276 u82 82) u118 118),Z3357,Z3357⟩⟩,⟨⟨(R u79 (R u78 Z647 78) 79),(R Z4954 u76 76),(R u79 (R u78 Z647 78) 79),(R u79 (R u78 Z647 78) 79)⟩,⟨(R u86 (R u78 Z1534 78) 86),(R Z6190 u82 82),(R u86 (R u78 Z1534 78) 86),(R u86 (R u78 Z1534 78) 86)⟩,⟨(R u49 Z2551 49),(R Z6953 u88 88),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3644,(R (R Z7510 u88 88) u118 118),Z3644,Z3644⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5267,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1911,Z6418,Z1911,Z1911⟩,⟨(R (R (R Z2911 u88 88) u116 116) u118 118),Z7072,(R (R (R Z2911 u88 88) u116 116) u118 118),(R (R (R Z2911 u88 88) u116 116) u118 118)⟩,⟨Z3886,(R Z7620 u116 116),Z3886,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4044,Z7660,(R u65 Z19 65)⟩,⟨Z969,Z5443,Z969,Z969⟩,⟨(R u38 Z1937 38),(R Z6482 u116 116),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u122 Z3008 122),Z7107,(R u122 Z3008 122),(R u122 Z3008 122)⟩⟩,⟨⟨(R u1 Z211 1),Z4508,(R Z7828 u118 118),(R u1 Z211 1)⟩,⟨Z1191,Z5750,Z1191,Z1191⟩,⟨Z2135,Z6735,Z2135,Z2135⟩,⟨(R u127 Z3252 127),(R (R (R Z7213 u82 82) u88 88) u118 118),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4810,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u26 Z1405 26),Z6060,(R u26 Z1405 26),(R u26 Z1405 26)⟩,⟨(R u38 Z2356 38),(R Z6853 u116 116),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨Z3488,(R Z7341 u118 118),Z3488,Z3488⟩⟩,⟨⟨(R u78 Z715 78),(R Z5005 u76 76),(R u78 Z715 78),(R u78 Z715 78)⟩,⟨Z1644,Z6244,Z1644,Z1644⟩,⟨Z2700,Z6985,Z2700,Z2700⟩,⟨Z3735,(R Z7542 u88 88),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4104 u76 76),Z7693,(R u1 Z36 1)⟩,⟨Z985,Z5487,Z985,Z985⟩,⟨(R Z2002 u47 47),(R Z6558 u116 116),(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u127 Z3056 127),(R Z7126 u118 118),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u86 Z276 86),Z4630,(R u86 Z276 86),(R u86 Z276 86)⟩,⟨Z1274,Z5851,Z1274,Z1274⟩,⟨(R u122 Z2179 122),(R Z6754 u82 82),(R u122 Z2179 122),(R u122 Z2179 122)⟩,⟨(R u63 Z3268 63),(R (R Z7235 u82 82) u116 116),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u26 Z473 26),Z4876,(R u26 Z473 26),(R u26 Z473 26)⟩,⟨(R (R Z1443 u76 76) u90 90),Z6110,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u49 Z2509 49),Z6894,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3536,(R Z7380 u116 116),Z3536,Z3536⟩⟩,⟨⟨(R u79 Z743 79),(R Z5045 u76 76),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1712,Z6314,Z1712,Z1712⟩,⟨(R u127 Z2834 127),Z7010,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3793,(R Z7575 u116 116),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z4244,(R (R Z7730 u116 116) u118 118),(R Z87 u82 82)⟩,⟨(R u86 Z1051 86),Z5601,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R u38 Z2033 38),Z6616,(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u63 Z3140 63),(R Z7149 u116 116),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z341 79),Z4704,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u26 Z1302 26),(R Z5964 u82 82),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨(R u44 Z2246 44),(R Z6799 u88 88),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3319,(R (R Z7255 u82 82) u118 118),Z3319,Z3319⟩⟩,⟨⟨(R Z562 u76 76),(R Z4922 u76 76),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1493,(R Z6158 u116 116),Z1493,Z1493⟩,⟨(R u113 Z2533 113),(R (R Z6915 u82 82) u118 118),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3614,(R Z7494 u88 88),Z3614,Z3614⟩⟩,⟨⟨(R u15 Z764 15),Z5244,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u100 Z1845 100),(R Z6388 u88 88),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2875,(R Z7043 u82 82),Z2875,Z2875⟩,⟨Z3868,Z7601,Z3868,Z3868⟩⟩⟩,⟨⟨⟨Z141,Z4366,(R Z7773 u116 116),Z141⟩,⟨Z1142,Z5700,Z1142,Z1142⟩,⟨Z2095,(R Z6696 u118 118),Z2095,Z2095⟩,⟨Z3201,(R Z7181 u82 82),Z3201,Z3201⟩⟩,⟨⟨Z379,(R Z4750 u76 76),Z379,Z379⟩,⟨Z1388,Z6016,Z1388,Z1388⟩,⟨(R Z2318 u47 47),Z6820,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3392,(R (R Z7288 u82 82) u118 118),Z3392,Z3392⟩⟩,⟨⟨(R u79 Z658 79),(R Z4960 u76 76),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u86 Z1541 86),(R Z6200 u82 82),(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u49 Z2598 49),Z6959,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3671,(R Z7516 u88 88),Z3671,Z3671⟩⟩,⟨⟨Z917,Z5295,Z917,Z917⟩,⟨(R Z1919 u102 102),Z6434,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u49 Z2932 49),(R Z7085 u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3990,Z7633,Z3990,Z3990⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4056 u76 76),Z7669,(R u65 Z23 65)⟩,⟨Z973,Z5452,Z973,Z973⟩,⟨(R u38 Z1941 38),Z6496,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u122 (R Z3015 u90 90) 122),Z7111,(R u122 (R Z3015 u90 90) 122),(R u122 (R Z3015 u90 90) 122)⟩⟩,⟨⟨(R u65 Z226 65),Z4528,(R (R Z7840 u116 116) u118 118),(R u65 Z226 65)⟩,⟨Z1201,Z5820,Z1201,Z1201⟩,⟨(R u44 Z2140 44),Z6739,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u127 Z3256 127),(R Z7218 u82 82),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z429,Z4831,Z429,Z429⟩,⟨(R u26 Z1409 26),Z6068,(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨(R u38 Z2365 38),(R Z6878 u116 116),(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨Z3496,(R Z7351 u118 118),Z3496,Z3496⟩⟩,⟨⟨(R u78 Z719 78),(R Z5010 u76 76),(R u78 Z719 78),(R u78 Z719 78)⟩,⟨(R Z1654 u88 88),Z6254,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2739 113),Z6992,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3758,(R Z7548 u88 88),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4120 u76 76),Z7698,(R u1 Z40 1)⟩,⟨Z989,Z5492,Z989,Z989⟩,⟨Z2009,Z6572,Z2009,Z2009⟩,⟨(R u127 Z3063 127),Z7131,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u86 (R u78 Z290 78) 86),Z4646,(R u86 (R u78 Z290 78) 86),(R u86 (R u78 Z290 78) 86)⟩,⟨(R Z1283 u90 90),Z5860,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R Z2184 u108 108),(R (R Z6762 u82 82) u118 118),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u63 (R u48 Z3272 48) 63),(R Z7240 u82 82),(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩,⟨⟨(R u78 Z503 78),Z4883,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1447,Z6122,Z1447,Z1447⟩,⟨(R u49 Z2515 49),(R Z6899 u118 118),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3546,(R Z7401 u88 88),Z3546,Z3546⟩⟩,⟨⟨(R u79 Z747 79),(R Z5054 u76 76),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1763 u102 102),(R Z6350 u88 88),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u127 Z2846 127),Z7016,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3800,Z7582,Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4318,Z7742,(R u1 Z101 1)⟩,⟨(R u86 Z1058 86),Z5607,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2040,(R Z6624 u118 118),Z2040,Z2040⟩,⟨(R u127 Z3154 127),(R Z7156 u118 118),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z349,Z4732,Z349,Z349⟩,⟨Z1355,Z5980,Z1355,Z1355⟩,⟨(R u48 (R u44 Z2254 44) 48),(R (R Z6804 u88 88) u118 118),(R u48 (R u44 Z2254 44) 48),(R u48 (R u44 Z2254 44) 48)⟩,⟨Z3327,(R Z7265 u82 82),Z3327,Z3327⟩⟩,⟨⟨(R u44 Z581 44),(R Z4929 u76 76),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨Z1499,(R Z6170 u82 82),Z1499,Z1499⟩,⟨(R u113 Z2537 113),(R Z6929 u116 116),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3619,(R Z7501 u88 88),Z3619,Z3619⟩⟩,⟨⟨(R u48 (R u15 Z768 15) 48),Z5255,(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨(R (R (R u100 Z1865 100) u108 108) u116 116),Z6402,(R (R (R u100 Z1865 100) u108 108) u116 116),(R (R (R u100 Z1865 100) u108 108) u116 116)⟩,⟨Z2883,(R Z7047 u82 82),Z2883,Z2883⟩,⟨Z3876,Z7606,Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),Z4438,(R (R Z7794 u116 116) u118 118),(R Z167 u36 36)⟩,⟨Z1167,Z5730,Z1167,Z1167⟩,⟨Z2110,(R Z6714 u82 82),Z2110,Z2110⟩,⟨(R u122 Z3216 122),(R Z7195 u82 82),(R u122 Z3216 122),(R u122 Z3216 122)⟩⟩,⟨⟨Z390,Z4776,Z390,Z390⟩,⟨Z1393,(R Z6024 u118 118),Z1393,Z1393⟩,⟨Z2330,Z6825,Z2330,Z2330⟩,⟨Z3403,(R Z7308 u88 88),Z3403,Z3403⟩⟩,⟨⟨(R u78 Z703 78),(R Z4980 u76 76),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6208 u82 82),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2634 113),(R Z6969 u118 118),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3682,(R Z7524 u88 88),Z3682,Z3682⟩⟩,⟨⟨Z948,Z5300,Z948,Z948⟩,⟨(R u38 Z1925 38),(R Z6442 u118 118),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u122 (R u113 Z2947 113) 122),(R Z7089 u88 88),(R u122 (R u113 Z2947 113) 122),(R u122 (R u113 Z2947 113) 122)⟩,⟨Z4002,(R Z7641 u118 118),Z4002,Z4002⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4072 u76 76),(R Z7676 u118 118),(R u65 Z27 65)⟩,⟨Z977,Z5458,Z977,Z977⟩,⟨(R u38 Z1945 38),Z6520,(R u38 Z1945 38),(R u38 Z1945 38)⟩,⟨(R u63 Z3024 63),(R Z7116 u118 118),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z237 65),Z4536,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1205 u22 22),Z5836,(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R u44 Z2149 44),Z6744,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u127 Z3260 127),(R Z7223 u82 82),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u65 Z441 65),Z4842,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1413,Z6080,Z1413,Z1413⟩,⟨(R u78 Z2393 78),Z6885,(R u78 Z2393 78),(R u78 Z2393 78)⟩,⟨Z3505,Z7358,Z3505,Z3505⟩⟩,⟨⟨(R u78 Z723 78),(R Z5034 u76 76),(R u78 Z723 78),(R u78 Z723 78)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6268,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2750 u118 118),Z6997,(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3762,(R (R Z7554 u88 88) u116 116),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4209,(R Z7709 u116 116),(R u1 Z44 1)⟩,⟨(R (R (R Z1018 u82 82) u88 88) u116 116),Z5498,(R (R (R Z1018 u82 82) u88 88) u116 116),(R (R (R Z1018 u82 82) u88 88) u116 116)⟩,⟨Z2016,Z6586,Z2016,Z2016⟩,⟨(R u44 Z3091 44),Z7137,(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R u15 Z315 15),Z4668,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u26 Z1289 26),Z5867,(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2229,Z6768,Z2229,Z2229⟩,⟨(R u127 Z3292 127),(R (R Z7245 u82 82) u116 116),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z524 15),Z4892,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1469,Z6132,Z1469,Z1469⟩,⟨(R u113 Z2525 113),(R Z6905 u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3566,Z7445,Z3566,Z3566⟩⟩,⟨⟨(R u79 Z751 79),Z5211,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1788 u36 36),(R Z6364 u88 88),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u127 Z2852 127),(R Z7025 u118 118),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3829,Z7589,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4338,Z7750,(R u65 Z117 65)⟩,⟨(R u86 Z1110 86),Z5650,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R u48 Z2050 48),(R Z6648 u118 118),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u127 Z3165 127),(R Z7167 u116 116),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z365,(R Z4739 u76 76),Z365,Z365⟩,⟨Z1364,Z5992,Z1364,Z1364⟩,⟨(R u44 (R Z2266 u36 36) 44),Z6810,(R u44 (R Z2266 u36 36) 44),(R u44 (R Z2266 u36 36) 44)⟩,⟨Z3351,(R (R Z7270 u82 82) u118 118),Z3351,Z3351⟩⟩,⟨⟨(R u15 Z630 15),(R Z4934 u76 76),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u26 Z1507 26),(R (R Z6180 u82 82) u88 88),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u49 Z2544 49),(R Z6949 u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3637,(R Z7505 u88 88),Z3637,Z3637⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5262,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R (R (R u100 Z1870 100) u108 108) u116 116),Z6410,(R (R (R u100 Z1870 100) u108 108) u116 116),(R (R (R u100 Z1870 100) u108 108) u116 116)⟩,⟨(R (R (R Z2907 u88 88) u116 116) u118 118),Z7058,(R (R (R Z2907 u88 88) u116 116) u118 118),(R (R (R Z2907 u88 88) u116 116) u118 118)⟩,⟨Z3881,Z7614,Z3881,Z3881⟩⟩⟩,⟨⟨⟨Z179,Z4460,(R Z7801 u118 118),Z179⟩,⟨(R Z1177 u88 88),Z5737,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2116,Z6720,Z2116,Z2116⟩,⟨(R u63 Z3234 63),(R (R Z7204 u82 82) u88 88),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R Z400 u88 88),Z4782,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u26 Z1397 26),(R Z6036 u82 82),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨Z2343,Z6830,Z2343,Z2343⟩,⟨Z3420,(R Z7313 u88 88),Z3420,Z3420⟩⟩,⟨⟨(R u78 Z707 78),(R Z4989 u76 76),(R u78 Z707 78),(R u78 Z707 78)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6220 u82 82),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2654,Z6975,Z2654,Z2654⟩,⟨Z3688,(R (R Z7529 u88 88) u118 118),Z3688,Z3688⟩⟩,⟨⟨Z952,Z5306,Z952,Z952⟩,⟨(R u38 Z1929 38),Z6456,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u113 Z2956 113),Z7097,(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z4022,Z7646,Z4022,Z4022⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30814 ok30814)
