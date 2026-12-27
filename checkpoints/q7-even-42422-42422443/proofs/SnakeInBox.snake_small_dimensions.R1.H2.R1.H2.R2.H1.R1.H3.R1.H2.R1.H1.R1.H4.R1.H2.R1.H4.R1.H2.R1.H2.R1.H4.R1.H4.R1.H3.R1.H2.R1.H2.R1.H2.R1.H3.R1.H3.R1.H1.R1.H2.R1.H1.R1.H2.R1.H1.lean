import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s37702 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3473729) (lf 7305577260705321746440) (lf 90117)) (node (lf 15033704604) (lf 1080966176089964602) (lf 1044928579018031146) (lf 15033704604)) (node (lf 120410953392339) (lf 981879287236476956) (lf 120410953392339) (lf 120410953392339)) (node (lf 16175194319) (lf 9298167936022699835476) (lf 16175194319) (lf 16175194319))) (node (node (lf 11275411588) (lf 3244397) (lf 8707854069482969071624) (lf 11275411588)) (node (lf 1433647) (lf 1135039060579942512) (lf 972888582535069752) (lf 1433647)) (node (lf 50033349713947) (lf 100066833399862) (lf 50033349713947) (lf 50033349713947)) (node (lf 1135041812513980628) (lf 1044940126306500620) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 10134659219) (lf 117658683621392) (lf 1062930883167944724) (lf 10134659219)) (node (lf 101717107859607) (lf 1080963973643681808) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101305049) (lf 981897980007891022) (lf 15101305049) (lf 15101305049)) (node (lf 16980549869) (lf 909832139229970470) (lf 16980549869) (lf 16980549869))) (node (node (lf 14698127515) (lf 131952670539811) (lf 108856349163556) (lf 14698127515)) (node (lf 5302181895) (lf 11543707672) (lf 5302181895) (lf 5302181895)) (node (lf 66528037642343) (lf 100063611715638) (lf 66528037642343) (lf 66528037642343)) (node (lf 3178773) (lf 1044943978019749958) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1204363) (lf 3424585) (lf 1044909887320260616) (lf 1204363)) (node (lf 10846928735012479320070) (lf 10939727936) (lf 118759201587248) (lf 10846928735012479320070)) (node (lf 5704933397) (lf 963856087936139292) (lf 5704933397) (lf 5704933397)) (node (lf 13577312605488510992432) (lf 14497079391) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 13624369291) (lf 3342709) (lf 891789696731217932) (lf 13624369291)) (node (lf 1071961176664260774) (lf 138546786795536) (lf 8117477228414757322822) (lf 1071961176664260774)) (node (lf 9224371956382669815962) (lf 981897979739455566) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 66528440393785) (lf 891794096455729172) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 83418980732527781374738436) (lf 107214597963800) (lf 7305739396888977145876) (lf 83418980732527781374738436)) (node (lf 12416630952) (lf 113257751363600) (lf 12416630952) (lf 12416630952)) (node (lf 1925349) (lf 1008926174841929818) (lf 1925349) (lf 1925349)) (node (lf 2105591) (lf 860288695306485802) (lf 2105591) (lf 2105591))) (node (node (lf 121506572230805) (lf 123158389948512) (lf 891813885987192868) (lf 121506572230805)) (node (lf 1663051) (lf 1080963973643681816) (lf 1663051) (lf 1663051)) (node (lf 7315742763) (lf 1080966172667019322) (lf 7315742763) (lf 7315742763)) (node (lf 3522845) (lf 122610043732050) (lf 3522845) (lf 3522845)))) (node (node (node (lf 303109) (lf 3227987) (lf 1044909887320358920) (lf 303109)) (node (lf 8486322024707295297670) (lf 1135020368882270286) (lf 118760812396592) (lf 8486322024707295297670)) (node (lf 1098999269854716114) (lf 9298113862040845713436) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 7986896947) (lf 909801897895477256) (lf 7986896947) (lf 7986896947))) (node (node (lf 11611119757) (lf 3539325) (lf 1098955282677366796) (lf 11611119757)) (node (lf 11289920813158002606098) (lf 116559507521552) (lf 972892981789605962) (lf 11289920813158002606098)) (node (lf 139103322218715) (lf 1135030262674980960) (lf 139103322218715) (lf 139103322218715)) (node (lf 8255135803) (lf 1099000914557960212) (lf 8255135803) (lf 8255135803))) (node (node (lf 3691175955) (lf 94568940011548) (lf 972888580119150612) (lf 3691175955)) (node (lf 1532077) (lf 138546787581968) (lf 1532077) (lf 1532077)) (node (lf 7852597349) (lf 927837185984954414) (lf 7852597349) (lf 7852597349)) (node (lf 8658067553) (lf 120959097602096) (lf 8658067553) (lf 8658067553))) (node (node (lf 221207) (lf 1008913530592428078) (lf 118760812396580) (lf 221207)) (node (lf 1663117) (lf 1080977167783411736) (lf 1663117) (lf 1663117)) (node (lf 68727060930661) (lf 116556286296128) (lf 68727060930661) (lf 68727060930661)) (node (lf 3309863) (lf 134154915053631) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11208351879) (lf 3293533) (lf 8117459179931387346952) (lf 11208351879)) (node (lf 10994736874783047434250) (lf 1135024766928781398) (lf 1099005860212703280) (lf 10994736874783047434250)) (node (lf 118211661586583) (lf 123156846411872) (lf 118211661586583) (lf 118211661586583)) (node (lf 68727329415253) (lf 76972189581324) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 26939175854093) (lf 89620666875920) (lf 1098997065730392076) (lf 26939175854093)) (node (lf 2007225) (lf 11543707664) (lf 9003002015344788996178) (lf 2007225)) (node (lf 16980353181) (lf 954863188104085558) (lf 16980353181) (lf 16980353181)) (node (lf 68727329366109) (lf 14496292900) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10330428900450345598996) (lf 981891931620196380) (lf 9003074038853966594068) (lf 10330428900450345598996)) (node (lf 1564859) (lf 11274813464) (lf 1564859) (lf 1564859)) (node (lf 7047274535) (lf 8855401021365870575662) (lf 7047274535) (lf 7047274535)) (node (lf 3293443) (lf 945860937456959544) (lf 3293443) (lf 3293443))) (node (node (lf 1564823) (lf 981891933365026870) (lf 1098999263142838308) (lf 1564823)) (node (lf 13893197967) (lf 1135030259721961496) (lf 13893197967) (lf 13893197967)) (node (lf 16175177901) (lf 8855392031758801862734) (lf 16175177901) (lf 16175177901)) (node (lf 3309875) (lf 1099008064269221996) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 155655) (lf 3178821) (lf 8559955857719852957704) (lf 155655)) (node (lf 352291) (lf 1135014320964337722) (lf 7453313361573549899818) (lf 352291)) (node (lf 133604958691475) (lf 1135001674567352348) (lf 133604958691475) (lf 133604958691475)) (node (lf 16040911055) (lf 1080981566367072342) (lf 16040911055) (lf 16040911055))) (node (node (lf 2885787659) (lf 3285391) (lf 9003074032256896827400) (lf 2885787659)) (node (lf 61026184060967) (lf 11542921232) (lf 9002956965054864048184) (lf 61026184060967)) (node (lf 121510733439179) (lf 1080966176425508922) (lf 121510733439179) (lf 121510733439179)) (node (lf 8121147479) (lf 1098955282677751820) (lf 8121147479) (lf 8121147479))) (node (node (lf 12013723795) (lf 123158389325840) (lf 6789167512429386874900) (lf 12013723795)) (node (lf 7010591510958326464662) (lf 954865381221548048) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101304993) (lf 1135020367338766414) (lf 15101304993) (lf 15101304993)) (node (lf 1056891) (lf 118758396649510) (lf 1056891) (lf 1056891))) (node (node (lf 14698111115) (lf 100067102187574) (lf 120952453464100) (lf 14698111115)) (node (lf 127008023109831) (lf 95661806960664) (lf 127008023109831) (lf 127008023109831)) (node (lf 132506789404841) (lf 8855392018564662329398) (lf 132506789404841) (lf 132506789404841)) (node (lf 3326229) (lf 1098987173548294214) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1597587) (lf 3244363) (lf 9002758780282980319240) (lf 1597587)) (node (lf 100617059377319) (lf 954876381639639118) (lf 118759604289584) (lf 100617059377319)) (node (lf 64327672045589) (lf 85769960554524) (lf 64327672045589) (lf 64327672045589)) (node (lf 132507192107241) (lf 860268901815189512) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 15944059559947) (lf 3449251) (lf 1062926485121433612) (lf 15944059559947)) (node (lf 35737416622097) (lf 85766202163216) (lf 8117513257211776352326) (lf 35737416622097)) (node (lf 53332555816989) (lf 1008922876038611028) (lf 53332555816989) (lf 53332555816989)) (node (lf 13872528070710259515496) (lf 945837291984273428) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 117108525670547) (lf 13086752792) (lf 8117396136133673811988) (lf 117108525670547)) (node (lf 67623924949019) (lf 116556286296080) (lf 67623924949019) (lf 67623924949019)) (node (lf 1925351) (lf 1135030262943416416) (lf 1925351) (lf 1925351)) (node (lf 2056439) (lf 990896932791222314) (lf 2056439) (lf 2056439))) (node (node (lf 10805813397) (lf 11544060024) (lf 990893079265738788) (lf 10805813397)) (node (lf 1486246156383641610) (lf 102262634922008) (lf 1486246156383641610) (lf 1486246156383641610)) (node (lf 16040960235) (lf 8855392020763685584954) (lf 16040960235) (lf 16040960235)) (node (lf 3473695) (lf 1044950569250971730) (lf 3473695) (lf 3473695)))) (node (node (node (lf 81373256810629) (lf 3359063) (lf 9002812823478508863496) (lf 81373256810629)) (node (lf 128105521160329) (lf 1008922877850550356) (lf 990907372917112880) (lf 128105521160329)) (node (lf 1098999269854716052) (lf 981870488727535644) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 16846332147) (lf 118756383383560) (lf 16846332147) (lf 16846332147))) (node (node (lf 5301739535) (lf 3441023) (lf 972878683977482252) (lf 5301739535)) (node (lf 16308953267) (lf 131952670539792) (lf 1062968272872112202) (lf 16308953267)) (node (lf 121510733455517) (lf 819750801236213806) (lf 121510733455517) (lf 121510733455517)) (node (lf 16980598971) (lf 4228251684) (lf 16980598971) (lf 16980598971))) (node (node (lf 12282159251) (lf 878301993364799516) (lf 8560235087493820203028) (lf 12282159251)) (node (lf 16980074669) (lf 819740897712504856) (lf 16980074669) (lf 16980074669)) (node (lf 893029) (lf 1008901980485582894) (lf 893029) (lf 893029)) (node (lf 8658034753) (lf 129755190755376) (lf 8658034753) (lf 8658034753))) (node (node (lf 778255) (lf 107214061633582) (lf 1098989367538040868) (lf 778255)) (node (lf 1941725) (lf 981901273039798296) (lf 1941725) (lf 1941725)) (node (lf 1639378441600868458) (lf 117655797940288) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3326251) (lf 1044956072647655516) (lf 3326251) (lf 3326251)))) (node (node (node (lf 13356032135) (lf 3408225) (lf 8560199052099731406856) (lf 13356032135)) (node (lf 129204361732267) (lf 1080983770423492698) (lf 9002902918560800620594) (lf 129204361732267)) (node (lf 9076798002144061571222) (lf 837765199477293102) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 13724936103172250681444) (lf 860285394758287372) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 10035172900632860393480) (lf 13087637520) (lf 9003074034455920082956) (lf 10035172900632860393480)) (node (lf 1499191) (lf 95661806960656) (lf 1044956074325377116) (lf 1499191)) (node (lf 778327) (lf 100067101835318) (lf 778327) (lf 778327)) (node (lf 14020102025499227553884) (lf 122610311200804) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 1269787) (lf 107212853674012) (lf 118758396182564) (lf 1269787)) (node (lf 11806208975238511067168) (lf 131952670539800) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 6912794663) (lf 1008901982096457774) (lf 6912794663) (lf 6912794663)) (node (lf 3293449) (lf 990893079467360312) (lf 3293449) (lf 3293449))) (node (node (lf 8191210140627507527822) (lf 1080971125167358006) (lf 118758396264486) (lf 8191210140627507527822)) (node (lf 1843407) (lf 783718704608559132) (lf 1843407) (lf 1843407)) (node (lf 16980484269) (lf 8265123242996786741326) (lf 16980484269) (lf 16980484269)) (node (lf 3506487) (lf 6272523563778688778248) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1138821) (lf 3342661) (lf 74770012209160) (lf 1138821)) (node (lf 1466531) (lf 117658683621440) (lf 8117459198623085019178) (lf 1466531)) (node (lf 8043744303020015894674) (lf 8855220867485170778140) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1974385) (lf 1135026961187274842) (lf 1974385) (lf 1974385))) (node (node (lf 2885902347) (lf 3457393) (lf 7305577262904345001996) (lf 2885902347)) (node (lf 91277957943850287122169870) (lf 4295163920) (lf 1098997068683182136) (lf 91277957943850287122169870)) (node (lf 138003407855819) (lf 117659019165760) (lf 138003407855819) (lf 138003407855819)) (node (lf 7986667575) (lf 747678908379611156) (lf 7986667575) (lf 7986667575))) (node (node (lf 14161436819) (lf 138549404860432) (lf 945837291111579668) (lf 14161436819)) (node (lf 9076653868811560468630) (lf 117653516058640) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 843877) (lf 1080980470345105492) (lf 843877) (lf 843877)) (node (lf 1007735) (lf 1044926379995160614) (lf 1007735) (lf 1007735))) (node (node (lf 15944730714125) (lf 13087637568) (lf 828760191729549348) (lf 15944730714125)) (node (lf 1035941177349128326) (lf 1080959575597105176) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1080992019110461608) (lf 8855446061760190873654) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3473689) (lf 118760812568650) (lf 3473689) (lf 3473689)))) (node (node (node (lf 1409359877) (lf 3359055) (lf 9002776794681489833992) (lf 1409359877)) (node (lf 127005875314855) (lf 981897979403911246) (lf 1098979471933243440) (lf 127005875314855)) (node (lf 119311307530389) (lf 8043708243428550230044) (lf 119311307530389) (lf 119311307530389)) (node (lf 17248952557) (lf 74773166325768) (lf 17248952557) (lf 17248952557))) (node (node (lf 1206980094170578948) (lf 3187075) (lf 9002758782482003574796) (lf 1206980094170578948)) (node (lf 1369155863667154990) (lf 1080949679992307728) (lf 1062968272603676742) (lf 1369155863667154990)) (node (lf 68725987057749) (lf 1008923975550238806) (lf 68725987057749) (lf 68725987057749)) (node (lf 13872528070710259417144) (lf 122610043224084) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 14295474325) (lf 117660831105048) (lf 7453376399873705295892) (lf 14295474325)) (node (lf 12550824107) (lf 117655797940240) (lf 12550824107) (lf 12550824107)) (node (lf 1990891) (lf 819750793988456494) (lf 1990891) (lf 1990891)) (node (lf 2023663) (lf 1098983323848310826) (lf 2023663) (lf 2023663))) (node (node (lf 10537312397) (lf 837765199141748782) (lf 909835981346619428) (lf 10537312397)) (node (lf 15772278987) (lf 123151745286168) (lf 15772278987) (lf 15772278987)) (node (lf 16040943819) (lf 954876376337989696) (lf 16040943819) (lf 16040943819)) (node (lf 3195173) (lf 1098993765584724050) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4764803079) (lf 3490135) (lf 972878683709046792) (lf 4764803079)) (node (lf 1044936279962468488) (lf 1135023667417153620) (lf 120960775323696) (lf 1044936279962468488)) (node (lf 12618104422856248573974) (lf 9298167905236374257692) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16577880243) (lf 1044909887320743944) (lf 16577880243) (lf 16577880243))) (node (node (lf 5301723143) (lf 13086515224) (lf 8560181039900245147660) (lf 5301723143)) (node (lf 8929061901273685835922) (lf 100067101294608) (lf 9003056054142271029322) (lf 8929061901273685835922)) (node (lf 139103322218709) (lf 963865989312331822) (lf 139103322218709) (lf 139103322218709)) (node (lf 16846250171) (lf 101161445556260) (lf 16846250171) (lf 16846250171))) (node (node (lf 14429905047) (lf 107212853215260) (lf 1044953870738718740) (lf 14429905047)) (node (lf 2072733) (lf 1008892084880637976) (lf 2072733) (lf 2072733)) (node (lf 827429) (lf 7822347324439237607470) (lf 827429) (lf 827429)) (node (lf 17249050865) (lf 118760075051058) (lf 17249050865) (lf 17249050865))) (node (node (lf 1319055) (lf 100059853537315) (lf 1062964968028782628) (lf 1319055)) (node (lf 129757137682572) (lf 1135023662652096536) (lf 129757137682572) (lf 129757137682572)) (node (lf 16175177963) (lf 1080987063388209216) (lf 16175177963) (lf 16175177963)) (node (lf 3522863) (lf 1098999263142838335) (lf 3522863) (lf 3522863)))) (node (node (node (lf 13745036271621) (lf 3514795) (lf 8560235080896750436360) (lf 13745036271621)) (node (lf 8633913991695816810658) (lf 1080987066810892384) (lf 9003001997752602951730) (lf 8633913991695816810658)) (node (lf 123159866687700) (lf 1008901985317683246) (lf 123159866687700) (lf 123159866687700)) (node (lf 13724936103172250566740) (lf 909832137485139980) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 1204243) (lf 107214597963792) (lf 801722100888141844) (lf 1204243)) (node (lf 65424767508519) (lf 981880382318559248) (lf 1099005866923688040) (lf 65424767508519)) (node (lf 1827031) (lf 116559775957056) (lf 1827031) (lf 1827031)) (node (lf 16980599021) (lf 129749620613156) (lf 16980599021) (lf 16980599021))) (node (node (lf 6107144219) (lf 95668786282531) (lf 1098969576328445988) (lf 6107144219)) (node (lf 1630403) (lf 100067101294616) (lf 1630403) (lf 1630403)) (node (lf 15638257831) (lf 1135002771931463726) (lf 15638257831) (lf 15638257831)) (node (lf 3293453) (lf 1098983324787834936) (lf 3293453) (lf 3293453))) (node (node (lf 6509830173) (lf 107214866481210) (lf 8117459196424061763622) (lf 6509830173)) (node (lf 16107962574) (lf 981877088213221404) (lf 16107962574) (lf 16107962574)) (node (lf 7584211023) (lf 8265105231896812109908) (lf 7584211023) (lf 7584211023)) (node (lf 3391803) (lf 972854494452875272) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1138823) (lf 3260743) (lf 909801896485879816) (lf 1138823)) (node (lf 1315106069256880132) (lf 123156241842240) (lf 1098997067743658026) (lf 1315106069256880132)) (node (lf 1744981) (lf 8855256896282189807644) (lf 1744981) (lf 1744981)) (node (lf 70926084186161) (lf 1135039055815180400) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 11476770955) (lf 3178869) (lf 8559955859918876213260) (lf 11476770955)) (node (lf 131403384971431) (lf 119852807421968) (lf 8707908139066776682552) (lf 131403384971431)) (node (lf 9224371956933029675210) (lf 11275272256) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16577781943) (lf 81370236190740) (lf 16577781943) (lf 16577781943))) (node (node (lf 46731190509587) (lf 11544059928) (lf 1062930883168043028) (lf 46731190509587)) (node (lf 66524279136281) (lf 8053587984) (lf 66524279136281) (lf 66524279136281)) (node (lf 942183) (lf 1008923975818674262) (lf 942183) (lf 942183)) (node (lf 974943) (lf 1098983323579875366) (lf 974943) (lf 974943))) (node (node (lf 10478164982626875818004) (lf 117659288232022) (lf 990889780730806308) (lf 10478164982626875818004)) (node (lf 581641) (lf 100059853537304) (lf 581641) (lf 581641)) (node (lf 1925227) (lf 1135007169977974838) (lf 1925227) (lf 1925227)) (node (lf 3391773) (lf 1062960569982378058) (lf 3391773) (lf 3391773)))) (node (node (node (lf 2483134469) (lf 3490127) (lf 909801896485978120) (lf 2483134469)) (node (lf 6715398561535624495238) (lf 1080977171206242382) (lf 1044943972181000240) (lf 6715398561535624495238)) (node (lf 134705007239381) (lf 8043735265026314502172) (lf 134705007239381) (lf 134705007239381)) (node (lf 8255348851) (lf 860288693024784392) (lf 8255348851) (lf 8255348851))) (node (node (lf 11610988683) (lf 3416479) (lf 891789696731316236) (lf 11610988683)) (node (lf 32439284424723) (lf 95668786282512) (lf 9003002008747719229510) (lf 32439284424723)) (node (lf 12839492374438441861204) (lf 1080983768611553370) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 8389615723) (lf 1044916484390510612) (lf 8389615723) (lf 8389615723))) (node (node (lf 1677910035) (lf 131954482479128) (lf 8560181044298291658772) (lf 1677910035)) (node (lf 16845856923) (lf 123153356161040) (lf 16845856923) (lf 16845856923)) (node (lf 1990819) (lf 819750797746552878) (lf 1990819) (lf 1990819)) (node (lf 9445859000902036996286) (lf 111063492804656) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 8117288054694580748428) (lf 954870335063883822) (lf 1044943972181000228) (lf 8117288054694580748428)) (node (lf 120410416439435) (lf 954876376337989656) (lf 120410416439435) (lf 120410416439435)) (node (lf 15772246187) (lf 963886874261880896) (lf 15772246187) (lf 15772246187)) (node (lf 3326245) (lf 122610312216668) (lf 3326245) (lf 3326245)))) (node (node (node (lf 9597689991) (lf 3539291) (lf 9002839845076273135624) (lf 9597689991)) (node (lf 32438747488267) (lf 1008923977362178134) (lf 1044956066809086000) (lf 32438747488267)) (node (lf 135804250415303) (lf 100067102228534) (lf 135804250415303) (lf 135804250415303)) (node (lf 9224480056519836713138) (lf 1098953083654496264) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 11745222791) (lf 116561319460899) (lf 9002956940865608237068) (lf 11745222791)) (node (lf 1466517) (lf 117659287601168) (lf 1062968273408983122) (lf 1466517)) (node (lf 139103322218653) (lf 95669055324206) (lf 139103322218653) (lf 139103322218653)) (node (lf 68727732084845) (lf 111057050353700) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 18143619751945) (lf 954870333855924252) (lf 8707854076080038838292) (lf 18143619751945)) (node (lf 532543) (lf 11544100888) (lf 532543) (lf 532543)) (node (lf 134156258181349) (lf 8265096203806836424750) (lf 134156258181349) (lf 134156258181349)) (node (lf 3162371) (lf 1044932977064927282) (lf 3162371) (lf 3162371))) (node (node (lf 1269903) (lf 927848737836482614) (lf 129756868476964) (lf 1269903)) (node (lf 12322920488879339945998) (lf 1008926169741606936) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 139104396091621) (lf 1135039055815114816) (lf 139104396091621) (lf 139104396091621)) (node (lf 3326257) (lf 1062977062656868447) (lf 3326257) (lf 3326257)))) (node (node (node (lf 92368171745412) (lf 3342691) (lf 1044953869933412360) (lf 92368171745412)) (node (lf 11611234445) (lf 1135030262339436640) (lf 8117459206319666413624) (lf 11611234445)) (node (lf 15034163414) (lf 837769597523804214) (lf 15034163414) (lf 15034163414)) (node (lf 139104664461525) (lf 118760074739724) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 3422740499) (lf 13086752784) (lf 945837291111481364) (lf 3422740499)) (node (lf 93694038668630720082395158) (lf 1135002771930857488) (lf 9003074078436385194076) (lf 93694038668630720082395158)) (node (lf 1585320401457348640) (lf 131952938975296) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 17249050869) (lf 105014500917286) (lf 17249050869) (lf 17249050869))) (node (node (lf 6107389979) (lf 11275624512) (lf 1044928579017981988) (lf 6107389979)) (node (lf 178127595274244) (lf 116559775957016) (lf 178127595274244) (lf 178127595274244)) (node (lf 16577781927) (lf 927841584031465526) (lf 16577781927) (lf 16577781927)) (node (lf 3440913) (lf 945864779774967878) (lf 3440913) (lf 3440913))) (node (node (lf 4362346513) (lf 954870335869190202) (lf 9003074048749571244070) (lf 4362346513)) (node (lf 12470404365078758055954) (lf 1134999475544096796) (lf 12470404365078758055954) (lf 12470404365078758055954)) (node (lf 7449927727) (lf 981901275053113428) (lf 7449927727) (lf 7449927727)) (node (lf 3350935) (lf 666607514057605128) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 155653) (lf 3506497) (lf 7748299118475156291592) (lf 155653)) (node (lf 1335331) (lf 1080971125435793466) (lf 1098971775351783466) (lf 1335331)) (node (lf 133605092925651) (lf 1008900885000749084) (lf 133605092925651) (lf 133605092925651)) (node (lf 16175194287) (lf 1080980466855444564) (lf 16175194287) (lf 16175194287))) (node (node (lf 1138699) (lf 3260781) (lf 9003001974662858768392) (lf 1138699)) (node (lf 26941189349415) (lf 138551552344184) (lf 972892980581646392) (lf 26941189349415)) (node (lf 67626072694811) (lf 1135007172930797622) (lf 67626072694811) (lf 67626072694811)) (node (lf 2023543) (lf 1044912086343999500) (lf 2023543) (lf 2023543))) (node (node (lf 10403094675) (lf 117660831105040) (lf 1098959680723779604) (lf 10403094675)) (node (lf 135802102669479) (lf 100063611633680) (lf 135802102669479) (lf 135802102669479)) (node (lf 141302345474265) (lf 1008919577772163150) (lf 141302345474265) (lf 141302345474265)) (node (lf 16980549853) (lf 945860936248999974) (lf 16980549853) (lf 16980549853))) (node (node (lf 12550627475) (lf 11275272227) (lf 111055640854564) (lf 12550627475)) (node (lf 5839052807) (lf 138550008840216) (lf 5839052807) (lf 5839052807)) (node (lf 8121032807) (lf 1135007169977516086) (lf 8121032807) (lf 8121032807)) (node (lf 3227925) (lf 1044943972181205062) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1335435) (lf 3457353) (lf 1062924286098178056) (lf 1335435)) (node (lf 10847144912193109418018) (lf 13087211584) (lf 1098976173398310960) (lf 10847144912193109418018)) (node (lf 64327135158293) (lf 981870486714056732) (lf 64327135158293) (lf 64327135158293)) (node (lf 13577380161132323242032) (lf 127556167467103) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 13624500363) (lf 3252619) (lf 909804095509135372) (lf 13624500363)) (node (lf 1071961176664260750) (lf 92369445945360) (lf 8560199086184591867974) (lf 1071961176664260750)) (node (lf 1810525) (lf 1008919577503727694) (lf 1810525) (lf 1810525)) (node (lf 66528440295481) (lf 909832138022010900) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 10182981044251920580612) (lf 107214866432024) (lf 7453313349478921994260) (lf 10182981044251920580612)) (node (lf 1531963) (lf 981901273039798288) (lf 1531963) (lf 1531963)) (node (lf 1990885) (lf 1135026964408533082) (lf 1990885) (lf 1990885)) (node (lf 2105583) (lf 891817740988891178) (lf 2105583) (lf 2105583))) (node (node (lf 10537361549) (lf 131952938975267) (lf 909828284765110308) (lf 10537361549)) (node (lf 58829979639883) (lf 100063611633688) (lf 58829979639883) (lf 58829979639883)) (node (lf 7449960523) (lf 102262634971194) (lf 7449960523) (lf 7449960523)) (node (lf 3359007) (lf 990907379560972370) (lf 3359007) (lf 3359007)))) (node (node (node (lf 9463472261) (lf 3277139) (lf 1062924286098276360) (lf 9463472261)) (node (lf 101716168335497) (lf 963886879429279828) (lf 1044946171204288560) (lf 101716168335497)) (node (lf 990910679573217428) (lf 8265105201110486532124) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 8255332403) (lf 945860934235734024) (lf 8255332403) (lf 8255332403))) (node (node (lf 774704907278172292) (lf 3359103) (lf 9002812825677532119052) (lf 774704907278172292)) (node (lf 11289920815357025861650) (lf 117659019165712) (lf 8117513259410799607882) (lf 11289920815357025861650)) (node (lf 123709890977949) (lf 131952670605424) (lf 123709890977949) (lf 123709890977949)) (node (lf 16980599027) (lf 105014500835364) (lf 16980599027) (lf 16980599027))) (node (node (lf 3691175943) (lf 783715955829489692) (lf 9002920916466635718676) (lf 3691175943)) (node (lf 1532061) (lf 92369445945368) (lf 1532061) (lf 1532061)) (node (lf 860261) (lf 954858784151830574) (lf 860261) (lf 860261)) (node (lf 8658067521) (lf 120952655151152) (lf 8658067521) (lf 8658067521))) (node (node (lf 221199) (lf 1080959579020197934) (lf 990902974870536228) (lf 221199)) (node (lf 15906611403) (lf 113257751363608) (lf 15906611403) (lf 15906611403)) (node (lf 13429788193594314408036) (lf 1135023662652096576) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3162411) (lf 134154915668084) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13355835527) (lf 3342685) (lf 8707754990291166740488) (lf 13355835527)) (node (lf 10994736881380117200906) (lf 1008926174237950042) (lf 1099008059235991600) (lf 10994736881380117200906)) (node (lf 135804116164759) (lf 131952939434096) (lf 135804116164759) (lf 135804116164759)) (node (lf 68727597867109) (lf 860278797688422412) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 26939175854089) (lf 107212852920336) (lf 8560280119092047478796) (lf 26939175854089)) (node (lf 16443187349) (lf 138550008840208) (lf 8707908153360427843666) (lf 16443187349)) (node (lf 9298167940976811344028) (lf 963870387358842934) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 114852675792889672658419804) (lf 14967046180) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 10330428896601853558792) (lf 1008895937198424092) (lf 91262686642212) (lf 10330428896601853558792)) (node (lf 1564855) (lf 113260972589080) (lf 1564855) (lf 1564855)) (node (lf 7449927719) (lf 963865985822670894) (lf 7449927719) (lf 7449927719)) (node (lf 3318163) (lf 118760075100216) (lf 3318163) (lf 3318163))) (node (node (lf 1826967) (lf 1008906383028650038) (lf 1062977062656868388) (lf 1826967)) (node (lf 16040714439) (lf 131949449314328) (lf 16040714439) (lf 16040714439)) (node (lf 16980484325) (lf 954876378753957966) (lf 16980484325) (lf 16980484325)) (node (lf 3326259) (lf 1099008059235991647) (lf 3326259) (lf 3326259))))) (node (node (node (node (lf 155659) (lf 3227973) (lf 8707529810309797806088) (lf 155659)) (node (lf 417827) (lf 113260637044800) (lf 972878685990748202) (lf 417827)) (node (lf 133605361377491) (lf 783712101364776988) (lf 133605361377491) (lf 133605361377491)) (node (lf 16040911023) (lf 8855446081551400173658) (lf 16040911023) (lf 16040911023))) (node (node (lf 5033271307) (lf 3375473) (lf 666609713080860684) (lf 5033271307)) (node (lf 25841409253391) (lf 95660598820880) (lf 990910677626093624) (lf 25841409253391)) (node (lf 138003542139091) (lf 102265856655418) (lf 138003542139091) (lf 138003542139091)) (node (lf 8121147447) (lf 105013292859412) (lf 8121147447) (lf 8121147447))) (node (node (lf 14161207443) (lf 131952334995472) (lf 9002776801278559600660) (lf 14161207443)) (node (lf 9076653869361651925158) (lf 1080966172666970128) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 17248821465) (lf 963886880033259604) (lf 17248821465) (lf 17248821465)) (node (lf 1056887) (lf 990896932522786854) (lf 1056887) (lf 1056887))) (node (node (lf 14698373275) (lf 102266125443130) (lf 127550328537124) (lf 14698373275)) (node (lf 118211393151111) (lf 927837185984806936) (lf 118211393151111) (lf 118211393151111)) (node (lf 132506789388457) (lf 954863184614424630) (lf 132506789388457) (lf 132506789388457)) (node (lf 3375385) (lf 1098987168514957382) (lf 3375385) (lf 3375385)))) (node (node (node (lf 7158066364012550996100) (lf 3260747) (lf 7305676339897124077576) (lf 7158066364012550996100)) (node (lf 96218610196615) (lf 954876383787122766) (lf 990893079265738800) (lf 96218610196615)) (node (lf 7852433429) (lf 1134992876326354972) (lf 7852433429) (lf 7852433429)) (node (lf 16175194349) (lf 666607518017028104) (lf 16175194349) (lf 16175194349))) (node (node (lf 15944059559941) (lf 3473785) (lf 972868788372684812) (lf 15944059559941)) (node (lf 62126769446959) (lf 954848888546885648) (lf 8560235114981610897478) (lf 62126769446959)) (node (lf 68725718605909) (lf 1080980470076670036) (lf 68725718605909) (lf 68725718605909)) (node (lf 113643749955258445950943288) (lf 1004418175557320724) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 14295408787) (lf 113262784528408) (lf 8560117993903508357140) (lf 14295408787)) (node (lf 11584834533905444192282) (lf 1135023662652096528) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1990887) (lf 131952939040880) (lf 1990887) (lf 1990887)) (node (lf 2056431) (lf 990885382885965866) (lf 2056431) (lf 2056431))) (node (node (lf 121506840682645) (lf 13087637624) (lf 1044936275599491108) (lf 121506840682645)) (node (lf 1486246157188947978) (lf 113254932676632) (lf 1486246157188947978) (lf 1486246157188947978)) (node (lf 16846266603) (lf 9298113878533520130106) (lf 16846266603) (lf 16846266603)) (node (lf 3490079) (lf 1062964973599031378) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1105927) (lf 3408215) (lf 7305739390291907379208) (lf 1105927)) (node (lf 101166412513416) (lf 1080980469741125716) (lf 1044950569250865200) (lf 101166412513416)) (node (lf 1761367) (lf 9298140883638609985564) (lf 1761367) (lf 1761367)) (node (lf 16443662547) (lf 990896930509520904) (lf 16443662547) (lf 16443662547))) (node (node (lf 3154239499) (lf 3473791) (lf 8560117989505461846028) (lf 3154239499)) (node (lf 16308986035) (lf 11275272208) (lf 1098997069891141706) (lf 16308986035)) (node (lf 16980353243) (lf 95669054865454) (lf 16980353243) (lf 16980353243)) (node (lf 16846315739) (lf 12818186276) (lf 16846315739) (lf 16846315739))) (node (node (lf 14429642899) (lf 837759151358033948) (lf 8707809040083765051412) (lf 14429642899)) (node (lf 16980074653) (lf 85766202163224) (lf 16980074653) (lf 16980074653)) (node (lf 7315693605) (lf 1080959575597252654) (lf 7315693605) (lf 7315693605)) (node (lf 8657969249) (lf 134153237332016) (lf 8657969249) (lf 8657969249))) (node (node (lf 86441664369572614215221262) (lf 1135002774548742190) (lf 118761349333028) (lf 86441664369572614215221262)) (node (lf 1810573) (lf 1008922871206674456) (lf 1810573) (lf 1810573)) (node (lf 1639378441399517284) (lf 1008926169741606976) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3359023) (lf 1044956066809110620) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1122313) (lf 3440993) (lf 9002920909869565952008) (lf 1122313)) (node (lf 129205167038635) (lf 119859854639194) (lf 9002920932959310135346) (lf 129205167038635)) (node (lf 9076798002144061472918) (lf 95668786429998) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 13724936103172250681428) (lf 860288693293219852) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 10035244966473436872716) (lf 95668450738192) (lf 747678904554389524) (lf 10035244966473436872716)) (node (lf 31339772796967) (lf 927837185984806928) (lf 1062970472834891868) (lf 31339772796967)) (node (lf 778319) (lf 1135007173199233078) (lf 778319) (lf 778319)) (node (lf 139105067245805) (lf 127556167467044) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1946378259) (lf 1134996726765027356) (lf 990883183660941348) (lf 1946378259)) (node (lf 11806492703664705568800) (lf 11275272216) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16040927463) (lf 9298167915131978907694) (lf 16040927463) (lf 16040927463)) (node (lf 3178765) (lf 1044940129259290680) (lf 3178765) (lf 3178765))) (node (node (lf 2214830105) (lf 107214598504502) (lf 9002812839971183280166) (lf 2214830105)) (node (lf 1974479) (lf 819747501627588636) (lf 1974479) (lf 1974479)) (node (lf 9298240007368016167084) (lf 9298140911126400680014) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3522871) (lf 630578717843881992) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1204357) (lf 3162439) (lf 801715503818375176) (lf 1204357)) (node (lf 160531180961796) (lf 117660831105088) (lf 8560181056392919564330) (lf 160531180961796)) (node (lf 8929188018558074372242) (lf 783712105122873372) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 62129856946225) (lf 1080987063925211232) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 5033517067) (lf 3482023) (lf 7748299120674179547148) (lf 5033517067)) (node (lf 91277957943850287122137102) (lf 113254932348944) (lf 8560280143281303289912) (lf 91277957943850287122137102)) (node (lf 120410684874907) (lf 119858042454080) (lf 120410684874907) (lf 120410684874907)) (node (lf 16577880279) (lf 860280997248581652) (lf 16577880279) (lf 16577880279))) (node (node (lf 7748434236364146507923) (lf 138551552344080) (lf 118757188304916) (lf 7748434236364146507923)) (node (lf 1515577) (lf 119852807749648) (lf 1515577) (lf 1515577)) (node (lf 876645) (lf 116559776251988) (lf 876645) (lf 876645)) (node (lf 1007727) (lf 1062954526560845862) (lf 1007727) (lf 1007727))) (node (node (lf 51129237020685) (lf 113261241720910) (lf 891810587452260388) (lf 51129237020685)) (node (lf 1035945575395639430) (lf 95665565057048) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 128108541542568) (lf 1008906380142968886) (lf 128108541542568) (lf 128108541542568)) (node (lf 3490073) (lf 990902975072010314) (lf 3490073) (lf 3490073)))) (node (node (node (lf 2483101701) (lf 3408207) (lf 801715503818473480) (lf 2483101701)) (node (lf 100617059360903) (lf 981897981551394894) (lf 909835981346619440) (lf 100617059360903)) (node (lf 134705007206611) (lf 8265069172313467502620) (lf 134705007206611) (lf 134705007206611)) (node (lf 17248952553) (lf 860278797419986952) (lf 17248952553) (lf 17248952553))) (node (node (lf 1206980094371930116) (lf 3219847) (lf 6789167508031340363788) (lf 1206980094371930116)) (node (lf 1369155862660497424) (lf 85769960259600) (lf 1098997069622706246) (lf 1369155862660497424)) (node (lf 53332555767837) (lf 1080981569588297814) (lf 53332555767837) (lf 53332555767837)) (node (lf 13872528070710125199416) (lf 990896931314827284) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 14295408773) (lf 119859854393368) (lf 7748524305053594992660) (lf 14295408773)) (node (lf 12550824091) (lf 1008926169741606928) (lf 12550824091) (lf 12550824091)) (node (lf 1925315) (lf 7822239238048180518958) (lf 1925315) (lf 1925315)) (node (lf 2023615) (lf 105015306240048) (lf 2023615) (lf 2023615))) (node (node (lf 121506572181645) (lf 95668450885678) (lf 945864778902454308) (lf 121506572181645)) (node (lf 13893197963) (lf 131948912050200) (lf 13893197963) (lf 13893197963)) (node (lf 16040943787) (lf 1008919572671742016) (lf 16040943787) (lf 16040943787)) (node (lf 3227941) (lf 1099000918718709842) (lf 3227941) (lf 3227941)))) (node (node (node (lf 2617368583) (lf 3359067) (lf 8117396129536604045320) (lf 2617368583)) (node (lf 1044936279962468488) (lf 981902377450422358) (lf 127557845188656) (lf 1044936279962468488)) (node (lf 119311441748167) (lf 1080949680529866780) (lf 119311441748167) (lf 119311441748167)) (node (lf 16846315731) (lf 1062954524547579912) (lf 16846315731) (lf 16846315731))) (node (node (lf 5301985295) (lf 107212852977692) (lf 8707754992490189996044) (lf 5301985295)) (node (lf 1515699) (lf 11543248912) (lf 9003074068540780544074) (lf 1515699)) (node (lf 123709890928797) (lf 981880387821846574) (lf 123709890928797) (lf 123709890928797)) (node (lf 16846119099) (lf 108864469516324) (lf 16846119099) (lf 16846119099))) (node (node (lf 963870385950048390) (lf 927831143905607708) (lf 1062968269248233492) (lf 963870385950048390)) (node (lf 16979959965) (lf 1080949679992307736) (lf 16979959965) (lf 16979959965)) (node (lf 15906709733) (lf 8265069182209072152622) (lf 15906709733) (lf 15906709733)) (node (lf 17249050849) (lf 990896933328093234) (lf 17249050849) (lf 17249050849))) (node (node (lf 1564833) (lf 100066497396790) (lf 1098993765584617508) (lf 1564833)) (node (lf 1695823) (lf 1080981565829988376) (lf 1695823) (lf 1695823)) (node (lf 16980484331) (lf 123153356161088) (lf 16980484331) (lf 16980484331)) (node (lf 3178801) (lf 1098999268176199772) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1140924421) (lf 3539297) (lf 8707809033486695284744) (lf 1140924421)) (node (lf 8633859947400709554314) (lf 1080987068958376032) (lf 9003056040948131495986) (lf 8633859947400709554314)) (node (lf 123159866687700) (lf 1080959579355742254) (lf 123159866687700) (lf 123159866687700)) (node (lf 139104664576213) (lf 909804096918732812) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1812111379) (lf 102265520603152) (lf 828743699055018004) (lf 1812111379)) (node (lf 30239992635415) (lf 1008901980485435408) (lf 1099008065946943596) (lf 30239992635415)) (node (lf 1827023) (lf 117659287601216) (lf 1827023) (lf 1827023)) (node (lf 16980599005) (lf 134153237332004) (lf 16980599005) (lf 16980599005))) (node (node (lf 3959644179) (lf 95668787241006) (lf 93461709930532) (lf 3959644179)) (node (lf 1663171) (lf 102266124582936) (lf 1663171) (lf 1663171)) (node (lf 16040911047) (lf 837769590544482358) (lf 16040911047) (lf 16040911047)) (node (lf 3326221) (lf 909835989198389318) (lf 3326221) (lf 3326221))) (node (node (lf 2214797329) (lf 927843788759089210) (lf 8707755006783841157158) (lf 2214797329)) (node (lf 1728595) (lf 1008898685977493532) (lf 1728595) (lf 1728595)) (node (lf 7584210991) (lf 8855401042256591503444) (lf 7584210991) (lf 7584210991)) (node (lf 3440955) (lf 8559919828922833928200) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1204359) (lf 3293511) (lf 945830694041714696) (lf 1204359)) (node (lf 1315106069256880132) (lf 123158389325888) (lf 8560280135584721895466) (lf 1315106069256880132)) (node (lf 6241820755) (lf 819740902141902876) (lf 6241820755) (lf 6241820755)) (node (lf 70926084153393) (lf 105012756471820) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 13624254603) (lf 3228021) (lf 9002677717688710758412) (lf 13624254603)) (node (lf 131403384971407) (lf 123151744958480) (lf 9003056044246666379320) (lf 131403384971407)) (node (lf 8191345281055680184474) (lf 138549740404800) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16577650871) (lf 860285395295158292) (lf 16577650871) (lf 16577650871))) (node (node (lf 15944596496389) (lf 13087637528) (lf 1098959680723877908) (lf 15944596496389)) (node (lf 66524816023577) (lf 138546787123216) (lf 66524816023577) (lf 66524816023577)) (node (lf 942187) (lf 1080981569856733270) (lf 942187) (lf 942187)) (node (lf 909407) (lf 1098969576328912934) (lf 909407) (lf 909407))) (node (node (lf 10478164982626875817996) (lf 119858311487578) (lf 1044932977064558628) (lf 10478164982626875817996)) (node (lf 7047012361) (lf 927841584031383576) (lf 7047012361) (lf 7047012361)) (node (lf 7449976939) (lf 954865381221597242) (lf 7449976939) (lf 7449976939)) (node (lf 3440925) (lf 1098989372571549770) (lf 3440925) (lf 3440925)))) (node (node (node (lf 106501) (lf 3539279) (lf 945830694041813000) (lf 106501)) (node (lf 8486322024707362447522) (lf 1080977173353726030) (lf 1062958370958917680) (lf 8486322024707362447522)) (node (lf 121510599237781) (lf 8265096193911231774748) (lf 121510599237781) (lf 121510599237781)) (node (lf 7852679251) (lf 891817738707189768) (lf 7852679251) (lf 7852679251))) (node (node (lf 95118293049477) (lf 3441021) (lf 945832893065068556) (lf 95118293049477)) (node (lf 63225878470707) (lf 100066832859152) (lf 8707908146763358076998) (lf 63225878470707)) (node (lf 12839366271999406669852) (lf 1135026964140097626) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 8389615707) (lf 1062954525352886292) (lf 8389615707) (lf 8389615707))) (node (node (lf 1677910023) (lf 13087211544) (lf 8707754996888236507156) (lf 1677910023)) (node (lf 102816351084699) (lf 1135030259721961488) (lf 102816351084699) (lf 102816351084699)) (node (lf 8929278100447367282850) (lf 837765192497971246) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 2105473) (lf 111057050353712) (lf 2105473) (lf 2105473))) (node (node (lf 270359) (lf 963865988708352046) (lf 1062958370958917668) (lf 270359)) (node (lf 8634058124478159274122) (lf 963883575726948376) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 9224444023324234301610) (lf 981901273039798336) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3162407) (lf 127557845188703) (lf 3162407) (lf 3162407)))) (node (node (node (lf 10134560903) (lf 3178845) (lf 7453376393276635529224) (lf 10134560903)) (node (lf 58827831894059) (lf 1080981569252753494) (lf 1062970465587003440) (lf 58827831894059)) (node (lf 119311441649815) (lf 11544100928) (lf 119311441649815) (lf 119311441649815)) (node (lf 2007157) (lf 860268902083624972) (lf 2007157) (lf 2007157))) (node (node (lf 13892706439) (lf 13087211555) (lf 990910674673303564) (lf 13892706439)) (node (lf 2007219) (lf 119858310889488) (lf 1098997070428012626) (lf 2007219)) (node (lf 16980353237) (lf 1135002775152721966) (lf 16980353237) (lf 16980353237)) (node (lf 68727732084829) (lf 115461539381284) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 31337759285257) (lf 963859940924637212) (lf 9003001981259928535060) (lf 31337759285257)) (node (lf 516155) (lf 95668786282520) (lf 516155) (lf 516155)) (node (lf 1892455) (lf 8855392014166615818286) (lf 1892455) (lf 1892455)) (node (lf 3187075) (lf 1062954527366152242) (lf 3187075) (lf 3187075))) (node (node (lf 1564827) (lf 954863187500105782) (lf 134154915053604) (lf 1564827)) (node (lf 12322920488879339913230) (lf 1135026961187029016) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16175177957) (lf 138546787582016) (lf 16175177957) (lf 16175177957)) (node (lf 3162419) (lf 1099005860212703295) (lf 3162419) (lf 3162419)))) (node (node (node (lf 9195012228) (lf 3211625) (lf 1062968268442927112) (lf 9195012228)) (node (lf 15906218155) (lf 1135030264486920288) (lf 8560181064089500958776) (lf 15906218155)) (node (lf 15034163412) (lf 100066832941110) (lf 15034163412) (lf 15034163412)) (node (lf 16980549861) (lf 118756651819020) (lf 16980549861) (lf 16980549861))) (node (node (lf 5570224147) (lf 113260637044752) (lf 118757188206612) (lf 5570224147)) (node (lf 93696104730989123407855638) (lf 100059853537296) (lf 9003074085033454960744) (lf 93696104730989123407855638)) (node (lf 12987084341976450695200) (lf 11543707712) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 17249050861) (lf 860285396503117862) (lf 17249050861) (lf 17249050861))) (node (node (lf 10537361555) (lf 113260973285454) (lf 1098971775351734308) (lf 10537361555)) (node (lf 1630279) (lf 117659287601176) (lf 1630279) (lf 1630279)) (node (lf 15503777959) (lf 954863182198341686) (lf 15503777959) (lf 15503777959)) (node (lf 3457297) (lf 118760544133190) (lf 3457297) (lf 3457297))) (node (node (lf 6509830161) (lf 981886984287633466) (lf 891806189405732906) (lf 6509830161)) (node (lf 12470512451469814947858) (lf 819749700650844188) (lf 12470512451469814947858) (lf 12470512451469814947858)) (node (lf 7449731119) (lf 9298140914424935563348) (lf 7449731119) (lf 7449731119)) (node (lf 3375425) (lf 6124985639985762959368) (lf 3375425) (lf 3375425)))))) (node (node (node (node (node (lf 286725) (lf 3522881) (lf 972858892499451912) (lf 286725)) (node (lf 303139) (lf 107214866939962) (lf 9002812842170206535722) (lf 303139)) (node (lf 118211795902611) (lf 1080958479038808092) (lf 118211795902611) (lf 118211795902611)) (node (lf 16040943823) (lf 9298239993616737894484) (lf 16040943823) (lf 16040943823))) (node (node (lf 1006739467) (lf 3309933) (lf 8707908112678497615880) (lf 1006739467)) (node (lf 26941189349391) (lf 85763786211344) (lf 8117513249515194957880) (lf 26941189349391)) (node (lf 104576584825608357357961242) (lf 102265856196666) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8121147507) (lf 1062926485121916940) (lf 8121147507) (lf 8121147507))) (node (node (lf 12013707411) (lf 119859854393360) (lf 6789149498030877360148) (lf 12013707411)) (node (lf 100617327796375) (lf 1135007169977434128) (lf 100617327796375) (lf 100617327796375)) (node (lf 123709890961569) (lf 1080977171810222158) (lf 123709890961569) (lf 123709890961569)) (node (lf 16980484317) (lf 945847187588923430) (lf 16980484317) (lf 16980484317))) (node (node (lf 14698111123) (lf 138549740724348) (lf 115454224236580) (lf 14698111123)) (node (lf 56630687883271) (lf 819750793317302296) (lf 56630687883271) (lf 56630687883271)) (node (lf 8121098345) (lf 8265069186607118663734) (lf 8121098345) (lf 8121098345)) (node (lf 3277077) (lf 1062958376529264710) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1597579) (lf 3162443) (lf 1098953083654012936) (lf 1597579)) (node (lf 10847144907794593103878) (lf 138549404860480) (lf 891813885987192880) (lf 10847144907794593103878)) (node (lf 7852499029) (lf 1008892084880932892) (lf 7852499029) (lf 7852499029)) (node (lf 13577380161132323209264) (lf 860264503768612872) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 7453250302387237781643) (lf 3375481) (lf 118756651335692) (lf 7453250302387237781643)) (node (lf 1071961176664227982) (lf 94568469200912) (lf 9002920943954426413126) (lf 1071961176664227982)) (node (lf 53332555817045) (lf 1080977171541786702) (lf 53332555817045) (lf 53332555817045)) (node (lf 70926621122617) (lf 909808494965243924) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 10182981046450943836164) (lf 4295254040) (lf 7748461254658811691028) (lf 10182981046450943836164)) (node (lf 32439015923739) (lf 1008922871206674448) (lf 32439015923739) (lf 32439015923739)) (node (lf 1876163) (lf 1080987067414872160) (lf 1876163) (lf 1876163)) (node (lf 2105567) (lf 945860936517435434) (lf 2105567) (lf 2105567))) (node (node (lf 14832345243) (lf 131952939393136) (lf 945857082320945188) (lf 14832345243)) (node (lf 1486246157188972619) (lf 1135007169977434136) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 8255266891) (lf 1135009369000771642) (lf 8255266891) (lf 8255266891)) (node (lf 3408159) (lf 990907373118521426) (lf 3408159) (lf 3408159)))) (node (node (node (lf 10000343173) (lf 3293523) (lf 1098953083654111240) (lf 10000343173)) (node (lf 128105521160359) (lf 963886881576763476) (lf 1098989367538040880) (lf 128105521160359)) (node (lf 1098997070630109332) (lf 8855401011470265925660) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 7718199347) (lf 945830694914506760) (lf 7718199347) (lf 7718199347))) (node (node (lf 1171471) (lf 3383707) (lf 7305739392490930634764) (lf 1171471)) (node (lf 12550856883) (lf 119858042454032) (lf 9002956974950468698186) (lf 12550856883)) (node (lf 14832853205) (lf 1135039058768003184) (lf 14832853205) (lf 14832853205)) (node (lf 16980599019) (lf 91265840758820) (lf 16980599019) (lf 16980599019))) (node (node (lf 5838659591) (lf 878297595318222876) (lf 972892978165727252) (lf 5838659591)) (node (lf 2072763) (lf 94568469200920) (lf 2072763) (lf 2072763)) (node (lf 7047258149) (lf 963865983540789294) (lf 7047258149) (lf 7047258149)) (node (lf 8658034801) (lf 127550328660016) (lf 8658034801) (lf 8658034801))) (node (node (lf 778267) (lf 1080971124630487086) (lf 1044946171204288548) (lf 778267)) (node (lf 14832722061) (lf 1135020364117164056) (lf 14832722061) (lf 14832722061)) (node (lf 13429788193594314408036) (lf 1008923970718318656) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3195179) (lf 134154915053663) (lf 3195179) (lf 3195179)))) (node (node (node (lf 11208417415) (lf 3318163) (lf 9002902895471056437256) (lf 11208417415)) (node (lf 102816082665643) (lf 1008926176385433690) (lf 972878686527619122) (lf 102816082665643)) (node (lf 9076798002144061571270) (lf 11544100984) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 68727597867093) (lf 860280996711710732) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 26939175837705) (lf 11275624464) (lf 9003001976861882023948) (lf 26939175837705)) (node (lf 2007189) (lf 819750793317302288) (lf 9003056058540317540434) (lf 2007189)) (node (lf 794719) (lf 1008906383632629814) (lf 794719) (lf 794719)) (node (lf 14020102025499227619436) (lf 120959097602084) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 10330428900450345598984) (lf 1008913529384468508) (lf 828753594659684388) (lf 10330428900450345598984)) (node (lf 1564847) (lf 116559507521560) (lf 1564847) (lf 1564847)) (node (lf 7986798663) (lf 8265123225404600696878) (lf 7986798663) (lf 7986798663)) (node (lf 3326211) (lf 122610043519032) (lf 3326211) (lf 3326211))) (node (node (lf 1564815) (lf 1008913531129298998) (lf 1099005860212703268) (lf 1564815)) (node (lf 13893165199) (lf 1135039055815114776) (lf 13893165199) (lf 13893165199)) (node (lf 139104127590573) (lf 9298113889528636407886) (lf 139104127590573) (lf 139104127590573)) (node (lf 3359031) (lf 5460866824533992112136) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 9518673074317735018500) (lf 3260741) (lf 9002677715489687502856) (lf 9518673074317735018500)) (node (lf 1368227) (lf 113262784528448) (lf 8560118005998136262698) (lf 1368227)) (node (lf 120410953375891) (lf 7822203199355556839452) (lf 120410953375891) (lf 120410953375891)) (node (lf 16040714415) (lf 1008926171352268890) (lf 16040714415) (lf 16040714415))) (node (node (lf 2885804043) (lf 3408241) (lf 666609713886167052) (lf 2885804043)) (node (lf 61026049810471) (lf 100059182202896) (lf 1044953873154637880) (lf 61026049810471)) (node (lf 121510733439131) (lf 113260972589120) (lf 121510733439131) (lf 121510733439131)) (node (lf 7986798679) (lf 81370236092436) (lf 7986798679) (lf 7986798679))) (node (node (lf 12013756563) (lf 131954482479120) (lf 828743699055116308) (lf 12013756563)) (node (lf 9076653869361651925142) (lf 113254932676624) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101272225) (lf 981901278542774356) (lf 15101272225) (lf 15101272225)) (node (lf 1056879) (lf 990883183862710310) (lf 1056879) (lf 1056879))) (node (node (lf 8043618171440365453450) (lf 11543248931) (lf 129749620228132) (lf 8043618171440365453450)) (node (lf 1035945575865442498) (lf 954858784151683096) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 131957033582820) (lf 9298113876334496874550) (lf 131957033582820) (lf 131957033582820)) (node (lf 3408153) (lf 945866978798223434) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1089541) (lf 3293515) (lf 8560054936911655288840) (lf 1089541)) (node (lf 127005338443943) (lf 963883580894396494) (lf 1044936275599491120) (lf 127005338443943)) (node (lf 121510599237843) (lf 7822347314543632957468) (lf 121510599237843) (lf 121510599237843)) (node (lf 16175194345) (lf 74771018842120) (lf 16175194345) (lf 16175194345))) (node (node (lf 1206973497100812292) (lf 3506553) (lf 8117315066942334484492) (lf 1206973497100812292)) (node (lf 62125695688721) (lf 981870486713761808) (lf 990910678565617734) (lf 62125695688721)) (node (lf 51133398294557) (lf 116559507816532) (lf 51133398294557) (lf 51133398294557)) (node (lf 13872528070710259515448) (lf 118760074805268) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 10537312389) (lf 116561319460888) (lf 8707691946493453205524) (lf 10537312389)) (node (lf 11585104751532957909018) (lf 1008923970718318608) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1892547) (lf 1135039059036438640) (lf 1892547) (lf 1892547)) (node (lf 2056415) (lf 1044940128319766570) (lf 2056415) (lf 2056415))) (node (node (lf 10805813389) (lf 138550009159804) (lf 1062950674377408548) (lf 10805813389)) (node (lf 12175328519692063694858) (lf 116553870213144) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 15906726091) (lf 981886981401952314) (lf 15906726091) (lf 15906726091)) (node (lf 3522847) (lf 1062964968028889170) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1006706695) (lf 3424599) (lf 7453313342881852227592) (lf 1006706695)) (node (lf 127555698237606) (lf 1080980471888609364) (lf 1062964968028782640) (lf 127555698237606)) (node (lf 65426780905495) (lf 8855446047466539712540) (lf 65426780905495) (lf 65426780905495)) (node (lf 16443662515) (lf 990866691188293640) (lf 16443662515) (lf 16443662515))) (node (node (lf 5301723147) (lf 3506559) (lf 8707691942095406694412) (lf 5301723147)) (node (lf 16308920467) (lf 138549740404752) (lf 8560280153176907939914) (lf 16308920467)) (node (lf 14832853149) (lf 927837192293302318) (lf 14832853149) (lf 14832853149)) (node (lf 16846315707) (lf 105015306240036) (lf 16846315707) (lf 16846315707))) (node (node (lf 12282159239) (lf 878304192388087836) (lf 9002956945263654748180) (lf 12282159239)) (node (lf 1417373) (lf 954848888546885656) (lf 1417373) (lf 1417373)) (node (lf 958565) (lf 95665565204526) (lf 958565) (lf 958565)) (node (lf 8657969217) (lf 891810589130145842) (lf 8657969217) (lf 8657969217))) (node (node (lf 1319067) (lf 1135014320159031342) (lf 990907372917112868) (lf 1319067)) (node (lf 1941645) (lf 1080980466318344216) (lf 1941645) (lf 1941645)) (node (lf 1639378441600868452) (lf 1080983764853276736) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3457327) (lf 1062970471157170268) (lf 3457327) (lf 3457327)))) (node (node (node (lf 13745036271623) (lf 3473761) (lf 972892977360420872) (lf 13745036271623)) (node (lf 102816082649227) (lf 1135026963804553306) (lf 9002956961756329164850) (lf 102816082649227)) (node (lf 9076798001593970114710) (lf 927837192024866862) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 13724918087124272316500) (lf 891817738975625228) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 10035244966473436872712) (lf 107214061027344) (lf 765693303332306964) (lf 10035244966473436872712)) (node (lf 31339772796951) (lf 954858784151683088) (lf 1098999269853921372) (lf 31339772796951)) (node (lf 1843423) (lf 102266124632122) (lf 1843423) (lf 1843423)) (node (lf 139105067245789) (lf 127550328922148) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1946378251) (lf 1135014318951071772) (lf 1044926379994693668) (lf 1946378251)) (node (lf 11806492703664705503264) (lf 138549740404760) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 16577798375) (lf 1080959576134516782) (lf 16577798375) (lf 16577798375)) (node (lf 3244301) (lf 1044936275599810616) (lf 3244301) (lf 3244301))) (node (node (lf 2214830097) (lf 1135014320695902262) (lf 972878685722312742) (lf 2214830097)) (node (lf 16175079631) (lf 92369446240284) (lf 16175079631) (lf 16175079631)) (node (lf 1957999) (lf 1008919574282502222) (lf 1957999) (lf 1957999)) (node (lf 3211577) (lf 6789032397843495747592) (lf 3211577) (lf 3211577))))) (node (node (node (node (lf 1335429) (lf 3211591) (lf 828737101985251336) (lf 1335429)) (node (lf 160535408844834) (lf 119857706909760) (lf 8707755008982864412714) (lf 160535408844834)) (node (lf 8929206032956583854226) (lf 819740898383806492) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 70926084186217) (lf 9298240000213807661152) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 9597722763) (lf 3506545) (lf 972858892767887372) (lf 9597722763)) (node (lf 91277957943849737030778894) (lf 116553869885456) (lf 8707854095871248138296) (lf 91277957943849737030778894)) (node (lf 138003407855771) (lf 123156577386560) (lf 138003407855771) (lf 138003407855771)) (node (lf 16577880247) (lf 765693306889125908) (lf 16577880247) (lf 16577880247))) (node (node (lf 1220629) (lf 107212852920344) (lf 990873288056373268) (lf 1220629)) (node (lf 35737953558553) (lf 123151745286160) (lf 35737953558553) (lf 35737953558553)) (node (lf 942181) (lf 1135023665873649748) (lf 942181) (lf 942181)) (node (lf 1007711) (lf 1062940778773078054) (lf 1007711) (lf 1007711))) (node (node (lf 10477894764999764770828) (lf 113262785298510) (lf 909824986230177828) (lf 10477894764999764770828)) (node (lf 8486466157489704943750) (lf 1135002771930857496) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 131957033582760) (lf 1080963974181027894) (lf 131957033582760) (lf 131957033582760)) (node (lf 3522841) (lf 1044946177043005514) (lf 3522841) (lf 3522841)))) (node (node (node (lf 73733) (lf 3440975) (lf 828737101985349640) (lf 73733)) (node (lf 127005875364007) (lf 1008919577168183374) (lf 118760543928368) (lf 127005875364007)) (node (lf 121510330785941) (lf 8855364982673246896156) (lf 121510330785941) (lf 121510330785941)) (node (lf 1153054011731837160) (lf 747672311309844488) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 95118293049483) (lf 3375485) (lf 7305676342096147333132) (lf 95118293049483)) (node (lf 1369155863667154960) (lf 1134992876326060048) (lf 8560280150977884684358) (lf 1369155863667154960)) (node (lf 68725987057693) (lf 1135024765116842070) (lf 68725987057693) (lf 68725987057693)) (node (lf 2056315) (lf 990873288258060308) (lf 2056315) (lf 2056315))) (node (node (lf 954848892909928580) (lf 123156241842200) (lf 972886381095862292) (lf 954848892909928580)) (node (lf 12550758555) (lf 1135026961187029008) (lf 12550758555) (lf 12550758555)) (node (lf 1925283) (lf 8264961095818015064110) (lf 1925283) (lf 1925283)) (node (lf 1958111) (lf 105015708942384) (lf 1958111) (lf 1958111))) (node (node (lf 14832345237) (lf 107214061174830) (lf 118760543928356) (lf 14832345237)) (node (lf 15772377291) (lf 8053587992) (lf 15772377291) (lf 15772377291)) (node (lf 16846250187) (lf 1080977167783411776) (lf 16846250187) (lf 16846250187)) (node (lf 3260709) (lf 120960776134748) (lf 3260709) (lf 3260709)))) (node (node (node (lf 2617434119) (lf 3391835) (lf 8560117987306438590472) (lf 2617434119)) (node (lf 127555698237576) (lf 981902379597906006) (lf 129756868476976) (lf 127555698237576)) (node (lf 135804250415315) (lf 1134992876326813724) (lf 135804250415315) (lf 135804250415315)) (node (lf 16846315699) (lf 1062924286098661384) (lf 16846315699) (lf 16846315699))) (node (node (lf 11745222795) (lf 107214597963811) (lf 9002902897670079692812) (lf 11745222795)) (node (lf 12416606357) (lf 113261241024528) (lf 990910679370924114) (lf 12416606357)) (node (lf 16980386013) (lf 1008901985586118702) (lf 16980386013) (lf 16980386013)) (node (lf 9298289549712696230074) (lf 108858027065380) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 31337759301653) (lf 927848736091652124) (lf 1098997066267262996) (lf 31337759301653)) (node (lf 138550948757660) (lf 85769960259608) (lf 138550948757660) (lf 138550948757660)) (node (lf 16443580645) (lf 927837188803641390) (lf 16443580645) (lf 16443580645)) (node (lf 17248952545) (lf 990889780932476978) (lf 17248952545) (lf 17248952545))) (node (node (lf 1826977) (lf 107214598045750) (lf 120960775323684) (lf 1826977)) (node (lf 61028197556295) (lf 117655797940248) (lf 61028197556295) (lf 61028197556295)) (node (lf 139104127639725) (lf 1135030259721961536) (lf 139104127639725) (lf 139104127639725)) (node (lf 3211569) (lf 1098999263142862940) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1677860873) (lf 3162467) (lf 9002956938666584981512) (lf 1677860873)) (node (lf 8633913990596238000266) (lf 123156242038880) (lf 9003074055346641010738) (lf 8633913990596238000266)) (node (lf 123159866687700) (lf 95668786888750) (lf 123159866687700) (lf 123159866687700)) (node (lf 16980549875) (lf 945860934504169484) (lf 16980549875) (lf 16980549875))) (node (node (lf 3422724115) (lf 107214866432016) (lf 891794094777729044) (lf 3422724115)) (node (lf 65424633258023) (lf 1080959575597105168) (lf 8707908158857985982556) (lf 65424633258023)) (node (lf 1843297) (lf 119858310889536) (lf 1843297) (lf 1843297)) (node (lf 141304224719085) (lf 134148203995172) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 3959644171) (lf 100066833752118) (lf 909820588183601188) (lf 3959644171)) (node (lf 1728707) (lf 11543248920) (lf 1728707) (lf 1728707)) (node (lf 16040911015) (lf 7822257256844736544822) (lf 16040911015) (lf 16040911015)) (node (lf 3375377) (lf 909835982755938374) (lf 3375377) (lf 3375377))) (node (node (lf 4362346521) (lf 927848738104918074) (lf 1098997067475222566) (lf 4362346521)) (node (lf 50033618231379) (lf 1080956280015552540) (lf 50033618231379) (lf 50033618231379)) (node (lf 7449960495) (lf 963886876543598676) (lf 7449960495) (lf 7449960495)) (node (lf 3506491) (lf 8707493781512778776584) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1335431) (lf 3342663) (lf 118756382900232) (lf 1335431)) (node (lf 1368103) (lf 131952334995520) (lf 8707908131370195288106) (lf 1368103)) (node (lf 51132995624981) (lf 927827290380304412) (lf 51132995624981) (lf 51132995624981)) (node (lf 13577380161132323242088) (lf 12818571300) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 11476787339) (lf 3277173) (lf 76969035464716) (lf 11476787339)) (node (lf 131403384938639) (lf 131948911722512) (lf 9003074058645175894072) (lf 131403384938639)) (node (lf 9224371956933029675162) (lf 954876381975183438) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1112522164304265398) (lf 860288693830090772) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 46731190542357) (lf 95668450738200) (lf 7748434233061047418900) (lf 46731190542357)) (node (lf 1405189058732695576) (lf 1008919572671741968) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 13060808272824844976162) (lf 117659287879766) (lf 13060808272824844976162) (lf 13060808272824844976162)) (node (lf 115457138689183988937637950) (lf 105014769352746) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 86322065875085) (lf 119859855065178) (lf 1062947375842476068) (lf 86322065875085)) (node (lf 860169) (lf 954863182198259736) (lf 860169) (lf 860169)) (node (lf 8255283307) (lf 981886979388473402) (lf 8255283307) (lf 8255283307)) (node (lf 3473693) (lf 1098989367538212938) (lf 3473693) (lf 3473693)))) (node (node (node (lf 2483200005) (lf 3162451) (lf 118756382998536) (lf 2483200005)) (node (lf 8486285992611741450374) (lf 113262784872526) (lf 1098987168514752560) (lf 8486285992611741450374)) (node (lf 134704738771093) (lf 8855392004271011168284) (lf 134704738771093) (lf 134704738771093)) (node (lf 7852679219) (lf 891787499385962504) (lf 7852679219) (lf 7852679219))) (node (node (lf 10537246853) (lf 3473789) (lf 118756651433996) (lf 10537246853)) (node (lf 11289668611578869858322) (lf 102265856147472) (lf 9003056051943247773766) (lf 11289668611578869858322)) (node (lf 123709890978005) (lf 1080987067146436704) (lf 123709890978005) (lf 123709890978005)) (node (lf 8389615675) (lf 1062930883168428052) (lf 8389615675) (lf 8389615675))) (node (node (lf 3691192343) (lf 138551552344088) (lf 9002902902068126203924) (lf 3691192343)) (node (lf 138001260109995) (lf 131949449314320) (lf 138001260109995) (lf 138001260109995)) (node (lf 1876069) (lf 8855274920576303972398) (lf 1876069) (lf 1876069)) (node (lf 8658067577) (lf 115461539381296) (lf 8658067577) (lf 8658067577))) (node (node (lf 270351) (lf 981880387217866798) (lf 1098987168514752548) (lf 270351)) (node (lf 1810635) (lf 981897974504865816) (lf 1810635) (lf 1810635)) (node (lf 1941613) (lf 1008922871206674496) (lf 1941613) (lf 1941613)) (node (lf 3211559) (lf 129756869156972) (lf 3211559) (lf 3211559)))) (node (node (node (lf 11208302727) (lf 3244381) (lf 7748524298456525225992) (lf 11208302727)) (node (lf 10994520702000933650442) (lf 1080981571400237142) (lf 1098999263142838320) (lf 10994520702000933650442)) (node (lf 135804250415255) (lf 113261241761870) (lf 135804250415255) (lf 135804250415255)) (node (lf 68727597867123) (lf 666609717040283660) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 13892968591) (lf 2349006864) (lf 1044953870201847820) (lf 13892968591)) (node (lf 16443138197) (lf 123156845821968) (lf 8560280157574954451026) (lf 16443138197)) (node (lf 14832803997) (lf 837769597792239670) (lf 14832803997) (lf 14832803997)) (node (lf 68727732019293) (lf 115455096930340) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 84626873552489231146975240) (lf 963877533110681628) (lf 8707908119275567382548) (lf 84626873552489231146975240)) (node (lf 516151) (lf 100066832859160) (lf 516151) (lf 516151)) (node (lf 7449944167) (lf 954858786567913518) (lf 7449944167) (lf 7449944167)) (node (lf 3219847) (lf 1098983324385181746) (lf 3219847) (lf 3219847))) (node (node (lf 1826971) (lf 954870335600754742) (lf 1044956066809085988) (lf 1826971)) (node (lf 13893198023) (lf 1080987063388209176) (lf 13893198023) (lf 13893198023)) (node (lf 16980517101) (lf 8043735292514105196622) (lf 16980517101) (lf 16980517101)) (node (lf 3195187) (lf 1099005865245966440) (lf 3195187) (lf 3195187)))) (node (node (node (lf 92368171745412) (lf 3178861) (lf 1098997065461956616) (lf 92368171745412)) (node (lf 15906218125) (lf 131954482544752) (lf 8707755016679445807160) (lf 15906218125)) (node (lf 1794139) (lf 1008906383364194358) (lf 1794139) (lf 1794139)) (node (lf 16980549845) (lf 990896930777956364) (lf 16980549845) (lf 16980549845))) (node (node (lf 3422773267) (lf 113262784528400) (lf 990873288056274964) (lf 3422773267)) (node (lf 93696104730989123407757334) (lf 954863182198259728) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12987084341976450695200) (lf 138550008840256) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 17249050845) (lf 860288695038050342) (lf 17249050845) (lf 17249050845))) (node (node (lf 10537361547) (lf 117659019796566) (lf 97859890708516) (lf 10537361547)) (node (lf 5839118407) (lf 123156845821976) (lf 5839118407) (lf 5839118407)) (node (lf 9076870068535266164902) (lf 1008906378532094006) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3490065) (lf 990900782491205702) (lf 3490065) (lf 3490065))) (node (node (lf 6510092321) (lf 1008908582051905594) (lf 909820588183650346) (lf 6510092321)) (node (lf 12470512453668838203410) (lf 94568469495836) (lf 12470512453668838203410) (lf 12470512453668838203410)) (node (lf 16175194347) (lf 8855446078252865290324) (lf 16175194347) (lf 16175194347)) (node (lf 3408193) (lf 666607514862911496) (lf 3408193) (lf 3408193)))))) (node (node (node (node (node (lf 90119) (lf 3547567) (lf 8117233999950018412552) (lf 90119)) (node (lf 319523) (lf 1135009371618508858) (lf 7305739408983605051434) (lf 319523)) (node (lf 133605361361107) (lf 94568469954588) (lf 133605361361107) (lf 133605361361107)) (node (lf 16040943791) (lf 8265123247394833252438) (lf 16040943791) (lf 16040943791))) (node (node (lf 1812045835) (lf 3342701) (lf 9003056017858387312648) (lf 1812045835)) (node (lf 61026184060971) (lf 11274485776) (lf 8560235107285029503032) (lf 61026184060971)) (node (lf 104576584825608357357895706) (lf 1008908582387449914) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8121147495) (lf 1098983321835044876) (lf 8121147495) (lf 8121147495))) (node (node (lf 14161191059) (lf 123156241842192) (lf 9002758786880050085908) (lf 14161191059)) (node (lf 135801968418983) (lf 102258876825616) (lf 135801968418983) (lf 135801968418983)) (node (lf 17248821469) (lf 113261241368654) (lf 17248821469) (lf 17248821469)) (node (lf 9445872513900345131228) (lf 118760074952742) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 12550627467) (lf 95669055676462) (lf 14495907876) (lf 12550627467)) (node (lf 12027736550504854511622) (lf 837765192095219736) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 13282196226605860044900) (lf 927841586850152502) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3293461) (lf 1062958370959122502) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1335443) (lf 3195211) (lf 972868788104249352) (lf 1335443)) (node (lf 10847144912192639614982) (lf 138551552344128) (lf 945857082320945200) (lf 10847144912192639614982)) (node (lf 6241820693) (lf 1080949679992602652) (lf 6241820693) (lf 6241820693)) (node (lf 13577380161132188991536) (lf 630578720997998600) (lf 13577380161132188991536) (lf 13577380161132188991536))) (node (node (lf 1155085) (lf 3424633) (lf 1044912086343516172) (lf 1155085)) (node (lf 8781505959233624260750) (lf 783712100156669968) (lf 972892981521170502) (lf 8781505959233624260750)) (node (lf 68725987057755) (lf 113260972933198) (lf 68725987057755) (lf 68725987057755)) (node (lf 66528306077753) (lf 945860935041040404) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10537312403) (lf 10939269144) (lf 972878684514353172) (lf 10537312403)) (node (lf 67623924949035) (lf 1080980466318344208) (lf 67623924949035) (lf 67623924949035)) (node (lf 1876131) (lf 123156846018656) (lf 1876131) (lf 1876131)) (node (lf 2105535) (lf 118760074985514) (lf 2105535) (lf 2105535))) (node (node (lf 88521223348365) (lf 131954482970736) (lf 118759604289572) (lf 88521223348365)) (node (lf 1486237360290619402) (lf 102258876825624) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 7181262891) (lf 8265096210403906191418) (lf 7181262891) (lf 7181262891)) (node (lf 3440927) (lf 1044950575089516626) (lf 3440927) (lf 3440927)))) (node (node (node (lf 10000375941) (lf 3342675) (lf 972875385174114312) (lf 10000375941)) (node (lf 128104447402121) (lf 981901280086278228) (lf 118761349333040) (lf 128104447402121)) (node (lf 1098999269653364884) (lf 8265123215508996046876) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16577896691) (lf 118760074706952) (lf 16577896691) (lf 16577896691))) (node (node (lf 3154255887) (lf 3408255) (lf 7748461250260765179916) (lf 3154255887)) (node (lf 12282388627) (lf 123156577386512) (lf 990910678834053194) (lf 12282388627)) (node (lf 139103053766869) (lf 138549740404856) (lf 139103053766869) (lf 139103053766869)) (node (lf 16980599003) (lf 105014769303588) (lf 16980599003) (lf 16980599003))) (node (node (lf 5838921751) (lf 819744752848519196) (lf 8117513229723985657876) (lf 5838921751)) (node (lf 12550774941) (lf 783712100156669976) (lf 12550774941) (lf 12550774941)) (node (lf 7852630117) (lf 981880382318706734) (lf 7852630117) (lf 7852630117)) (node (lf 8658034785) (lf 127556167467056) (lf 8658034785) (lf 8658034785))) (node (node (lf 188431) (lf 95668451344430) (lf 1062960569982205988) (lf 188431)) (node (lf 15906463885) (lf 963886874261880856) (lf 15906463885) (lf 15906463885)) (node (lf 1639371844329750628) (lf 1080981565829988416) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3309867) (lf 134155385634932) (lf 3309867) (lf 3309867)))) (node (node (node (lf 13355901063) (lf 3375457) (lf 972888579313844232) (lf 13355901063)) (node (lf 96218878664843) (lf 1080983768276009050) (lf 972886383109128242) (lf 96218878664843)) (node (lf 8191327264458147414166) (lf 819750800967778350) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 66528306045013) (lf 105012756086796) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 82208726765350394861289480) (lf 11544059920) (lf 8707908114877520871436) (lf 82208726765350394861289480)) (node (lf 134152768077972) (lf 837765192095219728) (lf 9003074072938827055186) (lf 134152768077972)) (node (lf 778331) (lf 1080963977670688822) (lf 778331) (lf 778331)) (node (lf 14020102025499227619420) (lf 120952655151140) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 10330428900450345582600) (lf 1080953531236483100) (lf 909818389160312868) (lf 10330428900450345582600)) (node (lf 70922862534705) (lf 123156577386520) (lf 70922862534705) (lf 70922862534705)) (node (lf 7986798631) (lf 8855446057362144362542) (lf 7986798631) (lf 7986798631)) (node (lf 3211529) (lf 990896933730746424) (lf 3211529) (lf 3211529))) (node (node (lf 1826959) (lf 1080963977066709046) (lf 1099008059235991588) (lf 1826959)) (node (lf 8781650092016033906830) (lf 138546787581976) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 15906676909) (lf 8265105228598277226574) (lf 15906676909) (lf 15906676909)) (node (lf 3424567) (lf 630578717038575624) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1106053) (lf 3293509) (lf 747672307484622856) (lf 1106053)) (node (lf 1400995) (lf 116561319460928) (lf 8707691958588081111082) (lf 1400995)) (node (lf 8929206034056162730178) (lf 8264925057125391384604) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 8855513644349823500462) (lf 9298167939321234718810) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 5033287691) (lf 3441009) (lf 6789068428839538032652) (lf 5033287691)) (node (lf 61026049777679) (lf 102258473893904) (lf 1062968271664152632) (lf 61026049777679)) (node (lf 138003542139035) (lf 116559507521600) (lf 138003542139035) (lf 138003542139035)) (node (lf 7986798647) (lf 860278798225293332) (lf 7986798647) (lf 7986798647))) (node (node (lf 14161240211) (lf 13087211536) (lf 891794094777827348) (lf 14161240211)) (node (lf 9076653869361651826838) (lf 116553870213136) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9445746397716005191840) (lf 1008922876307046484) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 1056863) (lf 1044940128051331110) (lf 1056863) (lf 1056863))) (node (node (lf 1286173) (lf 11544059968) (lf 134148203610148) (lf 1286173)) (node (lf 963883583311200390) (lf 1008901980485435416) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1080992019110461608) (lf 8265123229802647207990) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3424537) (lf 118760813355082) (lf 3424537) (lf 3424537)))) (node (node (node (lf 872488965) (lf 3342667) (lf 8707628889501600137224) (lf 872488965)) (node (lf 100616656707719) (lf 963883583041880142) (lf 1062950674377408560) (lf 100616656707719)) (node (lf 134704738771155) (lf 7896134290838605381660) (lf 134704738771155) (lf 134704738771155)) (node (lf 16175177961) (lf 105012487553032) (lf 16175177961) (lf 16175177961))) (node (node (lf 1206980094371930122) (lf 3539321) (lf 8707610877302113878028) (lf 1206980094371930122)) (node (lf 62126769446929) (lf 1008892084880637968) (lf 1044953874094161990) (lf 62126769446929)) (node (lf 68725718605853) (lf 1135023665605214292) (lf 68725718605853) (lf 68725718605853)) (node (lf 13872496543863466164280) (lf 118757188689940) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 117108525670533) (lf 117658683621400) (lf 9002839851673342902292) (lf 117108525670533)) (node (lf 11585104751532957843482) (lf 1080981565829988368) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1892515) (lf 138550008840312) (lf 1892515) (lf 1892515)) (node (lf 2056383) (lf 1062954526829281322) (lf 2056383) (lf 2056383))) (node (node (lf 14832378013) (lf 819750800632234030) (lf 1098979471933243428) (lf 14832378013)) (node (lf 14698537163) (lf 117653516058648) (lf 14698537163) (lf 14698537163)) (node (lf 15906726059) (lf 8855446063959214129210) (lf 15906726059) (lf 15906726059)) (node (lf 3178789) (lf 1098993770618060882) (lf 3178789) (lf 3178789)))) (node (node (node (lf 2617319431) (lf 3473751) (lf 7748461248061741924360) (lf 2617319431)) (node (lf 127554691580040) (lf 116561319755860) (lf 1098993765584617520) (lf 127554691580040)) (node (lf 12618104422856248672278) (lf 1008892086491807772) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16577880275) (lf 1044940126038065160) (lf 16577880275) (lf 16577880275))) (node (node (lf 3154239495) (lf 3539327) (lf 972886380558991372) (lf 3154239495)) (node (lf 133602945163411) (lf 95669054717968) (lf 9003002010946742485066) (lf 133602945163411)) (node (lf 15101305045) (lf 954858790057574446) (lf 15101305045) (lf 15101305045)) (node (lf 16846250203) (lf 105015708942372) (lf 16846250203) (lf 16846250203))) (node (node (lf 14429642887) (lf 89620667170844) (lf 990910675210174484) (lf 14429642887)) (node (lf 2072749) (lf 981870486713761816) (lf 2072749) (lf 2072749)) (node (lf 7852564517) (lf 1135002771931004974) (lf 7852564517) (lf 7852564517)) (node (lf 8657838145) (lf 945860937054306354) (lf 8657838145) (lf 8657838145))) (node (node (lf 1319063) (lf 837769597188259894) (lf 1044950569250865188) (lf 1319063)) (node (lf 15906611341) (lf 116556286296088) (lf 15906611341) (lf 15906611341)) (node (lf 139104396091627) (lf 1135026961187029056) (lf 139104396091627) (lf 139104396091627)) (node (lf 3506479) (lf 1062970465587028060) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1677795335) (lf 3490145) (lf 8117513223126915891208) (lf 1677795335)) (node (lf 6862972516324592599178) (lf 1135026965952036954) (lf 1098997068280528946) (lf 6862972516324592599178)) (node (lf 123709622509781) (lf 954858789789138990) (lf 123709622509781) (lf 123709622509781)) (node (lf 13724936101522781798484) (lf 891789698409218060) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 10035244966473436856328) (lf 100066497314832) (lf 81367081975828) (lf 10035244966473436856328)) (node (lf 31339772698647) (lf 963865983540641808) (lf 1062977069904658536) (lf 31339772698647)) (node (lf 1827035) (lf 113261241024576) (lf 1827035) (lf 1827035)) (node (lf 16980599029) (lf 129755190755364) (lf 16980599029) (lf 16980599029))) (node (node (lf 3959660571) (lf 11544101027) (lf 1062940778772611108) (lf 3959660571)) (node (lf 96718788228421268019740704) (lf 95669054717976) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 15638257863) (lf 9298239972726016966702) (lf 15638257863) (lf 15638257863)) (node (lf 3260685) (lf 1062954527768805432) (lf 3260685) (lf 3260685))) (node (node (lf 4362346525) (lf 102265520652346) (lf 972886382303821862) (lf 4362346525)) (node (lf 1974497) (lf 954855490448949276) (lf 1974497) (lf 1974497)) (node (lf 7584211047) (lf 9298167932724164952142) (lf 7584211047) (lf 7584211047)) (node (lf 3359035) (lf 7305541231908302716936) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1597573) (lf 3227975) (lf 891787497707962376) (lf 1597573)) (node (lf 1315106069256880132) (lf 119859854393408) (lf 8560199070791429079082) (lf 1315106069256880132)) (node (lf 8929206034056095482002) (lf 7822239228152575868956) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 62129722695729) (lf 1135030259722158176) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10403029131) (lf 3539313) (lf 8117234002149041668108) (lf 10403029131)) (node (lf 96218744414351) (lf 117653515730960) (lf 9003002001051137835064) (lf 96218744414351)) (node (lf 138003407790235) (lf 131952670539840) (lf 138003407790235) (lf 138003407790235)) (node (lf 16577781975) (lf 105013292957716) (lf 16577781975) (lf 16577781975))) (node (node (lf 15944596496403) (lf 13087604760) (lf 1044916484390125588) (lf 15944596496403)) (node (lf 66524816023607) (lf 131948912050192) (lf 66524816023607) (lf 66524816023607)) (node (lf 876647) (lf 981902378054402134) (lf 876647) (lf 876647)) (node (lf 974959) (lf 1098969576328650790) (lf 974959) (lf 974959))) (node (node (lf 85837127537679366701088780) (lf 116559776604244) (lf 118759201587236) (lf 85837127537679366701088780)) (node (lf 860231) (lf 837769590141796376) (lf 860231) (lf 860231)) (node (lf 131957033566376) (lf 9298239977124063477814) (lf 131957033566376) (lf 131957033566376)) (node (lf 3375389) (lf 1044946171204460618) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1409392645) (lf 3457359) (lf 891787497708060680) (lf 1409392645)) (node (lf 127005875298439) (lf 1008919579315667022) (lf 990900775847247920) (lf 127005875298439)) (node (lf 134704470319253) (lf 927827293198991388) (lf 134704470319253) (lf 134704470319253)) (node (lf 1990771) (lf 105012487651336) (lf 1990771) (lf 1990771))) (node (node (lf 10537246859) (lf 3391869) (lf 8560054939110678544396) (lf 10537246859)) (node (lf 1466419) (lf 11544100880) (lf 8707854103567829532742) (lf 1466419)) (node (lf 68725718556701) (lf 1008926174573494362) (lf 68725718556701) (lf 68725718556701)) (node (lf 8389615731) (lf 1044940126843371540) (lf 8389615731) (lf 8389615731))) (node (node (lf 1237015) (lf 123158389325848) (lf 8117459186528457113620) (lf 1237015)) (node (lf 16845856939) (lf 1080987063388209168) (lf 16845856939) (lf 16845856939)) (node (lf 1990851) (lf 8855256906177794457646) (lf 1990851) (lf 1990851)) (node (lf 1958079) (lf 108864469516336) (lf 1958079) (lf 1958079))) (node (node (lf 14832345229) (lf 927837191689322542) (lf 990900775847247908) (lf 14832345229)) (node (lf 129207314800843) (lf 138546787123224) (lf 129207314800843) (lf 129207314800843)) (node (lf 16846250155) (lf 113257751363648) (lf 16846250155) (lf 16846250155)) (node (lf 3309861) (lf 120960775348316) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4765048839) (lf 3490139) (lf 8707691939896383438856) (lf 4765048839)) (node (lf 1400875) (lf 1008923975214694486) (lf 134154915053616) (lf 1400875)) (node (lf 119311441748119) (lf 95669055717422) (lf 119311441748119) (lf 119311441748119)) (node (lf 16309182643) (lf 1098983321566609416) (lf 16309182643) (lf 16309182643))) (node (node (lf 13892706443) (lf 13086752803) (lf 972892977628856332) (lf 13892706443)) (node (lf 16443187379) (lf 116559775957008) (lf 1044953874899468370) (lf 16443187379)) (node (lf 15101304989) (lf 1080959579624177710) (lf 15101304989) (lf 15101304989)) (node (lf 2072701) (lf 111063492804644) (lf 2072701) (lf 2072701))) (node (node (lf 31337759301641) (lf 954852741669879836) (lf 8560280123490093989908) (lf 31337759301641)) (node (lf 1564735) (lf 1134992876326060056) (lf 1564735) (lf 1564735)) (node (lf 16443613413) (lf 7896161322331974303790) (lf 16443613413) (lf 16443613413)) (node (lf 141304157569248) (lf 1044940128856637490) (lf 141304157569248) (lf 141304157569248))) (node (node (lf 1269911) (lf 927841589735833654) (lf 127557845188644) (lf 1269911)) (node (lf 12322920488879339946054) (lf 1135024762163740696) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 15906726061) (lf 131949449314368) (lf 15906726061) (lf 15906726061)) (node (lf 3244337) (lf 1062977068226936936) (lf 3244337) (lf 3244337)))) (node (node (node (lf 9739988966106397196292) (lf 3309923) (lf 990910674404868104) (lf 9739988966106397196292)) (node (lf 8633913991695749628042) (lf 123158389522528) (lf 972886383511781432) (lf 8633913991695749628042)) (node (lf 14564376788) (lf 1135002774884286510) (lf 14564376788) (lf 14564376788)) (node (lf 16443662549) (lf 945832893937762316) (lf 16443662549) (lf 16443662549))) (node (node (lf 5570207763) (lf 10939269136) (lf 909808493555646484) (lf 5570207763)) (node (lf 65424633159703) (lf 95665565057040) (lf 9003056064037875679324) (lf 65424633159703)) (node (lf 1585337444088922204) (lf 123156845822016) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 141304224719069) (lf 860280998456541222) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 6107127819) (lf 11274813475) (lf 118758664650788) (lf 6107127819)) (node (lf 827477) (lf 113261241024536) (lf 827477) (lf 827477)) (node (lf 16577781959) (lf 837769594302578742) (lf 16577781959) (lf 16577781959)) (node (lf 3408145) (lf 945864786217418822) (lf 3408145) (lf 3408145))) (node (node (lf 6509830169) (lf 954865386523361338) (lf 8707908129171172032550) (lf 6509830169)) (node (lf 12470512453668972429395) (lf 92369446699036) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 7449927759) (lf 8265123246295321624660) (lf 7449927759) (lf 7449927759)) (node (lf 3522875) (lf 9002641686692668473352) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1597575) (lf 3375433) (lf 990866690986508296) (lf 1597575)) (node (lf 56628540137479) (lf 131954482479168) (lf 9003074050948594499626) (lf 56628540137479)) (node (lf 7852433491) (lf 954848888547180572) (lf 7852433491) (lf 7852433491)) (node (lf 111225898279995991999184944) (lf 105014501302310) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 11476885643) (lf 3309941) (lf 828739301008506892) (lf 11476885643)) (node (lf 855780147877691534) (lf 8053260304) (lf 972888583474593862) (lf 855780147877691534)) (node (lf 9224371956933029609626) (lf 963883581229940814) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 66528440393833) (lf 891817739512496148) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10182728842672787832836) (lf 107214061027352) (lf 9002812830075578630164) (lf 10182728842672787832836)) (node (lf 12416639145) (lf 1080977167783411728) (lf 12416639145) (lf 12416639145)) (node (lf 1892581) (lf 1135024765385277526) (lf 1892581) (lf 1892581)) (node (lf 2105595) (lf 860285396771553322) (lf 2105595) (lf 2105595))) (node (node (lf 10537361557) (lf 123156846370912) (lf 1098976173398310948) (lf 10537361557)) (node (lf 180326886850568) (lf 1008906378532012056) (lf 180326886850568) (lf 180326886850568)) (node (lf 7315742795) (lf 1008908577555349562) (lf 7315742795) (lf 7315742795)) (node (lf 3490077) (lf 118761350226002) (lf 3490077) (lf 3490077)))) (node (node (node (lf 172037) (lf 3195219) (lf 990866690986606600) (lf 172037)) (node (lf 8486322021408760414342) (lf 1135020366734786638) (lf 945866977925742640) (lf 8486322021408760414342)) (node (lf 134705007206549) (lf 954848890963263516) (lf 134705007206549) (lf 134705007206549)) (node (lf 7986896979) (lf 909832137216704520) (lf 7986896979) (lf 7986896979))) (node (node (lf 11610988677) (lf 3506557) (lf 1044912086343614476) (lf 11610988677)) (node (lf 11289920815357227327522) (lf 11274813456) (lf 9003074066341757288518) (lf 11289920815357227327522)) (node (lf 15101305051) (lf 123156577583200) (lf 15101305051) (lf 15101305051)) (node (lf 8255332443) (lf 1098983322371915796) (lf 8255332443) (lf 8255332443))) (node (node (lf 5838675991) (lf 92369916755996) (lf 7748542319452104507412) (lf 5838675991)) (node (lf 9224227823600260169882) (lf 1135039055815114768) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7315726437) (lf 837765196256067630) (lf 7315726437) (lf 7315726437)) (node (lf 8658067569) (lf 14497079344) (lf 8658067569) (lf 8658067569))) (node (node (lf 778273) (lf 1008901984982138926) (lf 945866977925742628) (lf 778273)) (node (lf 1941707) (lf 1008919572671741976) (lf 1941707) (lf 1941707)) (node (lf 68727060930667) (lf 1080980466318344256) (lf 68727060930667) (lf 68727060930667)) (node (lf 3227943) (lf 129756868477023) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13355786375) (lf 3277149) (lf 972886380290555912) (lf 13355786375)) (node (lf 10994736881380318601250) (lf 117660831383638) (lf 1062977062656868400) (lf 10994736881380318601250)) (node (lf 135804116164807) (lf 117659288272982) (lf 135804116164807) (lf 135804116164807)) (node (lf 66528306159701) (lf 105012755988492) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 927837190347636870) (lf 13086425104) (lf 1062968268711362572) (lf 927837190347636870)) (node (lf 1515669) (lf 131952938975248) (lf 8707854110164899299410) (lf 1515669)) (node (lf 139103053717661) (lf 100067101376566) (lf 139103053717661) (lf 139103053717661)) (node (lf 70926889558125) (lf 14497079332) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 10330320810210796666888) (lf 981874339434151964) (lf 9003056024455457079316) (lf 10330320810210796666888)) (node (lf 516143) (lf 102265856147480) (lf 516143) (lf 516143)) (node (lf 7047274567) (lf 8265105211006091182126) (lf 7047274567) (lf 7047274567)) (node (lf 3285391) (lf 891817741928415288) (lf 3285391) (lf 3285391))) (node (node (lf 1237135) (lf 981884785264377910) (lf 1062970465587003428) (lf 1237135)) (node (lf 16040714443) (lf 123153356161048) (lf 16040714443) (lf 16040714443)) (node (lf 139104396091565) (lf 8265096221399022469198) (lf 139104396091565) (lf 139104396091565)) (node (lf 3277107) (lf 1099005860212703327) (lf 3277107) (lf 3277107)))) (node (node (node (lf 11275411590) (lf 3195245) (lf 8560280116893024223240) (lf 11275411590)) (node (lf 129753983303820) (lf 1135039058432458864) (lf 9002902921859335503928) (lf 129753983303820)) (node (lf 51133398278219) (lf 1080963977402253366) (lf 51133398278219) (lf 51133398278219)) (node (lf 16443547861) (lf 990868890211549196) (lf 16443547861) (lf 16443547861))) (node (node (lf 5570453523) (lf 116561319460880) (lf 1044916484390027284) (lf 5570453523)) (node (lf 135802102669491) (lf 1008906378532012048) (lf 135802102669491) (lf 135802102669491)) (node (lf 1585337444088922144) (lf 954876382243618894) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 139104664527069) (lf 891817740720455718) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 12550643867) (lf 123156577935456) (lf 101158828245028) (lf 12550643867)) (node (lf 6912860231) (lf 131952938975256) (lf 6912860231) (lf 6912860231)) (node (lf 1908841) (lf 1080963973643763766) (lf 1908841) (lf 1908841)) (node (lf 3522833) (lf 990900776048754758) (lf 3522833) (lf 3522833))) (node (node (lf 15100813469) (lf 1008913531397734458) (lf 118758664699946) (lf 15100813469)) (node (lf 12470512453668972421138) (lf 954857689472204828) (lf 12470512453668972421138) (lf 12470512453668972421138)) (node (lf 16175194343) (lf 1008922872817385556) (lf 16175194343) (lf 16175194343)) (node (lf 3440961) (lf 6789068426640514777096) (lf 3440961) (lf 3440961)))))))
set_option maxRecDepth 524288 in
private def p37702 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x104e0888412a7a313943a784fb26de0db29e7c3730b7214ea9e6c5a10112147413088790f931fe43e44c8199320c5464053cb820e105203cc01b00f14f2627884ed08e94f1e02e823ea78b13bc278840ea78715e42ba87388583082c16053c1855a35329dfc375020e104a9ded3bd21f2106c87e53bd884e10848e647678ea21d9a9ddc37508251da64328768a7730dc42b78390a64708342b8823a8f974c8c3e553b7818e0a4a9dac5b9014609d2152c36505490976104808904b94ece15093b18c16181c29d53af8412022413152af873a0e6495743df87be0eea9d6c7c30ed54eae39f86e6a75300ec9d253a78412024c13153a58a920de2407c865101d4e8e99f81228f0f21943c3421b83264d2410d88110f131fe43c453a1a0de107c841539f8a5214ac36a539d8a42148c36a530d8af64c329cdc5f306be0ab40638290a7331d0c1b544fd89ca1d2c27e53978a8e4e5601989c4a7271f0c3d753918fb61e029c7c09304c11f6e45887daa71b044420b42fb86ba0bea9acc35926b10b3e0159311059e0c329c5c8c50f95065e27284fd032e4e26434879991721e629c3c6c50d8614ea9c2c5b10c1d08f6106823ca61b0834986537382e2121a203c6cb080e12729b7c80310df21c4437535983fa0dba9abc047265200aa932c6c102f20cb2412c3610da21d9e2fe87388ec713bc1b086d30e711d6e28e93730b95086e21580f50249085e3d888b30ecd009629e91a7040a010410d8217251a155494887b70ec6203c9c292650c7a1ebc3ad88250fb6154c94793592192469c02082050a7a149c29285230a420de49b780250832107c9ab9283250210542cf847d0756002c04982c324160c8c13c8274a70b085c946855525224d2416c9126a7071d4438353818b924dfe44087b2842f085c9bec39d20a14dee42488c50f154d5e2158425083e449c9459283020e4d5a9bcc6e10b954d5e29285230832107c9ab4217804a085a9bbc5250a3e0e429bac51d26e721f44588874a6e3185c2e3535b8dc210a43374215840a08529a7c205269d08662cf85c6842f469c020820526b64a4429e8217008a449c10c9348842f469c0208205042e4d6c948853d0a4e1494015936f0433203c3b187b704314dbe9a48379224e107c0839282a6db16842e34217842e01048d347bb818606740d381e8842f01748f687bb042d4dae02d8059001e4d8c19a81e8a6d34c5c43e53678b964d964058881914622029b1c1ad0185085e103853d042d1eee025805f24ee1ebc3ad87bb00ba47b4103855f044a4d8c905828324514d8e02f92770abe01748f687af0eb61eec0258207044a0a04293852104e64d8c2f3928ea6c74d6c2bf85bd0ab14d6e8d38041040a155c947853d0a4a147c1cb839d24ee414402f839107ba4a042cf821926b6449c2aa928d072e0e7493b905126c3017c9aec04500f54d6e3db8763101e1ebc3ad8825234e01042aa928d0a7a149428f935b25020de42138397073a4a2c93b905100be0e441e983a901160f2c864535ba6b6109c1de928aa6b7469c020853d06f11d7e3af889d0cdd4d668d380392522081429e821b0a7a149429187af0f6e1d6c3b18825101e0de49a48419084a107c893928b2506041c20a847d09124a0404593538b3e0eaa9a8c69b02a20c32012c02525024d4440787630f6e14f49a94025a6b214f4012880f0ec61edc9ae5359806a4d62012c53d0a3e020c012801926b64a442ab8555251e4a348d3859f072e49dc1c883d3075220943ad935f8f5e27129adc53d06f210649a48425083e449c945928326be4d6c93b535f804a148c01084150312104c28f801900223d8c7b2839108c2035c0f481ab02694d764e291a6a6b70e649acd34b20a14d4629e8523004a008404d90c900760de420c935124ee0e5c94685552522109420f928b26af4a0c2448414a6a3147c012801926a14d5641288b110114d4e04d90c90076028c9058209042f085c8d3535187ba0e429a7c03904354d3641288b10f5d4d2e00c801100f54d262a6803f08560de29a3c42301ee04929a2c54f04354d0e34d815108d14d060f881cb09f61e8c46288668eef03b445b88b90eed4cfe3da878591121e1299ec82511621daa99dc19301654ce609f8689266f059499ac6b126671e4c43888aca663180c152532f86ba04f434582fd0d624cb63f288c51149020604c80c280ff0204007807e8b9b15c4122830100ca08fa2e4c5cd0a261722995c59f0b954ca6081810103d10a8e1b282a2a64f13cc30683e69037219440d53258e3a18944619323918a222a8bac8b11049204e3ad881290f716842cf91748f8722c43e14005800a00042d0826090871d7c421475d8eba21ea3efc75f0fbd20563ae8814a64320a445188408f7b1ef445987dca63f20b43e3531d8b964c6e41288b110f94c6645987bc853f0d9414f482d8ec620b23e2c7bd11661f1298bc8b10f754c56436877b91261dea989c14b029e00aa988c14d029200aa987c0c7055203b2986c069047d4c2e3f788c511690db61ac836ca613109420d9288a60f0e5c1ce905e938b081410b48ed91da287c47c82ad136923b647689c505522432982c2ab055e2b9a476c2ab055e23b2981c06100ca07a2980c2ab055e2bda97fd2ff260200bc019908aa6034bfc7fc80391fc94bfe0188037007a3f9a97ec1fd06d5) (ReplayFast.packedGroup 6 0x522e08a815ea85750ac311548983f601d4a43c4ff2806059205ec0bd025e06e2a07c74b281e13f2a33c74d28cd5216035821d049d520e14f82a50c0e09d2a40c7b9102151fe98a84fea8fb4e2c3ba547b86d650a40b25479a6220c3aa3bc0d307b551d636984a0a8e70df4348814708a117e635e816f06b612d43a081f109ca219c43487ef0f322274197832d0332066c37486e7268202242d0863d01ea171c43e87c30fb6147413082c10d1e17e443a53d1855e4f42a38c0c907b60e6c312546f8552031ca36c36d287e03aaa35c5f30556519aa34c2650545519ea21942d0c45519637494638f422302a30c27704fd517e12b827ea8bb15c411e545ba87e0db2a2cc13f02c9515e0c0849ea8ab17c41ec545382e212bca28c6bb090d513e2a5944da6ee512e9bf85caa89350ec1ec544783161b4c24f5445823a0662386c73108d5189e197825705451886313870d0c41510e0f794418e9a0db2a1fc77d100550f63a7836ca8770e841e854398bc619e438354378326445aa1ac5550b2550ce4488624a8631b1c24f542f8be20df41ed542d900a225a3c6c7990f1950aea1084fea8531e4c401542786fa0e7aa12c1710d760fd42425423a81250864378894a83f4e64076541d90621dd2a0dc6030545506630682a2a82f17ec14940ef81de1dec3ce541590862032a09c6bb09095046a04940f8dd2503644e8868a81713f49fbd31501d94f963e487aca7b321d443353cd8eca219a9dbc05900b607a22c7c5530b1d4ece0e58878a7331dfc44b538f8d7622a29bcc0c901d94dce2a6918ea6d71d049b1c4b528114d6e30182a0a68b0cbc3fb8872a6831b9c2a386e8a6770d949fb47bb808e1eea997c20927990f7e1b983de859f0d8c167530f89ca4d0297ec01926d532061b293b2832f07c40cb44fb8e8e13ea467c037267523362a3935a9197151c9bc48c986324cba462c4e727c91d9e362876691730d7c9db48b7a7b23202459c3592731086e01f821a9163169c9c748a989ce4dca451c03d2689224e2a789c490e3010c9b148658a8a271215ec20b0579084e102821286df0d641b7429186be0a4212fc20904bd098e104826284c30824130485783f24c3a17ec35d05f9089e10382268447081c1114225840e0892110c20704410a4e1af829285f30d7417c429586be0a52161c20b05850afe10582be900f0d6497e436b86b20daa1b4c35906d1121e273848687b313ac1ec47a7900e1e9a402c80710091fde40387f68fd7201c3f547d1900e1f423cac8070f291dfe403877e839721c40e5479f90e21e7a41cc87110711fe643888568efb21c43be479390e21e4a006c7f900191f663fc87d88f731fe43dc47738ff21dca3f1c7f90fc51d86432876090c32194430477190ca1dc2422c865108922464498890906f224c41b48239126208a3e6c8930f992136454884c904322a4410489d917222da42ac8b910a91fc645c87f090eb231443a4765918a1d92429c8c510a5212646288489063231441847ef918a1fba3f2c8c50fc92226444889c90bf222442f485d91462172414c8a310511f5e45187d68edb228c3b647ed91661fb23eac8b30fa91476458851c8eb322c43ac483d916220f238ec8cb0e39231e467871c9187231c38e4879919a1c7243bc8c90e3921d6461871c8a3b21d428e47ad90f214723d5c8770a39072e3d581ca8f531ea40e547a78f5a072a3d1c7a703951d963d181ca801b1d9400647618ec200323acc75900190cae1ad832a865b0d6c196432f86b60cba242c4e70909113e274844e88a313a422843d789d60f5a1edc4eb07b5502627284fa89ef139427b44f989ca13e29f9c1fd27e54f1e10693c6a79f083c9e753cb86ea4f2a27ec1fb09f94d663a79358a74f169c9d3538d8cae4e329bbc54b269d4cc602f9376a4cb0d6c932440789de101a279c36526610a861b282a0854f0d9415343e789e60f9a137c20f04dd09ce107827284e3083c138449989de12621ddc37307750c2e1b1830a861f0d8c187431186c60c42207c375081d0cfe1b0833e847f083411f423b841a08ea120c20d048109d61078274882f0dd420b441186ea104211cc20d04710e4e1b8839288db13c4236446b89e211aa234c4f108d10c261b18308861b0d8c18642d184220b4213bc20f04ed0e461b88390871b0dc41c6438f86e20e3a20ac37508291196278846488cf13c4233450f89da143a250c4ef09411276277849c893713bc24d449f89de127a1cac37107294f161ba93c4a76b083c9da534389e24d0a9a8c36326a1173610685cca80f22e445b86e6a7230b049c88124a80b0584a01c86b0f1f22a43c75401a31e1b848c447a58f4a072a428c87110a11f9e45487e6a7ff180c31a53fd901e227a9fdc787113d4fe62e785d90a754fde39c829d03d10e56034857b07294fd606c80d500554fce272874f09f54fc63a784b3023a4f6c9c493eea28b107c215914488270dd420953ef83de4fb60b78198a7d71d1c25993db27d307c443981990f43201c3d053e783fa4f429f2c1790d820fd424244ff89ca13fa9f1c5710b254f868a8842725d14f7e2ff85fd0a754f7643588a79152229a9edc4e503e212cc27d53d9a7b22d8418b8b5ca7b30c6c18c8c7aa5c3456c21092e0a7af1c8439487068827195c2094c8199022daa9eac37508894f4e88d8421249d)) (q (ReplayFast.packedGroup 6 0x2c2334c7b5111219a26d2c3630641033e69883191711032e06585511d85032e7618efd007a27143db95cf1e32574406595d71d8600f44e287b311021c0478995a10b95032e3c38efb1d8600f41028e1f06c20d5c1b18365024604940f580cf1b36350c6bd816f027a37040659554819f1e1c761803d1df6049409181eb040a387c1b0835706c60d9433e8ddb1b4a360c6a7955502de04f4065c7e90396033c0658760aba31b5cae895d79dfa573c78c95d5883215542108f032ba7192c34055d19d863bf401e89c50f6e203c77e8ec3007a0de2ae7cec31dfa573601e89c52b971edcae4c80f26913bee07b80f51e063becadec36106c656ee088865705a13bf67618e8f05ca3c642a78efd1e26568410a87b31102172c74782e51e3256f47318efd1e261b84add55bd9d1e3bf47898ec305ca3c642a795bd0dc23c2c78395c1887656be280847aab4f029ca2f4efdab820b6477d82e51e3218f4761854f05be27143da88891dfa19b420c8cfb04fa0d34ad38045026a041c20f8f02ab4f3be412595a69dfb57041728f1905be3bf41b195c90cca56bc16f8efd06c60d3cadfd5bf1b0557261728f191d86153cae3c9c52b8b1edcae1c80f06f157060208ec2ab7f0c645db55bdab42513476155a18b42568477b55bb87963c2aadcc3c91e1556de109876d015956d69bb87b31102152c2e355b39bae0c646bf559d86c20d94ace55b199f656be66f831916e956b667d831519d156ae1b08365293956a631e80f52b520b043f087db0f0e2264091831b0cd956a618b831502464fec33655a79cc638cc0728abeab4b14fc9b855a3811202c2ad0c36106ca16642cf827701463c029d7c5a1275d1db63b687b2ab3f001c03b559d813209baaccc7b10eba1ecc44085450c2e5662acdc617042a1ecc3d888810eba56662e385170b0d565e01e8123267e2712acac453277d564e22995918ade0e4aac7c64501fe0feaac6c63d0cd9549e2f99526ab170d6c35e8874ab131f943fd55878e9a07e4157946c8cab083c10682a08ca3195432855858d7a1ba2a7ac02b27ea53d2ac1c03d0425560615182a504d208b429d557f8d121aa2abec5f3055a1892a5bc0d3296d55ee39087310c6954860fd80c92a4213faabcc18b0da61272a06c741281950fea1f836eaaef05bc35e832caaeb1a6418855738e82129ca04557183fe143aab7c4cf0a1d55b63a79568aad707b4433886d0eca1dec0c880e8a99307eca64556983f613faab3c4b50335559609f8689089d558e3f888c2a4730e6491c4caf896a32baab0c79910d250223f5c1f70fd5557e435886d114e224435887170c391fae27f95550fd621caaaed31100560b1c186555b885e11b23cec8910f394d5e04c820f26ad1aae34583190d55556625784ad1c01551618c9544a68b05bc0f8936b0d7a4d12aabcce72aab0c6409e868b05f9554e2c28cbc85f31f9c17c52e9a55a0e5c9744c019802348c2548c089803129c25a8c00aaa30d6c35e85f110e9553e946839724ed55360a8846c96af129c5ab554b8d765042aa4c1f702c9551e34486ac99c704f409f8ce2aa8b04f4aa1410b821e042c0f455438e8e521e0fb9486aa83410c1cc923aaa7f12bc1d554c380ea530aa85c1472a1554f6197953b8fe21ff2a1ec5af04e5222e0fe943c8b2f21d444545958b2a147c2cb5539a62a03aaa9bc0d904660a92a60d4c101d551fe0fd947f01d954d602180c2aa67100423440ef83da03bc0ca53cd89ca04fc9e684fe81c705bc1ad81ed01c6065407080e50f461e3c0ae40e38f361e5c3c7876501c60572a98c04f044d543e306950eaa5f0a7c0ef8310aa5b01d40b2552b8b6e09d2a94c6bb0dd1549e1568622aa4b1e4c3f454fda9fa0662a91d3b700f554861ec951f906e21b2a8ec4b103ee5032a8dc15108d55036a04940d0dcd546606480c71aa9545e20b8446a8231d04a085515a7ea0a92a89c37506e6126aa88c72b0549543e06e82a4aa1b071c076550b8d220bea3c6c78d0329523ea478834aa131e9c41d5507828e1a449d95505830a07a2a81c06b01d936b635e86bb1b595406390872329d953fea31819aa9fb1e7c3fa546582de1af4a32819aa9f71e3c3d154f9a8c61b9aa7bc047018553d613382a2a9e30cbca788486a9e70d6c3f78765065a04dc15b830ca9e31fe43fa54ef82e21212a75c22905420a7c39894ea8f570f6c1ec855f0f560eaaa76c229054a53ae0ef830ea9d310049a154e78af601a41c954e584ca506606e9418a9c71dcc40854e184c6013ca6fc7610f8d5376035821d29b715fc12954d9808a4edc01554d7a81a5022a6ac78f0ffe0dbaa69c577072553463cc819aa99f213443554cd86da066ca65c79f1005532606480eaa98f212443384fea98b140481f417d84ae527a0bdc17b02fa00aaa61c13d02c953063bd87a8a97f2154419488b9116188aa5ec773110d52ee3a1946ca9731a4c39c54b78bf60f62328c6510e7152d62fd8290a9671d743d854b1827a0bf2416c80310de13fa3d5c82d0f5552be02f807aa95b16dc13b54ab82de066aa54c74306d9529e43594a590420e7aa51c1ed0bf24daaa50c7412811527e0b786bd065d52762d78270a9371d0c1b694998dd2525e44e87fca92b208c436549384520c3c0ef84f2a92320e443c548f909a1142a46c07501d9189e06281c30c4d) (q (ReplayFast.packedGroup 6 0x1c1104f778082571a791c65b2b7a0adc1b0836306320c6c6b98d7b02de111c251819b0f2e1fbc19695770c7219ba6d2c2491b49121e2a995f8811f271431d842301ee032c10383570f5e1edc3da883d0f0e22241fd83fd268e048c336866f0d1204fc35d84af02e207ac39e86b1267222b402787f903961d6404784869def0c5c18d8b849c870d841b295e285ab107c7b0407dab7a010403e82dd2bda18dc16a88650f6a222477b839d1c86395ca59841f0cd93bde2bf80cb043a38a6126807e80fb01f472d8ef7073a38a277bc043072e52bc74f407d808221943db880f2692010443295bd1dee58247d7801300360b5c03e839d1c8501f62bf80cb043a093403e4ef78f6e203c729c42106f1391e045847f075538ee10a8613a6fe171a065d5ef1ca6184c2a289c52bde394c309854501963bdc1b183650f6e1ecc407888106f238ec1cb805d1e6e09042958e471f0a5694aef8f229c8f10640658ef70e5e076c1df83c9093e3df420d84271eee4f2c74f4e3f872e3cda309ce531c7e01043094e3f81960d8c1b28e4700ba09042ad8e531c7e4c8c7eb854b040a3e2410a87af0a3a3d5cade8fa70c760b6c7ee46139c7e394c9918fd70a963e2410a87b31102172c3db880f0ee20de4afa8e810c2656841de8f2d1f9212dcad146139c7e032c1b183651c8e0174120855b1ca64c8c7eb854b040a3e2410a87af0a3a1ecc44085cb0c8a57d47408f470b8e184c30c86b706ae388c32088790ff21edc3b891751f2a0f4404583ab094653bc05855f59c8e032c02e95f3808601ea991d3232bdf010472953239c7e394c1099323079a3a02991ce3f26463cb40448e5300721ebc3db91750ee2203c05883bf079257cc7ca8fc906f2169c25683aaa647032c13d8e8e9c8f38fc7238e4e9f1316842cf8f2d2b423e527c0c3c51dad3c3e02e935c9ca738fc0658ef71dd60e5c7694e4b855a0abc5c44e479c7e032c77b839d07323e0271fc0cb1dee0d8c1b29323048e58042a8836301960d9499182471c7e392c72389c49c9700f47878e289c8f391c71f80cb06c60d942b8824100364c8c12282470f6e203c7298e29007a392a7afc64b2775392e71483790832109c2108e4b2c12581a729c7b7101e1da471f80cb06c60d942b8824100963bdc7878f5f06f20e6474f815b084e57ec1e58f7c9c8f38fc7238f0f138a38fc72387b7101e032c77b934907323a7a723ce3f01960d8c1b29323048e57347144e3f86c6032c1b29323048e3bdc39b81e51f1258542a795ef2c1e27143db87b3101e22041bc84251c8e392c1e483bd0a02394c1f38e3f07e2167cafa55ef9f1258542a78033138a58540198f890a9e032c1b183650ae2090400d800f1dee1edc407839906f2106421295ef1ef95856065836306ca4c8c1238ef72c035804769561385ca3f0ab08c31515a13e267c480caac1f010401a8e2e9f130d8c1b29323048e3e241728e569f133bdc17283991f1158362988276ac1710e4ad7560986c20d8cade82d10c9a3ebab03ce432c0b0b9cb01c5550e06574ab00c3991c5d57fe07a80f71d9a56f476d55fd8aa61632afdc07707323cdc0728e6cabf318bc2c64f5f86c60d949918245048e38e477b83991ebd57de18c831b19bd38ee1cb839d1c7557d630885c69d1f0d841b1836504e23a3c13755f38a86154477555f198ae0aa462d484f906e213aaf7c1b5026957b61b08363020a0b42af5d33302c1549e15695270f9622e2af4c2af055a350a0d9c1b30269579e120805d04a95796406863d111219b2a59ce570d4e38e27b9d4b30b0d3c8e7b985a12b423c8aaf1c09904ed578604480ac9ee73bdc1cb8f72abbf167c0208ef7138a1ecc44085c7072e185c79b55dd8a520902aeac7b910c956861b08365299716e405182769e331ebc10a4f138b4e0ea2787c03300623a2a785c63b07f53c1e27580d303953c06546831715213bde1b183651d8715ec03482409d1f14a400c824084b7152c4e2937f2655032e0658f0b04b63a3c76184251ded3b0e7618e6380821544ae340cb8946096c0658ec307920f2c1de8f131cc63c042a880412b424ddc04587af0f6e1ecc8ba877111020eac05880ad0b96171c0b881ef055e52a4781d4cb03313bde1728f189c67022c70f425b9c66096c2158f1884b738cc77b825a9dff114c77cc05f07253bde7838ef90f5e45d4719841906c20d942108f030c961c0caea8f0f072e3bfc229840f277611f4244802100363c041c9852904ee3bdcaedc0930b4e0eaaaecc08b0161575e20c95aeab73114c9b8c50108e53bf618d8d8a9df71c140db83549df3560c7614e339d8600f42a88e330f6e2712719cec30aa200f4ae1425b884e3c2a065c25b01963c3c1ce8e33072e010ca578efe84b7398c77c825b04fe096c1a68efd1df6064cadc4efb81963c3c76185451dfa00f44e287b70f0e3bec0928bed085609341708f1884b73b0c0658f0f0a8a3bf401e89c50f6e1dc43d988811df23bdc1b08ced06ca332c12d93711e26203c9a495a31e32063c3808354a6e30d842e593712b453be676180cb1e1e151477e803d138a1ecc44087b70ee20d841b28ef92b5609c41378f130b32020c05885cb26e3063c36b83549df33b0c0658f0f0a8a3bf401e89c50f66220413d8f131df256849b855d1863230a2ae7c7e90f26058270fc7b70ee2) (ReplayFast.packedGroup 6 0x3adc75f8ea70aaa192c34086d70e023aec633c5a117f7512c4e243c59cc63a4c30a80cb06c20d8c1b28c7f084210ac1e28fd31f923e8c2aa864b0d020d3c17083511ece0bac66e8cdf17f633a4664832503de1d2414194cc878b10ac07a8e930aa201040658207138a1ebc3ed8c671fba0b9c6d28e57009e1d6404983c51f35319e21080cb043a0d8c1b2870305c238741418e5f1ed609341758c669cbf108407a80cb0aaa58147b0868105d618dc1604e1d9e8e581479e4c7f9d6631fc75f8ead083e3a9c2a880410196271472f87af0a2e156c2b491751d3e114c1c6839307a6006c208847d09123a8c04983ac98ff06dc2a8804101960d84381835505c209f44e28e9d1d763a5c3d782eb0b420a0c3e193171efa098230ac0cb0ac231fc70e8eb3036e185474e8e5f05c23afa72fc5510082032c103863d138a1ebc28e85a7078a3a8a30ac0cb0ac2154402082eb138a1ebc98b87db044e0024160863d0c29387606585610aa201042128ebf05c23a7417589c50f5e4c5c70e822298ff154402080f5084e10ac4e287af262e18540db8fd305c2032c2b08f6705d6397c11146158196154402089c50f6622043d787db262e1f0c3dc836106c631fc1aa86d71dfa0b8438187011ece3f3417585a10b8a337466f8bfb0c2e18541928f2383de533277ec36106aa1b5c7e987051fc216842e286171e9531fe06585610afe081c39b872704fa18d463f8efd05c23f847a585a105061eb412f82bb04453bf639b87270afe18d4065821d06ca3dbc79a8edb849a0a0c30b8c7298ff032c10e836306260bac12682bd044631ec5f58c7f064a0a0c0f7874d29993a4e1e380cb043a0d8439b872706c63a4c210842708563c947948f31036e1c0c1aa82e12c0a09f47908f2d1e5e3c7431a824d05d6185c63f4ed38aa2010406582072b8a228a763c36319c1393e07f8e4e9d17154410a4e5f85063d02727c64507f9390e78388789c3b0a0c74b48cd900a22ba44fc88911051f8e02194ae811f0b0c3f187ac801b01f40478ecf1d9a390c1b082df05c23a2c77980f5007e18f400688cd113e1e1c092818f1da60d52466c54d007e0d8433786d706aa063c3e4c1250f0a20341bc400d8c7a153401f8e5f1c3a032c13e82791dde3b1c76585a10506393c466800d10220de2006c0f501960d5c3c487c90fc60034092812304be0b040b781eb027a3b6a727c03f1c9d3b6e3b2879703353b4e779863d0a9a00fc36b866f1c9f570c44f400d840e0234029800c9c870b7c17080ef9d1610ac779408f9cbe03bc04741b3820e04d2077c0ef008e10641728ef3083e109476d8ee5020e06ca717c521170b14c434046ff8b42172a077c4191d16108421584271db63bcc77287030c963b3406582eb062608741b183650d0258142908e431d8e3b2c126828318cd023e76680cb05d6397c04785150a92153477780ef1de519b623f83fc81df0d84380827d06aa0b940c78e8b01ea00fc9c8408f9d9a032c17583630dfe023c0778efd1af503be76686ff1d16023c0778ef30cda2e1476d466d8c7a032c175836301fe0b043f087db108a22641fe866f0cda0c6c76f8131087630542578ee481df10f476f408f9d16032c1758e1d011e03f407c80ff1db603bc5c2c4311dbd03be1ab836306ca34cc6bd8afd018e0aa40fc94c0811f3a2c06582eb1c5e023c76d80350c8a0b043f0884507fa393c1b0836302622e145cb8a8d169205e4077408f81960bac717808f1db5393e1b18b9c9c5f032c175836306ca38bc779863d05821f6c44c866f1dbe10c46998afd1af6031c15481f9297538be1b1843717391bfe37f8ecc96bb15bc77f46ff9cbe032c1758b5d00863b2c71786ff170938be5ae80cb007e012c02f8ed30ad2089cae187c0970b0d8c1b28b99170a0aa45464b5d81960c4c10e83631c5e092c0ad8b5c859b088c28c82c0811f191416095c30fc101f603e82cd011d1bfe0ad807b1c5d0f1e13c959c859b01f437f8e5f059a57b4745803f06c20d8c16880f12b7a3b6c20f863b1c9e19b49a488110f12049409182d303d63c8c76742cdab7a3b6c20f863b0a62390c76382cd1dde3e041e343cf8eb21e021e3c3cf078e3b9476b80930b4e11fc1fe932107550b361668f81abfe3e02166c2cd1f030b6474542cdab7a3b6c20f863b2b92227c33786d70a62390c76382cd0a6e0844065821d06c20d943708ee505a606dc76783551d960a0c05c8f81008638bc125815b16b53e060658e431d8e0a0c01f82070056012c7c0809329be22c27c2d5c9110a172a727d5c9113d389698b82248dff153403e808f85b63bca03ec5512b7a0d841b1807d05b2010437f8e751cb603dc210808f1d0e193416b82d11cd6004c00d89c50f6e1e1c091815b00f63892047c2d900fa1bfc72d95bd1cea108407b8e1b008218ec4e2808f0f6e1ed43c388890246049433681eb1e451bfe7c286ff2b9a56f47d3842101ee01041b083631fba193416b82d11ed6004c00d89c50f6e1e1c091815b00f6393a37fc0412b7a3ddc20c8421084e10ac7d78fa30aaa193434086d70dfe27147d587b31102172c2cc85a11c863c927c4c37926ca171a7c2d5bd1d4e3e1474e82d71d7e107c7bb4f85ab7a3a9c02089c50f6e203c7c28ebf083e0de27c2c36106c61934168801300360c4c065821d06c622dc03d824a9efb)))) (q (q (ReplayFast.packedGroup 6 0xc6c62d569583fa3e9ab49d40509fd5a461be8450ad1f2dd41578a88ad1b059409b813d061e339aaabc21d0452555ab45c30d026e0592b44c4d50e0d5a1e0fe967ead0b1874a16836aad072b5c1578cf0ad034fcc9b78806acff1d3c4168806acfb1344383567ba0ae039486656798a020fc2b3bccfb2ceb0abc57056738d824f62b38c2ad19b159be01080c2acd759acb36c2ad05562b4ab35cccb055e2b3ab34ccfd055e2b8a7d3cfa709fd599e3b88e5eaccb10e423d5663883211eab30c86f09ed597e1cc91bc81671a2c35840af81660004057565d80be4ee2b2dcab7055e316a9eed3dd09fd59669d293652c5d595e2aa91e2acab1a2c30e86b12ca7229c447565190da224430e564f992e330c18d8b68ac9b0c6c5bf564b873a415a1e7c3cf0249592602f8390ac8f18f407a82c29caf4c5c72b56458c1a5802b21d6392c830e5c8dd563f87c65802b1ec39b237558ee01d8e9cac730f8c998563798c616146325635824a002c05854bb81ea533271dc54b1c753a1ea5d8e86a9eb1954a7a5581a76256029e6c1f7279951b60fc946c87bf16c41ef42cf8a6e0b3a97ec27925f9394e01f8e5296af1cf45ab554b894e552aa93c5f32a4d559e0f89566aa3b1d04a8e54c383e6530aa35c74d28d551be0fc946e926307c4498553983f654e2b19c03d138919b620e866cac6300ec1bc562f8a924caa783c35f1e0d55662549558817b137405e543989b650e29e8c1fb27a15096256942489f7139427d5627848e589aafdc14d2bf5553634d954cac5b10c4aca54a983de52a29b5c1f126d522c610488b09147081445148078e9e201ab15c551084e3ddab14c0890b420982a8dc69b2a35589e2aa93e2ac4b15ac2b68738ac4708143ac87af0425586e264961aac431a2c17d561f81320254151561da812547c1ed561b880258660c0849cac2f1cc4395865927bd585629685250b19583e033838eac13075c0e781b8ac0f092403f560589ba133420a56018ae60e42affc06303d157ee117830eabf310942159156abeb158411255ef83ea0582aa6d54d02a210bc235493189525022497c92f126214eaaf6c1ef03f207d454255e390ba2102a38c5f10192200c400877d10722244a3880ecabbf181429d5539855a031ca9c84fcab9b03242f883daa71b38742cf83d3271a171aae4c09904e9570e391872b0e0d54162779504ab4307c40cc559d83e2066aa84c1ef2955033606480cd0ed602b2a71c317062a2f7aa6fc7472a8d533631e82c0a98f1d1c0fb94c72ac919b607b866c9d3f06c404c827929ed391e74f8c3a908b11fc4228e46a727081445193931161206e40d87b6a97710bc76d54b5836253daa59c09904e5524621e93c8a89710cc76d543381fe0b0aa10c37929c602c29fdc18f0dae138a21fc1b509da13bc21f8da4a78b16bc13a5391886a3bea9c6c61107e137e6a4883da987f37e46ff84a9187d4c8e3c58164a64354241ec531d8b5e17aa7ebc545269d3f4e23f8e4e9f93029c1e84fabab46538c9d248778d52229c43b4fa7a7ba1ac23d1c84d0f453e8e27684f108f13e569aa93a49f13013c3ac4f818b3e11fc1d2475f8ebe20327bec531082d310627684ef188237ec2548e009edf028c2dc83ba9b4b1c0c27140d1807e36949a440cd819a03443ac4f31855e3cc25e4c4ed09de2f227b3d3fb0cdd2f86186830f05922f6e118853a969f2d3c5f08bd9096a2f6a5f0c4a9095e2f825e4cbc9179612a45a64da59b4a20427b0c0d329693d6e2ee83f09ea73cb4a044f358bba18d2799c7f1065d3cc63a685f103f23c7c1b74f2f8e9613f4796d4210c493c960dd84fe9e3f50cc4004efd8506089277dc4f109de104276dc64b2789104608384109da70dd49c64ec780be0e3a26cc75309b255c2759c4511d4f0e6c3584e9f988230e62538c389d3b167c74dc5491f113a4e106824c96af1394258866509f64f743564b4f969e2d5c5a84e87821610bc9dd4e7d80ae0892422c51b07f91e163c2876e8fc321143f04e758f724dda738c6c7093139b636b85c89cd709fc1a082769cd3039472f4e6587a6387272fc08b0159396e0c084a09caf158402782249c3b022c2cf83a89c371584a984da58f12048a6c6c69b2a9935d6045859f263a0ea266ed41506f131fe020855106f118de1418f3e836f00341d681b68c2b1d241b588cd0d590f1613e83611df50eb620c8e62859b153c31e89c505821f6c3d7425984b21ebc4e285150a220b043de822284b34c5c3ed82cc836f003403e80cb008215440db8e691cb603d412c8e65075a39ac17589c50f5e4c5c3ed82c10a3218dc32282271cea012c02b8e6d1cf20d841b2845307264eec294802104ed0eb6731842b05c23a1a12cc0f51c36154402083ad04b239ac1708ed31d0d0966065820706c20d5c1b1836505d635d46998d7b1d8e27141928283051609641a6834f0f6e1d8460b8d8d00aa07bca5487650ff50eb607a855100821084213842b1cea39f473c8e870c960eb41708e6a875b032c17589c50f5e4c5c3ed917505820af428d85190446089c12c804b00ae39b4229838f081e0f4c23e8489075a39c20dbc0cb043a0d8439b872706ca0f1c73183c51d363c7c210842708563d3c7a98f5d036e1c0c1aa82e104fa58147ad8f331eae18d476d43c59cc615440208e930c2a0f1421384250836) (q (ReplayFast.packedGroup 6 0x7b406493210282050c3ac425fad86439a046d6ad0a7a5b7402089c50f6e203c3b887690f5e4c5cb3b87450aaa59ac30696f50502081428f85ed07e21a7cb3485bf011a097c818824b2dbe5b94b7993a91cbe5b34332906b096e0ef4841503195a61d142bf966b043a08a4122829918be5b6481888c9062e01dc028920684bf155434f96692cee1d142bf966b0c1a5bd42f680c904be092c18996db2de64ea433296f720fa22b4280883928915bde33286b2ade75bcc7fb5031ade640c2b6dc0752d1d097e3a2857f2cd6087411496da811b1f0c27588b104c2097c046835b0d7a0f6441b871d0d0a1a1c28e56f38cca4e92b56d6dd2cd618342f696770a7a01044e287b7101e1ebc98b87c30aaa147c1f8869f2cd25bccb56824b2df25b94b7b9088adcb59ac140804f04420ba4b7256f9a3f25bde3328378ade715fc3a2861d112a20e444787e72dea59ac140825711625bcc1ec80c5053d5b76b6e8254adeb33bc1578ad4ade759ac10e82292db25554b4756ef855e33bcb778cf287af0e841eb50858eda03948429063872e418a7fad0e71fea0e6c86956f18e8e5ba2b77c37d2b995bb6842839925755baeb3582292db25a3c18c9676800b16842e3887d110e1f0c3dc800513895b163329668ad5b0a64b625523aa465ab2b74c1fb09fe5b8698a80e89cfb15a473e56adacb65b8467c8adf0552335cb568255049615fc10e82291a56339c3a496e791922dfab56cadf0c1a33e40fc8b7f06262b7c68280c9014e01d407487790f1e530cb5656ddadba093ab70d66b2cb65b9c12a824b0afe0874b7056e7acb60c7cb72d6772d1e16143a283132dc75b6434586b1115a22bc3c9880529862b4c0fa836aadbb59dc10e96dcadc308a4b3b87452db55b7eb3b96dd8b0a1d1418f96dbad1e2324b6cccdf055e2b42b6bc7d50f622712b6ac1ef11655b4e42a87fcada3316cb4c8b58ad9f198428e55e1844a3c6698b8f188edb00e43b695e0ad9b00e4057876d8eda2712b65c17129fe54a2b64d07b2d8f0e6495856c598be40bc1cc9214a69b4d341d541bb8bf24daa0b3c6b3115a1e4c0b1c1670376058ab61c39721a55b060e08198ad7f10ac7314c5798ae318ab2dd65b18c55af61c880d9053d5916b5180692c895aee1988354ad7311ec23c842d08d95ade19882e6ad6b1d24a3d56b39fda0e74865564ba3c60e748115299ac964a62a3dc1f528f55a5e04b9696aa474d2c021969726961cdc39a804310e2548ab58c05b08d93e9e3a38fa6ad5f132c38356a583160cfab51c06904795a368eb861723b15a2e466836aa66b1a2c99a94c2ab131d240fa9588ad1307d4b3ec36b119a1ac2b26c72b0e4659f2983d30720f141968328397210d3b46033845b07251b6e03a93a08d3f1cac39196888c7357e48af45838db65a8c67c8c632c9a01ac3988d2b0b06091c5bf874903ea0c6c1b587ff0f1e5a322c1d64d18c634ac035824d00ba2dfc10e874906b2268c29e851f0bda1cc40fa831b06d646b476891ab0ffe1fec2c1878f0fce4e2c0b29557038e335c12082952d16168416d91af0d3e21d436c863926ea1712b26c51f18c6092c69596a52c9a33e2b52cc5f29295a8e36d96a52d4633e4695806b16fe1d2418981f506d61ffc3c78165027a5ab618f8ce6ad571a2c09e93b2ad531d1cb53c1f709fd5a9636d8cf92d460c4c18f8d2b19ce2dfc3a4868b03ea0dac3ff87e7114e555410e824f0afe1ac2b51c6db18c55256a4a9014ac8359048f156978346030ab21c13d290d43aeac588a49c5b4d949d247c58f8a089262bcab7055a315a62fc3e300d20e4236dc6db0e62317c716857f2d2e590c875824717025a843068b7500d60c5c5bb8b71061e04dc0a88b7b0d12509aa52d4a5106943ae36d8c5f1c5a5a5cb2190eb2d432dd41558b6ea1d7092c11490eb1701597eb2f9024ad3b40741cc91b4ad2f38b42bf96432d2e01ac12387312cee0c6c18c8cdf061e04dc0a88cf30d12509c677860d2cd5509e1be942708a2212440f5697849643c418d831919be08a4b35565785b24d42b21c5552cd6009430691ad235e59e48d495c30dc259a2ac4d5552b120daaa4ac399234138b671682550ab20b9433f968f292a185c87f91d708f614048ee84272c7b344c18d8cf0a92b590cb2b50f199f60aac18a8cd9045233a2875cb75201f0c5c5b84e2da35a185c8d54c5f8db62d646329697235a185c2ca91aa98bb317c62e48aba92a13fa36dc8ab2d3a0924122831f2d1e17b418982e105be0b4cb1e96a10c321b6c88190f11ff243ac31e900f055607d41b587ff0f1e57bc09c8e2ca01f17b467d8cdf07321a2c09e90f50d620f8c4568cef0f2620e41ed81bd02c11b6e2f6831305c20b7c169963d2d421864b5190252026403c07a863d0db60aac0fa836b0ffe1e3c0b28e2d827a04ec16087bd04411b6e8128e2d1c6217b467d8cdf0d16551480e86b119ee140445295c3203e21d436d8cfcad471864b1e831302b25a8c157836b0ffe229cb3b86b10d162b42b51c07515a55a8688090232d1e0564b4f874d2d095a7e67d8cdf2cab1d14b2a569d8b2a22ae17085589047208c455569b866a09d262fc37d18bd58f62c286170c360c4c6328cfb063e0aac6748b8119b204f40fa836b0ffe1e3cb1e806b02c958f6306857f049e408c11596012c795a660fa967ead2f) (ReplayFast.packedGroup 6 0x21ac4338025114e20c418f83db2d062b42a8ec1f716ae1994388951cacab58e4b6d80050c06162c2ed96552d5a5b7633d8558adb700143018cd9055233eab2ac0052c72162c301969f03f65a8430085ed2cd221ac4338873109a20c440296db0552031c67783db00ea48541bd954519e6337ca8d847b0cfe5952b6dcccb063622cab6cc31f2c415b1667782a919995b0e03a80fcad5b336c1548cfcad432dbc1548b74ad3f33dcb42c2a919a957aeaf586acad0755141cd80b2acd31d1c27f56558bb61562b28c0210036037ab1cc0050c0657c6af88ab6ac430b149a855e187de31c2acdc1510621555e0a3844eaa4b349c18c8ce4aa475214aa2548f80d6093a9f4d3e928115126114824ca6d31d1c6614d95a71256724d1c2d105cd1a7e2c296548c871e4c45680b2800b001434f8c6286531dec07441cd839a127217dd48f07b5023e18d83151b29001634f8cf9000a154c29e8adf0552335c5bf860d1a0a17b490e808e81fb04fc90a937b02c9023e67c8d2b06361d2406484eb03f20d644d18ce70d1604f4a61878b0fca20c443a876505f60f6c1ec85a5065203f4321837f011d4cde25a96808d3f1a7cb2d52af83ee42aa34fd6770d3e59ac002874d0b7a17b42c2861d111e229c95796d91fd30c5c05947e9827a0c647f480b28d3f147c3f4966b0c1a592434f80050bc618342de85ed15a659dcb3487450b0a18744478895114e20e4b7793372d3e5bdca8d846f2d054cde2a983132dd60932983c8510f26113c0b183f3022a111a0a5c14b08294aee89a839722a14abe2a9921d84520c7c126469f800a16f42a9921d0e9a17b434f92af1a4e2df42c281f52d094abe8fb969917011a7e189869f049948762f68cf716ea07dc855858519f5485609f91408fd31fa4b2d520f827a5882906c2b72c4147de2c281fd215547ce3a387eaa2830df4878c68908a143363a584fea16f161485547e9a162001485b8553049e09546958adf06262dfc1148ce72aae1fa43c994c2a16f00142a996dca16b071c1ed50b3a55e4c1a1ebc58507ad42c6b35825ea15f4ca40a950ad8d160c6435850ab8e96594427f50858cfe1562818c13d28f540be18d96989feb1a2c09e93369fd34ccc0b2469f8d3e5a845c08229201d3c661de91409e2f11ec2008478903f40ac458905a8ebb332c18d8b6e8d3f0c6c8784619889611e22c1c569070d02360b293330d5900162c1965b2a460014306808d04bf2b7c111ccd7055233e20a0d5252aa90016290851f0c1e0a042c1965b2a46023429e85ed0e622b7c68284eb019200142bf85551a560fc434f8d2d0e7a05040358249048e33e41ac81f90446097c9a787b31102171c2cf859d07b220dc38e868b0d12339c68d858782a20c3a12fc06b019242ac074877510620f641ed859f1cfa4da42e342238bda088c01c89c50f5e1edc98b880f2df239f41cf83db1062207a111d0e90cca398a0a0cd2b0e7a15542bf80c9050214f42f68041138a1ecc3eb8881056207e40a0824b0626186402089c50f6e203c3d793170e7a0324b7c8e7d07b620d445396f71cc50506695857f043a08a4b738ce6800b160cb2d9523011a2b7c68280c90a42147c30782810a7a17b40a08005044601ac12f824d06262dfc0f98587269e1ecc3eb88810562172430cc5c70b3e0f6441d88051165161e0f980c90bda03a43ba883107b2157e2cf8e3a84bf0a0400284eb0bda0a641148ce706ba33e412f934f0f6622042e485c70e86167c2ce83d9106e1c743458d2a84bf090c85990b7062e566a111c51f049e0a6462f822301ca40b41cb902a84473fa485a839b216d05060468adf1a0a148428f860f050214f478b96490282093412f8039138a1ebc98b82230c324aea111c31315be17b45bf80c9072e47cc1ed8561044620d43c794c282830a0429e85ed053208a41218ce719f23c6401c89c50f5e1ec40a0875d241e487490a83170abe161a78cd0cd062e34aa78bc53d0a3e093c14c8c5f1fea0394842902e9047128c27c46199cfa47da1ebc74511910236b35860d2dea13ac140808d040a14f428f85ed2c923c6430c861710461554123967720624d3c3d787b70f724c5c40783d706fe512478b96692cd6183434f83f09e2f16fc3d6865d0d6e1a1478b887687af185cb35860d2dea17b41f8869f2cd24ea40358665073e4acc40f967910620f5c1e85031acd61834b7a828120620e041bf95e1215742c485596791cc610948565031acd6183486a83f10d3e5b1473148239e320234b35860d2dea14f410a87af262e40c4126966b050201ac41194492dbd208e18985590cb6185c30c9677073e208c35950318a7a08543d782430c2e42bcb3582810f8658a481850afacd60a64b75920ca063185cb7590ca9e33147c046966b0c1a5924035853d0bda40c42bf8555048e59dc3a2861d111e20841cf8f192cd61834b7a8281215e00e44e287b7101e5124b35860d2df20fc434f9668a15f42bca2490d29c4b38943d75207803601ea818c51f011a59ac30696492dea0a0429e825f007227143d79031262e481c95d91f728930e041bf8224a40f1614b3b50e7872e4ac212fd63904bd40c6b35860d2dea0a042f6805d04520a64b0096d904be00e44e2903102821eba818d21d072e48520a0c7c3007227143db877106ba13ac10288b101120974ad1876d02de))) (q (ReplayFast.packedGroup 6 0x2c52bc0d30116315dfe0838440aefb2cec5968eb3162950ce31e9432ae631cac3919730aef70d04baa827f00325d6a5a4cb4b062e2d225cbcba7062e2e5abbcd6e3062e2482bbbd0fb00724252bbac73d1ba95dce511831513d55d36989974ca9af12d4a6b577184fe16cc307576f861a090c188473588f60092307c7350c1e15d412648ab91560e7abb6c74906d55dae6bf8d9718324cdc6c8576985563bdabb3c7470e923742b84c6892e125592b3ec7492cf95d9615581f503de2d1aad9d28f0c2e4a325d0cba1062e2eca047c08f2b655a263a49688aec70194b9d405180a2013c8f7575f83fa5d7abb0cdd12b123642bafc1f103ee2d2abaed5fb2ab94ab683b839925595cd62749734aeb716cc13b57598aaa5b0ababc57307195d561278255063e5ceaba9c1ef03ea2d4c1558b46aea301a4b0044818e6211b424083752bbd373e61584a91b9d0b3eafd82ceaa1757dca85574f88f25d36398846d09020dd49ef574b976207ac612555b88f611e439884812ab615649ef5749841e09faba3c5532d851cd639b872b0e6a1c8cb1296c30a42183a195c7ef065519e633c95c2ae771cdc39587350e465ceaba2d2f7072e4ae2ba1c58520fe3c961cc92b4906b1a241be83db106a20c442688671e4a5a4204bc097012a07a2ba0c063072142d6344837d216a1142b9fc5b304e55cf604f81e8ae774f0c120555baab611e2b9cc02102695a9618c94dc942b083c1088a152d4a27bab9bc4c50931523e2bf948eae3f0c6c75955eb863657aa985d30b2b0959ce3c594c292631394b398930aacf1314abc5561896a5584ab3571b8b6609c2b80c01901b2520aa6ec73d03d6047433294dc8903120423656f586320c6c6bf53eb823a4faab71c92906322752a97c20f041a0844a9756c59072200a62fc57318bd547e1be951f09fd5b06259811d03e601d427c96e310d20704b7a551faa3e51dab41c01d0721102e205865884bf07bc45988cd134d001600283ef04bd59de29585310c1d3ace09f868903ea1d24459947b0ffe21344538eb28f7f33c466782a915ad097eb3b87bf04bd57ae08e81f5096e22cc3ff88030f1e1e7cb605521ac0211b2a6ec13d0d1657aa9bdd37b2ac94f6e4269564a70b4cdc5ff46b38e5610046c684990ae60ebc9c24481ae0a11aa002c7bf2d3e2d5c9068005044740bc56940058f7e2d5c90686b32d3e07dcaf8966910d6229c00295ad2e7253741548cde800b1efc906969f03ee59dc11186012d8a59a443387470bda54841d080c909ca001439587312e5a4f6c18d8ccb13220d7c9ef9715026e075c0a8876519e6531c1f984812e354f6e3df920d2d3e59dc11180052d0e1cc4b9681f72cd221ac453872b13224f7cb8a82c902a233cca6394df07e65c7a906d6a115112d5eb808cfa8d670c4c3df969f2be259dc002968315be23a44738ad327be0c7c568813d0d162d5c56b813d03ee59a4359886b15b21f9c906972496af1d1c0fb93db16ae2a941a88ae2ad071efcb4f874703ee0c4cb3b85ed04461804b6280c92cd221ac43388a710620f6cb9b973905525a0c66f573983ee59a4435878f29863322b9bc7bf063e57c2a6ec74729b95bae25b96eaae6b1a24ac5573387223632b98c6730e0d5c660fb868b0e8a12d4a04886b114e5c62b97c67d2c995cb6106821106155b06b608160ae57562c35e9729916a1b9ab8ec4e9284a1aec42a88c2ae331614358570f896e5c0eabb816f29f949969328cf4ad8715ac2c656778f7e59aaaefc6092bbd1ace0fe874f062e13fc359886aaa8f07ccb614d0588de5c623dfc6032cee1efc56f49a78e7a199435647bf8c0659dc5bf86032cee34ac30686032cee341406480052e1e0a042f68075134e339c18c868b027a530c3c587e510620bf41ed8e7d0f7e1f5cb5a82b0934f180c4d289a727621cc4aa356e38966047427c9403a806057a89ad13507324012999d3332bdd59deb4796770e8a1614002860b0c0e5c0cb8787312a8e56b4b71570bae164852aa3c31f2e391ace45386b30cb6551a99cc06b26715c9e10e88ad0f26523c0b2571d84525c72b92c72b0e62100c33b8658ae4716147f45721808e04d2b8fc65b0cb15c76164830aae37128467a5703ae060abc4c789910a755c66201814f88d211940a78390abef0dd41b88464ab5b57dcad6571784220dd432b853aa9bb1facaa294dd0165246e48c891b0a7526ae4d489ab0a7526864cf89a10a755c56164830cae2720e4a175711897e1262b87c6032cb550165ac8c6118ca40bc62d46b38d22051c3958731109a1f9c35953db83ee0474a0293daae1b0e648dc570b8d125c2642488a50d615c1e2a589c4ae0b100c23d550ba62611aa359c44f2a160fcc15b86588d5f1acc38586aeae0723a4473853aadcf5b9c6a7570195c20aa466c569fad3e2b72951d05b073a4a8ab7fc6bd2dfb19943734d959b2a13e20a5c46b02961192b7dc09d04e55be60eb846cadeb1e64ad056f381a60bee0a382faaddf1aec0b896eb8dce518ea318198adcf35343328d42adcb04fca3d56df843a0932a6bd4d72b0943ae34590eb01650bee1be869105f55b6e09e96ad8e82521ab1ccc5f2c92093a002c00507de58e2b2ac13f02bd58e6b2a8add2caa2a2400286030c0258e42c596550bb62b4c3a781fd0bda2b5456780d3210a2b8427f847b0636) (q (ReplayFast.packedGroup 6 0x1413d945787d25dc26e2c731063e5cb4abb949f056e095c18582e704fe08c433f86770b5214ea0bed3c1096a535ca0485bd10ce09fc3f7817c8fcb4c145834165800a4c047258d5f2a460d041a781f3063235fcb7b903102ca515c6d096730fca1fbcaaa8283293d05969809523000a0d3c7258d5f03e635fc818873d2dee0d0419482ad1a7605946e2827ea6174c2ca4f5523800a0d3cba783411c9620d4980979b1abe0ca46bf8b1715522c1c0b2827f26025e6c18c97470b0a53720b2c13d0632095c2d98277293e00643f9973b0f1e229c0b2948f016552160e7850ea8af35fc6a54dc58bda0c642de869e9aff1a2c18c967d0afe04f418c96b5290a56226afcd7f2e310ca600280c10651354e26194568c872ec4bc48a9a8ad71d24bba43298c861804194856b014e00142f687312a4602e405f85e107de5e146a98a1b176228646d98d4903e6032403a80e90ef21dd44268831242a51dc6e2837b2626556a6a9c3292a46190c2b5800507de5e142f080bf017218042ff8731055226fc5c789c11aa60c6caa38d5f262658e4aadd55b2a15548e002834f0c860fbc00286430c0217fc194856b162a2ce454d8aaf120e242459d831b2bd62c9405c80bf0bc24214b1c974d2ef9537609e88c92e4e02ca321c0050182190a759d2f30a024be2321c005069e190a6cec2ad1ab11e46af487911b7d20d60fa81eb1551190e00293010ad6190c41a4b01a0620aa46b74643814e23b472580b9017e5d44189831f0c851e461548d5a8c8735fc09e81f30c8601d4a6185850f221dec07480c72d6a352a41ac00506524c042b5883527812ace5598b0e906b23b439888352a452ace59382ab15d920d6725831f06260b7c170974f2f360f2c41a8449088e11bc1f997832e1216147598b16906b5d3ca6e8b010b0a2ac4af58b268fd71aec6ce43298ad61fac30088352eaa07ec5598747014e13fc436877b065201ac12a432983f603a419480c9018e350418d8b8a9847129c6115755814e2acc3f58601106a0c4c0fd874709fe21b43bd832900d65d52194c1fb01d20ca406480c7171559fe0fe84fe906b20d42b58005017202fcba88255003e57ca41ac00501820c4cbaa80052ebe13d43f586010bfe15ac2f687312be6592400f801d00b61784aad846b2cfe20d2baac0050fd613d42b59755049e007c00e806900ca1784aad90b2ae9f5e4458d43298e8e13fcaa1886d038e0ca2a91d74f2a4517962f2853aaea33a4c398975d2a451fae3f5856b000a1cc4ba8952384aa093402e973a8fd7001406087ea9aff35fc15797988fd700142b58ab3069e392ca91831f062613d43f58d7f055e5daaa91c31f1c965c643f5c7472a461faa559d781000a4c042ff856b0e622accbce978b15660c7c189800526020d3c30080a72f415b86b709408af4354640fb807501d21decbd0886d2ad95e866ed96db1b012ace00293010bfe15ac398890f15665e2e12a824d00ba5d3c1204ab3800a0d3c58c80c106262acc99b8b40af0f0aac553576982221052bb2c4c10e0d5d8e1cc9058906b2c645748b0d162a2c440698747106935febd08d7eaea75d04236572f822a0b9a4d1c34113455bde6139439855a302a818cdd9055a353a580c1f52f4e5d941559787160115ae316856a965f1a2c18b967c8ad70014818857f0e6223b49808e4b069e15acba797530c8515ae002856b0b1a5d1c4769439206215fc398974f2602392c002834f2f4e0094597846f2f4e0304b7b4b2fa602392cbd3800508ee2cbcb9786892d122c5c574834d2f155d4e18d83192f42023a2c1c0570b0550e631690310e6250e4002975191da5d3eb9680b9017e5d72a1cd0312f4611ecba793011c965da49e08e4b2602029cbca9438ae9f11e42b5858b0c025d3c125934b0086592403d801f003a5d32ba7c601041a5d44bb1974ea87315ac2bf800526024f04a1c858cae332becba98b00a8731cac39180c128725c62bd1d0310ad618b4bd14f01af4a3c04bd3c31b06322beabd2cb19153e0c5458157a3a602392c2c680252ed3023cbb4831915f65e861568d30af3f07ec7d356958e925a52818c62d20615bdea6e874903ea5db4b3e87ff0d16229c57e96f716095e7651182a91391537657d8b1b161e5374554491f92520aa448f579b8e921d1458b579392160aac47b57199c965d94bc98b1715522becb8c8b1aaf330aa469b575385562b92818c005018215fc8189752af2f1cf46ec5031a6020c4c002831f069e392c321d031055a0aa46ec86431afd5e563a380752912071cb745753aea6392abc9d79105564cdc558579195f20aac59f578f87324aca9c9c2832725190ea61873d0c855e361a08d3aa0634c04bc68d4b1a6e1d2403a9030af1b0abc3a293351a615d4e9808313000a0c7c1a797652f162c5c58097532f0d5e2e155874515522bec58d83d701660a0c45287ef293e0d04583576595d22bd457297652f0f1a2cb3e46298c525d1abc1d787165f2cbc57753c1a7825e0abc3d78b055a0aa46e353c1a7820abcbc3578b9a8a0abc6b05783af062cda597cb1105562cbabc4c2a9171d5e06bc08a9eaf0b35a41548dd2af032ed41548b92a78337441548d66a6035e049808dd7055235b2980d30127815e06bc08b3c9c975e147258a9105562a2abc3c2ad1a915e165d98a9d05522e42bc1caf30556) (ReplayFast.packedGroup 6 0x54b60f9952ca85350a4b71580b8e9655a21dcc3b907cd602638b8624a6b30c6c9ac44838bf60d7c27387ff10061fec4268f0710ea120c22758078372029c0db580588c2019c1c9414b8a3e148c0a7814b082a006c1c85803a07a0e749294c73aff631cc56482a9192d2ace3c88ab2aeaf0e34bab98018aee1ce2bffd6250b195ff6bf38594af1f15c4125416582ca0f42bb1d78f20f949febb1927ea45f48ac91786e124615feebfd82af05562ae2bfdcc6b055a2afabfcd4e7054a1834bab57f78caa00ac9fa805d05495fd664c8acb055e330abf9c20d054d5fc60fc97aaafdf0dcc1e857ed83f20db2becc5850be65f64abf52e583f21d34a38836c8f9717cc14987cb29c54b4696892f708fe4b92a71c74529c55f362fd94b72f9a0a4abf5c3f506fa4aa2a2dc5f10e8a1614312888f112a213441c90b481cf07e4a2d80e6970b155c5c285eaafd3192c20757e784965f962b8858cafc714ac2c657e195ae33c4befc2af1a215a0e2979682af6714acba05115af6649742159114afbb147c29485eaafb7109c88b57d9aca61892bebc39d207d38fe71f8f46afab492c2109116afa749242109114afa31cac38f8634ae6b1d14b9a482d83fa20b2be7c11527dd5f3641c87ceab2f16242c59386842f154421080f72b2d01de072821700ed5f2e2b78590af9309142ca57c78b3e56927a9c74b03e23d4aa1bd437217d5f163a587411bb15f0e6128dd5095e372abe0ccc1095e2fcabccc5512f3115ae3a3856a906b07cc41a57678e8a5d9ab8ac6952e29483e18c920ea8ef17eca3b45878d36161ab51c57b2d45033604280cca64313ac99057bfa1960e5c86256b180be5ac2bdec03f1d3959162ba9644af7711b423c540383ee500a03cc01300f10cee04f833b021a0632bdcc05f2c015ede6de8c1f095236eabdac72b0e6211b4bc4c1d709395e061bc84b910bb2174405555ba5ca10848af50f9a1f25e2488150f9883e10ac87c53d3af02556c9e957b3884e109488d57b1a4b20e5c91b57af8aea08ea9f2c5a727ca22c2a11c74b2846188a9bed37d251941d683a96e2a413167c2d09208af5b316c5ac831b18c9316662c8c6116b25514632571b868a5c6abd5d07528815e9e0fe97a6af5332540f78bf2af4f07c45f657a5a45a0e7481a55e998b65a1c6304ff3884a0de27f7cfef072e3fca7f3cfe7203d4af61ce8399257950b633e847aa0eb50b4af44f1381263c4a809c425083641d27f3d0251fce3fe410d9012af471094731517ba39222c48bd4217842e084abd0c54d23c95e76897841f22495e662a4854323c508f62ba823caf2310c40d953738aa24dca944c42b08424a22bc5d78b2006107c806578b8856108483a57898842474abc2d2570856444abc0c42b27a55df631d866eaef7363423c57799cc6462a91cd23920820e5c81b5239873a48e2bbac67b0cea4f7abb9c32105a6566abb8d03d073248d25cdc31717355dae2cf91fcaed343ec0ad91a6aeab4bcc20f92d8aea30e64850574d8cae5da2adbc0892b6d5d2e91283992069403e229847296a32d44ba54f1f8e9a3c7ca214d79863235e260dd5ad201e2e025a4cb4918355d2ebaf974a86531d24194836eae8f1a24b3e4b4986362d22b9ad0cd0b0a3cb2a71c5850c49364ea718d9306362e7ab93c47b2ded35aeb1c8d6aae33107c8a3432b90ce05bc19557098532092ab81c17109525682b7bd253072e48d2b71c74d06dd58e6bbc831b2dc557a63a68622aab7107c888482d905a4d62aa3d2530d4e495a868c39921a150ae3a5942aaa7707f43a784ff26de222aa91d42d2881518e388832e97c30c7cb968be097b70c7cb9681510b0e5c545ed545785b20122a22c43b08f52d46baf81f503de2d42818c47b080a11e26e6c6bd02de36626e2c6bb02e212bc2424d99a8c61ba260dcc1b062a2d526c9d4e31b2535de5d483151aed35aebb9893a96032f9c18a8d98919b2c0415790308653233435740e3800a038c19483410bfa18b4315977b04fe4d2c13b49d182e24f32359c057044d183e2f0827e850b27442fc8d7282fb0aa46b54165a99609fa0b1c07502c5038e071834d0009038e002834f1c96183c0b281f326020ca4002831f068205f4580873d01c65bdc6a58da102de0a143f987f50fde2134437879f116a351c9e093631b7e371425184af1b9a1acc1f49783242a36d26e2c1f3260221bc6a38dc527814d8e25b94449b8b1cf4a2b4d478e7a4d8a071c31f068207cc476873106360aa46088d3d2bd6356c45987fb0fde55dc6e282b7022a038a0bec005063e0d040f993010bda0abc3a282ad20625bdc69d817d2bd212dc08e953a82fb001419493010e8a07cc18f8341055e0ab469d817d0bda548ca9d84a3095e351c35983e92f063504a13c0750b0a1a2409f9426aa7705bcb818199056e1e5c9a897352f05548e002831f068234ec4769301065204546e287f30fde213445a9457094612bc6a386b307d25e0c90a8d4081c74d441869783026e13a4071545786520014ac285bd28ad183e002834f1c960594ba7883526025e6c002831f0682183c58b8ab115ea2c2c18d88b32a760a12307c60f2f0e2aa2142c16f0d7a0d6c2f687312aee527c15b828526a20c34bc181370fcb13a434493b28c1f00141949301063e0d04bcd88350fca05f4a91827f0b520fa430755238652))))) (q (q (q (ReplayFast.packedGroup 6 0x43327c7c1fb2cd13d463a893fe9e7f001431a4f27956e01d45ac4edf8d36566a756c4892e9939e61348c809c4b0f748104e218a5637e6291858c8e130f741c8469f8912105231bc2290549169e98d93528acf0c6434f43c5862a0aac83a43c3895e5b2a1abc01100865182103cacd055e326a02ac2832c51014e1e2805305ca06da029cedf078a014c7da962b05ca3ab2029cedf00aa3ef4c358f270aa201044e287b7101e1dc43d791750f8602241e283571ea2032c10382e51d5a03d43ac805700a60f0c2d39631274e22c47898e530756568c193828d07b652fc38443c59dbe3f0c2b383c487870f0c7c7456786ae3d447e180410aa201547de80cb03c207940e981db30d63c9c4e287af0fb6398c2158ead05be3d8c17594cd1e7e00247124563884a58c21e2cedf0082154402a8fbd1cf20f147da8e8b084a57121abd5bd1f3e0b6c7e18325883e398a02ac5631f8601547a895bd05ba3b7c7cf8ead0842398a02ac055014e159c0db40558c6e3c9c73c8edf011200ec2d085631f86152471080cb03c207941ab81d303b64d7c3e193af2c520c94193828d26ee51343db877101620b847b182eb00a92f7e38183d08c6f159c75680f5078e39e401d85631f860f1c73c836506c2532c7c780cb03c207940e981db05c23b7c7b18f3f05d661bc12c4567ac26158e2a480cb040e38841b0835706ca2f7c20f8f9f2b7a3d4431e8edf008218dc79394cb078e3e3c73c859f01164ddca2687af0f6e1b6436f91750a3a1dc470e85690ace158c05680c91bf118de76f804117be10ac756841f1f3e56f47a88549019616844e287af0f861f6ca5c94cd001618dc13054b9819607840f281d303b60bac16f8f6297cf1f6c103863d01ea14743ac821f29992f7e7318ede975313c4a5c460f97020d3c3074b558a56148c2c9460f97ce623c5ef8bb5153e0abc5f18b8131262d5425a8ba926d621a43cc9509014e183ac49c34d1701559e2009566b1231944168588f953e623c1f78be2b11f0abc5da57ab855e5eaa5d4c25704ca4d145d4588d86660b42c45c2470c520a92a84d50906822ea2c44c08f17c5621e2a8963084c7011413158858e8a1ffc40088a711226026c0486b0b1070d7409e87a6b103198c2e086e29e471d0c0b884af1e4561fe0649586aa7b510c0b7953cb0fb4084a8d573d84de0274b9e587b855a17cc796c74b1e5a602abced2892f3961e6ba68d8caf9b03fcbe658778be20bea857d0af03d161d6394846cab6314bc293858c9837306cad857a18a865e82c39c5290a421632bf9c20f2fe54cce1b287550c061ce23d6c2c7061114663a4813f2666604207cd3df0c69015601c82130f5e1f0cb14828b0b42152c3d988810fb64c5c3dc82070eda4db40f6873f01f2089c02a98730f5903e628c8567058221e407c81cab0e719049d9587181ca02b2b33d6670f6d61be2cf9377007238ec3db82ad2ccd61b616f824cb0d709ecad5586987ba597296cd15308424b62b79c1f503f22a6a7dcc5fb2de53ba67dc8ee88f0b1e14091577d8f723a2a7dcce6309da106423d8fb89c4b0a0c71254ef883e58c49fe977ca54f4acc20f92a6a23b53bc88f841f223953be215842124d938960448e250a2614443e2c7c504c138964e28e250f5e145c3e182609c4b38944e248c5ad4603748104855896a07c4a06470b89562312384c4ad29dd113e385870907ea113c242884b90aa212ac33c3650c161ce2c32c2db26a1618e2b7838c830b06240c254ffa9fe1b9ac30c2470b29525e37394972ed9617ea4b836ca747560c01e80f52745097e18b825eb0bb10847d6585b8ade3be2a7cc4b729f24d8ac2cc5550d01615e0d08134830b06140155737876a5cda99ac31926695266a4c836a9bbb133c6ee5855808a06cac29c1d9094161462b7846ca8eb062ca3a584f89961262996d0ad265a483a365c6cb0d9e14eac26c4eb09ce13946f4846f1bb95ce60089738b09715b4349853ab09358b42958efeb08f10947db45ad8b5616b424c4d99823a3662c22c4531ee9610e1408ec28b87167cc1b931b0b85610600d8134b06b13ac2739834b07f139c272983ab07b139c274863b07ed60e627384e9083e18ecc1c93a4b0771b8425c5839a82a0fdac1bc4eb09ce167c1d24fd79fae3a22c1ac08b074d578e0c998312bc612eac19c193097560c627384e901ee0fe2c17c3a722ea216a131c107005505ce0e7846681231f0c048826302e61d62be6c6450581533e20d8e6288a34334a678450a7a312d49e8570d81a65f329f2c20927c940860349020a6074c0c12050dda19e0e5c86e5017a02e0e74b8650218af60e4280bd021072e405ac16c69708d554ae19b952ab057180c279981fb03e0a82c14c5290a42164aa7ec16f29fa527ac13c6530c9e1ce2c12c6930e72194c2365823883e4732c10c425085643f2c0fc0d504e960769dc856f2e8201a427956d7adae0ac2c0dc571047d606632486470e71605e121807eb02b09149f158138d7612ac3715417824e04b49fa4f6581a6505a7b1cf651ec607a29ccc74d10ae4e64abe54d586de071c3ff878f2a5917960fc831529aa530a2eac5d50bc950fe0fc943ea5074a0c20f9290b0231a24358580f9cbe4cf470e543fa87e03b2c06c2af2dc5559609f86890e920dbc3ff878f109a229caf7956508461ab2878c13f21e1) (ReplayFast.packedGroup 6 0x24c427e887f1e5e14fc6ba8867271622e42b0939b0b42214c51388d709c21d6c4a886bf1151264647c81fb0aca26d44118a1f0be623b4bf785bd285524c647c81fb1046287c3a58565136a17cc47680c7094613f4797961d10da1dec1cd80ec904715944da88f9018e21fc513835f06e20dd4c678a0f09c2132c26a8951142e286c0f6817109ce0fac506882310ce20c43b283db026e0df4509846d0d06288c3a3893113e20d244c84a0fb182283c43f8a270bba23e442c97ef07de285c0538a1b03f612944b0895102e23652c60c87f144e177447c84db10b25fbc1f78a17014e286c0fd896112a205c42548d9490ff21fca32895093ab598445f49618182264243fc9613182288c39e98c3319e15944da835f10fe634450d98c9118e05bc4ea58c989d60fa450658c192c2630c1ba837313e251d450b817114461cf443f8565136a0d7cc6784e7118e2756c6087a712526324509492986e20dd46c689d5027a24a2c61c37306ea1af4c6158d1b19e288c39e887f0aca26d41af837306ea13940f884b52812219c43788792b16630ac67c565136a17cc2fd8a1f07d62832c64c13f125163062b289b5018e23e24b0c1eb12511f563ea896112d957de2f48990aae7130442c5563814e52aaaa5c93328ea248aa2fc37106ea04f409f942593ca503e6c68a5889ef1d1c27b52b586e20dd495a841b25554f965408a41150624f4a138a60a6c70dd40988442a0df2a045048a4114de2a0c49e89ed0be21d141ad817909d6032436081f32d5525864b08a7a9ce325246c6895c92c312a4537485986e60dd473847d58faa12bc25a8a648fab259425389608dc71b8c25b84b514911b8e4ac84b112c9198683789588acb62f41b98375141a1f543958603143e264442c8499142e19844a8856507a216f42f48a270e7e1aec25795630dd115963ea872b10b219844a888f90c0626443718a1b069e289c05381ed0ac91b8e1ba83730932285c0b881ed143e1d2c254940910d21e6437180a72b391b8e1b9940f07a119861ba83730faa1cac42c8499142e23e44c880c106a60f4451385bd0cc2286c0fd954a8cc321643ea860306e6287c47c899101820f442de8353144e1c8cc5e8a0d2ae21b8c3308a0e90b323e43ea86030e62634c25f8a1709aa289c26b895102e2133c50798c910b2509450985012bed216642c87a126c521fe1b883750d161a244ea8d8d14251f569f2861111f262f4506828106e60fbc50d81fb28be63041e880a7132203044a887d5144e55cc25a88690f32633a3eac37306ea1b5c3ea84a931a11f560fd80c909f221b43bd94c901d2635c15885c90faa21fac6bc371319b0e6495b58c18bc22642c5fc131088d55ce9b595733181517e1e4945f28cb0d344c8545fa7ca26444a883ef14360f2c1a78a2728be4d14c6653e5b17a283447c8a1f1322634ca3285bd0bd20f2451393e50dc7287c39f98bd141a23e400f801706ea62fc4a898cb00f624a450b80750d7612ac9d095630cb61b8ac5fca1f0e7e62f4506837306ea12dcab186e92a5262faab1c5f111f222fc45e8839112257341cb861ca8cb634c2768a1f132262f450685f109d60d9429b853306e651941e884bf09ae13542838a1712a2289c0b886bb0e7e0d0413f89f10daa095c1ad8739065e1a0cab15465932251941a78a26b1ab19f4220546591f2264406098d3014e63242b2d8bd141a0a04c668951143e23e42b293e5941e198400f801706e2585403d90b28cc311bc5118929284e284a2b2c16f0d7a0d6c39f85f1019213ac25b94ab28ca53fc3cb85c10fde20c443a8661293e5154ae6856527c9634ec5e83f0b1a339c450b58cfa95663361a089f0a6c74d8c494540f83f6287c4c8837306ea16f42f483c9144e12d4a07954b317f1ad4c5f58cb898662e2a17d42f142563260f98928b18f11fc838584f86e60dd4363984eb18b1334c5c58bd8c1a62f2c61c9f10d7651d450b58c1942e62e44a858bf8932285ac5ec37106e603741f352a986e20dd496e83972552108489b52dda5ba10848ab52d5a5aa107c97658bb81820f42837c915003e005c471807b00ea400c20d8421200d400e1ba9003084e41bac5cc1812a2562de1b883730bda17c41f38a2ab16b62cc49658af86e20dcc06380c9315d62ce1b88375027a04fcc58532781ba4c9aa77c54d29dd62c64ee8d8d148962be5159327137162b635d94250e7a1994b94c8532e5162ae329840e87fb50541fe58a987d64082c53c013002206940c658a589b6111ac51d50f2c020a92248c7390922626ac50ce6323ad627e2ab9674a50f44ac2109286b13b3a7476b589bb04e1052c4ccc7105523252c4bc453088d62562bb869b1df15296a52947691571d2c2c288aab1271804bdc45a98b5216ac39c588f827a0c64aa4586f92f223941548972ad97179c2eb853aaceb4ec429d85af054559a638f8658ac272ac41548c10ab8b02e413f559b950e2d841578b68aa13192c20a54cda3ae1a9c8ed54bf99f659d469554b9855e323aa53d15308564bca86bd0d7083e4382130c2830b4257d40038260a8c322042e44fc38b5e3f0a73cc5311cf1482e8f682832415513631e82c2a74f02d4b9c535f8c06038a63ecc95062e31f299fc2db23c93f0e9e28271013a0a927ded33f2b053ed6853819321fd0e56b51930d28324d441ca4f9fa94e)) (q (ReplayFast.packedGroup 6 0x82c147845100ea24341c2890e88a30dc41ba893b12720e162c2974308fe4aaa147c37106ea418423f905c841724145348933284e29aa0ccc5370a4a14cc296837106ea24bc52f890314ba295403a8585318e5d0a0bbc5370a4a14cc296837302ee0df44978a5f1206297403a858520d105de1b88373254503f603a81f327e603f208bc3ef1501013e018804f14f6244c1f783e912a211bc9f2404f8062013c49b8a771212517c07981171e5e29cc1f58a370bf627042b2831b00ea5ad20bac31b2da9045e39e81eb28be4ac41b8837306ea045c53284c52a2612640b481d70e521ad423687e514b1045e39e81eb28be4ac41b8837509ce1aec0b881cb2d5621e44f28689281d03ce06480c71e05013e4a8837308de03cc26783d107d20fbc2de86bf03de013c08b931914fa24e4b8f8a5c822f237c487971f120503ce053846f07de0fa435f804f01e6045cb8f893930fe237a08bc90f30fe29f2079c90330fe2972027c92b145e5c7c51e404d86e60dd4aa54031809a282401887d5009e1afc25a874103e25024434879906e60dd499b831b14d651d42628a052f9e111a027c4b50e8207c4a048873100a21a444e886710a61aec0b8938f009e045c08d86bf06b24cdca5495610dd20c6c46d80f3019a0384c07414586e20dd44ec8d8d145d03ce0f8940910e613941b88375261e620c09f887f13d5013e25a874103e2502443487992e0501365048031096a1d040f8940910d21e6443388530faa106402789330d7605c49c784852e0624ec3a081f12ac200dc045804c809f0dcc1ba9475098a248c223816f022a0662026c8d1096a1d040f8940910d222740c780f70246508c37493410f021e0c32e859f107a14743ac888107f61a1c0a2838508a20862018c7d506ea00c40ba891480631f541ba803102ea25a2018c0310f1e21acb54403194121f541b88375006236349f9817509ea257409f954900d611e447c40319ad607dc3a08375009a111c251940910d6229c018988f09ba2522026c1150262058409e8948806307dc3a084e506ea1f9c02680f302ee04f4345920f215a55540b086ad041603d42a08561009e04540189347088e1e0425193170fb61474a0495f5051e219c2fa958a82ef0dd44a481758262137422340f38c7e1974356404d8fce07dc1b88375009a058409e8949026201be1cc9132809b07dc3a084e508320dd408a8031088e128ca04886710e6013407981250f021f6c0ba8a2702f205dc14788d500de1d62147c68b241e5134356417586e60dd4a3a84c9129a234c4a481751f125552026c853094600c420c837306ea504c51394750992253472189492b161ac490798832aaa0a3c2ae80f5009a089409287870f81289ea9c89e0941350bc513837306ea4f540b8816f14de51d450453d5927a07dc5418747285e128ca04886b114e1e3c3ea837106ea530408a93d529be36344f6988f2a730e7485654df89ea11e2a60c1f70e8e128c9f4542f927a208c54181f70faa13d41b883750882111c08a96a910d61e3c0b083192ef627b2411c37106ea04fc09e88228fab196c3ea893d15065aa443588a7128a4fce18d86be928b1d1c1b883750d5a537c48dc68b10451f5632d8741123650bc3ea8565128a4fcc48a8e4306361ab4456886f2cfd4fce1b98375266e12d4a11831b0d6a1aec24c8932928b0dcc1ba8969096a508c35a86bb093229aa3eac91b285e196c27a837306ea251424c87d50d7e5d7c9f9886910e6227440294c1143629aaa60c8b314360c6c4994e718b0a27a24a2c65b09ea1ad44a295130faa508a721c37106ea1a243458e70928b1cac35a87290e8213941b8837306ea05a40eb81d908da0f9c72184b5122a25a44a2895d12aa07dc1af813f0d122672721c6b50cb6508a4cec5fb1c85246e32d84dd29820d34c5c85370a4a14cc296891b133a07dc35d940ca98362e4253834d1339519652a8d8d13c150be21c8950a8472154a0681f712294c662f897aaa5af1d0ca1f52b186b20d7c2b289c0a28b0df4a3b506794ca51d44ff4fd38e9a0aac3124f2f8be217cc781ca37317a27026cac0c911fd298652784d312d1289e26e84db12d9288e78197ec943f07bc0b8819894371aec3a186e6942f077439c4a138082154466e8fd28fbb0bac3ee97cc941f4c5c3594a0d8aca26e23eec7dd26321aca4f8d3551c3926d68da839723ad26461b88375254e0e5c96b841f25e10ffe27484e707fd258600f801700f5254600b801f126301ec47c49298066184e2a58613138923e61b8969d0aa223e485985250a5a0dcc4949067138a1ecc440858d090e184410c96c892530dc4b4e90b306e60e6494f96150c2218bc2af92b091f300d4020901c91db17cc2f88a3d11af62f44e446b38ad21aca454d14522aa108496d487f9b1a297a411c9ed1b1a298235fc87f144e15944da835f11f2031c4118a1f11da1afc05388a910b2285c27388d7143651944a881ed02e20fa407594c1141a1dd44948831285d235e43f8a271152216450b86bf014e15944118a1f136a23e4a9c84a912c22542454c6bf014e208c50f88f90aca26d425188a92a72286a35fc87f144e1afc50d84d52fde21fcafb8a26915321fc26a8a268d7f208c50f88f90aca26d44c884a32a7221fc51386bf0996285a35fc8f90aca208c4768a1f03f626d42f984a32846) (q (ReplayFast.packedGroup 6 0x27b408b896d051e03cc31f803114a20d6c27287470cbe29bc0bc84a509ee219c4298875090a1ab452098bd06fd1ab625284f710d6229c2fd89cd0aca0c5c20f89448cbf051408b98c512d915862fd85f314820fb45404533862e201a1bfc37f13990a3e1b983750d6a1b0472d8a6e822f00c40a280f302de0a3c528811714f64fac49e437f8bf617cc52083eb1501045e0798145051e14cc1bf8745022d14ce1b983750d6a1b04b888a6e86ff0514147837f07d229021bfc145051e045c0a2828f122613ac0798145051e18fc1ad85f102de07b406493b3104624f2147c18f06b603cc018837106e60dd435e873d051e128c37184af096e0fbc52384df11fe2934a89849907d2075c0ec8729145662bcc5b846d09d621e4b898a44851f0a3c018892d051e137c079873d0d7a05bc1ad803103d662cc1bf89b90a6628ac2b080c711fd158698783e9149114ce275899c86ff00c4c5981eb01e662f42b28a2b02ea13ac4018d9503950a3e079873d0d7a14dc2928031028a1a0433286e7116a23043f788052aee0adc0148031031e005c09a86bf2daa0c4c1734145b09e0d6c079803108a214cc27386c102f205141bf83ef051e137c47f8a4d03da03243a285f1316a4eca147c4510a660dfc1f784d5095a58540c78031051d0dfe1bf84d98062007c00b847712610dfe228835b0a661b040a283ef2c2a13540bc84e70dae03cc00f801706e20dd46c6807b06fe199c32f856109b2238a333c0f3006223fc52689dd070b1d141c2465f803e005c03d835b11d2158606481f300ea15044f4813d063253eca61454186e20dd42c29743083641c226cc3730bd262ea1bfd61509ce03cc018892d1272158446888df0e8a17c438e80c90b0a20dc44892b510ee515430e837f0cce197c1d1875a828b11442a083e901e600c44aa88fd09b20fbc23b892b1476112c3a28585266a05122a0c53308a203cc018801f06e2150451584ad09aa0fbc51d96152e864d74954454187d2114226fc0f300620dc41ba84de8a6703cc2998a690e8a00c4523845106e20dd426a83e9120a58545198585256a0df452a8d8d13c24cd4499453387de1142296c73108d90fd61fa955689bf1a2434598b0898f0dc41ba86890d165192228c03108f62542079c95101e605de018847a81e70fbc0188a4f2c2a03cc541817714d6632c4b484b7097e0a3e0148017026a4aa20bbc0f3150614dc29280310d025854527801f06ea12ac49d817725524d7436d890e82ef007c00b8501126103ce1f48a3d09aa55ccb0a8a7d11da007c00b837106ea03cc03d89eb1b1a05da079c93b003e005c1b8890f00f601d40798173a0c20e5c83f40f3921e07cc064813d06ba55cc53584e70062293c2568969069628140bc93210eca11fc3c5948b200500c635f80f31276243c0f98031147a62f44e482a902e629dc1f68a7d288201d40ccc8030efa215a0b9c0f3006211440cc403181e6243c0648031033229da018c0f3121e24ec01884c714d6007c00b837106e61d4c268817314be01ec03a837d051e416a0ccc35901e624ec01884c714d60dc41ba874f2d0e35ac6c684df14be27444b440f3833203cc018852d0d5e1504b54886b114e0dc41ba8d8d0e8e1f5409e83190a66045434586ad0cb662923eac07511e11506018819901e60dc41ba852d1b1a1504357954507d623c43a3837313b2136c2ee83d10192029cb7446af833203cc1b883750a5a363446f8561122e1abc2bf8d6b2f3d1abe0cc80f30a82007c00b807b0d5e21b43bd88df03f61f54c5e8371123e48e23eac8df00621d441b9892b09b6177406483d1014e1f9407546afad523e3c46f45418d7e1f541b883750a5a36340cc80f31ad60dc41ba8d8d0e8e59fc43588a70a82196c22381150d5e2484b9189388d5f07f41b883751b1a1d1cb498137027a11b473886832d29150635686af0d1639c2299c1f72d2514b60cc803106ea11e426d98d483330fbc299852d0a8200c429285370ea613440b9892f14ba16144b080310ea613440b99615098e0dcc481819900ea41a20b9c37106ea11bc0b9850e81e715040188a59126e0dc41ba8d8d13ca0c6409e84c714ca24240f99673121203cc27392b10eca05e41a289fe8fcb4d7c31a4541889600c433e854100620dd426d84790881150622587e5006213442a047e5827e1f9435f831b2d691f963f2878b0f2622b442490f10d121afc3a4831b1d4d1f96018867d027e0dd49f986bf2bde0454c5244c7898e216226fc4df06ea19f4c5f454190b2007c00b83ef00f658540bb85408fab136c01847838e8a5f6231fc37106ea1a2448d45f586e60dd443a958b0d76419a2b0c5370a4a14cc296837106ea1a24345892f1b1a24822aec1fb27ed134e25a93e681fb17eca8f404f84164ac4797858510ed00c601880fd14ee013c4b2813114f61cf41ba84dd26c6111c32d84c994ee082c49b945f06e20dd4484847903e601d46c6808d06322792105c37106ea1a24345942481fb013c00f801700f623e423784c904162454471895d01fa0fa44aa420b803e005c03d88f908de0fbc269820a8a830fa449544c9803e005c03d88f908de013c1f7841914c2082c4b44451921e28f406388d68417632c105845081d31dd40744451869a0fa44ca43858b0a4cd2105c01f002e01ecb0a817786e20dd40bb819906fa) (ReplayFast.packedGroup 6 0xae409e82f502ba072c8b28033019916464d9891d0636271a0bac175069a250a0bac9c3069e272c32d89b30e9a07bc0ba89bd02e212bc35d85912dde53fc45f88c1006e029c3fc8805271e52a404582af2e920d042de89b1261602b49d688b082eb26cc4e1834f1396196c3a685270a5e13644d886bd02ea1b9c46088052daa0c4c4b9858d1d2505d626c89b10d7a26cc0f7874d06b212d44df83e9136e271c27585f102ea26bc345831710ea1fec459417593660d64108820d1dbe26ec34488750ff605d448e4591895e286a2b3c0a72e9115960f884b510e6528226cc18b09b1158630382a68a831d24a1f43db86fa20c442483db0e2e5a42014c0292ad914de2b88247278d14ce22994e68a4b4d749a5805b00b21eea28ec62b0c62606227bc42708424a1226fc4ad096e12cc70744d98422083c369833e899307bc0f688f6898f054434d96b92a35114665583d5a9722b021d1d5ed06d10dfe3a7882c86eb09e4a954373a0960e5c82a437187320e7493d434b848e1642105c62f247105de28083d0828b0f9c1f8411780f648e2079c4bf0da9007e2f9801e80df08a4125404f90ae51f445c404d8fda1ec2018c39d242500a698a8856803f0874149401788a2045c02780310052005c00f892d124601341a584d507de04d448a9615095a4aa200fc11709aa0fbc26c801f002e01ec037837106ea363408b957301e600c401496150cce05dc1a58135028a04741058a69121a12b403a900684170dc420d974282ef013c0798a0302ee23d2037c117009e03cc018801f002e13541f7961500f601bc1a589f9140623d4491817780ea1502037c4d9003e005c08b807b07de585426a837106ea363402780f3006200a409a814500de24b40268939095a5d0a0a2c029002e04d4330406f8cce0dc41ba9003023a01ba08bc3a3022e29ec079837106ea13641f78d8d127a2a044f683851225045e1bf804f028a13dc25b8565022e05141f784c702ee013c079837106ea29a426c85f11b1a01342b389e0822f03cc0bb84eb0e7a1aec29b852500621a041bf8665028a12ac29984c7302622d428e811707aa21d4345820b25da137c2b0420b81e614dc29280310d020dfc33281450956131c1e48eb2828b131c1bf80f30cca1cf41d1817709d614dc29280310d02013c1b8837306ea27fc958820b28ea29942559813099222d42fa83d5028a0f2496944c787460dfc027837306ea13dc255906709ee0dfc25586dd096e03cc332873d02ee13ac29b852500621a0402783ef2c2a15942638a690be216147ed88768acb0dcc1ba94753196253227bc37f01e6199427b85370a4a00c4340801f002e0dc41f7961500f65d1428088f88ac303cc1b9837507de1404b0a8e7125a114ce7e085011fa114761b88375254e140495c44f786fe03cc332873d074605dc275804f06e60dd44ff92b1041651d453286bb0dce22ec45a88a70bea269c2fd89c10aca0c6c49b44df86e20dd46c6803108ed132695c83c9257d0e8e27a845082ef0dfc07983a302ee199452084df14f505de26483a306fe14dc29280310d020fac0bb96151321137ec5e80f3139a0fac4898a810b0a61ea264c3a306fe013c079837306ea29044fa8a370e7a51d425884f7146621a435d940687470dfc29b852500621a0402780f306e60dd41f783e91476585452089f50b0a1994a3a92f114661404968437f809e03cc018837306ea137c4fc8a5128ea1cf452384e70d760e8c1bf8a2b317a0fac4dc88ff149a0ab42f9858526490dfe079803114a21cf41ba8373009e27e4a3a8a470d760dfc01883a306ea0dcc02789f928ea291c27384df01e60fbc52688ff0be2161499282af055a28321bfc031009e27e41bf834312b10dfe018837506e6013c4fc9475148e139c0798a510e7a292425384f710ce1aec26f83a310ea21a43cc88530a6e1494340818f271e138c1bf43a386b20d7c506437f80620dd41b9804f13f251d452383a3094e236407983710bee0f5495c86630cba1474b81828f90124d220a2c37306ea4b0c20f92ce822f0dcc96785012595013e027803106e20dd426c83ef1b1a045c333892c822f013c08b837106ea13646c698cb01e60a3c35f86bd2c7205140fc81f511bd0516332873d06d6525c3ff84ab114e131c4d3411781e60a3c39e81170062256472186bf122a0c6c0fa968b134d013e027811701e60a3c4b2803112b2199437186bd2845013e14780310a6662e40a28a4914ca12ac02741458a6662e414780f30062132452384a706fe27740a286be899303cc147873d0d7a199425884c88a67128c079828f0e7a1af41ad803106fe158426f8a4913ba1394299456189461334079828f009e128c35e86650e7a13264ea86e6828b0c5cb40404f851e03cc332873d0d7a14dc2928031028a1a041b883750416299427381790ac251440278a7307d628dc31f83d509924a9a31fc73d0d7a0d6c43a88b52dfd013e332873d009d1586332873d0d7a5ca21fac3f510961c2a299c5611456598440188790bf626e429985648ac362f41f589b911fe2934c0585f327b10dfe1b883751b1a00c423a8950851f0dc41ba828f1b1a1362147c0f306b6051408b896d051e27b41bf8a7b319629bc2b0832307de41bc489456189ce18fcc5e83ed139a2a042b08745118e1e5449e8823063254b4489437f828a)))) (q (q (ReplayFast.packedGroup 6 0x54ec4af49618046256c154895f869a263a4aec02306be08441068edf1422288434493d91f1d256e1a688e692b3242c538844f2a7628724aac4b527ce2872485c95507de28e44ac844f14fe259c4ad8a6709b2280435e816f143a242c4b381ed004617ec275835f042208343a182f510061fec7838875026e1a0c17d831113cd256e485896703da1aec2578a1d1e46526c05385bd2e9226924acc3ef069e26924abc023050261ba4aac34d07de26924a9c1db03a6601a033c0672bfd254647481b8929b05ec0dc4949814616e4139494787d2327a4a2c0db0055250e18b976c927b05c4a0996d32da924ee0fd940a92730394019966726ed24de80e803523b224ce74e91c09263302c60a8c1d1f723082074c0c9027e01d41ed80e8925f12f4237850f039e54ca496c1f300ea24aea0f94e2869715c41a549238ae6600200bc0172ce9248600b989e923f005cb6545d5802e175248ec0172a29246e00b8e7884c7005c13146cb802e1b2a48bc017309503e600b80f8830b005c0c24915802e5fda0bdc01702f5244e00b9596921f005ca0b490d802e51e2484c0172ee9241600b8be09207005c5ed4901802e5d7247fc0172bbd23f600b961691f3005ca7a48f5802e5602478c0172ab923b600b935691d7005c9d848e9802e5362471c01727f1237e00b93de91b7005c64048d9802e4e1a46bc0172621235600b93128057005c015453b802e14ea469c5852afd122e329848b082d233e37085c891970a6413f80048edf233c370876f0ee62224443866f0a36232a468c34906a6252a45dc37d2949224e0ed8a168d7f07c435f487f855e4b9243bc7432fd9216620d8a1290af17cc7e942cf8a720b3a331c4030cc51986349866090970434c46482d8072224a2b1c54d0ac5208e2a897a0900f1514b1941fd83fa5bca3f6c1f930191f5627693328f5b05243d647c78e9e5f121bac09906e91ec600b828100464fd23d0c31929b91d6e09f93068e170d74b5546e3adea5d8236ec1f127d11b6e0fd96e08d7f1d04a6b46af895e5bba356c0392b6d1a3e18d9688859f1a5416746678e925c8a331c52b2e6519862958d048cbf192c74343c7878e4bf232ec1eb1a8d18fe18c94c28beb0c54ac445918e923fa22b2c1310371113e011844f05520ab450e444faf26008a226c99910e63b7cc41898887eb27bc0b7894e867f0fd425a833e87eb257c2538962867f12bc53143278d6a1aec35e8a1485f71fec9c5880306be031c0fc88b905ee072a17ac7432fda52a447042bb8076568a0aec1370611045e053815c819b22443bd820d0be24de4312806b29b5008e066811700460aec1f842ed8d7a07f41ae84e502de4dac25a88672d021fbc3b282ed06590bce19382f305ea4eca15dc20d041e4d6a15cc0c9287d087e4738993134a263c4a089ad0e9a07e4a3894a882c31054454414f83f24c6208bc0dd0c1a5fca011c0cd041a083c32a950f26b60a7c398952f0046045c26b801d0e56354c0ef80c50e4617b429c80272ae2058420a82bb069a0ae208bc6550e6254bc107820d053e07440ec801d002a135c1df83c1037258fc03d974905be001448c89892e960c544c74023819a1954398952f041e083414f81d103b20314395872326b6543c29c8027003a149c0118535002a087c0a783bb097e127428793bb08a60efc1e097492d86001408b414f819a1954106950f041e4d6c14f80c503a21cc4a97821f03be07643958539004e00740a7849f082a0aec17d88fb121623bcc3b890085f7033432a820f041a0a7c0e8814f003a543c9ad872b03b258fc24f80c50e6254bc10f8211067e17b41fa84e9089a07b417d89d7145227cc518835d0d22051c0b784ad0d82113c9d942fb8a72009c20a82fb13be276c25697ea889b254c17d894687eb033432a820d2a1e083c9ad829f018a0744398952f043e053c39581d9003a077c29c8027093e105415d8211067e17b45168a4312b6294c256844d07ea0f442f48998889b0334106820f26b6296c14f80c5014e561c508414f819a1954106950f041e4d6c14f80c503a21cc4a97821f0bda14040a743f58aca11344a3894b12be255c1fa896a889b11344fd89cf13ee2804503835d0d221cfcb8e444d8b2216f422689e714ce29fc1fa8a4a889b07b498c8a2502de0d6c0f684eb0d7a1cfcac288bf116a20e40e58875089a57322c8d749133626b44c4899707eb1a441fa456592b607b42b297491331159652d85bd2632284215dc7312a41053e1e58539004e14bc1e484bf2e9210540a782b99312264c17d8998843f1c8cab781618bda0074293820d002a11bcb61807b049e25f44bd82fb12e903364c380cd069e272a066c0cd0bc20d344a18341136205bc10f89bf096a5d2405381612b39087e1f780cc82eb450c20f913e82c31e842b2415d8b7a5d22066c34f13960d344a1859102ea270c1a089b1019a24740ae89af063e25ca0aec9b303de22cc3fd87ef293e55dc35e816f0ffa2274401879f0ffe1f9c3a6820305720aec09e815d023605840cd86e926820224b14932f0f8e1a3c3b0821f05f905864d984b5032626fc1f489b730fe23aa0aec9b303de22cc3ff878f02c103364d981ef11661fec3f7957702de200c3cf87ff0f1e20143a683590422080c10682e70aca04544df819507d226dc48e84eb0be2562c341830b135e) (q (ReplayFast.packedGroup 6 0x6760ce81e89203240420d842522992406b8c915a91f7027c0f448558d7a215247bc31f120123ce14c975a91df42fc1ce83971fd65ee485c4649aed24072323c68111da191c324862d0c6613b2476d7e30d0107562a5821480cf075403348e983aa248a473c1d512a114960ea85248a3b075428e45a983aa16a2248c1d5092123960ea989a91c3075485748d183aa5cf2445c1d5312121160ea9866904b0754c1247bb83aa5ffa04bc1d5012d1ea60ea98268ed70754c0c476783aa5d5a3afc1d526051ce60ea96248ca30754328472d83aa23b2085c1d502151c960ea88e88e1707549db469183aa4cea2b3c1d50f7514d60ea87668a5f07549e143c783aa0f1a278c1d5104913be0ea932889db075439c41e983aa07a226cc73d2df913260058003015912e60ea820d0dd61bd42e993c30a7510fe42f84b883ab3e8c0ea8ee9087e3f1c26484d8887f075477484ed087e3ac2276c1d51dd2512c7d0842109b3398c77144c9883e10ac7d093911d61113e8ba883d10890fd617597cc868f0b84224433f9efa0eea0eac4ed09e211e4771855103a90c9e2538bf083cf18f408b41d583aa10647bb41e3956a2ab42538aae83bb150c01f837883ab4f2427784ed068e0c9cbdb833f03ce078c0ea81dd089e0fd418d8f62889f0d1c19384ed09de30fa19fc33f09da13c417184751d6258ac771444d801e61021fac347064e2f221a3c41b067e3b6c2138eab29223e8219fc7250e5a128c1a3833f0e0d0d1e19383f5068e31021fac4ed09de137c1fa84a5095631421fac4ef09da137c62584b1188d0cfe1fa841b089a3bec2278429067d113e2138ec0889b10947d943f5864e0d1c62085e917fe0c9c1a38c410bd213bc1fa84a91a190fd61938347188213b42f48d0e868f0c9c27684ef068e30e461d434789da13bc25a84af1bed0cfe2128ec0864f13b419f8327068e12ac1a683511a510d1e19384ed09de0d346904327867e13bc1a68351064d0cfe277833f069a343219fc33f06a20d3468a433f89da129c1a68d0e864f12c42528d2281d307cc074431183ea35fa17dc74129110bde170986485eb1a44aab42f38ba2176c29d42ed83ea1d247fa415d81ee10841fd41178a9a1094370875f274900760ae801d022e244200ec2ed05ee0d444a082f502ba0bb417b898f05e614e429385350a5e007440197ed0e9226aa00ec35105f600743be83eb134a1d34a2188011122008c2f980c7041a1894a4780ec85f707e40f6894e85ef0bb40ae89ac85db0574179801d069e0bb41f4953b14f10bce01182a9131e0bb61a78a2482bb057400e83eb089d057600e83eb07d20bb448388f727ce12d40ae42ed85e607e417642f385e629c44d2834d12aa259a179c023018e1cfc17b82f310de1df407684ff00ea24d2179c8032882286440194410046031c2f987cf05264e6c3fa873f09ca008c063835f069a0d044a7832713de0fd44ae957705e6274a17bc0230be614e429385350a5e2684b9a89aa85eb25bc1a6893f069e26144ab89792952200c437801d26d60fa44bf42ed83e6249a10fc6c72d5d080e3b595a281fb07ec07540cd895e24f200ec0230406031c07e82ad019a17cc00e894f2fe2561c2de80a72e92250200ec34d01fa007400a807b0c2225bc293820d0a5e16341274203819a05764ad88e0819b008c07e86110be6057406688fb11e6045c488873f089e05bc01180d309d6084410684c911ee0db440187fb1e0e4e2cac5813705261a0c17b831111dd045e1a788e6819b03f406681ed0046031c156811701da01d448c4117804617cc29c85270a6a14bc3be889529c626aa066c34f01fa05740c7811713de289450583f512f21cfc35e81ed124e13ac01180c70be603344e9870b144103362758023018e0ab41af8211041a3b7c18f8a11019a04fc3d4411781fa008c15680c70be65fc408b958682bb03f40ae8203043e0d24512887f147d087e07e815d0406264c43f898e840724441a488e682bb080c36b80fd0682008c156818f0c22087a07ec90b12b203f40ae82ed05ea0bec1a089fc85f70bec19f834113dd0cfe01182a90e9e4f9c445946f094612d42548803014e20e419f89f3140e52dc2ef943a867f13641a48a6c85f7008c4a588d109b225ac4a7833f05f50bd6176815d01fa242c4cf894105ea008c254898f05f70aa49f342f5931613644cd42ed82ba23cc101c34111cd0576485815d068e0bb422680fd12b20bec10185e105e9080e101894f2946289217dc34f08990bd6011874f0ace51ba176c44d12160bb41a78a7885db242c0ae8a3501fa258c50c816f004617ec27582f512be1d0c3fd82fb2b15057607e890b00460574154894f1432008c0ae82a9089a080c1a781bb1449057622680fd1216008c47d890709d6034c472815d069e24420aec8f711c205bc0f8802306be0844106936b05da219c477831f02ba1d92226c0fd1216239c011835f0422083406389411326267c0f6816f09d626a448c87472d524f3422640fd92c2242c07e8347920e54ec47b40fd81fa0d1ca9d8a7906a6267a1a3ca2506a6263a07ec023042208341a3895f03f61d04a9d8a0b13a63b7c07e8a1092bf008c108820d143228d44f187431dbe5fb452b8803107245121a3c02312be286451a874309d617ecbf687fb12ca27f41a3899e92cb562c3458a7492bf) (ReplayFast.packedGroup 6 0xc5c6454d238e86526268fd75b00325cea53cc5310b6e29e4276446991aa11a22ddc8df0b75027e04f82768917122c22448e38216239246cc91309d917662ec875111c623645d44d1996fa349c18d8cf69a1b0e5c9494a03940613b2684c31119ed341673191869903312cb408c80947f0dfc693448386fe2df21b7c1f50e920dbc09f95650d12120c6864127824e04b401548938e921d0c69743398e5228fa0c1c339112505ee0bd81828cf319e4682423b843a08ec297c0cb0a5d3416b9888de993f583c64f4caf99aa339468c8fb91a05327eb519575071932066948b7d1a4e343caf58c02989733dc67d8b7519fa54746784185830a126a227c41d089d2fbe6578bee98835e9cbd440a583ae029446b4c3f882622a25e4c6d31791271e4e381e898773dcc4324c3989de04d2611c4b309622fe2610c76b0d0130765ed853a97ff2094c16853a97e3010484f4be1807e422a5edc6970af92f2624f84a1085a4eea5d0cbf717d60c5c5f644a5894a312a5c9c4c708f1060e0c183549507147c29586809503422420f907294ff3304a9d8c9a94fb40841c6960f2ae929eec3e8ede8917122c2224a798ada1a7253bc019277129d671b839d1e8d29ce85f8397217129c68088399230129be8c58397230129b688b8397221d29ae1cc8f3694d3111c23d4a67807e43ba532c0972969298e34a830c94c304f4ae7955494bf0b7c1254a5d8ada15c4422837526b516ae2d586d494b7077c2e682a494b3027cb4d4a5787de11e252ad50f07e1034621580d093e71dac4f945bb8b7614ea529c7450d6129462a685510a92479a527c5550dde1eea389c713255d29362b8875e94971dac3d4844494933fc41cc90ce948f154cafe97dd0df61bc43dd421782b6085a522c2c506a9290e89d839920151b3634d88f689e313c43664a418e6607842354a3f8b76245a3f0d19d23ce1f848e84a31825600aa3f0d4330fc2563a4dec7291461234682b839924f921c64de88d0891f029c9a5848f296a06da247c0432d2e4d2c43843398672123cc534a3d85c2111a51dc7511e6928e687392ee946f12d46114a35a69250540ae4a338b5217aa518c5bb0d2928beadd844693ff11e44ff847a945b1d4431a4a2b8bc6174c34a4081810202641a1826e938f00644e34a2989361b52513cec3144b4d44a734a218f524eea37ec0670725097e345825e8de71bcc37e4a1d8d2a13b250cc061047d265600c8994942f3fbc1ce90d0942b01d45644a13a0f60e749774a1180ba5c02506c30309d9282e1008321060207a2504c42708564782480c4271201281e480842b25c128165878a95062a2bf2366c6cd0a752656007899494072ea434b853a94032bfc18b8b1493ff115422349fda1420e5c85349fb885643824fcd5bf1bb527de20c847b11ca22a24fac47b216526c66be89b11ba5196658a8afb163247cc54841f783ee2a420a9c6590216100c0a949c18a1a140423789c093e71ea422349efa76a0f424f6d0d507323fda205c6cb081527ae210842b21b127a63d489e782164eea4f2d14b083e45824f1d09b083e424a37ec6fd09d9278626d83d08a0b06bc282820093bf36fc5e683151b112776213842b252d276e212912893b323a41c849d793ae40241cc913893af0e741cb900093ab44dc1cc90068d2b1a6434a853a8b6b16d4276487190e21c2caf949d3a8065a9a4e8c3cb08851b8e5ee86e31c25273e8d583972341273680e839d23ad272e7e182a0939316bc29d49c78042054a4b5c26312d5270e87d842723a927060f4847711c2054c0858446937f117423c4335866a027c9e249bd866a07a24ddc28100460d9437d85d30bc61ea429d49b98de21bec27649b780ea2aec56391f3159526ce9a8847893630c645d849af9fda0e6486249ad813a037a4d5cd39062a2e4a4d4d0c50736432a4d3c479312e11ea4d2cf6702492686b76839d20c500c64d08031205526861cb83992059267e229838e933b40c4bdd499b8afa23624ccc7511e7d265e10e80cb0ca20c1c2d4853a932b006c48a45678132159ca7b49938aa65f922b3c0990ace069c032872c931317643a8851d0dd626224c8c56f090d263e9a5943c93174d2ca9a49898a5e14ea082c1050055261e0b886bb29fd261646c870692ff1b2c4a5497d96e22dbc5bb8fb916f525ee1548cc892f35aec1734975a30646248c2844f213925ce0c2849c84d709ac2dd496f8d9612623c3c0370f0e1dc4b1a496d8b0e11e24b5d5bb05cd25964b2805b00f525a670f8212811f023c5d0988892cf36dc18a8d8692cb0c3c2b6858c92c70cd413f4961a50a064c86344079ede4f3cabc8407299616340ec84f292bf4dfc467495d8a96153c8b0495baaf2532a4acc0391cbd255e2cf95b492ab358c6e493991c1125467358c1a929f167c9a645658aca0d524a5c5b50775125624a88929283347c6848cdb1f7233aa49fc6cb093d24f62cf85470c764dd410c47818d8e0632227c0f7032600dc2278781024919b631d866c8f0b00dc3c28e5e830f427c8d4819321e5060e0c38183005524d60179870924f17cc15694e292475aa49b793589233245ca8543b7876e1b3cc2983e692231004b9b490b8aa65f2a260c7530982143a3d1c75309aa143a0a3c4eb06ba051c3d1947289b312dc26c42a78f620a9a483c06500c207a20aec63b02b9))) (q (ReplayFast.packedGroup 6 0x12428d1c67d270546761c48472a2a34544544516599fa0dfc69450afaa4a2df219ec33d215d4546b088ad29f1352cc4a483d098b301d45b0449d98b2178424e915104a622dc2c384791f114546125849d116e161c23c862f1f11439e81f8399246d432e05f88f09ceb42fc1ce8fea98b3092c62c4ca38e8227e24fdd005085641f229ec9fb2129127624e853d04a6178462cd16520b514f6317849d893a094c7c4847b08325e9429e92992d662a1c07293a9102239d480a453d893a094c7c484790b0e316423d84190c220f0413c9299234640540209150893b4674651853d08f2161c23d841907d615fc308824b04fe60a48658e432cf6439c1de80a31ede3c5cab3827709e660740ec81df30ea1272873d1a3241d432e55f81fd2425328e1f5919d0afe029c13c80c10a7a092c9ad8b5108f2161c651921321ce432cbca9898a4272afc5658b2f1575468e2a4803506f23a74408977d2345276e4ee89db225d483e7f6963b2099475e89f8075090546761258f8922cb11e42c38c58a2a3482474d453d849614f25a4cb49182a57445a5514d97b60bca89fcad306fe2b7289cc03b1d35384e2d08e9a9947384c5638cbf16ce328c64a874900ea0ae262ccf2718b1384e1bf8c99157e384c7c740a583be0292899cad315c20c6c5445111ac7a2de227cd31509f143560f68a9aa1a3229435450cf895e383282fc5b9014625fc5014327896a0c9a7c4c53d1f12409ec5490b29f1314f4abd8f89116e161c18790b307d6583a7c4c53d26f9384e98a80fd2992031c636453d87de14f2507c76b30b1248615b970e8f5b180c7b346fda4ee0e64828453da0b643447099071116e1bf49f1853d0aaa1eb413f834d069e095c1a08f890e8e62a4a8d969d2d925dc4524821501ca1edc83e8921101e19949d447ada0b6184486a90212d4609e4a0c46fda0b6434483888b705d260a431686330f5a14f42aa90cf04fe0d341a082010dfa5a74bb88a49042a03943d7905f141e409a37ec58706c615dc37e950f013d433e45b8611219e4356b4e96c9042a1ecc44090d4a1cf2d841548b5aa1ab0f041e582190b924b1c37092caa19f0fac2bb47ad916e1eb42c3801d0d2a287418582d905b6433a868c02520a2164c2b7839924ed2a1e55f8ac72d322a1a867cc3f091632b2865cc99055231d2863c133218b02fc02450698c0619524afc54b12be271218ec01b20d1013618e804d138942be2db86d488c7118c4f34577a04215da84fc56f07cd1bf62b786fca0b75eb482d508b818e4fda471c8e303d13df629883bd076a3df283dc7390a7515de2c3838d2c1e15dc187507392de0632838ca8715960c6c55f506f89ba04c42244ed3888a11242628ed2a0d300640c68906a0cf1a54185467189de5c82335c6710a2a19aa831c1f52dc528c60998a30945728ac4dc505d895e2cca82dcf2720a1412e2f9942aa05b10ecc2b44a589be12c4252502b8efa4de280ec37f19f13e8e2988fa2a013398c8ee4cb5aaa632fa4cdd5c31335248664d8cb512422db20d7d1e50dc247720d2c1af034a07a20d6c6ef0e71068e0d681a303d1400e647837f195126f639889bc821b00ac084c109021917fe2ff857c940f240450350018792111a2f5c5570b521bac2f54ff78dda1b1c4a583d09fa7106c88848e3892a238a2dac5e904fe0d24a6545b18b6216d23b7c4290edd3d8e01f803b21192ffe9b98fd28e1b1c345ff4c179ec6325a31cc6392bf2109c97b4a419482280a50ec3631439303669c827e969b305c60f8b4d187a08246064ff58076079a7f7cfef19353fc6b0682d09fdf4d146424f2f84d23cba7f4d419276a4c9a522ca4505cd3f6e8a8842b25e12f8601d8be09fa7398c1bc918f2bca45f2241c48316e93f4602f963e9a2b343c9c28d149f8f0d0c1004fc38a022e4a7e0c4cf08913ece20d92da9f57495c21292509f47148c2f54fa197ea331465e86bf19113e265fb8cbf198e4d146454f7d882e11027bbc8eb05493dce21896b09ecf54dc47c4f638b0a32626e6c1eb023a12dc6e64f3f941e202279bd18f213a086c8be4f358e922482797c2350a753c1e92b9251084a341261fc419187d3c0e41e8e4e9df75ddc01b90a49dd322c498f95da9dc71514b6b4e8fab4602c404591fc8acf3a3c2b344b98bc612e2490c31b2dc90bb618d82ec802f007400b491d803a2482104c1f50411234e3a288d28cab195448e491b8a42246a28cc31b0a31244601d8faa92071a6c48148f5803a23d246dc01d11b518163678910876f18141db42f3803a0bca19ac27b066914be10e852e9db713a4a834a2383da288a760c1eb29f10f163a2955e841317cc1e240918412024203bc03300ed3ac615797f0809f0aa40274eab895a62b2753c745310123c6b9688f09d2710bcae94e8781ea45f273cd351046a5c5a738c63d265d16ee00e85ba9cbf5e146824197896a065a425c84b05cd235e186972d11ad298e531820d0611396e13f833104ed390e731917e9c3f0c6c5f64331866209fa656ccad191e0c6c5b24e13992a32fc18d8b669c131cf4a4b466388f2198c23d4d9588f240c46c64d9386120c3c1088694921b5cb44864d87a4f20e648294d7fa5720e648414d6b86360c5c5d24d0d9a1a49e24d8cd931361358e1a48276821b04340f44d479cbe52f410c4d398682532a63ccc8518f2) (q (ReplayFast.packedGroup 6 0x3142627cd291a4212bc6014c4980d2092a208c4110a464efa482cd23189e31542538c488d2b1a54482420996f233846678cf1041234426bcc31b1af126ae4d58d4c9b5b5d7c27f4969807225a26ccd01f084a409266ad01d1a4904be665837f19a9005ebee8fa3002d04a609781290055348e70b84b5095238424e5c005139642c263ac46b082d311666f837f19c930d6bf08d1119fe33c42f890749853001415090b097ff2b7469282af19ed0a6e14d96fa969b08a42c34ab18f6223ac1514905814a2412486d53704661cc44864a29855a2c1a498c721255523be5ad8c75063631aa329d0132741188618583090e4252122f2c2af287108e698693270471081e1038cc4882310440c092e48afb08ac867449f845623e20a0c8f9048102360a09607028201fc170808c853f10c4bbd421b8352067c38540b38a161d5a046c1410afa086c071834d0bce0b4c16f827d063e02cc2f4806b0b7a0c4c1e48a29222a13044ba85ed00d60074046829f11fe23bc1f8819308de2ac44988eb10bc90a7eb3b972507d211e210dc34d05a60d0416f827b04fa15f418f8141048602cc2f4831311620a7c3d8802d03b20a0439588230b7a0f241df849f0c422d34731837910121f0c98b917b0ca6086c1cb8e7d22d92d365a690088c4318e43108425072e109c89e4621a22a5d1431093130c1e36b441a8d231bae368c614873f02de36625a6ce63072e46da458c013240d086e8c9821b2141194e87b88b121d915f61a6857c8c4318e433290468afb16f40a0806b0bd202cc16f83c9079a09ec12182a114520b4c18f8313003a023420c844707e6194c23c91d307d2142c7b1897509822ffc71f89f3123e15f4341862124ce17966088c19188a3ee461a408d88f602341f48f63222a25d45ff92b5169a1794a1b4a29863e0c4c2248a2891c7115c22a88e2a4cf064c91ece632139474e72593012f0620d49bd9458a08f16146cb8be506223762514c08d2ded194e5ed92d488cb194c232408da602233455986650e7a4c047258d5f106a1a2c09e808c92eb398c8c440b3828202cc00e85e912ea400c51483e907124c4423d4a2987e259242378a8292eb0efc1e485d70282017c059807b008a57cc03f82430bd2400c22c8453088e281c23d850b07d259245148ab3140e13047318974945314ac2c898a3108a09940ec8a28a00711e41f48ec69f43099c99440b385c2050402f807b008a0f241a6807f063e17a418984491f420d0472f80b31c964c046af8ab30b0a0c446ec96a5184d3e8613d85909c6f1c848e994d28cd318f4334821494d729ac71b4e8fa47a0e648224c9fa042093a598d0470732499a590c5911d852c0e966839725411e1e23c8f1723990f1657b8b0316423ee459841418282154c2c6856f0b2a09ec1e2857f04fa0c4c1a782df06820b841a6831f07924bfc1df80b321ce4454260929903261e1c74787b70ee6084c4089349231d130673190ee8167392c9808d5f106a1a2c18880b31f4e22b445293c10f260fa4a61979b09822c6c58b8b0709d655421e2c5530c5260541504141a5c20f1491c8c7304fa0f1450b827b0062405c91c92e1049e087418f86ad2602357c72581410c7d0f162f392e10bd209ec13e85bd07924d3498f831305be0d0416982e1069a31cc97f911530062ffc1e283e906423b7c64f43c5950e400c7d084470c4216141e284530d123e3c658534da6824b8613d827d0bce4b8480b8a1700720b7c170821313ae572c365534788824ccc20b5341a5b6093a466c8cd2e9d1646a0c8590963f5fe406c80dd071d2baebeb92588b234b84810851f2d7913065758b1f05562c32059c0b314a61644bcb41d38ea6130436381d30e714cee2379516a6675dfc224506da0fa107c8364c2398462fba994c7b1053d433e14c88f89c2f433c70b5321998e32fc25a8bf6a63f4b84b515319979a2a541578baca62738646ed82af16814c4633b891ea61f109cbe95307afa6106c9235303806a00fc7fc52fd877e4c9a06dc0db048104360d0844c81770874065820f052e08ac133810c816b02d405d802aa5b74b6cb5152efa9ce4d0c76152e5a77e1044295893ea5c3506481088db2f660a7a96dc31f1d852ac6554907515614b56201891ea5a31ec415146218b0a1884b298a52a59f5204b184239ad4608e4bd7806107cd251606b8944821304244455075abda41d28e5c38917b5175629785d4983f472c20f91da834306ac0d081e8955730f460f8aab029e30b2961c6c731554af6c4290628bcb161439e8bcd1b7e36242f28b26a56b370c7028de5029e2caa8e6d6f909353ece8e68fb2a3c31ea49df4ca999524b527d9d82323c132a62128fb297df2fbc65452b18302126a628cc510956311a0a2c3bf0289474e394873114054736212841b23a546668cc8e4f23994aae39487310e66280a832c8e90a751e0600d878093d7556c215841f22911b2e95e906489431b2c25049e393d6278a954cccb28ee33ba5f9c4b717e54a9e9b288cea5471d1c9ee87470d5106b60d69434a53342e41cc8feaa4fb019c0f4809d005549ee01f8e9a9c5b38b42e448fb813a23ea93cc5c926fe075292bc0132cdd36ee18c8d729647307c6dd84af1b850dce5558b23095e2caa1b8c37106e512761f7849c9b17362c18a8dc0a4270c6418d8d7aa41f244c9c1449188aa) (ReplayFast.packedGroup 6 0x23485884870ade29aa0b0c0311c2e0d940b095f100fe29d20b0c0311c2e014c065821d06c60d94189824f00d60b8416f81610412105c71f8705134d05861b2850107de42c476591151cc500c670b8031025f18bc523403185c205840188c55062600740bf8f5b0ad604bcc0b950f08f218240c5862b0bb104be018817f02c23d6c2b58c5500d60c4c03f934b0486543ca1e8209090631148f491ff025e28fc89f95450516150467b420996ae5a7c1049545241915ae2ef808c882f097420b8483188a28fcaa28d08882f2d5cb4f96a10ad6590c104ccc919be00a4568417f8062385c0bf807f0486543c0b08c5506260fac0c5d0b119a905fe70b8161006200741f883c90ba2176c318862b02fe605c23c847b1262062c22389f31839062e7b9935c82ff3154189807f048605fc224818b068660ac687825d18965e14b439684831711241898c8082ff01fc12188b118aa01ac189801d008a4d74834805b00be1c344a0897d19c65ab46574161879a062c1a882e103160074018816111624d2c286850111ce06040ec98171c2e05fca418c550b7a0b7c1f789cb1f46493c99d820883170b8401883ef0316058428098171c2e0b7c16983451396493c2608e631e6e46220c5c3ef0062058470b82e107d20efc7d188b10a02605c18985bd05be105c9278c3508de4cec0c58354882f0efc7d185011396511c99d841524925f820b0c3e9077e0f241f78e170062007403f88b12696090c3798fa32fba0584b2481ff2ae2239c39081d702fe060423589cb082e3ee45c28f068de700c403f82432696385c3d181d10de60d14a4146f38062385c1f790b10bc600741f496f71fa24074763416180fe090c7d197dd2c92116c0b085571392236a0b0d7dd2c923e8c03f824311621bccb7b844913965f84a2381608de74d2c458804526ba245409a805b14221cc4220944718e9116e85896f681bf016406f417b88a62f6a018c2e1079a0b7c8138e17145600c4315894d08f61064024817b1cc6405a0bdc2d308f200744d392db00d214cc22d85910de614140bd811324f925361f7803084bb2b4c5688ae106222a22018d0271c2e0b7c01883f107920efc5eb40319456409c70b82df003a14342808c5d063e4bfc1f480491046408491c90b1174a0a041158a17202e5f844a689c5088e1ebc3e18031045a26ea018d021003a05ec1aa89c10646262412e803098bb385c515965b07d23dc2515d02705be28ac318862b07de11ec23c83c9134e27cc8a64c1d88a6307262bcf2718ba40da5ebc9a7264e4a62515c24f14552f166e08d7b1b7e2c3c1c28bac9457385c51583f12a1e2f12515ce17145600149554a2b9c2e007419082d31dbe28acb2d97dd07d20e3491c4bc598ae4aaa5d2c6cb0856275a0a3cba517ae051c5e250279c2e4ad48169027062657a2813d027049d4ad61f7902d85be0f2422498032fc218e41ce902c99ab28fc2418c4519aa0e1489f52ab9e4e58dc8205299a16248e27f7c38519d5270628689071381227e7f78bec8cd71b84335889f2655499e22d8478941b543c3068a0ca4bb41141ce92609f4f1c84b344d119a22161468946f388f21bcc4d34d158e2e3e9a640cc811896302468a501d8df61bc480e49f78e6227da51fca3f19f54946677945b19e5493ebc285012229492650385011151279e22b89e68de71164379433d8ca20cf427647c58506015c3e2499b8e0e4f5c4cd520789b6473c4f051d38b425daa8e7c21f12961c1a8e5cc3f05cd45ee4748392a1db17a42da83d0989f313c60b4f858b423e1286dd08907324afa86ac41305cd433ec3c93509ee3408491c4c099ee212cc2588c08a0fb0834034802a9ee334a425b8c0285ab0b547b85075926211b27c2c5471f093c7ebb8959130053c0e468927f0dc2361a76dc08d04fd028608780a08bd71ca438f85ea81430284249833e9b9f466c78191ce8d9f55e49da82750d9e126265ac58531091dbe2a3876e989f0dfc65a4c019802313a0fec5f31e3d07de0fe81f6976307f45d881f3162933d60f590d48e231c447044bb183fa07dc5d84a37946e373a666d37901da3b6c666465d8bf21972669ccf50552334a202c021080a11a2832c41327760524bb74637800a18dc85850478452543a804d00915c140b683e842520ed40762e98a02a0270014858836509d94026b388d2a937700144dd41f783f607da7dcc44305c611027bbc5a920c93d8e212841b249d2866a0d8a1905413b6e06380d315a9343e67896871a1d39e62ab8c209c8f57b45a54b9b97362eaa6f3cab3119a2906332930088cb24c42328a409847139427484eb1bcd2fce6118bf3198108f6301823c9c2f17840464e118a5e0902556c4ab1559128654195d3094135e6add82312e2d271e6bc9250813f09dc04f809d138d375e36a852e9af341dc07290da935b492420f925c93130a5c4d6449b87920efc24d45d58ce61bac37a85d48b9f173c4c449679af2259a081c1032059348e00e8f769203128c4804ce18a9e4e52304c6092395246e00e891a853716cc14d4c55863e01fa082c2110209272610789c886df0c6c1b749f78e4227da0a9c1df02a5101e2aa840686731cc419c4a798b6629e2527c6f9149d26261068988930f12bc4c349978422265a323c5550c8d31461ae8eda979339e42c3418b83162f22252ce47094a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1544020805f30d25974af9914307a6426c0458e1d2c620e9c0589161095a0f248ad4f37877a4c9a3f2c7550fc9336e67e8cdb00522b8a349cfb523b9102e349840a9e0f11dc25e84789c6f3a5c2108f3c9a2f07640e881b8825304a423d4a7794ee25fa680d351132e161a12ec31f04b92b6e32589e695ab235483a4a6585be01f40d882d90a4a106456a847904024d445328c1b24ce398ca4a4ad5836228ac03e8e37008e0f0421d801d086200640c280a7022a11bc1f783e90a1a299409b8ad516ee2dfc544887f16e92b560f58ad50f3606540b88d011a2e03a456d4ad58f1e21340af807515aa2b848a08ad89c7363348404e37826253da719c4b520b9387eb61909f0b1937e6b9c94f6829b05341844d9d9b3a4c2494b4d9da612107c9424d7b9b3a37f24a0ce1f17ed0fd645b837085ab1d54ab8423b984e1794554407d814e0034053807d1d161edc40787af0fb606c411d804718fe03c60658419036604d416f82d501e2250402a83f51f5d250602080cb083e25047a74c1d80160b32145c0cb043a307211dcd7b05160b8c11d8f6b073a38e2145c28b134d35ee145807e84770a2c397872706ca01fc11d8594851735ec029843d05c61554065821d0e66011c1258d5305160d44ae94d7b81960874171824c9aa7011c687c8b102693426aee827699c705e4a784cd5807650823e4c03f0f913326af9805d1c5132be45895f308f65c8402d805903fe0672643c5532fba163263ac42d2b5d0a6e04e829a98bb094482d4a37946e5f0a625d4492d8653b25aec21d0b0d0a9e9bb87b70ee21ebc8ba80390b3e022c1d5944f016211f49fd426d8042004413682a681e714ac29487a301e6143a052c0a5137a0c3a52cc56f141715542c649018b2a4f8c24e405580aa488a1bac56f1bf258b202ad19f0aa23a2c73187b70ee2203c02a9275079a0efc1e490c3141649ac93885db01ca1504213818f209249b4937911f05570114bc84055a33e0dd48f58e8b0f6622043db880f0ee21ebc98b87c31cc60104480927314b20f041de90c324e201542a08427240a49b4937911f041e028c62585c9289e145c5ae80ad000e089414082ab129243b458d4b5d86ea47ac07282ad209239f45ae926898973d7425b80af01ca4124022826304365e4252cd19f1d161ecc44087af22ea398c480927324d658bc52c83cb24e2109c25b84ab223e576c0d8920504f228aa52cd19f06ea47ac74587b31102154493582190f6e1dc43d79175262e430c50589391c3a0ab482483d31cfa59749344a0da6ee152c2cf808b0bb61ebca2791752a7d24062bf8375233e3a2c73187b3073a0e5c20c8881209249bc934805f00fe093462592752f8e49ac23b83bd08a649c49ae890086eb0dd49398a0d2092467c02e8e8b0f6e0e5c40792690af64d7462e4a0d86ea0e749394375a4460dd48618c81209203948cf8e8b0f6e1dc4505839924d201a42b34a0ba18631d48cf4375990e15c47ae839924d2408465785cd048a5a8c98688c52c8a0a8c0d1837504f2164c50685210b2a1d5452c8a0a995f0e6493480690ae20e4c9a88b21013209e4b9794b5223d321e8248c81848e01fa63ac95924d5317688f81dd223a0e5c9378eff24d1312e12492730a8a0e5c934805f26c257cc88f90c3077e49ac2ed8193079249c2501ca0322f531162aa84390dda61621bfcc8506fe321a37bc02b045e0b42376c6f70dda1dac83d423b86c60b8c11d849c986b4f8c60ec07f0939301e4be8378980b0fa47b74c0387de42c242ec85d06f126b67b189ac91cf15dc6c645db807238cc9a7429baa560a6c276412d80620f242a98bfd17c2093402e935d0bc6154c2ab85db025a239c22482e717fa0d541df83e9288e4cc4ba68ca92fc25bda473cbe1025a176c2ab85530a3e0fc42f18bfd049a0174473935d1489239e5fe805d048250649ae897888c7118c0f4452788324eec654412d8062154c5fe83c900fe155c2938523025a07fcab883cd0e421c7c39383bf07d2354c99888b12696239c0eb846b268e4eec0128ca9222104b62f1806b0aae154c2ed851f077e0fc401291331a32306c83787c72ad221ac4108c0306f6017c77c839f00f62d34688812d21625e12601d32708b52ff612a905a97e71554276891318410ff631d800b0002107c1fe837897df0abc5084b45848e543a515ca2b16890bee3a082fb038e51fa4d2c63d01ea2692515cc071456300c8178bfc97c301fc82d4aa5818e17cc156892c909f213c8a24a2b980e28ac1f78c0517fa0abc5524bd7863e53b2535c31b257928ae5528bfd142307cc03a874906365354a1f49c981924de41ed877493831d1c3a08d2e937726ec3a59368937732f43a28cbe934f0d8c45b497d80822f8242bc2ab2a46215a4a6c27b26391c36044870c92830bac1664917ab6261cc2a995fd122e6142497ce63234d23b673191a88f8b45fc91597a324611c362b487c48e13155447647059e7e4e92379ce63231d17665f98bee8ba341c41f78a868b5f10642b5c3ef08f5159e2b787088a83106c63f41cd897a1004497850f0e52073220bc27f06a90a2e03d96b108ee014a0bfc2970acd058613d816102fe09ecc358161041e40744dc828b0b5e083ca1e96fb003238dc1f3428b963e4c9a0c5c27b02c205fe306971a82c30fac98e403182c218bcb03803106ca) (ReplayFast.packedGroup 6 0x1064045859f0bb60eacb17818f08fa1b5c271850100a50a2e0db80a706ca0f446038ab31cc620242678eef1dae45d475f41db86ca0d840b281b7014e09fca65803b0c22076c145855f0d5d0a2e170828a83b718441b2836102ca06dc053827f2996007401d81db0b160d9c25986af0832157c250834d07de3692357ce63313a3bba2afc0ef0db2157c26dcea308563e6a259cfc9036d0d9e308836506c205940db80a704fe532c01d86d717be0d9c7778ed701de3a721b3ce8b27021b620b2c1b7014e0d94858862f07de014c0b283d106c20af41aa84dd08f50af626d847a82cb0d9485883ef2d3e06dc397836129960ef44a98a2b06aa1b5c8d18ab509661efa03ec00d01ea3a5c76596bf1cc658ac7a584191c6e580c7a0400d81ea00340b28f4900fa399c7658551007627143db880f00fa399c1728f4b0ac60f247a0416581ea0034765855100fa399c01d89c50f6622043db880f0ee21ebc8ba811506c20d949d480f11e3a532c79c85db141a58bc04589590baa167c1d58e1d0e7e07b4357887f29fa19946d140f18aa200ec4e287b7101e4ea43d988810ee21ebc3e1876d0f3a0aea006c1650c5e0af417282d901e200347798ecd1fea3bba0b2c72700fa1ccc3979013057a128c1b0836506ce02340b2436786c60d946af82d901e20b060658ecd05d63b3a15ec2df05b2032c10e836306ca03c47668ee51d9e06d41758d5f093a014c12cc0450876343a078c2df05ca032c10e872f0e4e1ccc1b28e8b1cc61ebc3ed825918e6404c125834d01e1096617282df0196014c10e849d1d161ebc3ed8e6308320d94078847b069a300a07ac0f50196087416f824d134e3daa07aceb71dd60964065821d06ca3d1c07a95f105130b8412640f59dd63a2c3d787db1d6e2f9c01d834d069e03d412cd6bf1fb903d60658f471dd6388c10e83630cb60b6c1708f57049a3dac07a82eb057a09641608beb18f6320c144864103260d9cb954be791863a02078c2d9008a03c255acee51f9a3ca42d0944e918701f40db479d83da4db4b1493af05761bfc25b873f27da1e74abe48898c9658b23e4c45330c51b667f096bf1d7517462298f5e88d344ec0c990d2879f24c423441eb81ee0f3a0c8c5d115910346215803f0c7a03d455a93a901a21f2436f86d9101220340f581910fb62224a5d96472b1a04f4a4f868b0fe61fd43f887e70396230c17e80850b362f9a4d2c6e1134921161e883eb1edd102e205853a81e7348c42281d101e53ee6215842725d93ed61de9114956b151c33793fd275112b61b98ab5095a2cd27aed1cf07a1213e4279214852717cc1494ce388324f4c927900e8d831154238429b8d82338a0f2c1e505350ff62a683fc8bab152410c44058026101229cc20d0ba9102e29c840a8a4b01f4292472d80fa1cb268fc7531eb9073623781cc99eb0a6468f43b981ae0ee25d8cbb103ef13d40fb498983e233d20f0c0611311069e02380c3033b069c03e819c82a707840a9420f841e417a248c491144106b637c81ac9f5f1bac7fb4ab1803a2ac2334c54f0cd1298618c8a60881714ac2054f2f841e3cba7b9c31f1ec715dca8d4f5d8d8e5d927adc4b51e7b4dac35f934510d216f412b87992ac609fa6b1c0310c692ff61ae873d0d161c724c9c27104ea296c47d47bb83d607b40f78a908f471e8c0e88d630ea62ff479e89932b5654442f187ba9e7b56aca4e86c90e7257f25fec03117f91e8e3d18d63825a4c72627cc4f2459342e22c8b1e999f5f9c12a495d8b2a253ebc795fc86df33fc5bc8cf1199e344c1b78d0a8993132470e47d79ac609fa161ce2904a504be17396b72b7502c662a82e6805f455488180b1228600bc8068035025e45841ce839922be44f42b782c321360f2c8ad859f0a92271473187af0f6645d4440962f140e12ac22983a507a60e32161c12f22c200bc4a740b1805e40341ce915f073244f42b783dd071a0ef4229895c805f00bc84d8f3d0fc644f2017d103025e45842a4802f22b61f5c8a1802f220602c48af8e63072e281c89e845307ba3b1a017c501058604bc8b09103008202c48af802f09923afe70e890b87a60fc2097c02f220604bc046890b22be0e741cb900d227a455403f8ebf04993d3e1e48a06921702c4806802f025e02348819155073244f4485824b1d7f14cc1e4895d940e398a1d3c3dd2c9104be88180410aa2446c4e287b70ee21ebc8ba802f1d7e0f3484d8e6307920efc8ad91430116176c4ac812f095a03948af83a7201a0e5c1e9913d07e23f4400e802f1d7e0fa499896491d8e4074bee494fa01a24e488d47d781164ddc4a7859f0bb612bca2744c9abaa20ba161c3bd22850ace2a480e526ee5b3473187b3096e5182017cf4f201a446c7ae909b01ca00bc7ad91610c22440c4ae93770f5e1edc3d987db0ee21f5c159828112521db426480ad0a361664885808304ee09cc1918331058601527aed1031e9e40347ad895d006627143d9888122c2184410c83c122853d6e7a7900d0c5e0e748af4f4f9e9e017c7ad4f4f9e9e3d6e79e913c9e9f45548818e6331521064c4980b108f611dc1f6839102f6492279ec0b1072e457a058c07f048e0924881911b220e44bc74587af262e22c49a580b1227a015c2b48e7d0d663bf414082e905d6442c02a96b71fe102c68818e8b0f6e203c3b887af22ea)) (q (ReplayFast.packedGroup 6 0x139cc178c38820720b47df80390a9a20b40818f8703563eb422980671f32308420c842526e23f3a033c45307ba0e3c61180a10a1a019a0d5c82d0072153420f8c21307a3e6442183bd101a158c7e74103807600e42a6882d02063eb420f8cdd3079040e41683991caa00e42a68c6f1f9e1404216848908563af4155935d008a040c0d5870a8913139c2728c211bee12247cc4c6f905a00e427384e50ac61094406885f0976063c0c982ab1d79311663f8e609873139c2729832984360d49aa9630905b30e46108039007615341df8379101220448ba87b9306a20b476c4c39879a30847318e6098430f3401c8425079239fc1df8f93306a20bc3dc882d1dcd300e212842b1d6900e677a80391fc6300c72c83bf1f3a0f34744983522ea20241ce8fdf0c5e0e647c583c91faa621c2a083171f620dd47e24c0380723f8c6018ef518423e741e483cd1faa3a24c1a91751012621c2a083171f6261247e24c2180720efc7f14c039f1600e47f184eb09d20f341df8e891f3a60d44138397102a3f7c2a9862f0696160c78d44c99c3a4c6c2ea40399dea00e426483991f1513266018e8909d6308401c839d1fbe15bc7e283dd077a0e347ea84531cc6106c7d840399cb2300c74484eb00723f7c26483bd18433e745f9cbfb1c39132660185bd07a261a45f98f8a8073300c744803909d630847ea83bd09923e72610cc031d1230843db880f27520c5c1cb93611f1530867eb8c0398060f047ce4c0389d6139c2cf83a517f75df44174bf389d613a41cb8fdf19023c6c02b8569070e5df440e47eb8d7a1faa5f5c65105cd1fb63f696c52b992e363aa863495db019c1c7498783da261a4b9cd5d15da2e344b98d5b17de350a4b9c3ef1aba2e34576807503e625cc6a88d5908f61d1c27f954518de21ac699884d242a3dcc6ab49739aba25cc6ac83eb15da1d1cab48873100a2acc6a19359171925ce4b983ed1ab525ce6a18aed1aba2fbc5c6440d805610344b94be789d617c48754bdf862632b45a680f488d311a495b4ba98a962fea5cec005054642c22efc22d0bbd2e6e03f92aa865b05bc196439ba06a48b41cd922495b733ec5ba8cf9070a337a55aca2b03de07b45694a79932a01ea2d3c5a70b91264e01f90fe801b00344c94a75801a2b6a527c00d187129360068cae8437003410d4463801a118a47dc00d11f51bb600686ec940700345014a4b801a3112523c00d17e528ce006901c944300348bd4671801a19c24f3c00d13cd0cf6006833c941f00347bb49f7801a39e204fc00d013d238e00688e293e700348f0410d801a04320d0c00d0341042600681088923003424841ad801a06b24f7c00d141d083e006820e93d30034510431d801a0c720d2c00d034927660068a328bd700342f541a3801a068a2d8c00d0b6126e600689b8934f003453c4871801a21c24b3c00d1841254e0068a4e920f003452548e9801a27ca472c00d13ed23860068a4c91b3003452348c3801a27622e7c00d0b9d222e006890680cf00340334849801a23a228ec00d0a3916a600685a8906b00344724825801a23823fcc00d11151f6e0068ba88f5300344124097801a025a3cec00d0f511dae006876a8ecf00343b3475f801a1d7a3c2c00d2a091ce600687388ca30034328410b801a042a392c00d0e491c2e006870a8a6b003429a44ef801a13ba276c00d09d907a600681e88edb00344f44759855e54ea39bc84921a11cce21787088e5f54cc20097888c8f003432344a5894a556426f8dfb096a37da393c4b503e24dac9c494aa862f109c18b46d9970216145bf46afab9227ba33ac1df2ea519ae00688fb04ed197e0f9948c8bbf607c69144b9801a12e22afc3af264d13c639484f08a7f5cd42c28d1489c700440108382890b00743018484893f004424f44db86365db217ec7ff0ff61f9c3f7946305f912ce18f9492875721a43cc88670fde0eaca5544a18cea19ec29d449f80423e821c1c49f0ca907ae3a3813f298e43c49e6838302be021c01b81ea890b177cabd800d0bbe1d4446c86348757569ca4f4367801a114c32f4365875e0f9a1b1c42d2e990d8629f86a70cd509863e1931704c10c5e212802e85830abca5440f7895e1aec0b881ef10061e7c3fc8a1f0336514424280f70f090a2e0f994292a590a0e88090ef0c2e43fa0dbd4cd234d0596115932881eb03d49098b9d062e2eb207acd8b179d03be353802e819702a43ac407d92ce2e6c5e140538f7620d4723400d801a032c029857f043a38a403e800d0afe29d2029c07d001a15fc7658e6305be0b8471f8ce300a501f603e8165001a0d941b080f5299606dc858808d05be0b844be80ef0d5e398c30b8eee83b7385c13f40f581ea0c4c0b240f58e5e1c9c39980f51e4206dc76d901281eb0034065857f043a0a0c07a800d06ca06dc76d8cd706ca161466c41b7801a15fc39b87271ac50596006857f0196087407ace29001a15fc065821d06ca094c24e8c7280fb029c461400d81ea003403e836502ca06dc2f0808d03b60b9cade8f4f20022aca0edc1b702ca17842f482db06c60d946af808d058106de0b281b7014e0d841b1836504fe532c0ed8c731abe0f4414582db0e060d9c12482c18582398c20c870886cf032c10e82e104950a2e528828b01df29440db80a707a203bc36c84db1d161ecc44087af22ea) (q (ReplayFast.packedGroup 6 0x581c7068bd906323da20e4c4e709ca05840df8c470206064c6fb80390e2a1c3c0e483890b7a0ddc4468701113a1ba4707438989ce13940b081bf188e040c0c98df70072196c38a870f039227841bb8e0f280e22321bbc4e709ca06fc2758de9020600ec38d870f07d6382c30e8e63188a3b620e4c1030072150c6108f9108723e4a0dfc0390cb61c5427581c5037e072438784e50712128c1de84c509960ddca3a83af1bbe38046d383eb164a37f437388bf116a22f43be87ef11220cbc12b941912e635ecabe839d01d90ebe1c484cb098a0f241de819d020600e41d78ea51d7a60d42cf91750c8e21f475c95a51d310ebe1bb838907920ef4081985d08423e3466b8edc86ef0e2426583bd02c200e427584e909ca0fcc1bb8c4318660fac601873318dd0dde01c8389099613141de84a3020600ec32d871b0e2a1c3c272837719ba38041f58dfd1cc61b9c45e88911db2311461085430c390dde1c483c9077a0674081871f09d6139408e8bbf06ee0e2426583c9077a0fac25183af020600e410a86450f5e1ccc8ba98351f2e0e5c7ba84531e0d0ebe081803b0072196c38a84eb037e07243878ed91dc23bc4c0784c90e6635d477686e70c2e0e743bb4389871218440b0819d020613ac27384e909ca0fac6198d030bc20ffc1d78623275244e4404851b107a0fdc75481931f49188e1d784eb09ca05841c483eb186600e432d8715038a06fc38786231bde5bac25b84211f49188e27584e5069e340a1d7c38909d60fac2728d030bc20f4466e8db3075e13ac27281611866308c01c82f71906097c6c244e18aae1bd42e988490a750ebe1a78dee87131c6c27584e50712340c6928cf715ba0ebc1e885bd1d610ffe0ce83ff02050e261c483af07e10ffe75e81931f9d0e260b080390cb61c5438784e507a2511c2de85570bd20fc41ff83891c2a36bc6e886e5116a23043f78805293e1384a544389a88e007401c871b09d2139431194671d624f045968ac7264e03741c488f50c9625ba311c0390cb61c6c38a870f09ca367c6ea86e5116a22f43f78891293e188c270c25728324f021ffc71b09ca2abc6268eb118490586081803b007213940c7871907d613842ab83bf02c250641ff93c11e7513860c7803909ce13a4272885d077a133427084dd1c0e37dc50184211806191c637c10300760ffc7cb8f8d072e6112601c10300760ffc7c84a03833a040c01d83ff1d4921761e88719075e139c38c84e516660fac7058bd91b962fbc7064841872e3f6238cc4e509d600e432d8719037e2efc6d98ded06361852416c3971f95206e0ce8ebd084e3f3a261d0211b1907360e68721098506ae0d58ebc8e5f139c2728f931d4a578c7c6471f9d4a3af466b8e8c83573f3c0d58f988c8b3e4466b8fbe8a27106436b864689871c7c397448988b213b220ec41d306107fe2ab86f50ba61bac50141b98aaa18cc39c85928303130c0c081ff03710ffec1a933d2bb103fe32280ff07fd040e0818e5d033b0b9401c4103807213ac2738103083200fc0ce8e85077e39cc73d842f1cee60c44208843105220341d2851306f1067601f8103083200e49d28809107a60c473b842f1cf5040e01c81031cfe067474186470dae1c04742828f89ce1394213803f0a925e020cec19d072e39ba0cec19d073a389a0cece7b020639fc27484e5084e0774404883d306239dc2298ec707d237c2081c1030072108473b8e7b033a3a0c3818646833b14041cb900f1cdd040e01f83bd1ce60f246228e84807306740818489105a00e4212841f308e3f3c7d28ee7272e1ebc8ba8399306e3dfc0338f92833b12240818035033a00e42a6837910221ee4670419d905a00e4773885d1de1040e244803902060a3c212841f1806611c7268fa526ba0aac02d805903390a3e0818489105a0a3c7e78ee70082311468a428f820620b401c881b007e217472a882d007200fc42e8c6f1fb2320478a8043295e3e1c2c18813051d31be0218039007e21744168397295e3e1a40dc81b1a66350c0208c6e9a8720b401c885d072e3af472a93611f0d34ce41680391fb23bb4020885c9037206c637c82d00723bc47468e31307e4d74787885b00be3b1440985831da9206e41680390082217475e8e5526ba320402f8f151f0e3a2c40d8582820700e424481031cfe109463780411cc134561e08f9290bb153442e4c6f80721534081882d1d0a39fc42ec85d307d31167ca98368913040c416803907960ef47428e73306e20bc8ba87b910124d2472e8c45020600e420f8e771cf639840818039036a0aac6708e26820700e40818547091200ecc1c83791842203442f983f18de3e341de8fa498df122401c81030a8e308427384e909ca345469983bd1d4a10d47c885011bee37c42668c6e9a6700ec2a38379101a217cc1f88111a471ee49bb8ee69a2b00e408184890076151c1bc88110f72228c406885f307e34541de8ee69a2b00ec2a3837910221ee44518c211db1337627584e5184610046ef4cd789d62fca244c0390912611c244810309d60ef47c88e1d105e1ee47458ee08b0713ac27485828913122401c8103014e20b4aeb8c03007660e47d283d100ce3dfc65783991c9932be00e82ab2696086c1314c8389ce139464183af1c19320e27584e51bd931be15584531c820e647ba4489884a00e20d5c08b09d6) (ReplayFast.packedGroup 6 0x107600488c6881f002443c43ff801221d21d7c6f90dde13b21c4ca1119ed0dde88c842724b50d9e0208a668447041446b41c988f604920e2c21b26b906fe02d935c835702749e24161a61e3f4cbe941259f720c5c8a7410f84462a22081c42f1ebd03fe83b8427200903c62aa876b0a75019e5718075170500e66758d2915c634bc5c189c1266900260b081c9021e03c401c85550ade1634033810f003a03c42b780390aaa002427584e709ca0f041f783eb12de37a2078c0f11daa03c4004812501e2043c0208f7b02063e1c01c80ff1ef2192c1b3842f30b23dd436b825a81ff03c401c8541101220f40e280ff1d420b747a6410f81e2043c1d78f82821f06ac1bb810f071206ac035803909d607241ff83af1f963db47d4821708363ae421e81bf1f2e0f747128251193906fe0d58f6d042e3ae401c8859037d0ffe0d5839d1dd90fe621785d0821f06ac1ce8fbb00cf072401c864b085e114c2e88067081e006c087943115060e4a1c4c1ab06ee00e40e482e3075e3f2c75c83f907123ea21fcceed038a210c4068540875f0e740d54389885e0e1e2298476835703c401c81ab1c9238f471881c91c9a3a2c3db880f18fe150420c84271c8a38ac3259594835706ac0b0cee117f600241e08f91306e05820d5c0f1001200e41c4838703563a821c3c38701e20e2476a8009100e1edc40783af084e04921d7c1dd070d0e263f18008870f03c40048f830fc639421bbc39d1f750a3e5128b20833b10dc0d9412587963dfa078c0f1024a0e5c7dd4161879a3efa078c0090782040c09280f1102e20a47df98371f2103c62bf81250732160c07841258072049421781610c8e1b5c081800909ce13941e5828f06ee3f3cb13819d1e2a3af42c18427087e2062147c00907960e6401c8125085e058432386d706ce15241c383890b06205c41498371c823e4c0ce828f1d490e2671a8f0d033a0a3c748438780721554b1385711c82163430885c282c300240b083cd108105861b383970a923e5cc1b882f104e1ee440a81612c663bb21bbc39902063952092c125001200e41cb83991f52391408196271f5a3c142c18817105260dc1e08f8c86cf0f0400441c987960022092c009024a106c0e483cb1f6d0726092841b0842072407f8847107e1ee440a8160839300240e483cb00720b747aa41c980120f2c75a41bf85ba3d620ceca4d0011049609288091022204c41e87b90732160c1cb98310339049627384e9024a0fe41fb80030a2a0de2092c847107e1ee440a83990b0604941cb819d81e205861cb8583001200e40b0819d2c4e3a440d5c43d1499067675c8f0f1e2105861cc81031caa075471841258732211c3dc8125020639542a496331c61049601f8397107e205442387b9024a560c77641258b06320408193a51e29040e1e6800881e339247848c811f7500260d583bd033a00247578161001203c40ce810309d60fa40928181037e07340e48c2c837f06740b0812503020fa4004810309d613a40e48c2e824b058409280090356040c60281bf0393064c7db41bf81e2040c9d4880d10be139c27284bb12223caa092c00903560efc7df400981e206ac08184e709ca06fc0048125032612ec42d885f107a203420e93a9077e06ac7c380671f5904960b0850b0356067401c8ea107ba5a0c1b38e2b073a3ae42aa856f30c616342c9846f08b218b45234009820606ac0ce8039072e002475c83bf1d7a4ea40e488088013040c01d84eb09ce13a427281930976216c431885f10261e2440696310a220e1c004812486cf058428581ab00720f7402f963f1d8e4cc4461876b08de61343638680837f3b9c0ce8eb50aa258cc07892cf020503c6078842708423edc7d281bf1efe20b407884271f6e10847d281bf1efe00e420c81030c8e1c0440d83671a4620721b3c0390732160c72696271e1903c60ce8eb51d5e106c75481bf1d420e5c0788eb88393204c1cc85831c56589c74841bf80ce06aa078c039033a040c20c81ab0afe191c380881b069e0d1474693b501e23a520d5c1bf033a040c01c84e709ca06ac7c98ea51f22064c213872f0976217c40681dd27523e5c7cc862f0e021cca0d5c1bf033a040c01d803909ce13a4c1a882b22ea210c42f880903920d9c6228c2118fe06ac28a83f706ee18bc38087331db90dde0818c210a8606747e58c391d710d9e0b0850d037e067401c841906ee3ad420d8ea907123ae41ce8e2b072e0d9c7504389837e0e2401c4377883206fc01c842708423e941bb8fcb0713191c38083d086ef058428681bf00720e7472683971efe0d9e2298ec707ca0d9a0e4c19d02063edc7578427187107162109830837f058425f81bf02c213ac27383e91bb906fe0df816109d6139c1f484d7186106fe0b080390cb61c5427584e7038a1c3c38183e91bd63b045de4161807205840df81c9083236941bb84e509ce06fc0b08c4709d637a40e48b331a420fac70583d10bd209ec26f8f431e563e4c1568ee886ef06fc27384e5039205846238377023a2f621bbc1c9037e139c27283bd033a05842758de907ba0fac20c80391d423ad41cb84a512a63ae20e4c4e709ca06fc0b08c47033a040c6fb8e6303920ddc0c98e8c8393398c0ce81c91d190dde27384e509d606fc6f483dd077a139c27284e91c0e00e4aa68d8f1efe0e5c1cc8fcb1c9a)))) (q (q (ReplayFast.packedGroup 6 0x18441b380af010d048e36b875101e216642e240af8072000c042862f0c22398c20c83770c8e1b5c93c4087a31240448c690ef22fe1524213815b06f23a747098811230645cc3c493cf024619347434039800602f401c82e30939000e04386110c5e02f405783c708724d7c528800323ce408c8dd8425006a0de4404883d084a18bc2c483eb056a0e348e3844b08a6474431d847f07ed000e308862f017a02bc1e38439010e0fbc9af8a51010a000c01a8129101622042ea88cf23920ad48de412986f2153420c8fb3201e46f2001c3ef0c2218bc05e80af078e10e49af8a51010a162c2c48002810f0fbc308862f017a02bc1e3843926be2944042858b0b1204a41cc8003a04a3664467887d110a20f440783792692000c7fc808708f2406c2258f0a825318bc05e80af025110e6808918d231e00d446793650a990f1e05e80af010a407c1e38399236d0f1e05e80af010a407c01a918926be18bc8ef85890c220fac15a838d2386114c7d98e9c856b162c2c4801d0c660fac1c68a770911057618b8e62815f16bc7314087803a10c4083808708f502b601c82df0939025e474847a810f1d5419c4085810a56bc21c84190c5e010452895c6810b140431795af087210b421d8419010a0d9c8c690ef231e46149d28809107a18640ae4085877a18bcad7843914a210b421d8419017a18441f583cb25fe025c1bc88091022202c98b883d0ee61f6444080852152471c7349022810b4bfc74e8e9b0b9240648df91c921ee428c8b385170b3a166c36f815d01ca02b40438085015e54c415a81ef18a10ed673191848663162c00e8a470ea2574a0f1c33103c50ce624889e9106a24fc22a8494866338cc59a84a916750c9610081e8853f04441734259a2fe48c4b5f910c841f11b41f28674817b0924123862d041e295c1f7847b0832161c0358c1b0e2a390c4ca95f30179083e458934b0c5a18cc20382470492162c3178589003a083c3f195f300b6295c2c387a90a76268c526846f086204c423683c10c0a0f1c19c420f849218b43198407048e162c3178589069a187452b8341069a09fc458934b003a161c08482e7037e0964657872520e661a43d493ce82130cc43fc40bd8c5e09241f78633080e091c9af858b0b1204241f7806b269622c423d84790b0e0824150950f09e6245410781d903a202f44f08978821301ac9ae805f132a11ec14f820881ff0424810863326be00e4123862f0b12007430896c92d3a069c09280ff01e2166449441098796025e04b90210c664d7c01c858b302a091c3178589003a184438c85990a7603c45f54097a04218cc9af858b302a091c3178589003a04241e8832501e216c404b83af8d36295a04bc3d10b7209fc2cc86111836025a192c62f02120f44319935f0072162cc0a8589003a0b9c328853b0b620fbc4ff410980724084319935f0b1660542c4801d0a02582c63a8479098e0c9439484f12d7219d40e7810905cd0c96280847b09ba18bc1de902108f2131c9af86332c1600e42c59815003a13b43ed89bf06720784100884b03d10c768dd81298732408a04bc9af11a256d4a4a403980c2025c01c8a650ad500e6030856b012e01842c59815048e18bc00e857f087610f49078a57087a10c421d846f07a204a41f58e2511ce3c0c01c412988620fac4738c1a812f0fbc030858b302a18bc2c4801d288a11ec23c8431087a04a402380c10402025c09582d911fa0d04192814100320c7456a83b512dd025e023822f02a24d4404b8104825311ec2188479288a007413f81290402595c099812b068215f412094cb12de0c72030c061048e1064c5481a6864b01a476184e31461069e731969c80c3091c3178589003a1844238935f0c660fac81096c92d3a152c23289f3064a01840208719149227142cc87b701e2203c65493a880c31194192824708e24d7c31989f307d64084b4e862f2d920fbc2c58589003a0f044b78061094a1bb4b0f80990482069c4de83af241d1bb600e812729ed12961a781a78c8e32a473140618c2200640328061034e030493c8e3b0dae167c25292c688e362a4bb84465848e162c3178589003a1844319862d07d64084b64969d0a9601044e287b31102171c2cc84650a750c96319862f07d640841de83cb07de18b42c58247003a184423889f30e320c942cc86ed12cd0c96b64969d2ec61c642cf832525811c6652496c92b6a5a72094c19f035204a444588fb04ce09040a884788253067c0d4888b02511c5660d82091c85101e38c934b0aaa15ac38a8407069a162400e8677068214ec1f786052be51c6e6e982a91671181600d820108f21c2c302818c8e3315ac21c862f07a21c542b584070c5e09fc2c485550cee4f3a203c3ef2c4e581c4b6848f18361c5431785890ad610bc21c84192c4e581c0358e4307a20fac203935b04111c56b03870f8aaa30d237cd08b1f1d1ba64f7875508f51916bac98731c42292a2a6c54d1fe5188e2f2978685ff0bfc183824a8c3b143410045d19cc640422e1c0331751165e98a980a8b070f8c1c64543803a237a011c281004623aa2a0c24d04aa0174708400980122ff2068c00901a1145600493b28a2300242cb44eb80124c92274c0093105139e004956a89cb0024ac544df801253ca265c0090f49072e00481ca899300243b2443f80121e9a21bc0090e39) (q (ReplayFast.packedGroup 6 0x6661f5863106a20c4c10f826318360d0c90e806716ae44ccb50831b0eba038c677884f19e61a6c2c39351098613b41188997273a100409682cb08f60f340c04067a266087c1318c1b06a202dc1a1921d00ce16f4a4e825305ba1d74063828d16ea33b40cc88bf19fa1af439e835f0dca1a8420785fb06dd0a361af91330626224c18d8b7317060f3c43b86bd043a0a343fd858707fe1a245bd433183f207cc5ba4253843e098c60d8351243a0cc2033c263043e306c1a88313016e0d0c90e806704a608741e38b7516de224c1e7cb7522665fb4a9d87fb1a324e2c1f68f6516ed0f1e1a883130686087c1318c1b016e48740338253043a0cc4899831b1996031c0cc87cf1eca0dbe1f58cee833306648994331a2662e046978cfb19b207cc3a1836d018e200c0ccc77d0cbd019e899921d00d6019c5c08d2f19f633640f9874303320db2033c3132af657ecbe8921d003a551c198935d05864d2c118826f05ce156416488df0b762e341d38d1908f62e4c03384192f621b843794331a4c61a9c92f42dda4021a9c90142d5972e0c6c6dd41d59aee368a0a4c74f194502de60d821f04c60c4c05b82dd04aa05349ae40b7843e098c90e81d50cb60c4c3088351049a095411782f705b602dc16a957b171a539c1868bb108f20524b0484a309ba01ec7af802d1a32444403389b525b2503435c861285ab087c1318313049a08c428e82f2816f0c4c131821f04aa007402180b711ee0f34abd41d583aa0dbc19882d508ee0bdc1e3436f803a19dc33f88de866307542fe821f26be1cac398826306260b941e3833106de586412a82f720c90f1e301821f0e561c8c18982630a810dbe1898263043e4d7c30181d505ca180412a8fd1219e11d4bf4930706dd07561f78d1906262ec425186010c06087c9af826304aa01ac0ea433185d2148c33b864d0c96240c23a922124a6444c92397cd0fbe1ed44039186859f3c3c12642cb849a3c3c12a42bf87d63dc215dcb6d0636326a131c001043f0d34bd641d5a26613e4666414d845e0532067c9ab1dee033a0d0c13f03e601d44e44197a9a2132a0b4d899158d04d62cf89c517525b3c3d74123807615243db87b30ee2203c44082bb274a12dc37f410f80b2016c08640ff8002093a05ecf3707e102be1cc910e815b232c07140a588821e749a34087800201fa042d0c711f1018602c83e680070b0c000c08505be02b4001862f00020214030858b0b1215fc00e824b00d64d2c458804520d2021c05283eb07a218cc31683ef12fe13b45d880af0d062d5cb4f82092546161c50e82cf0cb6149c7be87be814b4d7402c8045037e00740868419125e306c1de80a4810f000c0428061049622c4022906926ba01640df80ad0c5e00044a483d10342021c43840ad8002000c04280610c5e09fc1a682df06820b64125934b116206fc9ae804500be04d4184906904ee532c1e88633086a119c4d3400187de02b4060820101720214053800300c20454317801d0c2202f445881bf2c0e354c392841902d224bc15a83cb07820004078c2d9061100065a489b1000217243a0819680032214443880f0f7207548ea91c1274a12a425a80010b4d02f605680030c5e03fc001808500c2092c317861105c603c40428047018206cc00180bd183d02b604285250159019e0338cda81ff184420c80f1878203fa042c0f10832048c9af858b0b12000c317801d0c2218cc1f58907010a14ec2cc821f093a592413182bf0782043a15fc3d11cc64f3c8bb91b522d21c34852426388320afa10fc2490b16162400e812326be18cc00180f1120e14ec2cc84190c5e184410f83c125fe3a6c15a421f800603c412484190c5e184407f40f182460fbc9af858b0b12000c317801d0c660b2c48984ed05961b5c319801d0c22087c078859904c60ad493c927b21f50ad673191d884c7098c8a984270e064baa131c6d724f21c0c4e1421f8dae0fac319861104c6087c15a88e5294e006c458839124f25a72165c633003a184432382cb14a222a43ce853b0b32529c2e388870f723a2c191d0fb0856476a165c61104c60ad630882b5057f0ef408742b594a2184473191d923aa476c9538c0684c70f2c1e08125021d04a601e895e8247000c889862f24aa461c2a880030c2258cc73187b308325e144408e6d0c8d043e73191c123b25ef487d40ff9cc624da05ec3cb094902be05680af000601842c5862f0b12007412480451df249548f49229246a02f428d85990b3e168429d924123fe4d2c07f801b20d2532c19182cb24420bac35987bd057d03fe022810504c648843ee9246817b184492a8e3b230d02be00180610b1618bc00e861124aa461c71d85990b3e168492091ff0146297c0228919079e017c13140878a120802042c00301fd00e6570810f15b9000e00182e1017a18bc24e80af00720fac810831c807302bc01c808726be000c04283ef024610649de86c10661048e01c8087017a02bc981935f0006162c2c4801d0c223a6c2cc853b01e21d4433b86e8815f021c9af80030b12154474587b3110202bc0918039017a12743178129299e452c2998a42825358ac091c039017a1274042862f024645648409295042e4b7c2998e3882473a2c3d988810aa2021c9af80030b1202be05783ad0dd102be00e86110245021e05e8039000602142c5862f0b12) (ReplayFast.packedGroup 6 0x341a203c0c712550ece203859480c3017c030410d87e20ecc1f34063885a58b42958ed12b26018c08643c784aa0e9600085552ff9043e21d810e869715bc76841c1883244549e589ac82ab1bac1e3413583820554ad04025804a11fc8288135234e11d41a5928d074a4a3c91495b3072e3a2c93b87b31c4a22042ea928088eb11fc828813519024a341cb98a924ed04d68d38135245207ac12680011d161ebc98b8489216104d609a83a5879224bc245928a826b469c947922908fe414474587b31102129409a8247251a553cbe38474826b12948d3847f20a23a2c3d988810f5e45d4497928f049a04d493b98692cba4a041e9859f2c5e38741d290c90956125209ac4a5049a47b48d38e8b0f662204497841900824a3c2a582050ad212b4940962f026a1b5c3239290895b48a48d38e8b0f5e4c5c8f68e7d2416129412684891a71129623f807f20a112561e5928a8917109c212807905ca4a42244d1ed08fe4144140950f1cfa597493b447fa34e1224947847f00d63a2c3d988810f5e45d449783c10796115c1cc92812516092c93b859f2c5e408425583d3074912261e6847f873a4a3423f862f00d6257223fd28f2452469c864839d251a01ac49c83992502115c93b8c490acd11d6712928088af4144012839d12024a32208c001053f0214a2e420d841a006c29b8079053e46bc8d3949529ce564c2258a3523490a7e731820d00f20a7c94442d5952a2f345d68f31177108362aa8571065d040618282e6813715c4032809b28ba17340808085047e054452b41018b2a026e12380010b9a073c0eb857105aa098c768927f013640542a7821502021edc7f6880f0ac6414c21d8501017a4dc40a8875e8137173412382d50ae23b44a4a809b0b9a15c416a820d0832098c00081df039e388423d89e70a023672106c2470b9a15c416a8ed1020226bc23a800104c649fc2a782150f6e203c10e820d152a2c9c559822915fa0f5c594420d8876158c6c3410188ea0004080806503be073c10680470e5a00ac23f93a71739026e10681cf03be17340328101048e11d42b882d504c63b4407289af00ea011c1e5802b0136122420c8d9d0ce2115c2084489841a04040328047005611fc9d38b7888ff08340808065008e00ac16a80b914c90b562e6847f05aa4a4223fc2470cb617342b891a70dfa60149418e6288eb091c2e6857124523b44ba544718abe0fc216ac5710aaa0b520d4ce4f2349067e0cf81a903d1119e0209302839b12f40e644658a521484197443985525fb221ad39f0e71108e20985872b750fde5bf8a8916de61ec5be43ed8e720cba1e7c75d19b1047e3a487431c3102a601b8fbd023e02a4b1140cb806e0464065439580364eea1b9c7c709fd0dbe2f586f50ed613821aec373095a12dc556432f8b260b56000858c83ab0b540ea428d8b3e170a0d3d4e704950216319800100fe000404280878aaa2402042c00120b60a34043862f0c0602149ad839504fe011c1e592d1020e32a40d34085810a03740f0849c810b000482d808704f20d3427993e3051a180c1f583ef204208042778025116e41c42388a492a6e4d4404280e513e641b4656428d810e0b9c000870e810f0004301828d010e416c197801b30361272197c65106820b42146c00100fe1274000905b0c064f8c182830709da0b1c7b3828d05bb09e4a2b428d858e1554000859108d60b6461f848b195a0092138c16f03961fd4197425386ba0d641ad8d72844b151461d41ad818e03b4a0e94b680f306b403c83c9225901e60d680790796423a03cc5bd00f20a3403c912b073a01fc7ff4079807615240d682250c2200043168633221a0ef41f791230116351c10c8e9d01ca21f444284191ffe45d43b8807926a6576423e818f106a3694bce4225a1e63a2c3d79175224e06b4b3c83d3077a387489141ad85ba06b4895839d072e3ffc893912106de09c41e841ad835a094c7ff41ada1e644a41128e6302ba10640d68646844b0f3c890910d05ba423c894836f225a43cc2a58247269e283488287af2246015c2b49317044a3bf414091091cc605744a485b50832191a1e7c36f225a43cc16e908f225261a4506912284e343cc7318e2504e10b761e69129225a44348798041079e44ac16e937f10c90f3e02083c12246167c731815d0a262ea216ec61705b9094e12990f2878f1bd427643b7ae2e298a1b7c3c921e644a473184190836276c89285570e02574a16ec5d50782448a146c03b225a44ac8798865072e1ecc8908881049a389488697c7224509c67e8805f077a0f741d39129071e05ec20d912484a7398c8938399224215bc129826394160004a1a425388325e74adc89da837300040dc421f823a28aa0f5d65b03335eb4b6883ef18c105e66838b77063633ba05bc58704623402033c34d06a2087c1318c1b016e0d0c90e806716ae44ccb50831b19fa33b435e873d131a1d74063835f0662063c0cc87e51a325aa4435886f0f1e21341298cf30d1204fc42793cd298e43c42078cef02f20fcc1bd828719a60edc23c827100ea5bc44e99219084607aa129c21f04c6306c90e806716ae44ccb5081990fca3464b54886710620c6c129951b06f60fac95442539836087c1318343243a019c5ab91332d4206643f28d192d52219c3f797d1063633b423d831326a20adc18d961b24c9))) (q (ReplayFast.packedGroup 6 0x32822d7c1cd19222b0c659887f128d169eb699452852322e4a70829087f718ec2a3893d043217dc43e83ff107a1a341fd459da11a10ac860459ba4c210ac88b437f98f20dfa2c7c2db145d126645b8321004911fe3948498887f07ac91c43a387ba0f4215ec43f10e50976015822b0ca90036189858f0b2a5f2418f859b04ba11fc0068c2915b60e8c3ff878f114e0af450894c319d1166e1a8847f8626097427c833115b6047c1b587ff0f1e229c15e94c308fe094467342bd96fe2e043338b70801b003428082bc801b163c46c82e12b865f2423285930a1a142c00683370e0d164e1f8950f1f11163e1709607000207ac16f8f2720224114b5f8ffc806b00d402090108b1b1c04643458b85be28f22c1c21b089909ae368826a8ae7003c4864165801e059208fc74d023d136e2b9858288c707d426d4405885e118a013c0270809073623781cc8b1301fc62b454fa926312a0a9c1cf02a514d699d84488423084437b452d8bc628ca291c6031431140e471876c88c7077c53a42dd8c9e118a0e2c1c505ba10c60228d0e85bb0b64018804500fe01ac20c8431025604c416e827b069e4d740df816500a601740a68e290afe000448b847908220fa41a44411a602392c4668d5f0e7a1fa21a4ce43019e023c780807d018e215c2f988bb1256372216ec03100fe4d7402e8e2900022362166c2c5061106a60d4919085770aec8ab841b22910aee21392dc851710bc248417b9cc6476a08dc17b2fea32640bd8cc30e9a2dac0fa836d193205ec661874d023632fc1f48acb28e2329a0bdc28b02370b34663817b19160aec5fb898302361844a518aca82f70b3415d84f5264232640bd93e6859b0d3c63242bb869a3192145c3ef197d07be1a681ea82f707ac1a4811b07de046c56581eb0c22331c5fb8983197e528c15d411b8236330c64c828b1595046e64c8cbf26424f9c6618bf71932331c65f8b6b264252fc0bd85c126d64cdc43388690fde1e641a08c8b27e255dc9f78855023656a20bdccc317ee32646638cbf16d64c840f7817b0e26504215dc341191505ee64c8acb198605ec145c87f07d2329a128c07525ae071c145417b9376161465f956910e620140bd81f3182e5fd4a20417b96d216145b54149942a2da2093c5cf13ed007e06381f90e9a5fb442b87fb0afe4e2c00f8250802b314c18d8b52802714d43eb401185be011415d804705ba09fc00880130b665c247354013808a0aec12a824b0ae2157c02382dd04fe0054008800f02f608a413282631462049c1a7804701360114009800f022a0b340a480f5135a3eac1e880b30921052625182cd169207540b795af2ee24ee41f489b102921b72166c2cd2e9505ee02282bb04aa011c16e801102f50aee02382dd04fe095c04d8045005a0054008800f022a28c4093834f06820b6417282bb2e965e94166d2311c86107cac8802508a6489a15dc05308220aec1668cac85772db456682bb00ea40448198669208910465a18bed154601d418a8feb202240cc8228c1d12d10b3628184b7157a32145af83150e8601d45119011206641140b582cc853f0a7c24e42dd85ba154c02284110abe5ff2208c2dd008a153a16ec09b008a0054008800f04aa5e9451881270bd248e41e48aeb0bb20fa42bb88b6830740441ce918a82f71194735409b85be148c022809b02f6011c0228523001e004400a8a3105be104404d8341024e045416c82e5069e4d440c1806f1566233423b8a412ec5060e029935118e61144103818305ba163c13f825708ae140c282cbed17ea0abc5514503896e53f222bcabd190a0abc64442dd88ee42ca0c1c51f0a5208d4833417b82f62c7c2c882dd26a105ee04d841105be011416c9351034e31ca04dc41105be003c00a8011024e28c42918045008e04540bd82552ffa154c13f834f0682014c12b809b011e2d2478080f5055e27e425b94fd03a9026e2918047008a0b7c0078011002a28c4208817b04aa5ff4125809b0e6a060c37e83e92771060e007801102f60954bfe87350aa61194735824b04fe0a5c056834f0aaa15fc0098477030614041e880b309220fa42368d9d0d060b545e28f030d1e4c4a0c1c00f1a160fd42828503030607a21fac56707a105ee2ca85890a5a114445b83f52a1e115cb008b1f07220fc4685817b0a1614042768d9d1f5e2a0a2c4d30d07eb16541fa441185be003c00a80111462011424e855f05b21044c0d8569a61a0fd2208d351093a539c23b84112165157e00082548a9f154c48045378fee20ea205c559081514b66398255049615c4120452385be148a293c2550002253a291c1eb008a0954000824b216208a4252821d0afe52fc24488c90929144e39482d9061913e65718b831a5a3fbc69744f189961386731918c8997398c261d09d230627c49d444ad87620f9a255d777007a3bea158c2b11a4e0c4cb438cfa856307ac25580010c220c4c1408005063e358c5d8873b095a0ac45be968716e912b6672968719bd0ac60f583110f4233dc15884ad23e6395c3e944adaa8a40bc66f44aba97e12245ff81eb063e2ec424a84a5062233e486691f32a8a21ac10e806b114e093c2bf90ac894b11fc5684495ad1e2dfa245c25503d512263a4874519f111fe66f82af19cd11d63a1985f14350e2e46a802b128a0e2c29683e6887734745c08ae10342) (q (ReplayFast.packedGroup 6 0xca4bc181f704c615b400e857f11ee357c26f83e9119a392c39e971f06325c2c1f3459386b20004858843d08ca0234735443da6961932194c359000242c40fb826308de0d3c541427183ee0d64000826304e211bc4a98a8284e307dc17e83e904e10bf60fb83590002007432282630b5e0bf41a883430a1610d495883c1030109c61ac80010cb615fc138805307ce0ca418d8bc117161e0c5dd43e7961a35046da8aa5175509c61ac80010cb615fc02983e70e8a09c44478897114e2014354868928822c446a28aa5175d0f9e1f38749065210f418d868917a510f635488af100a0db21f3cdc71a96213c5d942718be209c20fbc35900020f9c21e81f7260110f613185af06b2000452c8571003a1554b6184650c3107de21e83e706b2000452c847b0cb615fc2c997832a9a07dc6af868b2545164e21e87470afe0d64000847b07ce196cabf88ad10de42c433e834d119a4dac11d443d887a0f9c1ac800104c6164c58e858d2781164e131857106b2000400e85552d8611942d78a590b26186631182a48b2715fc1ac800114b211ec2c9847917ba1864aa693351b21164e1ac800107ce15fc52c847b0e8a0ab423c8b8f2a9a4cd469a443d86b2000448543e787ce0d64000801d0c8a098c52c847b0832029c04683f10b1a0f444ba83e10aaa5b0c086843d0ae2119473584c12c56164c0c9918d122245ca326c3590002155417097fc8c330d64000976687cf18642d783590002296400e85552d8611941f883e70c47077c83a84788c3311ec20c83c1247916be2aa8e9309bf0d64000895287672f0c08e8c36874b0fa41dd435987661554170890085fb10f41a88a8284e31d143124087874a021a0e5c3ef069e0004a0241b98dde06e20dec0e902c716ec6df85af1c062f340b18df306b209c461e87490c9a1ffc40188a7037a60441a7857f09be38120b1c359164e09c461e8bcd1c061d2432687ff10061fec3c788a70fde188c36b81bd09be0bf40e5811502c50bf62bf8e030cb638bc2aa86ab120636220e5c271187a0b9c1a082fc837b2c9c1388c3d03da186418f8d89027a06f40e5464d8e922c9c1388c3d03da0daa138c271179911ce239802484e336fc5938e0314220d34bef419782de09c4ad381968c470d3c70242fd856e55dc6d441bd9b7e06f40e18b27018e25cc0648de129ca36a4a87821d2832095c17489df05fa5db470144df90062c9c0fc83590c32188c6c4864d039604fc6f98b4d2c421a6c55984df1b51193606380c912e6411c6f046238ffe1f9cb6f95548c3305bc1a08da889bf07e435e887709be1fea2d7cbcd0636380a211c4190846281a2c6c22d2a1d0e36229838c83131b3c0c4849a8823017c51043fb80fe48e21e1cac100ea2d921a4d6a3261a539c5e49342857323fc0a241efa0425bda0d3c3972379066e32b8394829f2dd4544814f16ed05c65a48024811b00041e48701003a121cbee8a83069a0efc20c856f0ada14ac294808d0aaa15fc16d894d02e201ac123906711b60d040cd842f016610d424d91cd03b2387c02984110691066e20c8025019e023c78082ad1a0905c604683a48293616c0d3408d800202342c640fb84fe30a2074c0fb16d203a465585bb069a325c5fa95eb023503ee30c8cc481d303ec3118cc501d232f464b964f266d03ee2dd834d17e903a656480e9192e2da408d8a11069e07aa074cc9701d233143a180fb17ea12bc2d78b692e3e046a07dc3e9194a2b240a4964f03de0ae2074c4cf01f6066c5fa80e902e1066e26781ef01f503a60f5834f01d105c6639807f0292133c81f40fb80fe052481f40e9992e33143a1841906b22b240f6898101d232e40b886bb0c9a261c1e1819b0f2e214ca298dc507d2329406483fb01f6065a326c4cf1592029c1f48ca50c9a32cc237807f138d1936225864c81d3133c56481cd07d232cc65280e90c9b2c7c1be923701ca01fc83040e987d232940e68cb3159203a45b44623869e318a30cc34f0b75169e2d394a88c0b36f45e5831b1bfd013e1f4806b0c0218644b985f30c2203d41898791018e188c3028b5d009d188e6e0892d175918665ef86010c0a37045d68db1284e36e2302c2af0c0a2f3c6fa81a11bc5181618d8bc728b62ee2300cb29152a0c6c58745fb855a031c0f694a9003f200c00f877d2a05043e087935c847708ec31196128bef4c1469e82a916150e5622983952b25072620c81c88bb710640d98ca88bb33d7c86a45d580f601841f8405792925cfc0304055a3ce176402a935d005e58ac97c807f21d2294474587b7101e17dc95f83bd1d161edc40787710f5e17648748a51040a4b4c2ea96310bb6032c1cb805725f6091c8fc45f7a5e658c472984192b724b9a2eac5d521d11766af980558bb200bc01e805d23f2017c95f801b0aa258ac97c85f7253a58cc3d787b7262e45d440786b305d20bac02a8379005e106421092e72e9a195c34f812f08fa4b4caed921e8bef017c95f9607072e4bea2ecce630832160a2eac95925a5005600a8c26871b0e341c7852b0729173e2b684868b9b0d3c60d45c788f200922ddc5bb16fd1716a8695428b7716d46958cf914222b7a2dad0b11a5616d40f5831f19f22dfc18d81f5091248745a682290afe346c99c824a8b6b33e45bf8ce703d60c4469545b385c2347a2d7c5af192632e456283e910fe) (ReplayFast.packedGroup 6 0x21140f094cb080223d433b84468027000404b80df1332038460d801281c311ecaa6801300ce291206fc47b0832398c5374013aa9e273c1d6847a800701fc00998a90005004e1f78bb1094601fc00080972af601ac1268cc904fe017403d935d005a004c10582c3090a099414b873b04a6037cb5c81a52dee00942358f0113622d240ea80e107d604d47ad816f038e051a06fc09704161cec13f82650586128c000957b2fa2184409b80df2a9e03861298bb100ce3c044d88b4903aa5bdc86e940902de038415e40df826e09fc126829704ca0a0412b9799043a128c23d96650832156447a8153056e0d3406f89b1169207541958dac81bf2ec403c8259139e5b5c20882f8802701fc0008097049a01749ae8cc904fe22c49a583ef01be004c2e384c704e1004e04b80132cca2e4c4d1853112a1004e000824d136a437404b957b0026025c3088e6b0b3214c4ada8359056a106471740dfa696025c03f80012af63324126805d26ba01ec13f83ef0c225ae40128067040243744da83eb01be07a44b182771a12629c2cc830d098a1234ada82db09ee0ad217cc36b28f61ffc5cf93a305f110466d694872d0221ac9d182f917310e062a8934f0f66220473186650b9100a667d8ae11a4e00a466c436d92822d0a179c4df08ed07e635e84d8803f07e4063801f06d90bbe2f7932e85870004a8093fe841700049ff4119812e00047a840a9818e107428a87d105de22e204bc5e1012e0f24161862f0062553c1df85dd07de019c9748c01288e0d5204bc20b0bc218bc018807f049a0f240e28097045a02a204bc6310c560fbc04b82f281530f241df807f079a07144c781190151049e536962b14dd046631782c3006217741f781271456302408c8e63072e42840c990f4824f019c4e7962b00f104665158c091cc61a4a054c97d0c5e00c412682c3160634340338a2b024e0e5c871915723ba486c7318551138a1ab408e81190f5e02a48ba83811e25049e16186310c5646dc89b8e632d7e106409392b884171784018855f041505ce0b9839d1e49082e0f5820b058700c41f59021093a0fac03f965d0062408416141c389da1164208413b82260b9a09ad40910d21e64435878f00ea04d40e1815f01c2139a09cc13902761d822d7c0e10326065a0e1c6db038656722c9c7f1293d14fe390845513d11476018895c89ef11ec45444eb8ce63e8a26ec6bf268a1c9c2de95a689134ab41e58a4888c30b84bc2444388fa5f0419384a917f10cde19b86d4887b4a4c9158617252910cea878e6a882b0f3cb86817887db1d342448cfa87cf161408d426b84d606321c9d4ad09d90cce35086a50d4e13aa082c01102090c965a2965c83ff316455f416380be4d741bd806b004a110c0b183c903fe11240e48bb101ea1814300857707d606f445587591b8107fe0b185571fa2017c00e81ff08860c9434089f70a3a1d5a192c32502c6155c7e8805f003a07fc221867707cd0c960b189910725058e22187e3087a0f941ee83eb07a2058c20c83330cfe19dc52c8433064a4d0c1c9d4e71c510c9603f841511ea0c92199c4c509ba017c03d935d05ce11147698461040207a419998a6864b13dc2dd41638fc6017c221843d07ba0f441f583ed0726058c21e83eb07ca0dec19244159d8638a2192c4a3004a22c40358325011e14fc2c9432582a24d0cb8a8415091a5814192459393623c0406780c7055a24ea29fcbb1004a01fc0358b4d13623c044558759176a5b04ad6834d169113de15a98a10c2e34120b1c05f07da0e4c03f8163004a341415a86173142618426fc58701e910f602f843c8887017c1f4843da772408471443ed8af615bc71443e780be4d7400e8991079238a422190210af6117c1f5853b0eae16a20d3c1a723c90e7e51f853f19ee5b8c65a8a3e86fb11e4b7b435985ce0c144d142fd8dde150217ac19314e509c61a08d0883e307c479e426d8bee34ec51485f71b4107de52c81132b620b842aa97fd03ee02e4197856d0086542c2b889651c420b9432d857f04f2254c46d86470832274468283f32602357cbc188cd0d160bd439e873683ef165404682e10aaa5ff41a6832f0ae2388423295b1022600941a7864705b60d04833827f04ae4d2c04789511e0207542c688f507e201f406284cf10fe0f444fc83a10d7a0e7a0d4cb89176a2ebc3c18bb2813f0a0404f411386b200040fb827107d2098c2b8801d0c8a1554b6185af011a142c1f6811303520bf4136957912960f441a195352ff90bf60d4827104c60d6400085552d86388423285de835315541ac8001003a16bc710827111ea098c2b888db04ca095c06c80c502260bf40fb850b07da1ad41f484f50c8a02341a6824b26ba0df44a982790e1210d41e8841908fa0e841cf88ed078a12ec42d8863107a1ee474581a8878b01e44b094cf030d0e7e047807d16920754a2a816f1e6620ca1bec8b105a10ca627b8078822709c413185710aaa0d6400096c30b5e581c1718a5b001a0a9486281d90f620b5c08942fd8aaa0d64000827104c615b4b618bd684e3098c2b88359003a11942aa8271063e0b6c833427183ee0fa40fb83590002137c384846f04e215fc17e805326020f14a8c832917c62f0c5ea987717450ca6a8c80750cbe1de43c78821073e2554a2c837d00f909c61ac800104e2164c85880bf087a))))) (q (q (q (ReplayFast.packedGroup 6 0x107664d8c7705522b3220bcc8518d20aa455e441181f205ca206cc91055e2b0a077c0ef00f110160a181810959088e00888f90042088a18ccb05081a101418c8b4108220fbc59f4411915e1a2c2c28a52881b10144398b4115425aa459d440b8be2538a202cb41100a2c6c2318aa086332d0418c8aa088030a5c47a4209863e0ac401c920d00ea08221efc46f08910f1660c8c2716a617d462943bb938a1ebc8ba83bb0dc212bc90195db24890eee4e287b31102096c37f91fc875700c4189975f2d0213ec64d8bed07563212161c6e11c59007600e82c2874f007434a42b9803a0ae212ec01d04b90e9600e84a087170074205436f803a0dba05ac01d01690e2600e899a86d700742064359803a2b5219cc01d0a590cae00e8984864f007450742f5803a1b3215dc01d20cd061600e8184854300744a24289803a24c211fc01d146107be00e8a1c83af00744b541d3803a247a0d6c01d121d06a600e950a8343007447b4187803a12020c0c01d11fd05de00e88d4805700740154143803a14ea081c6651d8103ee216839481f3110c65d8327196d032e11f869b11e1013602683cb005a01fc9a583ef07d2135c1e484d5097e133c3848a831c5e59240658e6b08b5032e38482e105ca4874b7b8053136a4aec86e954f040a560c60d807d169203d4780808f0f5e0d0443f811d0196094c0ea89f90fd62e640a185ae809b0b8403f800301f2040c02680fb183605c6a2490b081f70134714805d26ba332408180f9005a01fc0b09449069a2d240b180fa82c338a402e935d1992000c03f93011c960c641a68d5f04760bdc15e80fb81c24372026c10301f2000c016934b00fe091c1f480fb009a07dc85840fb84c615b42329759011a03ec1e8825707420eec0e981611e02023c03e8c1b055e0324a2a834d068227e441981710b2607520b0c62129da396c8584103820600b471483e903dd040e01680f90206000c9a5807f011a098c23283d107d20eec0e9870902ab10646824103800600b49a5807f0cb60074035804319921f8c026857f048e1554232896512320fa40678f01011e4e640d48aa5034103e60168024809b000c458934b00fe00740218cc92eb20972016c2e1005a055408180f9009a1404089807f2696000c71482cb02ee06b41ef82992af2060420b402d82aa013428083d10a16013408986350ed6055408180f90a024d2c03f81ad132a4d740168161030e090c15086cf1809061e28586350a1a14047149449045a061c237869d09da0be424b86d30ac9061ebf080f51c8505860b082bb0b6a1614a5f402d87d20554285804d022618d40d6899526ba09fc602847d11624d2c48a802d0ed603e428081d7277a0b6c089979909ea301c404880d107a217c0c384bb2331061e9de811300fe0b847149449030e08b407a9085279d075e0898501009a5e6407c815504fe0b6c602847d03ae060408188650f6e203c1cb8c070832058423b8a8305c2239c1d38329011e2d2430b846883af0aec6038e631b9e20220d6c15501f2013428083e9035a09fc4ad8c04835b0e840898949035a42c4091d2592316497c90090bf02463a2a0d6c5bb00d6161436c900915c2336468381f30359055608982e11991040e170867d08ee03e40268501022633241a7807f0596000c1a882f7183616ec51583c5087903e602685010a16044c458801d085e192c08184552a12055429485211c5e16c419c80f90b6623fc664813682ab044c03f8289116210bca84850d02061154325804d0a16044c03f801d302e01747878003199201ec0c081550a7619ec0eb828b0a061d8c09b80dd06ae0d520ebc40508aa044c39582f70a8218343488493026d0556118822d05fa2a0a026c50b022622c400e80310aae38a4026810308aa3a4c2d481550aea1282026c50105ea044c0188cc9038a06042d68e29043a155c04b807f003a0fa41df849b204225bc0eb804d046208b483a84190656390c47683c504750cae780808f00fa033c064887f055a1f2c0d042f5822600c47148557038a025c280850b00fe0fa4810804d083211bc17a85eb09d614bc25c89d90d3a5124858812712e90bd600e85d70a72155c33b83411bae14ea026c1c5022600c4664897d012e16f423b8d8d065617a41a6834105ea0d645a480f51e02023c0ea82bb277a0abc2c2861b0a8a01346e68dda86b301e419497bf11da064c555432b812e1c045c242f582c225d455582f509810be62d883a485870e2c1d8907483432ed46db81a11b910af6c2d94e7049906e61e5809703724e0c0e597d083731d4400e8909037219ec00e8909057a0b0a167c49d204227d2161c0970006240451641b98372358a15ec001012e28b400083eb003a025c9af867907de5c9c81097b901fd09c65d88a3f227e120c8eb83892d5221b43bd85c4847319943448614834b025cabd4153877e08e20a3c549105e221c9c6413782ee0fc209ac2cf00fd037e2c7847a80272ec468c83cf22661be4014400380fe000412698a900fe0004664824d00ba4d7404b83ef0026553cb7b90dd00ce02b431a873b01be000c13f834107a2532c1618b4901c34aec0c992e881bf0004b7b954f00ce2ec404b957b183628ac68c9133257612cc0c996a1079e0d7c09a4013812e01fc0008cc907de11ec8428479049a01749ae83eb0026000c13f834107a2) (ReplayFast.packedGroup 6 0x462c4a48e6312be0464279926105c6345c604429180020fbc10492390407389407f41398002025c1de92f523c60b7c731842722b903e6001855e81b701e401289db0652109c1fc8d0c812300ec5f8408d811a415c1e4901501224164bd190528123083c82a808d20ae025c12a80f8811b40547318091011a414c212841b20b20094827820f11120dc2046c3cb077a41342de80251fda40540468bf3093a0f4c09b4091a02a01e4731841908561084213802520b2413c829820f0a020dc42298472811b3fb480a854926ee1ebc3db87b322ea203c440808d041e41642b19053004a0ef4280938d209902361b88e2520423994826407186262d32036c5f3018e0d7c0fd90cd011a412cc3d80db10ce21cc036807127164e6c45c85a1011204e4048816b040504e627484c91c3604e43e0416b818e05bc0b58290838f16143a281c7112e22bcc0441c78efe1e5432f81c72a590cee35e8626866706f45d6887f17710c3e0de887f07d233fa0f7ca5d03dd0bee30883ec80af006402b4127812e049a14dc09713950a2604b88d8846f1cc429f420f85c2021a105c0190ae5059600d816483df025c9ff419f812e18d20c5c0552111062604b820a830f025cbe840e381c605a2079c51f01e505c60f5858882a72b6c56940d18a8e03420a2c595173501be18f806e825b077c10741278f46005a082c07505f5040602a90da810309e404040fd8c6e07aa045c41f19aa022c14d83fc81f30f9c07440df88fe473206dc59701f9035e73191d481633fec2159028815f02bc7fe408d8aba602a022cc1b1c85005e022808d012e321c058808d008a025cbee8017016f0f94ba0401781620234022809701ae036c3ab8031049a025c62f812d002e02da06dc08d008a025cbee80b10062035c126853329ce3e8c1e480db038a29a448e82f71d85036e018825501af02c40468045012e3e8cbee83f101ae2954a0c8b1f002e24740a9815101b601fc29983c9031211ec223819f03d603e457540db811a04b206bc08d00622f8404680b12d4600c403f81eb12da22dcbd2401384b201ac00940b1811a025c01880b101ae05c40f540d7879248e4bd896f7038a049a058c097006202c41f880d7049a0fea06bd2fd011a011404b97dd069102c60468097008a5f7401881eb000a09341f8809725fa036c0a24045811a025c46c8031016202341268045000a037c06b833929cd037e04b83f081af023404b92fd2161011601880b101be025c1f880d725fa1c042e985e30de21bec2a081ef077e0f340c583a7049a0114080818706f9037e91c80d78ba6178c01880b1049a539c144809707e226e4018824d00d2539c481830e8163025c2ca808d07e203a408d81eb079a0efc1e980310792025c1f383fb245a3d1492c9243217e0f8c045836f24c2158c40491750752168c2d28332811b041406b80b1012e00c41a783410eae08dc125824d038a121c046843505ce037c262847a846f0d341a0834f020a035c04b811b18820fc4a87816906760dfc53f8c7d1eb62e82082c0d7012e0edc08281d3045a15ec2ba8031012e179c667805d0bd2035c05883410eae38442d583f1028a0ee40ec849b1d26075a082c031012e179c667805d01ae14ac120827b0b22105a06bc0b1083a035c118803103a60b244d940d7883a02c404b803100fe26cc16382c903a615d411b857b07e2051406b82a1020a431220ec0b1006225b21dbc15307e10d2601895e702a502de018824d016e3b0a19dc0970b2a00c462742b9a042092a067c201067607a2058c03106920ae4126821d0162025c2de80251362023c780874b2a4e033c20b827b16410ae65d884870ae215fc0588097006216f401282b91362023cc3d90ab019e17c4a87807c869302c424c430f8c1a5cea058c5e7061e0d24058816180fe42ca058c031069200941878097049a51241178231079217a40e996f721661d5c071935d02c219440584349861e00c42bb8349049a512411892ef300a175c1db434980fe00c42eb98030692543c0b440b78062093405b94e6861f00c42a984871322119431485711b26077c20e42b98aa615fc15c8097006216f41878a9f167a16542e792af1e0217cc2a78af6883b025c0a2410d87e2035c086430f8572025c2ca808d090e15c423285cf0aa600c4780830f0496240cafd82bb06364d7476991cb161d0c3e04b8a9d0b2a023424385710c5211942e78553006216f45488f0123ee092c48194ed2bf60aec2f9935d1da6472c4b942b9857200c40128b39162a0c6c54d42b99672107456382b9061e025c01893c12892280220ec30f158e025c59b8b390b0a179c2f480970062333c8d581c500f2398cb5f8419250e574c94d430f890e0ae42b8809714aa4f0215ccac7012e2cdc59c85850e8a00c42de83f10bce107471084870b9e26442c6857105722bcc0ef85f3061e187c57f888f0d16229c50086b0883b025c2f485e7158e2cdc59c85850062333c8c581c51cc610642cd95d32fa9105e04b92fd07e106ee232827682d305a463995e103d605a41a7841d2ff625c421681bb082d05a620b842d02d210f415481eb069e326a216c1eb069a10b220bc1eb0682105a0b4c43d02360ab407482a912ee2d8432e8168887b5fec0c8416987de05a2081c73d02050a1e35e835f0fde0ffc143949e885b2fa45f682a91545)) (q (ReplayFast.packedGroup 6 0x4ccc0238e9f25a100f6000816902a9002e6588c95023608e4660400787d6001c0018001064242cc1698a7b14f9001e1f7847b000e2994000800308f20c841e583eb001640842298edf05ae111a005c001087d001e1f784790002000c190869b03720d34bb983cb07820fac81087870821000e0058007007a000c20c85d100ce06e405380011e4e0db4838862d00ea046c0ff8b6d0e9252a41a0946f28da1fec5af88ef0fde0cea01ec00b00061064721400b893a001c2b8800102d207ac00582790a45002e0008169000e02141d7800102d2180cb0f849d0466432c0f5400787d6001c24e9021034a061c000800b02d21f5430181eb06e202fc45b8d951ecd009e000823c80170afc24e40078006600c000905b034a061c24e816921661f5498694e700d2164446294e926a2009c0a880b5019d000e001849d07de0fac23d90212ee1000e0008169000615ac042400387de0fac16740018002000c0058cc90abd000e00580030182123c04e400380060274218800b013a262c121809700025e641e583ef0006001c30887e308f64aecb7b89b525d228e401e963312be1ebc13c82e123ea098490c4003801606e40538001034a000c023805b0abe093c18981b107820fbc1e598a924724d7c10480b90115016e005800300020b7c6644003801600040d28097013a010c00180cd269600ac3f183cb00ba016c02c85ff02320fbc1e084790f0e11b407c842f0ab2050c2a1812101fe030a090c1a30015046600587e300025bda066c8b10139000e04e80cd00164d2c9af800107de069404b95f3000622c423c87e300ba5ac410485ff01f210bc78b85590286030407fc201078209ac38540cd813a002c0008cc900160f2c1a3409d813a00041f580ff247102761f5855f00160fbc1e083cb26be00040dc80a7034a0c4c10480bf018202e464f808ba16605cc3c38479169e28dc48281e302ee5e54154899d08da09741f98d65024203346074055873a40e2005c0550002093c15f80550abe002c1f782b1012e09fc00582690c06138c0008055049e0fbcc5490b308f611e484290c706b240c412e405580160fbc001831300aa0ac413840558006002c1f782432a1e4d6c12b8603132a4d74189809700025e640c4873b12360d0417082d3243a094c04e8391163e156c2258119133e11ec2c5841909460ef473180970c22048c0458055215253bc8e8408b812e1844091805521521f848e8930b0115048e4be8e9d21ee428c8ca80d1239104661f7897d01ae0ef400380970c220384a538323044a184c93c859f0cca4b2a070c0970c220ad4731893281af025c30881c9056a05ec16180d6813b000404b85591162002c1f7950f26b613cc04e81df12fa062414081a5000e18442ff81431f4e03e4b7b92bb136a11ac86e8ee310ca046419f96870f6e0ef423e88611f724ba407084ba81f35c1423c400b833a03e40058001268248e207cc001012e0fbc005819d01f20c7c127821d181a04e2090c17d167503e604b83d109460674189800126be067c39d8a3b00160fbc308831f049e2ec410e8139069a076c12b8341024203e432184ff2d0e2d2c4928bb70bf22e9a090c1232d0e048457940f9800204e49af819f0e7628ec04b8611035203e40cb86590bea2bfa0cbc253176204840638d7d184a367c6ea813d0d7a065a0d4cbb109fe5a1c43588670cb21f9c9c580c7052a1c5ca588c15050a360a09ccb572d3e483409c8038833b002c2af4139a3e625ec66f41239a922e246a691f31a610486b4082a90c8634d42fa80f98e3635a2005c00b07de000c10480030626002c1f7827080c31184682400f83262692005c09704fe34e49a5809707de03e400081a507a2002c03d805f00b60184b5c81a90231002e007809707de000c16f897d000218441f5812108f6106400585990a520e447318e9b2c8104861f580970002184400585990a520e4486e89b52b6a28e208cc0070002025c3088ec7147243744da8957072e4a7a07cc5fd012e002e9a58e6a800f03e400383cb0242025c00080070232478c1f781230a4a002a091c3eb012e000409089a101ff408407f41218002001c16f81211cc60f2c17086388243001c16f800121fe264c09083cb23b904860008611084e3a741e091c48233001c1e580c1017e000404b811923c64bd47318427084a106c8ae92fb033a4b8a08cc09700025e6400383c10c2204649b6821904f2485a08cc001110e1ee474581193152090c80b41198002001c1e588870f723a2c8ee8885101e21f498b83ef01820f045a881a5037203fc8b6811926c226d43c391b9120a28dc59786b282330a444c993a4807710644f5838d1749001e00383ef00020b7c01d966305c23f6a01dc0011cc6429c00080970c2200ec73191e2807700ec7318e9d2389001e1f58001012e18441f783bd027204647b7847d02465e6416f800723ba002e1488e62800f080c4be824300d60c4c1488e631c5a44e49d4916d0d2643fc28b88091022203466a93170f12217c003800b044e12ecb6d81208523106423d93e08407438c853962b2131048e091813900020ef41488203142d0a4601d8611000203fcc54901702e60acc731895f084e421c17189d68233076c08c412380020ef492c918b05be5f6c7314119827200041de83ef012e184410490bf24b200ec14882430246) (q (ReplayFast.packedGroup 6 0x10ec2c28a6b24a100661a782df008a01cc2e985e30de20d140998019053602961268144803300641f487530a5e050c330817104aa017403d4073808a134416f801907d210643a98707068a15641c486c50d8604cc357821d0ab22ac40cf800712ea1bcc3e2977906c21052022c4d105be00641f484190dae01141448465043a3204ae1834502661abc14292d12cd6001c3e285d122661054039825b14e101162688419051211949eb834505b21abc1858235008900661f4902109a2029400c934b071e4ee423783df069e0b7c62e40a587d213443a9835101da110422480a50806117c0b592070bc61bc4193416b869e53da052c76709b61b1c05240ed87d21d4c1a8861d08de1d9c576838f0d921e02075c7072586281a055c4d10ea6347cb2684470f3a14d2054c08f0be63c0406382ad06be02a43ba877d27162254149862507fe0bc43518d8081533c04063808f055a197a004cb4900a622dc04785f31e02031c156835f062617ec5da8b99124a02a4345800902da14443bd87cd0b7e03ac07680ab02d502a604785f31e020ab41af8bb517321a2c054430393f235ac58040998afa571204bcc1b243a067a045c04f0379021604581b1012e0c440424095813202e404a8222801f151c0074301804e29c2093d3c52696049a081cce32f09028e114819f0452091c1598465069e09fc12b8e6b069a0d0405181b902e604e4104826d07a205bc35e8103268a061c267814684d309a42b042e38afe5b7a16bc31f0b0d0b56822903d084a5312167d04526923ff2165c3e701d1000600083c4857f000418742b580020cca00ac001002904de00081368567000428e42b180022952154c0010dc507de00081f684db000413641bd800206f2074c00101d10a7e0008cce852b00046f3429180021752142c0010b7509de000849484d7000425242678002115a086c0010219098600084f8823f000408f423d80020fda11dc00106e508e600082d4846b0004614423380024c6205ec0010179089e0008470844b0004bfe41538002054a111c001173908660008d108413000411d42078002081a101c00106e907be0008bc4828b00040a241e38002388207ec00101f9072e0008c168393000480941b980022332059c001016506c600093128353000422841a58002254a047c001011d068e00097f4833f0004858419d8002566a0ccc001297d065e00097c883230004bf041898002357a0c3c001156505f6000979a82f70004bc141738002392a0a3c001278104e6000930082530004b3c412380021d5a090c001153904660008d4a81ff00045c840e18002358206bc001162d033e0008da0819b00046b640cb80022bd2061c0011a7902d60008d66815f0004608409d800234da04bc00117c9022e0008dd8810b00046cb4077800235ba033c00107e1018e37f932b23f901862a493672749016e59580c7019225cca0c8de480ab0004282404b8002392c9808a611abd00f60008594804f002c0038027007a497400093770de61ee47478375135a14041de8147248900f6003811326ee1ee401e90410ba248e4444903b083640fc28083bd028e015201ec00702264ddc3dc8e63073a48e4444924b0836496428083bd028e490a013d0c1022639d2005c00b0796002c1d680071cc6107c013804b00b60ef401e923e80b70ef481c404b8a020a9a01ec39d07321404153923300c6490a013d0bb1fd60e6473a80632171002e73180010cb610944d68aeb06ea439a003c00b24c6001c821800324aa044c03f82e30595002e0039043000649548c6810f1cc6109492d4007800201ac001839d2a82495492f811306ea498c926841f09c1000e92a800310221ee488c918d000e044c4519262800f463488c803f10ca497a001c00122324d24931811324be0e740ee904308320ddc2108397249a48ec77f8501233a59e2000c00b000e127401e80070002012c1f59021000608cc033400380960fac81080070016069402d803d012e000c13f8001004e0184033c169247101861338223218a23c2025c00b00b600f40018097068209fc003800108ca012ca2e8267053e15c400583ef000211ec23c90c70195012e00c823304ed00f600088b700024c3400580070c220234025803d032203941cd404b8016001c0468001261a000c10e83ef30365d2c02589af292a26dc03b405b80020662005c001064231541f7800300b60b8416982df00163b7c97f84a308f2035a005c05b07de2ec462a83130006000416982df1dbe4bfc23c940502362a1c1a6834f0682271c1d583bd0016038202dc00300b60b7c2328001012e019c0b4945d00c20064735800c80cf016c0e5831307de000431995e90c060c0c276800300b60b7c62a804900022d54232830107de076c1a687ad052e0cdc100878480b7315400083eb204248e40b4800107de31541f59021247207ac00181db04d208cc11a809705c242cc2ac8663028500f600189a8800f000403f4003800201fc02d803d000e029c00083eb000605a4c0e91352d3a58ac244400380060f2c02d803d05c20494682405b85be000a01ec56b00060b7c00183eb000e00f41e5800100b605a417084470f92025c30890e7015e3a3caa0812914e1016e0038003007a0034319862d000207bc13c83ef017e16442918d9525a100f6001800705c218b401e83cb0892) (ReplayFast.packedGroup 6 0x81caf5819c808b2cbc57e402b85b20b4c15b8019008a0d5413c827d017e02e40a182c9058e00ac105814500b6108c88a822f02d1016e52880a70032053c379800309820544370806316562f4402d8dc302b6047c07340638dc213d429a847d3076217c44183c100c50546b5f9188829f00641368187041205cc09c81b907be111cabb817b07e64f6c3f94145858e00ac10582b70032276c721826d030e05a4104817303720f7c0d0957702f61a0c17f87f500d61d6a0a1c27905b256ec2c78a0701ea390c0c381a902860594af94143830e06a40b2824b04aa08340154133837a36ac6cd8b09055e48ba022c2d9056e0d04162898b18360a144ed807905f623b4022848b04d609dc0cc857f2659049e1a6828481ef005c07b40a596362c4c2578aa880e703a40e580731936006464a8abf03f6049c1bd81ff1f3d01ce0398abf01d2046c0528c9116c2509c1f48c8c814b01cc55f80e90236072c01e8b6103fe01fc1c2907918f611bc647866505ee421a039cc9501d2046c0e58abf30f631ac62d81fb0dae01cc85b85ed00ce0374a0c946904ae0d3444f407398b601cc1a68bec80e73254074811b03962afcc3d8c5b03f61b5c11d8869113a1e64433807306823212039c4b50b8201cc9a280a50e4d049e0ff8abf09ea0b2c01e987b18d6089c62d80bd192601fc83f84a9094e2fb41a98c9a82430c7c698410ba266306c14282fb243a02ac1e740f78746019a076c1bd1b822ca43f68de281d70fa46aa40d390961d7a049c1230ed501c60388093154101c654f812115221d34085805300e22a645428a8901a603dca5489432daa05cc0ce8a8d0626411c5a694eb15262a5c13285f101d62a3a069c10b150a2a440388a990d762a7c02980d30cca3aac23a8e09152e05cc076819c81a701c454c810b150a12a42578a9b00322a82049c34f151101c65448121024e2a8439f8071151617cc23e810b150a23740998a9b1522014c0b994a928d6215c40187fb0b8216fc41c938b0fde0fa454980d31ec252dc04983410f562a3c35b84e50c820cb2099c071024e2a840858a85152205cc269412782162a1400c8989153604840388a8b0be62a7c0b9973480e301c41a78aa080e301c40938a9b07d22a4c0858a8502422a7c2058897100a52a454840718242049c54d83e9152617c439f8a9f00e22a5c09980eb8d120d6c35e8437081e20dc42890b480e32a7c0938a9b02162a140e68a95096e19945488053033a097c0758071151904ce1a08a8e824f042cbaf8a8506823d6c547410b869a2a22076c313169a3c02075c7110c2902ae15685f30f9e225445c82e30c4902963438685265d01ce3f7874b29561af4abb958509ca4d1475393ab0c7a0bba032c5810bde3d4a027c07908564a7200cc4d50031008e0f581448033008c2f4802300e61bc4380804f01560cd407580a50a1a07a400c87530392001401080fd05ba11740328825249103ae1a281aa8157008c0398019015603ac002833908ed03ae0ef81d9004600c4027801900e614343808351135a493cc2a810705b20b5411b8f2713720c3412a824b053a2382055c223014b008c018835100321c0402789ad249e615416a85271e4d013e00c804e80e7008c38080190ea6143c0e8834f068a049c1118fab009f33c415f8ad68047008c17083510046006416f8073302e065c18983e9204202941a7804e814b275c1a780ec80e7008c1a782e105be1d4c9eb95c300e60c4c027c019249e013a039c02103ca08d2027c28516f2344c56b8191038d008e00c875306a20fa405580730b9a013c01180190ea6161c23b80eb05b61882027c3e900e6008c00c81bd05e603d4027834f0aee0644bb84073804600643a9835107d202ac1a88019069e01e407680a5037a0d4400c834f00f203b4052807315ad029603c834f014903b60c8821f04ed01ce03c801907d20d3c03980ed014b27740d280a481db0ad40e38dc081570d3c1728df92e723d72039c74d06a2014c1b483e9003251c465a83b31bc5008e01180ed00e60fa481087530e0e1b0c36486c51a3e570c9eb801906a21b5c1a786af021608b40558c810546035460d82f911a2525404692090b85042e0cf81c114560a144b98cf1043207f2039c02301da06943a9807304560bf2039c023034a0b9408580790ea61bbc2978019048204cc1a783a50c0e13b40a180730b0a06f419484550049050e949962b235501ce0cc8072826711dc012410b80461732076c023007a01fc2b4402380321d4c01181cf02a211dc28740ab8ea65b74195402380460c3416d87530e0e144c00c8d1f2e9a02ac03f830d05b6281c0de83d507861742055c023061a0b6c3a987070a26006468f974d045208bc50381bd07d2061c4738477004a013c78f4023a7ae1a6434d8023286a006423b94e702c101ce03c922b008b58ac8bf402384524f5c32d869b043a0d3c1428351156a067c01194410ffe1fec453938b008a17cc45c8ae111a62b62022c28519a2234c66c4023850a067c5698ccb19f6031c3e540198cfa0062010c2a5033d0066268875306a20fa400c933308de0d3c999861d0042495c90385d30bc604ac223810b081259440a18023068a26e42bc807280330fa42688753003202ac1ef85bd0ba6178c2f486f1068a01cc297814311d2001402240738b7a0a6c022c285029e)))) (q (q (ReplayFast.packedGroup 6 0x46c0118077159a01c403982cb01222adc18d803503ea03a4551805511665d1c59787fb0682103455d87ef04ce11bca8d949f04ae1642048c07100e6046c18d81f501d205a403fccb52dc501de08d807100e62fbc074403580e201cc074803500ee2b1c5f7811a80ef01cc491811a80470d3c011407180e22d9c0ce811e80e32d6408d80e900322db439f807100ee00dc039843910022244493407780e6067400c8b6d00e203a41a0834d16be2d0c35e953d04ae506443f8b6280cb602c43780aa806f00dc03f897300ca01dc6a28d4d08de2e2408c8ae9070a026469883e91ec501de01b8ae900ca01dc5c4813f0122027203fc41900ee00dc032801902322ba46a696e700fe351446988ad0f262e2404ec1f300ea595203fc03719960d3401b8ae9181607b408c8d4d0b0a019400c84192dce01dc6a7873f00fe2e2403a838502ce34c418996d926a2248405440918f16024406483da80ef00dc5c4807712e600dc665811d069a302a03bc0371712353403b8099806e2ba408c807f070a048203bc0371a9a2ba45c4811900ca01dc2378d45284e02461f48d4080ef045403f80770cfe0a7c026806480ef3f04032c07700ca01dc01b80a51a9d01de6a4803780ee00dc04c8b8e80ef00dc03880a700ed00de03b8037016a006457c8bef1ae100de04c8077015e01dc01b8091006e01dc16082af03ea1d345f7947101d502465f78cd9069a304a01bcacf15ee00dc4b995eb012100de57b831b00ee030c83188030ffa20043cf889d112200dcb8f809c806f03145538af700ee1d3425785a71e46287ca9480370816603a062c34d159d030e57b80c315ee0c6c03f8311004a0c7c57240c388de5c7c0bd40b580ee0264057c0af17de2bca057cd690133029404c40a790fe031204ecaef039a2bc203bc09d00ee006405280b4813b027409380ae813b03fc053809d062a5b543ff878f019618fc06640a7814e019405a80ff018625ccaf580cc818703fc0658075019a0c6c79a80c30049029e18f807e8133026405340c587d22e2a061c46f01c102a65c38ae7018634ec5f78d3e814f01946b840a5814a0d3c66540a5814a0d3c66c40a5814a05cca9d40a592460d3c0cf409980ca353c0dc8923172901960328acf00ca2bdc574807106364cdc048c34d154d01960328d4d0eb20332032c09119960d340324091813201944918090813301941a6819e80cb019460980af181617944918b4680cb026403284d3023101960538099096a13f49e8886710d235343f7889d00ca0294bc640a7850a4f4466540a5896a1d0435e8727268a1afcabb86e71d4e39c204cc1fb033e12d479e834104d902461a68b6e80ff01cc03f8c71157203a41f4887f18d901fe0b480730236248c5ad406f96322c3458380d706322bec0be8be680c70a04a65405784ee0c7c0cc826b0622054a004c0a90011012e142913f09064594128810519ed002e00595c100ad002e005804b033e00140f5809b243a016c10e8a79049d015e025800b04ee067c0f5809b0226015c0d680d901aa5e449ae823f032202443298075001a45446ce4057800a03f4010821d00b5012e1a6807f05be015c12a861d0016026cbc8804b00de0d04129824b045615c4089857f022a0d3c15980992e72293c23b95af018a037414b9741025a09fc3418729014e0dac08780f1014a2d246c38d9d00c503c60ea8d9d02650296029806f02de06543cd87970f321e7c45384c90ffa22fc052808503620c0c52940a580a60294078410f811a194c07a40f18c1e07e411940a582ae01d46c388b301490266115800b013604ac04c823e809701fc16f805704aa092c2b8800b009609041a68091047e02e4051409181365ce417a84768097012c1a6844c8097015c16f807f049608bc10e800b022a04c4029804a80ff0b7c02b800b022a01ac0e2935d269604d41a7834d00a60b641a0814d00fe05cc104826d037606240b7827f027a029c3c6815e80ff0b7c9ae8057029a10c420c81350226017400588b1021e071404d89952652543c2f682571d3e0f441d08e6300fa23b48c88091235e079c8d6407d969207541818f0100fa527c064853707b1015e0058057006b01cc01a81a3033a40bc563405780e6002c0d182cb022a067428c8019006a2b0c237834d00a900d615780e8804f01d48a8400b80160b7c09a800b05be0954165800b004e0b7c09a4027804e002c92c918b006a398c91c841b1112492a01ad7a324c1009e2808017021e002c1e580270305002e089800b021e140400b806707960ef400383d3004e130c8c7841f006a4612005c15101e2015c03f800b01ee0c0203fc11302d626b401ac2030289002e02b83c1000e044c01a800b208a0a34922400b8226001c02b83c1001600d68c4918f2306109401a965880af4d7410d80f100fe091c158934b26ba019c1e9800702264dcc21882ab08320ed44ba86f30c761b8433788991142226c8ba87b911023e0410a86ff0b96460c8b98599078210cc02b41518062154c0e2822481e303c40a8814482d7001c0b0c6f30dc225d20a8c2df01e20fa415c803c828b044c747800b14e103c600381130032581c03f8247037e4d743e2821b089a106437989750dc203c4181411faa7601ca073c19f000d018e1ae81bd055e2c8a02dc28504d606641eb827680ab01cc0d480550346) (q (ReplayFast.packedGroup 6 0x9140f18279072a48446bf89d523e24e4c950403d85c2057401e804f0122057400196bf009a420a027c003200a401c026d5d71cc500f6170804f007a013402d8e63024a5e142158939077a4b2a02dd6bf21c10136170804f007a0574001805b1cc61064215804d073211ec0f1807724920e5449c8d7f077a4a9202dc2e12d7e398caeb90e4807b057401e9113212a453c49c8f18807b057401e805b1cc610641cc847b03c601dc9248395127244dc1de913080b7425c63a89e31cc5013e170800308ce5c1c3d988810f6e203c1ce815d009e000c16796bf2f8e420c1de906a809f000c0178ffd1fca185c1c09598809b5afc73195d725ed00f60ae8e6322ae31d44f54027804e09da01dc0030565007616c82db05a600741e6801d009a00ec02d803d0102013c01e405b8796016a040c01d009a0f2c02d801d0796000c1a08e63140e044432b8095218a084202dc00308ce29444e287b7101e001c88a93a4809f08740cf822900b50136001824b00450076169804d003a29440018467138a008c3db824b0ee2203c72f8003009231fc4fd81251152529c29e8399077a044449c8935253e020c83e401d803a013600182b30077000c12a8022803b398c026803b0732294410a87b7073a0c5c20c80030092027400e803d0496013c0178079083e02048a3819b13a90206017841f077a025c49c8081011e44c204bd093011e4242027c7710ed2000c23396bf0842013c04b893501ca056cacf404f93da14cc86c401d8ab2007201dc4190006013c01d841308a6290cb5f8100813b106400393d30b3a4454927859b0cae0e541538ead24650136731841914a208543db880f00060124167804d2f1600f40888657072a5d34125809d00ce04dc28580ad0921027615080ad06c90266001900b2d7e062a04bc0031cc649fc1ce89db2f3a023c94d4091800627ec731408f8cae03ea040c175042e10ac962403b93ca085c21592e6803b000c7318419007618e400e89ea809b000c73184192f1604442ec84530d965afc4eb402181ee0f74229850d01422bb200ec1110cae0d8c2ec82a10302114c1b24013840213ba001c01300064d7402e8059003a160c0058154803b00140104013869a000c9ae83ad0899000e009803100d6315400e804b0626000a025c28504ee066413581530b0a0bb2001c2850006012c5d8839e8097006402682611cbe140492781608073014c01b8173031204e410481b904da04f4345873d050e4c8a01ac173031204e410481b92d4a061a00ec0390026007400f804d006a3a2c3db880f25764d24959839725e100d600e80390026008c00f804d07d2090c018805f1d8e592403d85290a561a5c1a0835701e6141c0928e62803f008c1a6934b0486019ca87801f006a010c1e0829101c65bda01ac3d300620d3c170843306820ec4049978509e1007e03383d30062017c1a782e100f60d0401a8093020500769a588b10026008c121803100720d3430e801f003a01341f485010ab20eb423b804b00f60164385808f078202041a0899504d2063430597b52e2e0e2a040c0810a02142c27a80391d161edc430801300625e641a0818d08fa037c28180e300060d9c9278975077612ea047c27f026e30142dc849306b1012e1218031008609fc1698137068230142dc94cb0716182c5ed401d80620d34121847b08f2019c20c834f210a0f4ca878609006a019c9a588b102ee007415080f9080900d6021827f0682532c04984f0803f008c9a58013048600c43f18fd1200609fc1a782e108a602cc0e185b7086600d403340139162008c0258013007201ac1f4801f226605e40858097066240aa00fc01f1cc5012e00983e90072008c458934b1c523324026805d05ce0d040258e63249e492432b841303ae2d341188f7301c6074c2858491026d012e1a082e71f82133c2c7850b04620b240e9807e803f009428080da8013023c18181d51e021cfc35e801f001100a6a7389031641004e04880390026008c714921d043a306c02d82708027024400982852cd6005c07386d700723a2c3d98881002e5e642e5859906ce319c9a5827323fe474ca168fb51cc5004e01c8cc90122067c01c8e292696004c4be8e8b0f6e1dc40488029031e0b6c1a1826f051e29ccad19201072e47ea014ca2b00d61eec14280370be600a402540138122067c0094029a266101c0144091807233240484093828e06e410484dd04d9024600b8341069a0d3c13f8039004622c49a58e2911e6048c03f8093012208a4200867f0e6a398c18181d513622d2425881f08123005c1a7812304fe0d049a588f300ba0d34a6594ad1a120f4427682f708f2128cc4a806d2ded01fe13f88f30ab20b9c08486511e5e0c1c1c9406d96a2051c0dc82091e7a09b202aced3088a0b5cadd403988ca4d2c01c8023048e092402a806d00ee08d4b5b827480ef493c731406d80ce543c0cf802304b2397c23c82d718350156011803903c622c412482e7048e268c2c3806d075a0152036c47900ce30fc7698e5f2a1e061a01cc023048e09242bf82050226013403b80672a1e00dc03f81f7050a42bc11e819f00da00e203fc4650aaa0b6c15d4077804609240124073808609e4994407182722cbc0c4405584920b9c2098035a492398a011c07100e607d4074811b063601dc01a802300fd00d61a68ab68047) (ReplayFast.packedGroup 6 0xa4121831f00620c4c035804d12fa0d3c1a682d303b60d0412b825300720444094802f0042003c066402f863e00c4026815f005e035c01986e1010900861cb8137025a011c223802102e605dc08080d1011d011e0de858501d900a641182e719920144014801704f6030c08f808101b210ac04485010186054466a402980a209ec0268397005203bc0418103027900a6028827b002e0b9c1a0824d0a0204b41cb81dd0bce175c1df8809005235e4073883d02e6025c336804680a30d3c126805d269602cc13f824d009a02b42ac834105ce01fc32880b0809b0134170816b015201340188007062602fc0b887e300e5013605f8255199202741268171057a4084062845307a60f740268051089e10844ba84cb0792001a0a3c509097a063438541258732025a072c2e7024a05d41198105088a013cadd403d8152016c30b803c8143000c7c280a0816305ec163814680e703940ed82d3013a095c06880b0806f01cc01b4039850200e201ac2810069053e140814e81270a040494071850201c2001c0032801034e14080d282f7100401b4177800627f20bac003064505ce00181a682e3000c537416f864a00da0b6c28104d905ae0018182817b02f401b4169800629c20b3c00306390596001965e82c3000c4c9415f80060a0a0aec2810cd5056e00181b682af059401b4155893e00da0a8c0030d2505361408208828f0a046844145a08e00da09fcb4d006d04f62c8803682770a040dc40bb817600da09cc003139904d600190f88267000ca4a4131800626d2096c003141104ae4ca8036824f000c4e7412580061922091d21d006d0486140819e823f000c99f411db11600da08dc28106ad04660019820822b2c7c01b4111aa1e00da087c003202d043600197508217000c7f3410985020622083c281030d0416140817282070a0409c41018006590207fc0032d3903ee001968c81f3000cb2540f7a9d600da079d419006d03c600193bc81d70a9401b40e9800621ea06ac0d5006d039e00191b081cb000c76440e3800645c2070c00322d5037e001919a81bb000c8d040db852e00da06cc00322f1035e0019100819b000c8f140cb800643ea062c003230d030e00190a6817f000c87740b580064622058c00322f902be001917e8153000c8c740a78006465a052c00322dd02860019172813b000c84e409b8006428204cc00323a9025e00191b6812b000c8b140918006476a047c0032325023600191ba810f000c8c04083800643d2040c00321fd01de00190a880db000c8ef405b8006479a028c0032305013e1148036809b000c8c24047800646ca020c003237900f600191e48077000c8ee4033800643f2013c00323b1007600190250dc2407a009c003035d003e00191e52336079c8ee400d8852003a002d0a50007008c0198013009a0034001825500760014a5a809500a1004e00280bf018201341728a51042a1edc1e5880f001a000c12a803b0bb631fa002c033001a000c125800500d2016c01d801d009e0b9c02883f5036a003400e82e70136009c001803c800b003402d8003049615c4131800d000a0134013805b000600ec125808d00a2011c02d800d0076014404d8a5107d2000c125827f069a07840098509099e293a009c05b001a00ec028809b0082084c3db880f0105001602d800d0076019c026801300a2026c002810d033e03747f4825d1f8e13ba028c027000640f2009c05b001a009c001803b00ce0134125834f04fe00441a6834100260f4499384a300da40f2009c3e12996004c2be403b803a002c09d4027804e00ce01d805a804f00cc0068003049601340058027003a5b1c74f828e80670144006800304aa009c003824b00d20fd401982130f6e1dc4026800b077a437c072895925910146001804d0016009cb644047833e08a460d402780ee011c026800d003a000c028805b0ade092c0a48069051e40849a8824102fe159c1e9800d004a009c9208bf32179014603b804700665c1c3d79317001a00740018b310dfa021c14080510452009cbb840518732014404091ee810f000c03b8047033e5dc2040c2eb0441011e1a6804d05ca00ccb8387b7101e152c03b8081008e0f2c041c5db06f1020603b834d009a0b9400680030496004413f8081010608a41158299052e138c1c1823f09de08040068003049601341f485092042176cbb886fd01ca2812041c04d00ee09fc12b800d0006092c1a0801d29960f440418a272ee1020e251834f06820d3408a81b9041209b43dd94fc81030044006800304960d3c17280332e0e1edc407854b01020a641c1810721ae0de2040ce63217a438420c829480ef002c026405b801a000c12a404f8006021a026c00d000600741e382e6801b003418f80310006398c20c804d000e012c1a682e11502026404d81b2809b3a2c3db880f1cc61064020800d00620e7402682e103c6001c02794a725e65d5404d93cb0366153426692ea809f078c20c8003001611ec18b92491d660e54b5f8a42809b000c50989a1070e56bc97194cf25e900f67318419036641b2006c2df001a000c23397070f5e1f0c98b87b7101e00f4170831f0006398c20c89fb2f1611dc23d845300322e9412282cf0162012c1a68279006a0a0473e83c1103d0036170803d000605741e583c1073a398c20c8125140e18e488a8399001a))) (q (ReplayFast.packedGroup 5 0x464030801d0dc2049200ac05300e200e4082807500dd004e0548007222a02d4001802e801b001413c800100120d3c17382b3069a0d041e5800d0056003e033809301e5003605f80a90142001a004c005079a0f2c1e08001049209e405c80c105ce32041a08423001222c400680370892041a006c3410086050c015896c80130d9c00391d300060182002c0010012083c000800905660d341a0834f001a003c18f824505a6004c00a811100ce03fc7e081110ade0cbc05b811501d61cc40a584bf0009005601a8fc10125004e18980bf015201cc003400f84960394062400d80020024159834f06820d3413f897d08ca003c189831f048a0b4c30e801302d205940b380150222019c280810b07320434041808f001a025a00ac09f006a11bc049401380a61874232857f06f60d2c0ae8111022a1f24033813508de03b40de81ef04722fbc022400f80020024159834f06820d3413f8049044a092c173851f001e004c28681690146024c09995bb017a04d422380f480270b9c000846503c602ec069830502b9003e0048001044a147c173824b05660d3c059834104fe01240f1814900d214cc62f8e250722116409a833d07a6061427884c5014603d410682d0801300040fb8001001e05d412482e719020d3c1a6834100aa004c00481070222019c04580248027003c000824902c5003e0008113069e09241a6834105ce003c00482b71902078c45889a305d2161c7e1847908ee108c29a84f5029e11f407b827b14a2004c00a8c0710124c5c73e80a5003e038a00ac0dd0106026c04b81930029004e5288013002e01dc03680a500b63cfc2b1401792fa005c603801f9012203498b885f1cfa60ec07040178e0a038a009c08d0082020c04d80970ede064c37082af185500260008249190202fc04a80af0152021c9a48809262e39f435982e90011003e232816f1322017c08d807a8003003c09c800f04aa0b84007824f021e095418f8b2104f2003c12a831f00620134087834104a6093c59082571c4a03e410e8313069a0d3c16983d10a02000430b815f007a030c06880de8003021400082a92d0e4d14067400f801e0b8400981630261004e00782e11992003c009802d002d004e126800f009a0d3c13f80ad068202cc3b5960b07a238940318127024605ec33f80f501e222c41454005819612ac0488027000a029c0068098801f003c0268175002600c400f8fc101f606f2009c175009a04c4126802502b6408408180f3024604bc22280f4801f01340148031001e57cc02f817302020f2c01081610c7200ec009802f822e146c03040218796185c08c83970106025c01f82c2801f) (q (ReplayFast.packedGroup 4 0x14004800b004a000460d84650019002e06280098002001400480af04ee066400580790afe1194006826b0096054c34581592cf90036000812101fa013c07b81df01aa0b3413a400980020a148998c1b0012066413b8121055e051409f8cf3284e05e2004c001000a15fc0048d19183644cc089800b050a493c888846f001a05140bc843b28b617c4064892d16f5003600080050afe0a1489982fb2afa02ac06388970efa201432f97ed16e900260008c1b22660a1417d80651e5a05142f88178800b0014091800904aa0004035804b015d002600080050246306a002c001050a59b4057824d043a0004142966d05f644cc05580c70efa1f2c32f8b808003008c1a78009000a0004005800d0002002c098400d990203fa004c001000a0034005800901fe06fcb03857f05b20d341a08309001e04440aa806726ba006c02c8583028e055c095811d04ae17b40128279287601f2007c16d020604ec0a681090e7a1a2c14388a5215a0412006d86d00010026000800b01890016002857b29ce01a4000801105b20b7c1a68341051e4d4467a827b04f2610c0a080db09de4d7410082550a120fd2002c00105be4d841254001800207dc00080090566119c00283cb00260d3c006831f062615fc060827906820f0400783e9002a04f40b2816701d2) (ReplayFast.packedGroup 1 0x230002001402b80c5000a0c7c0008031000e0c4c13880190a0209841708002800b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37702 : (runProg 6 (evenMask 217) (s37702,get4 s37702 0) p37702).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [11] [16, 32] 0 1 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4193 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4245 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4425 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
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
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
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
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5961 := (m.poolC false [3, 17] [30] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6177 := (m.poolC false [17, 23] [30] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6289 := (m.poolC false [18, 57] [30] 0 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6389 := (m.poolC false [23, 51] [30] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6685 := (m.poolC false [43, 57] [30] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6705 := (m.poolC false [51, 57] [30] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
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
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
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
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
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
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h22 h34 h36 h44 h72 h76 h82 h88 h90 h94 h96 h98 h100 h102 h104 h124
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s37702 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3617,Z6739,(R u1 Z4 1)⟩,⟨(R (R (R Z810 u72 72) u76 76) u96 96),Z4502,(R Z7408 u88 88),(R (R (R Z810 u72 72) u76 76) u96 96)⟩,⟨Z2110,(R Z5083 u22 22),Z2110,Z2110⟩,⟨(R u127 Z2840 127),Z5849,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u100 100),Z3813,Z6879,(R (R (R Z193 u72 72) u76 76) u100 100)⟩,⟨Z1129,Z4728,(R Z7662 u44 44),Z1129⟩,⟨Z2313,(R (R Z5245 u20 20) u124 124),Z2313,Z2313⟩,⟨(R Z3012 u124 124),Z6090,(R Z3012 u124 124),(R Z3012 u124 124)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4026 u72 72),(R Z7051 u82 82),(R u65 Z434 65)⟩,⟨Z1375,(R Z4835 u72 72),Z1375,Z1375⟩,⟨(R u104 Z2491 104),(R Z5392 u22 22),(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨(R u94 Z3221 94),Z6262,(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4241 u20 20),(R (R Z7206 u82 82) u88 88),(R u79 Z648 79)⟩,⟨(R u36 Z1772 36),(R (R (R Z4950 u22 22) u76 76) u124 124),(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨Z2652,(R (R Z5606 u96 96) u124 124),Z2652,Z2652⟩,⟨Z3412,Z6590,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3654,(R Z6761 u82 82),(R u65 Z28 65)⟩,⟨(R Z938 u20 20),(R (R Z4546 u96 96) u124 124),(R (R Z7496 u44 44) u88 88),(R Z938 u20 20)⟩,⟨(R u34 Z2145 34),(R Z5142 u96 96),(R u34 Z2145 34),(R u34 Z2145 34)⟩,⟨(R Z2882 u40 40),(R Z5935 u44 44),(R Z2882 u40 40),(R Z2882 u40 40)⟩⟩,⟨⟨(R u65 Z238 65),Z3849,(R Z6908 u82 82),(R u65 Z238 65)⟩,⟨(R Z1177 u88 88),(R (R Z4750 u72 72) u76 76),Z7772,(R Z1177 u88 88)⟩,⟨Z2347,(R Z5287 u20 20),Z2347,Z2347⟩,⟨Z3075,Z6135,Z3075,Z3075⟩⟩,⟨⟨Z481,(R Z4072 u76 76),Z7109,Z481⟩,⟨(R (R (R Z1445 u76 76) u96 96) u124 124),(R (R Z4881 u72 72) u124 124),(R (R (R Z1445 u76 76) u96 96) u124 124),(R (R (R Z1445 u76 76) u96 96) u124 124)⟩,⟨(R u113 Z2526 113),(R Z5408 u22 22),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3249 127),Z6302,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z704,(R Z4300 u22 22),(R Z7229 u82 82),Z704⟩,⟨Z1871,(R Z4988 u76 76),Z1871,Z1871⟩,⟨(R u49 Z2707 49),(R Z5660 u96 96),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3458,(R Z6656 u44 44),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z3701,(R Z6803 u88 88),(R u34 (R u1 Z45 1) 34)⟩,⟨Z969,Z4648,(R (R Z7541 u44 44) u88 88),Z969⟩,⟨(R Z2183 u98 98),Z5177,(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨(R u49 Z2927 49),Z5999,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u102 Z293 102),Z3879,(R Z6958 u88 88),(R u102 Z293 102)⟩,⟨(R Z1259 u26 26),(R (R Z4777 u20 20) u72 72),(R Z7803 u44 44),(R Z1259 u26 26)⟩,⟨Z2377,(R Z5309 u20 20),Z2377,Z2377⟩,⟨(R u63 Z3140 63),Z6168,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4126 u22 22),(R Z7147 u44 44),(R u15 Z524 15)⟩,⟨(R u94 (R u90 Z1531 90) 94),(R (R Z4903 u72 72) u124 124),(R u94 (R u90 Z1531 90) 94),(R u94 (R u90 Z1531 90) 94)⟩,⟨(R u49 Z2543 49),(R Z5456 u96 96),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3267 63),(R Z6386 u88 88),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z731 15),Z4356,(R (R Z7267 u44 44) u82 82),(R u15 Z731 15)⟩,⟨(R u104 (R u102 Z1954 102) 104),(R Z5033 u76 76),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨Z2764,(R (R Z5736 u96 96) u124 124),Z2764,Z2764⟩,⟨Z3505,(R Z6685 u44 44),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3747,Z6852,(R u65 Z126 65)⟩,⟨(R Z1046 u22 22),Z4692,(R Z7565 u88 88),(R Z1046 u22 22)⟩,⟨Z2230,(R (R Z5204 u20 20) u22 22),Z2230,Z2230⟩,⟨Z2971,(R Z6035 u82 82),Z2971,Z2971⟩⟩,⟨⟨Z356,(R Z3978 u72 72),(R Z7030 u44 44),Z356⟩,⟨(R u94 (R u90 Z1327 90) 94),(R (R (R Z4797 u22 22) u72 72) u124 124),Z7839,(R u94 (R u90 Z1327 90) 94)⟩,⟨(R u102 Z2394 102),(R Z5345 u22 22),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3194,(R (R Z6215 u44 44) u82 82),Z3194,Z3194⟩⟩,⟨⟨(R Z588 u44 44),Z4172,Z7172,(R Z588 u44 44)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R (R Z4926 u20 20) u76 76) u96 96),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2598 49),Z5496,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3325,Z6470,Z3325,Z3325⟩⟩,⟨⟨(R u79 Z752 79),Z4452,(R Z7289 u82 82),(R u79 Z752 79)⟩,⟨(R u104 Z2007 104),(R Z5053 u76 76),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u102 Z2795 102),Z5820,(R u102 Z2795 102),(R u102 Z2795 102)⟩,⟨Z3560,Z6710,Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3632,Z6745,(R u1 Z9 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4512,Z7426,(R u49 (R u1 Z830 1) 49)⟩,⟨Z2119,(R Z5087 u22 22),Z2119,Z2119⟩,⟨(R u127 Z2849 127),(R Z5860 u124 124),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u1 Z200 1),Z3823,Z6883,(R u1 Z200 1)⟩,⟨Z1136,(R (R (R Z4735 u22 22) u72 72) u76 76),Z7677,Z1136⟩,⟨Z2326,(R Z5255 u20 20),Z2326,Z2326⟩,⟨(R u63 Z3024 63),Z6099,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4036 u72 72),Z7070,(R u65 Z446 65)⟩,⟨Z1388,(R Z4842 u72 72),Z1388,Z1388⟩,⟨(R u104 Z2495 104),(R Z5396 u22 22),(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨(R u63 Z3232 63),(R Z6275 u44 44),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4262 u22 22),(R (R Z7211 u82 82) u88 88),(R u79 Z659 79)⟩,⟨Z1808,(R (R Z4955 u76 76) u96 96),Z1808,Z1808⟩,⟨Z2680,Z5635,Z2680,Z2680⟩,⟨Z3420,Z6598,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3665,Z6778,(R u65 Z32 65)⟩,⟨Z948,Z4622,(R (R Z7507 u44 44) u88 88),Z948⟩,⟨Z2155,(R (R Z5146 u96 96) u124 124),Z2155,Z2155⟩,⟨Z2886,Z5958,Z2886,Z2886⟩⟩,⟨⟨Z249,Z3861,(R Z6915 u82 82),Z249⟩,⟨Z1190,(R (R Z4757 u72 72) u96 96),Z7783,Z1190⟩,⟨Z2352,(R Z5294 u20 20),Z2352,Z2352⟩,⟨(R Z3092 u44 44),Z6147,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z492,(R (R Z4080 u76 76) u96 96),Z7114,Z492⟩,⟨Z1466,(R (R Z4887 u72 72) u124 124),Z1466,Z1466⟩,⟨(R u113 Z2530 113),(R Z5414 u22 22),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3253 127),Z6334,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u94 Z709 94),(R (R Z4306 u22 22) u124 124),(R Z7234 u82 82),(R u94 Z709 94)⟩,⟨(R (R Z1894 u33 33) u38 38),(R (R Z5000 u76 76) u124 124),(R (R Z1894 u33 33) u38 38),(R (R Z1894 u33 33) u38 38)⟩,⟨(R u113 Z2727 113),Z5690,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3464,Z6663,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R (R Z87 u82 82) u98 98),Z3716,Z6817,(R (R Z87 u82 82) u98 98)⟩,⟨Z1016,Z4660,(R Z7553 u88 88),Z1016⟩,⟨(R Z2188 u98 98),(R Z5185 u124 124),(R Z2188 u98 98),(R Z2188 u98 98)⟩,⟨(R u113 Z2943 113),(R Z6011 u44 44),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3883,(R Z6977 u44 44),(R u15 Z309 15)⟩,⟨(R u90 Z1265 90),(R (R Z4781 u20 20) u72 72),(R Z7810 u44 44),(R u90 Z1265 90)⟩,⟨Z2381,(R Z5314 u22 22),Z2381,Z2381⟩,⟨(R u127 Z3154 127),(R (R Z6177 u82 82) u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4140,Z7160,(R u79 Z550 79)⟩,⟨(R u94 Z1535 94),(R Z4908 u76 76),(R u94 Z1535 94),(R u94 Z1535 94)⟩,⟨(R u49 (R u34 Z2547 34) 49),(R Z5460 u96 96),(R u49 (R u34 Z2547 34) 49),(R u49 (R u34 Z2547 34) 49)⟩,⟨(R u63 Z3271 63),(R Z6394 u88 88),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z739 15),(R Z4364 u124 124),(R Z7271 u82 82),(R u15 Z739 15)⟩,⟨(R u104 (R u102 Z1964 102) 104),(R Z5037 u76 76),(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨(R (R Z2777 u22 22) u38 38),(R (R Z5741 u96 96) u124 124),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3525,Z6690,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3759,Z6860,(R u65 Z130 65)⟩,⟨Z1053,Z4700,Z7604,Z1053⟩,⟨Z2238,(R Z5210 u20 20),Z2238,Z2238⟩,⟨(R Z2987 u26 26),Z6050,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R Z375 u40 40),(R (R Z3988 u22 22) u72 72),Z7036,(R Z375 u40 40)⟩,⟨Z1341,(R (R Z4802 u72 72) u96 96),(R Z7843 u44 44),Z1341⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z5350 u22 22) u124 124),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R Z3201 u30 30),(R Z6220 u82 82),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨Z618,(R Z4184 u124 124),(R (R Z7183 u44 44) u82 82),Z618⟩,⟨(R Z1627 u30 30),(R (R Z4934 u20 20) u76 76),(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨(R u49 Z2610 49),(R Z5504 u124 124),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3357,Z6479,Z3357,Z3357⟩⟩,⟨⟨(R u79 Z757 79),Z4460,(R (R Z7315 u44 44) u88 88),(R u79 Z757 79)⟩,⟨(R u104 (R u102 Z2058 102) 104),(R Z5058 u20 20),(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨(R u102 Z2799 102),Z5828,(R u102 Z2799 102),(R u102 Z2799 102)⟩,⟨Z3578,Z6716,Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3641,(R (R Z6750 u82 82) u88 88),(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4530 u96 96),Z7457,(R u113 (R u65 Z857 65) 113)⟩,⟨Z2131,Z5099,Z2131,Z2131⟩,⟨Z2859,(R Z5868 u124 124),Z2859,Z2859⟩⟩,⟨⟨(R u1 Z211 1),Z3829,Z6892,(R u1 Z211 1)⟩,⟨Z1153,(R (R (R Z4740 u72 72) u76 76) u96 96),(R Z7681 u44 44),Z1153⟩,⟨Z2338,(R (R Z5262 u20 20) u96 96),Z2338,Z2338⟩,⟨(R u63 Z3037 63),Z6107,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4046 u72 72),(R Z7089 u88 88),(R u65 Z452 65)⟩,⟨Z1393,(R (R Z4853 u72 72) u96 96),Z1393,Z1393⟩,⟨(R u49 Z2509 49),(R Z5400 u22 22),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3237 63),Z6283,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z676,(R (R Z4272 u22 22) u96 96),(R Z7215 u82 82),Z676⟩,⟨(R Z1814 u100 100),(R Z4963 u76 76),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R Z2696 u100 100),Z5647,(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3436,(R Z6611 u44 44),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3680,Z6792,(R u1 Z37 1)⟩,⟨Z952,Z4630,(R Z7511 u88 88),Z952⟩,⟨Z2166,Z5167,Z2166,Z2166⟩,⟨(R u104 Z2899 104),(R Z5963 u82 82),(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3866,Z6931,(R (R Z272 u22 22) u38 38)⟩,⟨(R (R Z1204 u20 20) u22 22),(R Z4765 u72 72),(R Z7789 u44 44),(R (R Z1204 u20 20) u22 22)⟩,⟨Z2360,(R Z5299 u20 20),Z2360,Z2360⟩,⟨(R Z3096 u44 44),(R Z6152 u44 44),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u90 Z504 90),(R Z4100 u76 76),Z7137,(R u90 Z504 90)⟩,⟨(R u94 Z1478 94),(R (R Z4892 u72 72) u124 124),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u113 Z2534 113),(R Z5432 u96 96),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3257 127),Z6346,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u94 Z714 94),Z4322,(R Z7257 u82 82),(R u94 Z714 94)⟩,⟨(R u102 Z1900 102),(R (R Z5008 u76 76) u96 96),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u113 Z2738 113),(R Z5725 u96 96),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3489,Z6671,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3722,(R Z6824 u44 44),(R u1 Z92 1)⟩,⟨(R Z1020 u82 82),Z4672,(R (R Z7557 u44 44) u88 88),(R Z1020 u82 82)⟩,⟨(R Z2214 u44 44),Z5189,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u113 Z2953 113),Z6019,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z318 15),(R Z3898 u76 76),Z7006,(R u15 Z318 15)⟩,⟨Z1287,(R (R Z4786 u22 22) u72 72),Z7816,Z1287⟩,⟨Z2386,(R Z5321 u22 22),Z2386,Z2386⟩,⟨(R u127 Z3165 127),(R Z6187 u82 82),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4148 u96 96),(R Z7164 u44 44),(R u79 Z557 79)⟩,⟨(R u94 (R u90 Z1545 90) 94),(R Z4917 u76 76),(R u94 (R u90 Z1545 90) 94),(R u94 (R u90 Z1545 90) 94)⟩,⟨(R u49 (R u34 Z2551 34) 49),Z5481,(R u49 (R u34 Z2551 34) 49),(R u49 (R u34 Z2551 34) 49)⟩,⟨(R u127 Z3292 127),(R Z6430 u44 44),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4425 u96 96),(R Z7281 u82 82),(R u79 Z744 79)⟩,⟨(R u102 (R Z1975 u98 98) 102),(R Z5041 u76 76),(R u102 (R Z1975 u98 98) 102),(R u102 (R Z1975 u98 98) 102)⟩,⟨(R u102 Z2782 102),(R Z5747 u96 96),(R u102 Z2782 102),(R u102 Z2782 102)⟩,⟨Z3543,Z6697,Z3543,Z3543⟩⟩⟩,⟨⟨⟨Z152,Z3763,Z6871,Z152⟩,⟨Z1071,Z4710,Z7629,Z1071⟩,⟨(R (R Z2289 u100 100) u124 124),(R Z5218 u20 20),(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,⟨(R Z2991 u26 26),Z6070,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨Z406,(R Z4000 u72 72),(R Z7040 u82 82),Z406⟩,⟨Z1350,(R Z4808 u72 72),(R Z7847 u44 44),Z1350⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z5366 u22 22) u96 96),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u94 Z3212 94),(R Z6227 u82 82),(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4193 u20 20),(R Z7187 u82 82),(R u15 Z622 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z4939 u22 22) u76 76),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2624 113),(R Z5508 u124 124),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3378,Z6490,Z3378,Z3378⟩⟩,⟨⟨(R u15 Z762 15),(R Z4472 u96 96),Z7366,(R u15 Z762 15)⟩,⟨(R u104 (R (R Z2081 u72 72) u100 100) 104),(R Z5068 u20 20),(R u104 (R (R Z2081 u72 72) u100 100) 104),(R u104 (R (R Z2081 u72 72) u100 100) 104)⟩,⟨(R u63 Z2814 63),Z5839,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3591,(R Z6726 u44 44),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3647,(R Z6756 u82 82),(R u65 Z24 65)⟩,⟨(R (R Z888 u20 20) u26 26),(R Z4538 u96 96),(R Z7482 u44 44),(R (R Z888 u20 20) u26 26)⟩,⟨Z2136,Z5124,Z2136,Z2136⟩,⟨Z2874,(R Z5872 u124 124),Z2874,Z2874⟩⟩,⟨⟨(R u65 Z226 65),Z3842,Z6898,(R u65 Z226 65)⟩,⟨Z1168,(R (R Z4746 u72 72) u76 76),Z7685,Z1168⟩,⟨Z2342,(R (R (R Z5266 u20 20) u96 96) u124 124),Z2342,Z2342⟩,⟨(R u127 Z3062 127),(R Z6115 u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z466,(R (R Z4058 u22 22) u76 76),(R Z7093 u88 88),Z466⟩,⟨Z1404,(R (R (R Z4857 u72 72) u96 96) u124 124),Z1404,Z1404⟩,⟨(R u49 Z2515 49),(R Z5404 u22 22),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3242 63),Z6290,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R Z694 u30 30),(R Z4290 u22 22),(R Z7223 u82 82),(R Z694 u30 30)⟩,⟨(R u36 (R u34 Z1822 34) 36),(R (R Z4980 u76 76) u96 96),(R u36 (R u34 Z1822 34) 36),(R u36 (R u34 Z1822 34) 36)⟩,⟨Z2700,(R Z5652 u124 124),Z2700,Z2700⟩,⟨Z3452,Z6623,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3686,(R Z6798 u88 88),(R u1 Z41 1)⟩,⟨Z964,Z4638,(R Z7536 u88 88),Z964⟩,⟨Z2174,Z5173,Z2174,Z2174⟩,⟨(R u49 Z2917 49),Z5982,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u102 Z283 102),Z3875,(R Z6950 u88 88),(R u102 Z283 102)⟩,⟨Z1247,(R (R Z4769 u20 20) u72 72),Z7793,Z1247⟩,⟨(R Z2369 u38 38),(R Z5304 u20 20),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u63 Z3126 63),Z6159,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u15 Z513 15),(R Z4112 u76 76),Z7142,(R u15 Z513 15)⟩,⟨(R u94 Z1483 94),(R (R Z4899 u72 72) u124 124),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u113 Z2538 113),(R Z5441 u124 124),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3263 127),(R Z6370 u88 88),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z719,Z4344,(R Z7262 u82 82),Z719⟩,⟨Z1912,(R Z5029 u76 76),Z1912,Z1912⟩,⟨(R u113 Z2745 113),(R Z5732 u96 96),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3496,(R Z6676 u44 44),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3741,Z6828,(R u65 Z115 65)⟩,⟨Z1037,Z4680,(R Z7561 u88 88),Z1037⟩,⟨Z2223,(R (R Z5195 u20 20) u22 22),Z2223,Z2223⟩,⟨Z2961,Z6027,Z2961,Z2961⟩⟩,⟨⟨(R u79 Z343 79),Z3946,Z7026,(R u79 Z343 79)⟩,⟨(R u94 (R u90 Z1320 90) 94),(R (R Z4793 u22 22) u72 72),(R Z7835 u44 44),(R u94 (R u90 Z1320 90) 94)⟩,⟨Z2390,(R (R Z5325 u22 22) u124 124),Z2390,Z2390⟩,⟨Z3182,(R Z6203 u82 82),Z3182,Z3182⟩⟩,⟨⟨Z576,Z4164,Z7168,Z576⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R (R Z4921 u20 20) u22 22) u76 76),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R (R Z2593 u82 82) u98 98),Z5490,(R (R Z2593 u82 82) u98 98),(R (R Z2593 u82 82) u98 98)⟩,⟨Z3317,Z6439,Z3317,Z3317⟩⟩,⟨⟨(R u79 Z748 79),Z4440,(R (R Z7285 u44 44) u82 82),(R u79 Z748 79)⟩,⟨(R Z2001 u40 40),(R Z5047 u76 76),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2790,(R Z5751 u96 96),Z2790,Z2790⟩,⟨Z3551,Z6703,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),Z3774,(R Z6875 u44 44),(R (R Z188 u72 72) u76 76)⟩,⟨(R u94 Z1110 94),Z4718,Z7656,(R u94 Z1110 94)⟩,⟨(R (R (R Z2293 u76 76) u100 100) u124 124),(R Z5235 u20 20),(R (R (R Z2293 u76 76) u100 100) u124 124),(R (R (R Z2293 u76 76) u100 100) u124 124)⟩,⟨Z3008,(R Z6082 u44 44),Z3008,Z3008⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z4008 u72 72) u96 96),(R Z7047 u82 82),(R u1 Z420 1)⟩,⟨Z1362,(R Z4812 u72 72),Z7851,Z1362⟩,⟨(R (R Z2476 u40 40) u44 44),(R (R Z5370 u22 22) u96 96),(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨(R u94 Z3216 94),(R Z6238 u88 88),(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4210 u20 20) u96 96),(R Z7199 u82 82),(R u15 Z634 15)⟩,⟨(R (R u34 (R Z1737 u33 33) 34) u38 38),(R (R Z4945 u22 22) u76 76),(R (R u34 (R Z1737 u33 33) 34) u38 38),(R (R u34 (R Z1737 u33 33) 34) u38 38)⟩,⟨(R u113 Z2635 113),(R Z5600 u96 96),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3394,Z6579,Z3394,Z3394⟩⟩,⟨⟨(R u15 Z766 15),Z4488,Z7397,(R u15 Z766 15)⟩,⟨(R Z2105 u33 33),(R Z5072 u20 20),(R Z2105 u33 33),(R Z2105 u33 33)⟩,⟨(R u63 Z2824 63),(R Z5845 u124 124),(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3613,(R Z6731 u82 82),Z3613,Z3613⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3618,Z6742,(R u1 Z5 1)⟩,⟨Z811,Z4504,(R Z7410 u88 88),Z811⟩,⟨Z2112,(R Z5084 u22 22),Z2112,Z2112⟩,⟨(R u127 Z2841 127),(R Z5850 u124 124),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z194,Z3814,Z6880,Z194⟩,⟨Z1130,(R Z4732 u124 124),(R Z7673 u44 44),Z1130⟩,⟨Z2314,(R Z5246 u20 20),Z2314,Z2314⟩,⟨Z3018,Z6091,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z437 65),(R Z4028 u72 72),(R Z7052 u82 82),(R u65 Z437 65)⟩,⟨Z1376,(R (R Z4836 u72 72) u124 124),Z1376,Z1376⟩,⟨Z2492,(R Z5393 u22 22),Z2492,Z2492⟩,⟨(R u94 Z3222 94),Z6270,(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4245 u20 20) u124 124),(R (R Z7207 u82 82) u88 88),(R u79 Z656 79)⟩,⟨(R u36 Z1774 36),(R (R Z4951 u22 22) u76 76),(R u36 Z1774 36),(R u36 Z1774 36)⟩,⟨(R u36 Z2655 36),(R Z5607 u96 96),(R u36 Z2655 36),(R u36 Z2655 36)⟩,⟨Z3415,Z6591,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3656,(R Z6762 u82 82),(R u65 Z29 65)⟩,⟨(R Z939 u20 20),(R (R Z4548 u96 96) u124 124),(R Z7500 u88 88),(R Z939 u20 20)⟩,⟨Z2146,(R Z5143 u96 96),Z2146,Z2146⟩,⟨(R Z2883 u40 40),Z5943,(R Z2883 u40 40),(R Z2883 u40 40)⟩⟩,⟨⟨(R u65 Z239 65),Z3854,(R Z6909 u82 82),(R u65 Z239 65)⟩,⟨(R Z1179 u88 88),(R (R Z4751 u20 20) u72 72),Z7773,(R Z1179 u88 88)⟩,⟨Z2348,(R Z5288 u20 20),Z2348,Z2348⟩,⟨Z3080,Z6138,Z3080,Z3080⟩⟩,⟨⟨(R Z483 u26 26),(R Z4076 u76 76),Z7110,(R Z483 u26 26)⟩,⟨Z1447,(R Z4884 u72 72),Z1447,Z1447⟩,⟨(R u113 Z2527 113),(R Z5411 u22 22),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3250 127),Z6314,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u94 Z705 94),(R Z4301 u22 22),(R Z7230 u82 82),(R u94 Z705 94)⟩,⟨Z1885,(R (R Z4989 u76 76) u124 124),Z1885,Z1885⟩,⟨(R u49 Z2712 49),(R (R Z5661 u96 96) u124 124),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3460,Z6658,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3703,(R Z6804 u88 88),(R u65 Z62 65)⟩,⟨Z1004,Z4650,(R Z7543 u88 88),Z1004⟩,⟨(R Z2184 u98 98),Z5179,(R Z2184 u98 98),(R Z2184 u98 98)⟩,⟨(R u49 Z2930 49),Z6006,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R Z294 u72 72),Z3880,Z6970,(R Z294 u72 72)⟩,⟨(R Z1260 u26 26),(R (R Z4778 u20 20) u72 72),Z7804,(R Z1260 u26 26)⟩,⟨Z2378,(R (R Z5310 u20 20) u124 124),Z2378,Z2378⟩,⟨(R u127 Z3151 127),(R Z6170 u82 82),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z529 15),Z4130,Z7151,(R u15 Z529 15)⟩,⟨(R u94 (R u90 Z1532 90) 94),(R (R Z4904 u20 20) u76 76),(R u94 (R u90 Z1532 90) 94),(R u94 (R u90 Z1532 90) 94)⟩,⟨(R u49 (R u34 Z2544 34) 49),(R Z5457 u96 96),(R u49 (R u34 Z2544 34) 49),(R u49 (R u34 Z2544 34) 49)⟩,⟨(R u63 Z3268 63),(R Z6387 u88 88),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z732 15),Z4358,(R Z7268 u82 82),(R u15 Z732 15)⟩,⟨(R u102 Z1958 102),(R (R Z5034 u76 76) u124 124),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R Z2774 u38 38),(R Z5737 u96 96),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3517,(R Z6686 u44 44),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3749,Z6854,(R u65 Z127 65)⟩,⟨(R Z1048 u22 22),Z4694,(R Z7566 u88 88),(R Z1048 u22 22)⟩,⟨Z2231,(R (R Z5205 u20 20) u22 22),Z2231,Z2231⟩,⟨Z2976,Z6038,Z2976,Z2976⟩⟩,⟨⟨Z359,(R Z3980 u72 72),Z7031,Z359⟩,⟨(R u90 Z1330 90),(R (R Z4798 u22 22) u72 72),Z7840,(R u90 Z1330 90)⟩,⟨Z2397,(R Z5346 u22 22),Z2397,Z2397⟩,⟨Z3198,(R (R Z6216 u44 44) u82 82),Z3198,Z3198⟩⟩,⟨⟨(R Z589 u44 44),Z4174,(R (R Z7174 u82 82) u88 88),(R Z589 u44 44)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z4929 u20 20) u76 76),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2607 49),(R Z5497 u124 124),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3326,(R Z6474 u44 44),Z3326,Z3326⟩⟩,⟨⟨(R u79 Z753 79),Z4454,(R Z7290 u82 82),(R u79 Z753 79)⟩,⟨(R u104 Z2009 104),(R (R Z5054 u76 76) u124 124),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u102 Z2796 102),(R Z5821 u124 124),(R u102 Z2796 102),(R u102 Z2796 102)⟩,⟨Z3561,Z6711,Z3561,Z3561⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3635,Z6746,(R u1 Z12 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4522 u96 96),(R Z7429 u44 44),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2121,(R Z5091 u96 96),Z2121,Z2121⟩,⟨(R u127 Z2850 127),Z5863,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u1 Z201 1),Z3826,(R Z6884 u82 82),(R u1 Z201 1)⟩,⟨Z1141,(R (R Z4736 u72 72) u76 76),(R Z7678 u44 44),Z1141⟩,⟨Z2327,(R (R Z5256 u20 20) u124 124),Z2327,Z2327⟩,⟨(R u63 Z3025 63),(R Z6102 u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4038 u72 72),Z7081,(R u65 Z447 65)⟩,⟨Z1389,(R Z4846 u72 72),Z1389,Z1389⟩,⟨(R u104 Z2497 104),(R Z5397 u22 22),(R u104 Z2497 104),(R u104 Z2497 104)⟩,⟨(R u63 Z3233 63),Z6278,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4266 u22 22),(R (R Z7212 u82 82) u88 88),(R u79 Z660 79)⟩,⟨Z1809,(R Z4958 u76 76),Z1809,Z1809⟩,⟨Z2686,(R Z5636 u124 124),Z2686,Z2686⟩,⟨Z3432,Z6599,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3666,Z6784,(R u65 Z34 65)⟩,⟨Z949,Z4624,(R Z7508 u88 88),Z949⟩,⟨(R u34 Z2156 34),(R Z5147 u96 96),(R u34 Z2156 34),(R u34 Z2156 34)⟩,⟨(R u104 Z2888 104),Z5959,(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨Z258,Z3862,(R Z6927 u44 44),Z258⟩,⟨Z1191,(R Z4761 u72 72),Z7784,Z1191⟩,⟨Z2354,(R Z5295 u20 20),Z2354,Z2354⟩,⟨Z3093,Z6148,Z3093,Z3093⟩⟩,⟨⟨(R u90 Z495 90),(R Z4092 u76 76),Z7115,(R u90 Z495 90)⟩,⟨(R Z1468 u30 30),(R Z4888 u72 72),(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨(R u113 Z2531 113),(R (R Z5415 u22 22) u124 124),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3254 127),Z6335,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z710,(R (R Z4308 u22 22) u124 124),(R Z7235 u82 82),Z710⟩,⟨(R (R Z1896 u33 33) u38 38),(R (R Z5004 u76 76) u96 96),(R (R Z1896 u33 33) u38 38),(R (R Z1896 u33 33) u38 38)⟩,⟨(R u113 Z2731 113),Z5692,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3465,Z6666,Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z88,Z3718,Z6820,Z88⟩,⟨(R (R Z1017 u82 82) u88 88),Z4662,(R Z7554 u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2189,Z5186,Z2189,Z2189⟩,⟨(R u113 Z2946 113),Z6014,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u15 Z314 15),Z3884,Z6979,(R u15 Z314 15)⟩,⟨(R u90 Z1268 90),(R (R (R Z4782 u20 20) u72 72) u124 124),(R Z7811 u44 44),(R u90 Z1268 90)⟩,⟨(R u102 Z2382 102),(R (R Z5316 u22 22) u96 96),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u127 Z3162 127),(R (R Z6178 u82 82) u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4142,Z7161,(R u79 Z551 79)⟩,⟨(R u94 Z1536 94),(R (R Z4910 u76 76) u96 96),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u49 Z2548 49),(R Z5461 u96 96),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u63 Z3272 63),(R Z6398 u88 88),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z741 15),Z4366,(R (R Z7278 u44 44) u82 82),(R u15 Z741 15)⟩,⟨(R u104 (R u102 Z1965 102) 104),(R Z5038 u76 76),(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z5743 u96 96),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3536,Z6691,Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z141,Z3760,Z6862,Z141⟩,⟨Z1058,(R Z4704 u124 124),Z7611,Z1058⟩,⟨Z2240,(R (R Z5211 u20 20) u96 96),Z2240,Z2240⟩,⟨(R Z2988 u26 26),Z6054,(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R Z377 u40 40),(R Z3990 u72 72),(R Z7037 u82 82),(R Z377 u40 40)⟩,⟨Z1343,(R Z4805 u72 72),(R Z7844 u44 44),Z1343⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5351 u22 22),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3208,(R Z6222 u82 82),Z3208,Z3208⟩⟩,⟨⟨(R u15 Z619 15),Z4186,(R Z7184 u82 82),(R u15 Z619 15)⟩,⟨(R Z1629 u30 30),(R (R (R Z4935 u20 20) u76 76) u124 124),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u113 Z2621 113),Z5505,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3372,Z6482,Z3372,Z3372⟩⟩,⟨⟨(R u15 Z759 15),(R Z4464 u124 124),Z7331,(R u15 Z759 15)⟩,⟨(R u104 (R u102 Z2059 102) 104),(R Z5060 u20 20),(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨Z2801,Z5831,Z2801,Z2801⟩,⟨Z3579,(R Z6717 u88 88),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3642,(R Z6751 u82 82),(R u65 Z21 65)⟩,⟨(R (R (R Z885 u20 20) u22 22) u26 26),(R Z4532 u96 96),Z7458,(R (R (R Z885 u20 20) u22 22) u26 26)⟩,⟨Z2133,(R Z5100 u124 124),Z2133,Z2133⟩,⟨Z2863,(R Z5869 u124 124),Z2863,Z2863⟩⟩,⟨⟨(R u1 Z213 1),Z3830,Z6895,(R u1 Z213 1)⟩,⟨Z1154,(R (R Z4743 u72 72) u76 76),Z7682,Z1154⟩,⟨Z2339,(R (R Z5263 u20 20) u96 96),Z2339,Z2339⟩,⟨(R u127 Z3056 127),Z6110,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z455,(R Z4048 u72 72),(R (R Z7090 u44 44) u88 88),Z455⟩,⟨Z1394,(R (R Z4854 u72 72) u96 96),Z1394,Z1394⟩,⟨(R u49 Z2510 49),(R (R Z5401 u22 22) u124 124),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3238 63),Z6286,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z689,(R Z4282 u22 22),(R Z7218 u82 82),Z689⟩,⟨(R Z1815 u100 100),(R (R Z4964 u76 76) u124 124),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R (R Z2697 u100 100) u124 124),(R Z5648 u124 124),(R (R Z2697 u100 100) u124 124),(R (R Z2697 u100 100) u124 124)⟩,⟨Z3437,Z6615,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3682,(R Z6793 u88 88),(R u1 Z38 1)⟩,⟨Z960,Z4632,(R Z7531 u88 88),Z960⟩,⟨Z2168,Z5168,Z2168,Z2168⟩,⟨(R u104 Z2902 104),Z5966,(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z3868,Z6934,(R (R Z273 u22 22) u38 38)⟩,⟨(R (R Z1205 u20 20) u22 22),(R (R Z4766 u72 72) u124 124),(R Z7790 u44 44),(R (R Z1205 u20 20) u22 22)⟩,⟨Z2361,(R Z5300 u20 20),Z2361,Z2361⟩,⟨(R Z3097 u44 44),Z6154,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u90 Z505 90),(R Z4104 u76 76),Z7139,(R u90 Z505 90)⟩,⟨(R u94 Z1479 94),(R Z4894 u72 72),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u113 Z2535 113),Z5436,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3259 127),(R Z6350 u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z715,(R Z4326 u96 96),(R Z7259 u82 82),Z715⟩,⟨(R u102 Z1901 102),(R (R Z5009 u76 76) u96 96),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u113 Z2739 113),(R Z5728 u96 96),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3491,Z6672,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3733,Z6825,(R u1 Z100 1)⟩,⟨(R Z1021 u88 88),Z4674,(R (R Z7558 u44 44) u88 88),(R Z1021 u88 88)⟩,⟨Z2217,(R Z5190 u124 124),Z2217,Z2217⟩,⟨(R u113 Z2955 113),Z6022,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3902,Z7007,(R u15 Z320 15)⟩,⟨(R u94 (R u90 Z1315 90) 94),(R (R (R Z4788 u22 22) u72 72) u96 96),Z7817,(R u94 (R u90 Z1315 90) 94)⟩,⟨Z2387,(R Z5322 u22 22),Z2387,Z2387⟩,⟨(R u127 Z3166 127),(R Z6198 u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z562 u76 76),Z4158,(R Z7165 u44 44),(R Z562 u76 76)⟩,⟨(R u94 Z1546 94),(R Z4918 u76 76),(R u94 Z1546 94),(R u94 Z1546 94)⟩,⟨(R u113 Z2568 113),Z5484,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u127 Z3293 127),Z6434,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4426 u96 96),(R Z7282 u82 82),(R u79 Z745 79)⟩,⟨Z1977,(R Z5044 u76 76),Z1977,Z1977⟩,⟨(R u102 Z2787 102),(R (R Z5748 u96 96) u124 124),(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3545,Z6698,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u36 Z154 36),Z3764,Z6872,(R u36 Z154 36)⟩,⟨Z1072,Z4712,Z7631,Z1072⟩,⟨(R (R Z2290 u76 76) u100 100),(R Z5219 u20 20),(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨Z2997,Z6071,Z2997,Z2997⟩⟩,⟨⟨(R u1 Z411 1),(R Z4002 u72 72),(R Z7041 u82 82),(R u1 Z411 1)⟩,⟨Z1355,(R Z4809 u72 72),(R Z7848 u44 44),Z1355⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z5367 u22 22) u96 96),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u94 Z3213 94),(R Z6230 u82 82),(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4194 u20 20),(R (R Z7188 u82 82) u88 88),(R u15 Z630 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z4940 u22 22) u76 76),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2632 113),(R Z5587 u96 96),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3380,Z6570,Z3380,Z3380⟩⟩,⟨⟨(R u15 Z763 15),Z4482,Z7368,(R u15 Z763 15)⟩,⟨Z2083,(R Z5069 u20 20),Z2083,Z2083⟩,⟨(R u63 Z2815 63),Z5840,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3593,Z6728,Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3649,(R Z6758 u82 82),(R u65 Z25 65)⟩,⟨(R (R Z889 u22 22) u26 26),(R Z4540 u96 96),Z7483,(R (R Z889 u22 22) u26 26)⟩,⟨(R u34 Z2141 34),(R Z5125 u124 124),(R u34 Z2141 34),(R u34 Z2141 34)⟩,⟨Z2877,Z5879,Z2877,Z2877⟩⟩,⟨⟨(R u65 Z227 65),Z3845,Z6900,(R u65 Z227 65)⟩,⟨Z1171,(R (R Z4747 u72 72) u76 76),Z7686,Z1171⟩,⟨Z2343,(R (R Z5267 u20 20) u96 96),Z2343,Z2343⟩,⟨(R u127 Z3063 127),Z6118,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z470,(R (R Z4060 u22 22) u76 76),(R Z7094 u88 88),Z470⟩,⟨Z1413,(R (R Z4858 u72 72) u96 96),Z1413,Z1413⟩,⟨(R u49 Z2518 49),(R Z5405 u22 22),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3244 63),Z6291,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R Z695 u30 30),(R Z4294 u22 22),(R Z7224 u82 82),(R Z695 u30 30)⟩,⟨(R u36 Z1828 36),(R Z4983 u76 76),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u49 Z2701 49),(R Z5656 u96 96),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3454,Z6626,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3688,(R Z6800 u88 88),(R u34 (R u1 Z42 1) 34)⟩,⟨Z965,Z4640,(R Z7537 u88 88),Z965⟩,⟨Z2175,Z5174,Z2175,Z2175⟩,⟨(R u49 Z2920 49),Z5994,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z290,Z3876,(R Z6953 u88 88),Z290⟩,⟨Z1248,(R (R Z4771 u20 20) u72 72),Z7794,Z1248⟩,⟨(R Z2370 u38 38),(R Z5306 u20 20),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u63 Z3127 63),Z6162,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z517 15),(R (R Z4116 u76 76) u124 124),Z7143,(R u15 Z517 15)⟩,⟨Z1490,(R Z4900 u72 72),Z1490,Z1490⟩,⟨(R u113 Z2540 113),(R Z5443 u96 96),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3264,(R Z6371 u88 88),Z3264,Z3264⟩⟩,⟨⟨(R u15 Z727 15),Z4346,(R Z7263 u82 82),(R u15 Z727 15)⟩,⟨Z1923,(R Z5030 u76 76),Z1923,Z1923⟩,⟨Z2750,(R Z5733 u96 96),Z2750,Z2750⟩,⟨Z3498,(R Z6679 u44 44),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3742,Z6848,(R u65 Z116 65)⟩,⟨Z1038,Z4682,(R Z7562 u88 88),Z1038⟩,⟨Z2224,(R (R (R Z5197 u20 20) u22 22) u96 96),Z2224,Z2224⟩,⟨Z2965,Z6030,Z2965,Z2965⟩⟩,⟨⟨(R u79 Z344 79),(R Z3966 u124 124),(R Z7027 u44 44),(R u79 Z344 79)⟩,⟨(R u94 (R u90 Z1321 90) 94),(R (R Z4794 u22 22) u72 72),(R Z7836 u44 44),(R u94 (R u90 Z1321 90) 94)⟩,⟨(R u102 Z2391 102),(R Z5326 u22 22),(R u102 Z2391 102),(R u102 Z2391 102)⟩,⟨Z3183,(R Z6210 u82 82),Z3183,Z3183⟩⟩,⟨⟨Z579,Z4166,Z7169,Z579⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z4922 u20 20) u76 76),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2594,Z5491,Z2594,Z2594⟩,⟨Z3318,Z6442,Z3318,Z3318⟩⟩,⟨⟨(R u79 Z749 79),Z4442,(R (R Z7286 u44 44) u82 82),(R u79 Z749 79)⟩,⟨(R Z2002 u40 40),(R Z5050 u76 76),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u102 Z2791 102),(R (R Z5752 u96 96) u124 124),(R u102 Z2791 102),(R u102 Z2791 102)⟩,⟨Z3553,Z6705,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u72 72) u76 76) u100 100),Z3794,(R Z6876 u44 44),(R (R (R Z189 u72 72) u76 76) u100 100)⟩,⟨(R u94 Z1111 94),Z4720,Z7657,(R u94 Z1111 94)⟩,⟨(R (R (R Z2294 u76 76) u100 100) u124 124),(R (R Z5236 u20 20) u96 96),(R (R (R Z2294 u76 76) u100 100) u124 124),(R (R (R Z2294 u76 76) u100 100) u124 124)⟩,⟨(R u90 Z3009 90),(R Z6083 u44 44),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u1 Z421 1),(R Z4018 u72 72),(R (R Z7048 u44 44) u82 82),(R u1 Z421 1)⟩,⟨Z1364,(R (R Z4827 u72 72) u96 96),Z7852,Z1364⟩,⟨(R Z2477 u44 44),(R (R (R Z5371 u22 22) u96 96) u124 124),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u94 Z3218 94),Z6242,(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4222 u20 20),(R Z7201 u82 82),(R u79 Z645 79)⟩,⟨Z1765,(R (R Z4946 u22 22) u76 76),Z1765,Z1765⟩,⟨(R u113 Z2636 113),(R Z5601 u96 96),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3395,(R Z6583 u44 44),Z3395,Z3395⟩⟩,⟨⟨(R u15 Z767 15),Z4494,(R Z7402 u88 88),(R u15 Z767 15)⟩,⟨(R Z2107 u33 33),(R Z5075 u22 22),(R Z2107 u33 33),(R Z2107 u33 33)⟩,⟨(R u63 Z2826 63),Z5846,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3614,Z6732,Z3614,Z3614⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3619,(R Z6743 u44 44),(R u1 Z6 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4508 u124 124),Z7422,(R u49 (R u1 Z821 1) 49)⟩,⟨Z2113,(R Z5085 u22 22),Z2113,Z2113⟩,⟨(R u127 Z2846 127),Z5851,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u1 Z195 1),Z3816,Z6881,(R u1 Z195 1)⟩,⟨Z1132,(R (R Z4733 u72 72) u76 76),Z7674,Z1132⟩,⟨Z2318,(R (R Z5247 u20 20) u96 96),Z2318,Z2318⟩,⟨(R u63 Z3019 63),Z6095,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4032 u72 72),Z7056,(R u65 Z440 65)⟩,⟨Z1381,(R Z4837 u72 72),Z1381,Z1381⟩,⟨Z2493,(R Z5394 u22 22),Z2493,Z2493⟩,⟨(R u94 Z3223 94),Z6271,(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4250 u20 20),(R (R Z7209 u82 82) u88 88),(R u79 Z657 79)⟩,⟨Z1785,(R Z4953 u76 76),Z1785,Z1785⟩,⟨(R u36 Z2664 36),Z5628,(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3417,Z6594,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3661,(R Z6763 u82 82),(R u65 Z30 65)⟩,⟨(R Z940 u20 20),(R Z4550 u96 96),(R Z7503 u88 88),(R Z940 u20 20)⟩,⟨(R u34 Z2153 34),(R Z5144 u96 96),(R u34 Z2153 34),(R u34 Z2153 34)⟩,⟨(R Z2884 u40 40),Z5954,(R Z2884 u40 40),(R Z2884 u40 40)⟩⟩,⟨⟨Z244,Z3858,(R (R Z6912 u44 44) u82 82),Z244⟩,⟨(R Z1180 u88 88),(R (R Z4752 u22 22) u72 72),Z7775,(R Z1180 u88 88)⟩,⟨Z2349,(R Z5289 u20 20),Z2349,Z2349⟩,⟨Z3084,Z6139,Z3084,Z3084⟩⟩,⟨⟨(R Z484 u26 26),(R (R Z4077 u76 76) u96 96),Z7112,(R Z484 u26 26)⟩,⟨Z1464,(R Z4885 u72 72),Z1464,Z1464⟩,⟨(R u113 Z2528 113),(R Z5412 u22 22),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3251 127),Z6326,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u94 Z707 94),(R Z4302 u22 22),(R Z7232 u82 82),(R u94 Z707 94)⟩,⟨(R (R Z1892 u33 33) u38 38),(R Z4990 u76 76),(R (R Z1892 u33 33) u38 38),(R (R Z1892 u33 33) u38 38)⟩,⟨(R u49 Z2717 49),(R Z5662 u96 96),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3462,Z6659,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3704,(R Z6805 u88 88),(R u65 Z63 65)⟩,⟨Z1005,Z4652,(R Z7545 u88 88),Z1005⟩,⟨(R Z2186 u98 98),Z5180,(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨(R u49 Z2932 49),Z6007,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z300,Z3881,Z6973,Z300⟩,⟨(R u90 Z1262 90),(R (R Z4779 u20 20) u72 72),Z7807,(R u90 Z1262 90)⟩,⟨(R u102 Z2379 102),(R Z5311 u20 20),(R u102 Z2379 102),(R u102 Z2379 102)⟩,⟨(R u127 Z3152 127),(R Z6171 u82 82),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z530 15),Z4132,(R Z7158 u44 44),(R u15 Z530 15)⟩,⟨(R u94 (R u90 Z1533 90) 94),(R (R Z4905 u22 22) u76 76),(R u94 (R u90 Z1533 90) 94),(R u94 (R u90 Z1533 90) 94)⟩,⟨(R u49 Z2545 49),(R Z5458 u96 96),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u63 Z3269 63),(R Z6389 u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z734 15),Z4360,(R Z7269 u82 82),(R u15 Z734 15)⟩,⟨(R u102 Z1959 102),(R Z5035 u76 76),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R Z2775 u22 22),(R Z5739 u96 96),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3519,(R Z6687 u44 44),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3756,Z6855,(R u65 Z128 65)⟩,⟨Z1051,Z4696,(R Z7573 u44 44),Z1051⟩,⟨Z2236,(R (R (R Z5206 u20 20) u22 22) u124 124),Z2236,Z2236⟩,⟨Z2977,Z6042,Z2977,Z2977⟩⟩,⟨⟨Z365,(R (R Z3982 u20 20) u72 72),Z7033,Z365⟩,⟨(R u94 (R u90 Z1333 90) 94),(R Z4800 u72 72),Z7841,(R u94 (R u90 Z1333 90) 94)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5348 u22 22),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R Z3199 u30 30),(R Z6218 u82 82),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R Z590 u44 44),Z4176,(R Z7176 u82 82),(R Z590 u44 44)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z4930 u20 20) u76 76),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2608 49),Z5499,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3327,(R Z6476 u44 44),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z754 79),Z4456,(R Z7291 u82 82),(R u79 Z754 79)⟩,⟨(R u104 Z2010 104),(R Z5055 u76 76),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨Z2797,Z5822,Z2797,Z2797⟩,⟨Z3572,Z6713,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3637,Z6747,(R (R u1 Z18 1) u33 33)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4524 u96 96),Z7431,(R u113 (R u65 Z853 65) 113)⟩,⟨Z2122,Z5095,Z2122,Z2122⟩,⟨(R u127 Z2852 127),(R Z5864 u124 124),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u1 Z206 1),Z3827,(R Z6887 u88 88),(R u1 Z206 1)⟩,⟨Z1142,(R (R Z4738 u72 72) u76 76),(R Z7679 u44 44),Z1142⟩,⟨Z2328,(R (R Z5260 u20 20) u96 96),Z2328,Z2328⟩,⟨(R u63 Z3035 63),(R Z6103 u82 82),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4040 u72 72),(R Z7083 u88 88),(R u65 Z449 65)⟩,⟨Z1390,(R (R Z4851 u72 72) u96 96),Z1390,Z1390⟩,⟨(R u104 Z2498 104),(R Z5398 u22 22),(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨(R u63 Z3234 63),Z6279,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z669,(R (R Z4269 u22 22) u96 96),(R (R Z7213 u82 82) u88 88),Z669⟩,⟨(R Z1812 u100 100),(R Z4959 u76 76),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R (R Z2694 u100 100) u124 124),Z5637,(R (R Z2694 u100 100) u124 124),(R (R Z2694 u100 100) u124 124)⟩,⟨Z3433,Z6607,Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z35,Z3668,Z6790,Z35⟩,⟨Z950,Z4626,(R Z7509 u88 88),Z950⟩,⟨Z2163,Z5165,Z2163,Z2163⟩,⟨(R u104 Z2891 104),(R Z5961 u82 82),(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3863,Z6928,(R (R Z270 u22 22) u38 38)⟩,⟨Z1192,(R Z4763 u72 72),(R Z7787 u44 44),Z1192⟩,⟨Z2355,(R (R Z5296 u20 20) u124 124),Z2355,Z2355⟩,⟨(R Z3094 u44 44),(R Z6150 u44 44),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u90 Z502 90),(R Z4096 u76 76),Z7116,(R u90 Z502 90)⟩,⟨(R Z1470 u30 30),(R Z4890 u72 72),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u113 Z2532 113),(R Z5416 u22 22),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3255 127),Z6338,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u94 Z711 94),(R Z4310 u22 22),(R Z7236 u82 82),(R u94 Z711 94)⟩,⟨(R Z1897 u33 33),(R (R Z5005 u76 76) u96 96),(R Z1897 u33 33),(R Z1897 u33 33)⟩,⟨(R u113 Z2732 113),(R Z5700 u124 124),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3467,Z6667,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3719,Z6821,(R u1 Z89 1)⟩,⟨(R (R Z1018 u82 82) u88 88),Z4664,(R Z7555 u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨Z2209,Z5187,Z2209,Z2209⟩,⟨(R u113 Z2947 113),Z6015,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u15 Z315 15),Z3885,Z6980,(R u15 Z315 15)⟩,⟨(R u90 Z1271 90),(R (R Z4783 u20 20) u72 72),Z7812,(R u90 Z1271 90)⟩,⟨(R u102 Z2383 102),(R Z5319 u22 22),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u127 Z3163 127),(R Z6182 u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4144,Z7162,(R u79 Z555 79)⟩,⟨(R u94 (R u90 Z1543 90) 94),(R Z4914 u76 76),(R u94 (R u90 Z1543 90) 94),(R u94 (R u90 Z1543 90) 94)⟩,⟨(R u49 (R u34 Z2549 34) 49),(R (R Z5462 u96 96) u124 124),(R u49 (R u34 Z2549 34) 49),(R u49 (R u34 Z2549 34) 49)⟩,⟨(R u63 Z3273 63),Z6415,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z742 79),Z4368,(R Z7279 u82 82),(R u79 Z742 79)⟩,⟨(R u104 (R u102 Z1966 102) 104),(R Z5039 u76 76),(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R (R Z2779 u22 22) u38 38),(R Z5744 u96 96),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3540,Z6694,Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z146,Z3761,(R Z6869 u44 44),Z146⟩,⟨Z1063,Z4706,Z7622,Z1063⟩,⟨Z2241,(R Z5214 u20 20),Z2241,Z2241⟩,⟨(R Z2989 u26 26),Z6066,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R Z378 u40 40),(R Z3992 u72 72),(R Z7038 u82 82),(R Z378 u40 40)⟩,⟨Z1344,(R Z4806 u72 72),(R Z7845 u44 44),Z1344⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z5352 u22 22) u96 96),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3209,(R Z6223 u82 82),Z3209,Z3209⟩⟩,⟨⟨(R u15 Z620 15),Z4188,(R Z7185 u82 82),(R u15 Z620 15)⟩,⟨(R Z1630 u30 30),(R (R Z4936 u20 20) u76 76),(R Z1630 u30 30),(R Z1630 u30 30)⟩,⟨(R u113 Z2622 113),(R Z5506 u124 124),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3375,Z6483,Z3375,Z3375⟩⟩,⟨⟨(R u15 Z760 15),Z4468,(R Z7338 u44 44),(R u15 Z760 15)⟩,⟨(R u104 Z2064 104),(R (R Z5062 u20 20) u96 96),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨Z2806,(R Z5833 u124 124),Z2806,Z2806⟩,⟨Z3582,Z6719,Z3582,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3644,(R Z6752 u82 82),(R u65 Z22 65)⟩,⟨(R (R (R Z886 u20 20) u22 22) u26 26),(R Z4534 u96 96),Z7459,(R (R (R Z886 u20 20) u22 22) u26 26)⟩,⟨Z2134,(R Z5116 u96 96),Z2134,Z2134⟩,⟨Z2870,Z5870,Z2870,Z2870⟩⟩,⟨⟨(R u65 Z221 65),Z3831,(R Z6896 u44 44),(R u65 Z221 65)⟩,⟨Z1155,(R (R Z4744 u72 72) u76 76),Z7683,Z1155⟩,⟨Z2340,(R (R Z5264 u20 20) u96 96),Z2340,Z2340⟩,⟨(R u127 Z3057 127),Z6111,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z459,(R Z4052 u76 76),(R Z7091 u88 88),Z459⟩,⟨Z1400,(R (R Z4855 u72 72) u96 96),Z1400,Z1400⟩,⟨(R u49 Z2511 49),(R Z5402 u22 22),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3239 63),Z6287,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R Z692 u30 30),(R Z4284 u22 22),(R Z7219 u82 82),(R Z692 u30 30)⟩,⟨Z1817,(R Z4965 u76 76),Z1817,Z1817⟩,⟨(R (R Z2698 u100 100) u124 124),(R Z5650 u124 124),(R (R Z2698 u100 100) u124 124),(R (R Z2698 u100 100) u124 124)⟩,⟨Z3439,Z6618,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z3683,(R Z6794 u88 88),(R u34 (R u1 Z39 1) 34)⟩,⟨Z961,Z4634,(R (R Z7534 u44 44) u88 88),Z961⟩,⟨Z2169,Z5169,Z2169,Z2169⟩,⟨(R Z2907 u88 88),Z5967,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨Z281,Z3873,Z6937,Z281⟩,⟨(R (R Z1208 u20 20) u22 22),(R Z4767 u72 72),Z7791,(R (R Z1208 u20 20) u22 22)⟩,⟨Z2364,(R Z5302 u20 20),Z2364,Z2364⟩,⟨Z3124,Z6155,Z3124,Z3124⟩⟩,⟨⟨(R Z507 u76 76),(R Z4106 u76 76),(R Z7140 u44 44),(R Z507 u76 76)⟩,⟨(R u94 Z1481 94),(R Z4897 u72 72),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u113 Z2536 113),Z5439,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3260 127),(R Z6354 u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u94 Z716 94),(R Z4328 u96 96),(R (R Z7260 u44 44) u82 82),(R u94 Z716 94)⟩,⟨(R u102 Z1905 102),(R (R (R Z5010 u76 76) u96 96) u124 124),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u113 Z2743 113),(R Z5729 u96 96),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3493,(R Z6674 u44 44),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3735,Z6826,(R u1 Z102 1)⟩,⟨(R (R Z1022 u82 82) u88 88),Z4676,(R (R Z7559 u44 44) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨Z2218,(R Z5192 u124 124),Z2218,Z2218⟩,⟨(R u113 Z2956 113),Z6023,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z340 79),Z3922,Z7008,(R u79 Z340 79)⟩,⟨(R u90 Z1317 90),(R (R Z4791 u22 22) u72 72),(R Z7833 u44 44),(R u90 Z1317 90)⟩,⟨(R u102 Z2388 102),(R Z5323 u22 22),(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨Z3175,(R Z6199 u82 82),Z3175,Z3175⟩⟩,⟨⟨Z568,Z4160,(R Z7166 u44 44),Z568⟩,⟨(R (R u94 Z1550 94) u96 96),(R (R Z4919 u76 76) u124 124),(R (R u94 Z1550 94) u96 96),(R (R u94 Z1550 94) u96 96)⟩,⟨(R u113 Z2569 113),(R Z5486 u124 124),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3298 127),Z6435,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4428 u96 96),(R (R Z7283 u44 44) u82 82),(R u79 Z746 79)⟩,⟨Z1989,(R (R Z5045 u76 76) u124 124),Z1989,Z1989⟩,⟨Z2788,(R Z5749 u96 96),Z2788,Z2788⟩,⟨Z3546,Z6699,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3765,Z6873,(R u36 Z159 36)⟩,⟨Z1074,(R Z4714 u124 124),Z7632,Z1074⟩,⟨(R (R Z2291 u76 76) u124 124),(R (R Z5220 u20 20) u124 124),(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨(R u90 Z2998 90),Z6078,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4004 u72 72),(R Z7044 u82 82),(R u1 Z414 1)⟩,⟨Z1356,(R Z4810 u72 72),Z7849,Z1356⟩,⟨Z2454,(R (R Z5368 u22 22) u96 96),Z2454,Z2454⟩,⟨Z3214,(R Z6231 u82 82),Z3214,Z3214⟩⟩,⟨⟨(R u15 Z632 15),(R Z4202 u20 20),(R Z7194 u82 82),(R u15 Z632 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z4941 u22 22) u76 76) u96 96),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2633 113),Z5591,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3392,Z6571,Z3392,Z3392⟩⟩,⟨⟨(R u15 Z764 15),Z4484,(R Z7391 u44 44),(R u15 Z764 15)⟩,⟨Z2084,(R Z5070 u20 20),Z2084,Z2084⟩,⟨(R u63 Z2821 63),(R Z5841 u124 124),(R u63 Z2821 63),(R u63 Z2821 63)⟩,⟨Z3595,Z6729,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3651,(R (R Z6759 u44 44) u82 82),(R u65 Z26 65)⟩,⟨Z917,(R Z4542 u96 96),Z7486,Z917⟩,⟨Z2143,(R Z5140 u96 96),Z2143,Z2143⟩,⟨(R Z2880 u40 40),(R Z5887 u82 82),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u65 Z232 65),Z3847,(R (R Z6903 u82 82) u88 88),(R u65 Z232 65)⟩,⟨Z1174,(R (R Z4748 u72 72) u76 76),Z7687,Z1174⟩,⟨Z2344,(R Z5285 u20 20),Z2344,Z2344⟩,⟨(R Z3068 u124 124),Z6122,(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨Z472,(R Z4062 u76 76),Z7101,Z472⟩,⟨(R (R Z1420 u20 20) u26 26),(R Z4879 u72 72),(R (R Z1420 u20 20) u26 26),(R (R Z1420 u20 20) u26 26)⟩,⟨(R u49 (R Z2524 u33 33) 49),(R (R Z5406 u22 22) u124 124),(R u49 (R Z2524 u33 33) 49),(R u49 (R Z2524 u33 33) 49)⟩,⟨(R u63 Z3247 63),(R Z6294 u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z702,(R Z4296 u22 22),(R Z7225 u82 82),Z702⟩,⟨(R u36 (R u34 Z1834 34) 36),(R Z4984 u76 76),(R u36 (R u34 Z1834 34) 36),(R u36 (R u34 Z1834 34) 36)⟩,⟨(R u49 Z2705 49),(R Z5658 u96 96),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3455,Z6627,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3697,(R (R Z6801 u44 44) u88 88),(R u1 Z43 1)⟩,⟨Z966,(R Z4644 u124 124),(R Z7538 u88 88),Z966⟩,⟨Z2178,Z5175,Z2178,Z2178⟩,⟨(R u49 Z2921 49),Z5995,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u102 Z291 102),Z3877,(R (R Z6954 u44 44) u88 88),(R u102 Z291 102)⟩,⟨(R Z1256 u26 26),(R (R Z4772 u20 20) u72 72),Z7795,(R Z1256 u26 26)⟩,⟨Z2375,(R Z5307 u20 20),Z2375,Z2375⟩,⟨(R u63 Z3128 63),Z6163,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4120 u76 76),Z7144,(R u15 Z518 15)⟩,⟨Z1491,(R (R Z4901 u72 72) u124 124),Z1491,Z1491⟩,⟨Z2541,Z5451,Z2541,Z2541⟩,⟨(R u63 Z3265 63),(R Z6378 u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z728 15),Z4350,(R Z7264 u82 82),(R u15 Z728 15)⟩,⟨(R u104 (R u102 Z1952 102) 104),(R Z5031 u76 76),(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨Z2753,(R Z5734 u96 96),Z2753,Z2753⟩,⟨Z3500,(R Z6682 u44 44),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3745,Z6850,(R u65 Z117 65)⟩,⟨(R Z1044 u22 22),Z4684,(R Z7563 u88 88),(R Z1044 u22 22)⟩,⟨Z2225,(R (R Z5200 u20 20) u22 22),Z2225,Z2225⟩,⟨Z2966,Z6031,Z2966,Z2966⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z3973 u72 72) u76 76),(R Z7028 u44 44),(R u79 Z346 79)⟩,⟨(R u90 Z1324 90),(R (R Z4795 u22 22) u72 72),Z7837,(R u90 Z1324 90)⟩,⟨(R u102 Z2392 102),(R Z5340 u22 22),(R u102 Z2392 102),(R u102 Z2392 102)⟩,⟨Z3185,(R Z6211 u82 82),Z3185,Z3185⟩⟩,⟨⟨Z586,Z4168,Z7170,Z586⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z4924 u20 20) u76 76),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2595 49),(R Z5492 u124 124),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3320,Z6446,Z3320,Z3320⟩⟩,⟨⟨(R u79 Z750 79),Z4444,(R Z7287 u82 82),(R u79 Z750 79)⟩,⟨(R u104 Z2004 104),(R Z5051 u76 76),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u102 Z2793 102),Z5818,(R u102 Z2793 102),(R u102 Z2793 102)⟩,⟨Z3555,Z6706,Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u100 100),Z3810,(R Z6877 u44 44),(R (R Z190 u72 72) u100 100)⟩,⟨(R u94 Z1122 94),(R Z4724 u124 124),Z7658,(R u94 Z1122 94)⟩,⟨Z2295,(R Z5243 u20 20),Z2295,Z2295⟩,⟨(R u90 Z3010 90),Z6086,(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R u1 Z423 1),(R Z4020 u72 72),(R Z7049 u82 82),(R u1 Z423 1)⟩,⟨Z1366,(R Z4831 u72 72),Z1366,Z1366⟩,⟨(R Z2478 u40 40),(R (R Z5372 u22 22) u96 96),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u94 Z3219 94),Z6246,(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4230 u20 20),(R (R Z7202 u82 82) u88 88),(R u79 Z646 79)⟩,⟨(R u36 Z1770 36),(R (R Z4948 u22 22) u76 76),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨Z2645,(R Z5604 u96 96),Z2645,Z2645⟩,⟨Z3397,Z6586,Z3397,Z3397⟩⟩,⟨⟨(R u15 Z768 15),Z4498,(R Z7403 u88 88),(R u15 Z768 15)⟩,⟨(R Z2108 u33 33),(R (R Z5077 u22 22) u96 96),(R Z2108 u33 33),(R Z2108 u33 33)⟩,⟨(R u127 Z2834 127),Z5847,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3615,(R Z6734 u88 88),Z3615,Z3615⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3620,Z6744,(R u1 Z8 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4510,Z7425,(R u49 (R u1 Z827 1) 49)⟩,⟨Z2115,(R (R Z5086 u22 22) u124 124),Z2115,Z2115⟩,⟨(R u127 Z2847 127),Z5853,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u1 Z199 1),Z3817,Z6882,(R u1 Z199 1)⟩,⟨Z1133,(R (R (R Z4734 u20 20) u72 72) u76 76),Z7675,Z1133⟩,⟨Z2319,(R Z5254 u20 20),Z2319,Z2319⟩,⟨(R u63 Z3023 63),Z6098,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4034 u72 72),Z7067,(R u65 Z441 65)⟩,⟨Z1382,(R (R Z4838 u72 72) u96 96),Z1382,Z1382⟩,⟨(R u104 Z2494 104),(R (R Z5395 u22 22) u124 124),(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨Z3224,(R Z6274 u44 44),Z3224,Z3224⟩⟩,⟨⟨(R u79 Z658 79),(R Z4254 u22 22),(R (R (R Z7210 u44 44) u82 82) u88 88),(R u79 Z658 79)⟩,⟨(R Z1791 u33 33),(R Z4954 u76 76),(R Z1791 u33 33),(R Z1791 u33 33)⟩,⟨(R Z2669 u20 20),(R Z5630 u124 124),(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3418,Z6595,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3663,(R Z6774 u44 44),(R u65 Z31 65)⟩,⟨(R Z941 u20 20),(R Z4552 u96 96),(R Z7506 u88 88),(R Z941 u20 20)⟩,⟨(R u34 Z2154 34),(R Z5145 u96 96),(R u34 Z2154 34),(R u34 Z2154 34)⟩,⟨(R Z2885 u40 40),Z5955,(R Z2885 u40 40),(R Z2885 u40 40)⟩⟩,⟨⟨Z247,Z3860,(R Z6914 u82 82),Z247⟩,⟨Z1181,(R Z4753 u72 72),(R Z7782 u44 44),Z1181⟩,⟨Z2351,(R (R Z5290 u20 20) u124 124),Z2351,Z2351⟩,⟨Z3086,Z6146,Z3086,Z3086⟩⟩,⟨⟨(R u90 Z491 90),(R (R Z4078 u76 76) u96 96),(R Z7113 u44 44),(R u90 Z491 90)⟩,⟨Z1465,(R Z4886 u72 72),Z1465,Z1465⟩,⟨(R u113 Z2529 113),(R (R Z5413 u22 22) u124 124),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3252 127),(R Z6330 u44 44),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z708,(R Z4304 u22 22),(R (R Z7233 u44 44) u82 82),Z708⟩,⟨(R (R Z1893 u33 33) u38 38),(R (R Z4991 u76 76) u96 96),(R (R Z1893 u33 33) u38 38),(R (R Z1893 u33 33) u38 38)⟩,⟨(R u49 Z2719 49),Z5689,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3463,Z6662,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3706,(R Z6813 u44 44),(R u65 Z66 65)⟩,⟨Z1006,Z4656,(R (R Z7552 u44 44) u88 88),Z1006⟩,⟨(R Z2187 u98 98),Z5183,(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨(R u113 Z2940 113),(R Z6010 u44 44),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3882,Z6976,(R u15 Z308 15)⟩,⟨(R u90 Z1264 90),(R (R Z4780 u20 20) u72 72),(R Z7808 u44 44),(R u90 Z1264 90)⟩,⟨Z2380,(R (R Z5312 u20 20) u124 124),Z2380,Z2380⟩,⟨(R u127 Z3153 127),(R Z6174 u82 82),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4138,Z7159,(R u15 Z531 15)⟩,⟨(R u94 Z1534 94),(R Z4906 u76 76),(R u94 Z1534 94),(R u94 Z1534 94)⟩,⟨(R u49 Z2546 49),(R Z5459 u96 96),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3270 63),(R Z6390 u88 88),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4362 u124 124),(R Z7270 u82 82),(R u15 Z735 15)⟩,⟨(R u102 Z1960 102),(R Z5036 u76 76),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R (R Z2776 u22 22) u38 38),(R Z5740 u96 96),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3524,(R Z6688 u44 44),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3758,(R Z6858 u44 44),(R u65 Z129 65)⟩,⟨Z1052,Z4698,(R Z7600 u44 44),Z1052⟩,⟨Z2237,(R Z5209 u20 20),Z2237,Z2237⟩,⟨Z2979,(R Z6046 u88 88),Z2979,Z2979⟩⟩,⟨⟨Z374,(R (R Z3986 u22 22) u72 72),Z7034,Z374⟩,⟨(R u90 (R Z1338 u82 82) 90),(R Z4801 u72 72),Z7842,(R u90 (R Z1338 u82 82) 90)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5349 u22 22),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R Z3200 u30 30),(R Z6219 u82 82),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R Z591 u44 44),Z4178,(R Z7180 u82 82),(R Z591 u44 44)⟩,⟨Z1624,(R (R Z4933 u20 20) u76 76),Z1624,Z1624⟩,⟨(R u49 Z2609 49),Z5503,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3352,Z6478,Z3352,Z3352⟩⟩,⟨⟨(R u79 Z755 79),Z4458,(R Z7292 u82 82),(R u79 Z755 79)⟩,⟨Z2029,(R (R Z5056 u76 76) u124 124),Z2029,Z2029⟩,⟨(R u102 Z2798 102),Z5824,(R u102 Z2798 102),(R u102 Z2798 102)⟩,⟨Z3575,(R Z6714 u82 82),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3639,(R Z6748 u82 82),(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4528 u96 96),Z7432,(R u113 (R u65 Z856 65) 113)⟩,⟨Z2130,Z5098,Z2130,Z2130⟩,⟨Z2855,Z5865,Z2855,Z2855⟩⟩,⟨⟨(R u1 Z207 1),Z3828,Z6889,(R u1 Z207 1)⟩,⟨Z1148,(R (R Z4739 u72 72) u76 76),(R Z7680 u44 44),Z1148⟩,⟨Z2331,(R (R Z5261 u20 20) u96 96),Z2331,Z2331⟩,⟨(R u63 Z3036 63),Z6106,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4044 u72 72) u124 124),(R Z7086 u88 88),(R u65 Z450 65)⟩,⟨Z1392,(R (R Z4852 u72 72) u96 96),Z1392,Z1392⟩,⟨Z2503,(R Z5399 u22 22),Z2503,Z2503⟩,⟨(R u63 Z3235 63),Z6282,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z671,(R (R Z4270 u22 22) u96 96),(R (R Z7214 u82 82) u88 88),Z671⟩,⟨(R Z1813 u100 100),(R Z4962 u76 76),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R Z2695 u124 124),Z5643,(R Z2695 u124 124),(R Z2695 u124 124)⟩,⟨Z3434,(R Z6610 u44 44),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3670,Z6791,(R u1 Z36 1)⟩,⟨Z951,Z4628,(R Z7510 u88 88),Z951⟩,⟨Z2165,Z5166,Z2165,Z2165⟩,⟨(R u104 Z2897 104),(R Z5962 u82 82),(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3864,Z6930,(R (R Z271 u22 22) u38 38)⟩,⟨Z1202,(R Z4764 u72 72),(R Z7788 u44 44),Z1202⟩,⟨Z2358,(R Z5297 u20 20),Z2358,Z2358⟩,⟨(R Z3095 u44 44),(R Z6151 u44 44),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z503,(R Z4098 u76 76),Z7117,Z503⟩,⟨(R Z1471 u30 30),(R Z4891 u72 72),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u113 Z2533 113),(R (R Z5417 u22 22) u124 124),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3256 127),Z6342,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u94 Z713 94),Z4318,(R Z7237 u82 82),(R u94 Z713 94)⟩,⟨(R u102 Z1899 102),(R (R Z5006 u76 76) u96 96),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u113 Z2733 113),Z5702,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3488,Z6670,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3721,Z6823,(R u1 Z91 1)⟩,⟨(R (R Z1019 u82 82) u88 88),(R Z4668 u124 124),(R Z7556 u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨(R Z2212 u44 44),(R Z5188 u124 124),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u113 Z2952 113),Z6018,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z317 15),Z3886,(R Z7004 u44 44),(R u15 Z317 15)⟩,⟨Z1277,(R (R Z4784 u22 22) u72 72),Z7814,Z1277⟩,⟨(R u102 Z2385 102),(R Z5320 u22 22),(R u102 Z2385 102),(R u102 Z2385 102)⟩,⟨(R u127 Z3164 127),(R Z6186 u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4146 u96 96),(R Z7163 u44 44),(R u79 Z556 79)⟩,⟨(R u94 (R u90 Z1544 90) 94),(R Z4916 u76 76),(R u94 (R u90 Z1544 90) 94),(R u94 (R u90 Z1544 90) 94)⟩,⟨(R u49 Z2550 49),(R Z5463 u96 96),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u63 Z3274 63),Z6426,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z743 79),Z4422,(R Z7280 u82 82),(R u79 Z743 79)⟩,⟨(R u102 Z1970 102),(R (R Z5040 u76 76) u124 124),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨Z2781,(R Z5746 u96 96),Z2781,Z2781⟩,⟨Z3542,Z6695,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u36 Z150 36),Z3762,Z6870,(R u36 Z150 36)⟩,⟨Z1070,Z4708,(R Z7626 u44 44),Z1070⟩,⟨Z2269,(R Z5215 u20 20),Z2269,Z2269⟩,⟨(R Z2990 u26 26),Z6067,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R Z379 u40 40),(R Z3998 u72 72),(R (R Z7039 u82 82) u88 88),(R Z379 u40 40)⟩,⟨Z1349,(R Z4807 u72 72),(R Z7846 u44 44),Z1349⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z5365 u22 22) u96 96),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u94 Z3210 94),(R Z6226 u82 82),(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4190 u20 20) u22 22),(R Z7186 u82 82),(R u15 Z621 15)⟩,⟨Z1631,(R (R Z4937 u22 22) u76 76),Z1631,Z1631⟩,⟨(R u113 Z2623 113),Z5507,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3376,Z6486,Z3376,Z3376⟩⟩,⟨⟨(R u15 Z761 15),(R Z4470 u96 96),(R Z7365 u44 44),(R u15 Z761 15)⟩,⟨(R u104 (R u102 Z2070 102) 104),(R Z5066 u20 20),(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,⟨(R u63 Z2811 63),Z5834,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3589,Z6722,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3645,(R Z6755 u82 82),(R u65 Z23 65)⟩,⟨(R (R Z887 u20 20) u22 22),(R Z4536 u96 96),Z7465,(R (R Z887 u20 20) u22 22)⟩,⟨Z2135,Z5120,Z2135,Z2135⟩,⟨Z2872,(R Z5871 u124 124),Z2872,Z2872⟩⟩,⟨⟨(R u65 Z225 65),Z3832,Z6897,(R u65 Z225 65)⟩,⟨Z1167,(R (R Z4745 u72 72) u76 76),Z7684,Z1167⟩,⟨Z2341,(R (R Z5265 u20 20) u96 96),Z2341,Z2341⟩,⟨(R u127 Z3061 127),(R Z6114 u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z460,(R (R Z4056 u20 20) u76 76),(R Z7092 u88 88),Z460⟩,⟨Z1401,(R (R Z4856 u72 72) u96 96),Z1401,Z1401⟩,⟨(R u49 Z2514 49),(R Z5403 u22 22),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3241 63),Z6289,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z693,(R Z4286 u22 22),(R (R Z7222 u44 44) u82 82),Z693⟩,⟨(R u36 (R u34 Z1821 34) 36),(R Z4979 u76 76),(R u36 (R u34 Z1821 34) 36),(R u36 (R u34 Z1821 34) 36)⟩,⟨(R (R Z2699 u100 100) u124 124),Z5651,(R (R Z2699 u100 100) u124 124),(R (R Z2699 u100 100) u124 124)⟩,⟨Z3451,Z6619,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3684,(R Z6797 u88 88),(R u1 Z40 1)⟩,⟨Z963,Z4636,(R Z7535 u88 88),Z963⟩,⟨Z2172,(R Z5170 u124 124),Z2172,Z2172⟩,⟨Z2912,(R Z5974 u88 88),Z2912,Z2912⟩⟩,⟨⟨(R u102 Z282 102),Z3874,Z6943,(R u102 Z282 102)⟩,⟨Z1235,(R (R (R Z4768 u20 20) u22 22) u72 72),Z7792,Z1235⟩,⟨Z2367,(R Z5303 u20 20),Z2367,Z2367⟩,⟨(R u63 Z3125 63),Z6158,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z512,(R Z4108 u76 76),Z7141,Z512⟩,⟨(R u94 Z1482 94),(R Z4898 u72 72),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u113 Z2537 113),Z5440,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3261 127),(R Z6366 u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u94 Z717 94),Z4338,(R Z7261 u82 82),(R u94 Z717 94)⟩,⟨Z1911,(R (R Z5011 u76 76) u96 96),Z1911,Z1911⟩,⟨(R u113 Z2744 113),(R (R Z5730 u96 96) u124 124),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3495,(R Z6675 u44 44),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3739,Z6827,(R u1 Z104 1)⟩,⟨Z1023,Z4678,(R (R Z7560 u44 44) u88 88),Z1023⟩,⟨Z2219,(R (R Z5193 u20 20) u22 22),Z2219,Z2219⟩,⟨(R u113 Z2958 113),Z6026,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z341 79),(R Z3930 u96 96),(R Z7022 u44 44),(R u79 Z341 79)⟩,⟨(R u90 Z1318 90),(R (R Z4792 u22 22) u72 72),(R Z7834 u44 44),(R u90 Z1318 90)⟩,⟨(R u102 Z2389 102),(R Z5324 u22 22),(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨Z3177,(R Z6202 u82 82),Z3177,Z3177⟩⟩,⟨⟨Z573,Z4162,Z7167,Z573⟩,⟨Z1553,(R Z4920 u76 76),Z1553,Z1553⟩,⟨(R u113 Z2572 113),Z5488,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R (R Z3316 u96 96) u124 124),Z6438,(R (R Z3316 u96 96) u124 124),(R (R Z3316 u96 96) u124 124)⟩⟩,⟨⟨(R u79 Z747 79),Z4438,(R (R Z7284 u44 44) u82 82),(R u79 Z747 79)⟩,⟨(R Z1998 u40 40),(R Z5046 u76 76),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u102 Z2789 102),(R (R Z5750 u96 96) u124 124),(R u102 Z2789 102),(R u102 Z2789 102)⟩,⟨Z3547,Z6702,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3773,(R Z6874 u44 44),(R Z162 u20 20)⟩,⟨Z1075,(R Z4716 u124 124),(R Z7655 u44 44),Z1075⟩,⟨(R (R (R Z2292 u76 76) u100 100) u124 124),(R Z5221 u20 20),(R (R (R Z2292 u76 76) u100 100) u124 124),(R (R (R Z2292 u76 76) u100 100) u124 124)⟩,⟨(R u90 Z3001 90),Z6079,(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4006 u72 72) u96 96),(R Z7045 u82 82),(R u1 Z415 1)⟩,⟨Z1361,(R (R Z4811 u72 72) u124 124),Z7850,Z1361⟩,⟨(R (R Z2475 u40 40) u44 44),(R (R Z5369 u22 22) u96 96),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨Z3215,Z6234,Z3215,Z3215⟩⟩,⟨⟨(R u15 Z633 15),(R (R Z4209 u20 20) u96 96),(R (R Z7197 u44 44) u82 82),(R u15 Z633 15)⟩,⟨(R u36 (R u34 Z1726 34) 36),(R (R Z4944 u22 22) u76 76),(R u36 (R u34 Z1726 34) 36),(R u36 (R u34 Z1726 34) 36)⟩,⟨(R u113 Z2634 113),(R Z5596 u124 124),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3393,Z6578,Z3393,Z3393⟩⟩,⟨⟨(R u15 Z765 15),Z4486,Z7395,(R u15 Z765 15)⟩,⟨(R Z2104 u33 33),(R (R Z5071 u20 20) u124 124),(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨(R u63 Z2823 63),Z5843,(R u63 Z2823 63),(R u63 Z2823 63)⟩,⟨Z3596,Z6730,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3652,(R Z6760 u82 82),(R u65 Z27 65)⟩,⟨Z937,(R Z4544 u96 96),Z7488,Z937⟩,⟨(R u34 Z2144 34),(R Z5141 u96 96),(R u34 Z2144 34),(R u34 Z2144 34)⟩,⟨Z2881,Z5891,Z2881,Z2881⟩⟩,⟨⟨(R u65 Z237 65),Z3848,(R Z6905 u82 82),(R u65 Z237 65)⟩,⟨(R Z1176 u88 88),(R (R (R Z4749 u72 72) u76 76) u124 124),(R Z7771 u44 44),(R Z1176 u88 88)⟩,⟨Z2345,(R Z5286 u20 20),Z2345,Z2345⟩,⟨Z3073,Z6134,Z3073,Z3073⟩⟩,⟨⟨(R Z480 u26 26),(R Z4064 u76 76),Z7106,(R Z480 u26 26)⟩,⟨(R u90 Z1422 90),(R Z4880 u72 72),(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨(R u113 Z2525 113),(R Z5407 u22 22),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3248 127),Z6298,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u94 Z703 94),(R Z4298 u22 22),(R Z7226 u82 82),(R u94 Z703 94)⟩,⟨(R (R (R u36 Z1843 36) u40 40) u44 44),(R Z4987 u76 76),(R (R (R u36 Z1843 36) u40 40) u44 44),(R (R (R u36 Z1843 36) u40 40) u44 44)⟩,⟨(R u49 Z2706 49),(R Z5659 u96 96),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3456,(R Z6654 u44 44),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3699,(R Z6802 u88 88),(R u34 (R u1 Z44 1) 34)⟩,⟨Z967,Z4646,(R Z7540 u88 88),Z967⟩,⟨Z2181,(R Z5176 u124 124),Z2181,Z2181⟩,⟨(R u49 Z2926 49),Z5998,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u102 Z292 102),Z3878,(R Z6956 u88 88),(R u102 Z292 102)⟩,⟨(R Z1257 u26 26),(R (R (R Z4773 u20 20) u72 72) u96 96),Z7796,(R Z1257 u26 26)⟩,⟨(R u102 Z2376 102),(R (R Z5308 u20 20) u124 124),(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u63 Z3136 63),Z6166,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4122 u20 20),Z7146,(R u15 Z519 15)⟩,⟨Z1499,(R Z4902 u72 72),Z1499,Z1499⟩,⟨(R u49 Z2542 49),(R Z5452 u124 124),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3266 63),(R (R Z6382 u44 44) u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z730 15),Z4354,(R Z7266 u82 82),(R u15 Z730 15)⟩,⟨(R u104 (R u102 Z1953 102) 104),(R Z5032 u76 76),(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨Z2755,(R Z5735 u96 96),Z2755,Z2755⟩,⟨Z3501,(R Z6683 u44 44),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3746,(R Z6851 u44 44),(R u65 Z118 65)⟩,⟨(R Z1045 u22 22),(R Z4688 u124 124),(R Z7564 u88 88),(R Z1045 u22 22)⟩,⟨Z2229,(R (R Z5202 u20 20) u22 22),Z2229,Z2229⟩,⟨Z2968,(R Z6034 u82 82),Z2968,Z2968⟩⟩,⟨⟨(R Z349 u72 72),(R (R Z3976 u72 72) u76 76),(R Z7029 u44 44),(R Z349 u72 72)⟩,⟨(R u94 (R u90 Z1326 90) 94),(R (R Z4796 u22 22) u72 72),Z7838,(R u94 (R u90 Z1326 90) 94)⟩,⟨Z2393,(R (R Z5341 u22 22) u96 96),Z2393,Z2393⟩,⟨Z3188,(R (R Z6214 u44 44) u82 82),Z3188,Z3188⟩⟩,⟨⟨(R Z587 u44 44),Z4170,Z7171,(R Z587 u44 44)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z4925 u20 20) u76 76),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2597 49),Z5495,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3324,Z6458,Z3324,Z3324⟩⟩,⟨⟨(R u79 Z751 79),Z4450,(R Z7288 u82 82),(R u79 Z751 79)⟩,⟨(R u104 Z2006 104),(R (R Z5052 u76 76) u124 124),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨Z2794,Z5819,Z2794,Z2794⟩,⟨Z3559,Z6707,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R (R (R Z192 u72 72) u76 76) u100 100),Z3811,Z6878,(R (R (R Z192 u72 72) u76 76) u100 100)⟩,⟨(R (R Z1125 u82 82) u88 88),Z4726,Z7659,(R (R Z1125 u82 82) u88 88)⟩,⟨Z2300,(R Z5244 u20 20),Z2300,Z2300⟩,⟨(R u90 Z3011 90),Z6087,(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4024 u72 72),(R Z7050 u82 82),(R u1 Z426 1)⟩,⟨Z1371,(R Z4834 u72 72),Z1371,Z1371⟩,⟨(R (R Z2479 u40 40) u44 44),(R Z5390 u22 22),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨Z3220,Z6258,Z3220,Z3220⟩⟩,⟨⟨(R u79 Z647 79),(R Z4238 u20 20),(R (R Z7203 u82 82) u88 88),(R u79 Z647 79)⟩,⟨(R u36 Z1771 36),(R (R Z4949 u22 22) u76 76),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨Z2647,(R Z5605 u96 96),Z2647,Z2647⟩,⟨Z3399,Z6587,Z3399,Z3399⟩⟩,⟨⟨(R u79 Z788 79),Z4500,(R (R Z7406 u44 44) u88 88),(R u79 Z788 79)⟩,⟨(R Z2109 u33 33),(R Z5081 u22 22),(R Z2109 u33 33),(R Z2109 u33 33)⟩,⟨(R u127 Z2837 127),(R Z5848 u124 124),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3616,Z6736,Z3616,Z3616⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37702 ok37702)
