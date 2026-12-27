import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s27048 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 113259361976336) (lf 90117) (lf 90117)) (node (lf 59926403964965) (lf 122609640570962) (lf 59926403964965) (lf 59926403964965)) (node (lf 119311441748167) (lf 103364025614372) (lf 119311441748167) (lf 119311441748167)) (node (lf 114852675792889672658419772) (lf 103361341620284) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 9887652990688889487364) (lf 136349911810076) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 7852204069) (lf 860288695306485802) (lf 7852204069) (lf 7852204069)) (node (lf 1827023) (lf 118760813002826) (lf 1827023) (lf 1827023)) (lf 3293453)) (node (node (lf 1261038684137005078) (lf 9150666019036560490540) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 139100906021021) (lf 1004413780731969604) (lf 139100906021021) (lf 139100906021021)) (node (lf 7181262891) (lf 107759119400996) (lf 7181262891) (lf 7181262891)) (lf 3162443)) (node (node (lf 6509830169) (lf 8855401042256591503444) (lf 6509830169) (lf 6509830169)) (node (lf 13893198023) (lf 97866467393548) (lf 13893198023) (lf 13893198023)) (node (lf 9298276040563618513108) (lf 107759119401008) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 3416479))) (node (node (node (lf 1335431) (lf 837761893560287256) (lf 1335431) (lf 1335431)) (node (lf 12617883818) (lf 6375735332) (lf 12617883818) (lf 12617883818)) (node (lf 1794139) (lf 97866467393584) (lf 1794139) (lf 1794139)) (node (lf 1056891) (lf 1098997069891141706) (lf 1056891) (lf 1056891))) (node (node (lf 7600842263877932630150) (lf 9150359772062875484200) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 9076653869361651925142) (lf 107764957872176) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1925351) (lf 9932996712) (lf 1925351) (lf 1925351)) (lf 3522845)) (node (node (lf 8043618171440365453450) (lf 102266795671606) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 614467) (lf 1004413780866187334) (lf 614467) (lf 614467)) (node (lf 7449731119) (lf 134148204101668) (lf 7449731119) (lf 7449731119)) (lf 3359063)) (node (node (lf 96218610196615) (lf 12818087948) (lf 96218610196615) (lf 96218610196615)) (node (lf 102158438020456222141603906) (lf 107756703219724) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16577880279) (lf 134148204101680) (lf 16577880279) (lf 16577880279)) (lf 10940022812))) (node (node (node (lf 1171591) (lf 1135007169977434136) (lf 1171591) (lf 1171591)) (node (lf 26941189365801) (lf 14497079332) (lf 26941189365801) (lf 26941189365801)) (node (lf 53332555817045) (lf 118759202390066) (lf 53332555817045) (lf 53332555817045)) (lf 2056431)) (node (node (lf 12013707411) (lf 95669054717996) (lf 12013707411) (lf 12013707411)) (node (lf 136351858475176) (lf 134153237332016) (lf 136351858475176) (lf 136351858475176)) (node (lf 7315693637) (lf 93465736462372) (lf 7315693637) (lf 7315693637)) (lf 3424553)) (node (node (lf 846764701413228692) (lf 927843784262795322) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 5302181895) (lf 111057922941002) (lf 5302181895) (lf 5302181895)) (node (lf 13577312605488510992432) (lf 828755793683021866) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 3162467)) (node (node (lf 31339370061861) (lf 122608834625548) (lf 31339370061861) (lf 31339370061861)) (node (lf 64327672045651) (lf 101158828245004) (lf 64327672045651) (lf 64327672045651)) (node (lf 141303956283577) (lf 7231970454783723536440) (lf 141303956283577) (lf 141303956283577)) (lf 1135001675037114412))) (node (node (node (lf 11275468932) (lf 92369446043676) (lf 11275468932) (lf 11275468932)) (node (lf 102816619585683) (lf 122606686961702) (lf 102816619585683) (lf 102816619585683)) (node (lf 121510733455517) (lf 891816090245054524) (lf 121510733455517) (lf 121510733455517)) (lf 17249050873)) (node (node (lf 1237015) (lf 927836087681400876) (lf 1237015) (lf 1237015)) (node (lf 9224227824150620029098) (lf 891817741928415288) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 16577781927) (lf 1098976173398310948) (lf 16577781927) (lf 16577781927)) (lf 3391803)) (node (node (lf 1319063) (lf 131956025983066) (lf 1319063) (lf 1319063)) (node (lf 12175328513094792527882) (lf 134155385634932) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16846315699) (lf 846777889042399280) (lf 16846315699) (lf 16846315699)) (lf 3285391)) (node (node (lf 129205167038635) (lf 14966489124) (lf 129205167038635) (lf 129205167038635)) (node (lf 121510599237781) (lf 103361072824332) (lf 121510599237781) (lf 121510599237781)) (node (lf 16980599003) (lf 1098997068683182136) (lf 16980599003) (lf 16980599003)) (lf 16912769148)))) (node (node (node (node (lf 90119) (lf 9664462864) (lf 90119) (lf 90119)) (node (lf 26941055082509) (lf 122610311659612) (lf 26941055082509) (lf 26941055082509)) (node (lf 118211661586583) (lf 115458653700132) (lf 118211661586583) (lf 118211661586583)) (node (lf 139105067245789) (lf 909834883848290372) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 3154255887) (lf 954848889352650780) (lf 3154255887) (lf 3154255887)) (node (lf 1499191) (lf 118760074985514) (lf 1499191) (lf 1499191)) (node (lf 12987084341976450695200) (lf 118761349873746) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3457297)) (node (node (lf 3959660571) (lf 102266258800686) (lf 3959660571) (lf 3959660571)) (node (lf 138551150198940) (lf 122610043617348) (lf 138551150198940) (lf 138551150198940)) (node (lf 16846250155) (lf 108858631045156) (lf 16846250155) (lf 16846250155)) (lf 3342667)) (node (node (lf 303139) (lf 981902372954128470) (lf 303139) (lf 303139)) (node (lf 13893165199) (lf 111060607123468) (lf 13893165199) (lf 13893165199)) (node (lf 1135041812513980628) (lf 108858899480624) (lf 1135041812513980628) (lf 1135041812513980628)) (lf 3383707))) (node (node (node (lf 1597579) (lf 1134999473395925016) (lf 1597579) (lf 1597579)) (node (lf 91276186993368266130636814) (lf 105015708942372) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 104576584825608357357961242) (lf 108861583835184) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1007735) (lf 1098989367538319434) (lf 1007735) (lf 1007735))) (node (node (lf 1224996691971784716) (lf 102265856147496) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 3825655849) (lf 122608834625584) (lf 3825655849) (lf 3825655849)) (node (lf 1990891) (lf 828753594659684388) (lf 1990891) (lf 1990891)) (lf 3473695)) (node (node (lf 10478164982626875817996) (lf 12214599734) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 1663171) (lf 122608834936902) (lf 1663171) (lf 1663171)) (node (lf 16175194287) (lf 118758396264486) (lf 16175194287) (lf 16175194287)) (lf 3359067)) (node (node (lf 127005875364007) (lf 105014769303564) (lf 127005875364007) (lf 127005875364007)) (node (lf 133605092925651) (lf 7248052236) (lf 133605092925651) (lf 133605092925651)) (node (lf 16577650871) (lf 7231970451485188653106) (lf 16577650871) (lf 16577650871)) (lf 783720904101576748))) (node (node (node (lf 11208351879) (lf 14362001432) (lf 11208351879) (lf 11208351879)) (node (lf 62125695688745) (lf 122610311200804) (lf 62125695688745) (lf 62125695688745)) (node (lf 51133398294557) (lf 1098976175546335282) (lf 51133398294557) (lf 51133398294557)) (lf 2023647)) (node (node (lf 12013756563) (lf 100067101294636) (lf 12013756563) (lf 12013756563)) (node (lf 94905178124558541550665754) (lf 882810542271004722) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6778560549) (lf 107756703318052) (lf 6778560549) (lf 6778560549)) (lf 3309867)) (node (node (lf 990895282853224596) (lf 136353267253326) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 963883583311200390) (lf 122610043732050) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 17181843694) (lf 118758664699946) (lf 17181843694) (lf 17181843694)) (lf 3342691)) (node (node (lf 10920940896786848227366) (lf 14496292876) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 1531287651155091524) (lf 115454224236556) (lf 1531287651155091524) (lf 1531287651155091524)) (node (lf 1153058410315284664) (lf 9002857885863061717048) (lf 1153058410315284664) (lf 1153058410315284664)) (lf 13087719478))) (node (node (node (lf 5033517067) (lf 8855211860285916020764) (lf 5033517067) (lf 5033517067)) (node (lf 1089973376620322978) (lf 882796792805621798) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 16980353237) (lf 990895282047385660) (lf 16980353237) (lf 16980353237)) (lf 3162371)) (node (node (lf 5838659603) (lf 9150539918246993887276) (lf 5838659603) (lf 5838659603)) (node (lf 1548349) (lf 105015709335608) (lf 1548349) (lf 1548349)) (node (lf 8121032807) (lf 118759604289572) (lf 8121032807) (lf 8121032807)) (lf 3547567)) (node (node (lf 1269911) (lf 16912449632) (lf 1269911) (lf 1269911)) (node (lf 13893197963) (lf 1098999263142862940) (lf 13893197963) (lf 13893197963)) (node (lf 68727597867093) (lf 101162049536048) (lf 68727597867093) (lf 68727597867093)) (lf 3506545)) (node (node (lf 129205167022219) (lf 14966489136) (lf 129205167022219) (lf 129205167022219)) (node (lf 134705007206597) (lf 107759387836428) (lf 134705007206597) (lf 134705007206597)) (node (lf 16846250203) (lf 882808888037507132) (lf 16846250203) (lf 16846250203)) (lf 1080981565829988387)))) (node (node (node (node (lf 77978150488493595035746308) (lf 927820694518611984) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 59926672416781) (lf 12819005548) (lf 59926672416781) (lf 59926672416781)) (node (lf 9076798002144061472918) (lf 9932996644) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 141304224522429) (lf 118760410021956) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 9731956871) (lf 9298140883638609985564) (lf 9731956871) (lf 9731956871)) (node (lf 101717107957911) (lf 105014769844266) (lf 101717107957911) (lf 101717107957911)) (node (lf 876647) (lf 1098993767732379730) (lf 876647) (lf 876647)) (lf 3424537)) (node (node (lf 10537361547) (lf 119858445107246) (lf 10537361547) (lf 10537361547)) (node (lf 516151) (lf 107759119622212) (lf 516151) (lf 516151)) (node (lf 110016824881924623630630956) (lf 115455969345572) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3457359)) (node (node (lf 1400995) (lf 1117012562409160794) (lf 1400995) (lf 1400995)) (node (lf 1695889) (lf 9932963852) (lf 1695889) (lf 1695889)) (node (lf 8121147495) (lf 118761349333040) (lf 8121147495) (lf 8121147495)) (lf 1597475))) (node (node (node (lf 2483134469) (lf 927836086473162776) (lf 2483134469) (lf 2483134469)) (node (lf 96218744414351) (lf 107758515421220) (lf 96218744414351) (lf 96218744414351)) (node (lf 138003407855819) (lf 120956211920944) (lf 138003407855819) (lf 138003407855819)) (node (lf 909407) (lf 120960775454812) (lf 909407) (lf 909407))) (node (node (lf 1225005489071464460) (lf 11275075624) (lf 1225005489071464460) (lf 1225005489071464460)) (node (lf 66524279136281) (lf 14497079344) (lf 66524279136281) (lf 66524279136281)) (node (lf 1990819) (lf 118758396182564) (lf 1990819) (lf 1990819)) (lf 3227941)) (node (node (lf 10478164998020239958028) (lf 927841585239539766) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 11953940565910645915652) (lf 118760813355082) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16040911023) (lf 828753597881057318) (lf 16040911023) (lf 16040911023)) (lf 3318163)) (node (node (lf 8486322024707295297670) (lf 105015306240012) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 133605092909203) (lf 91266713174028) (lf 133605092909203) (lf 133605092909203)) (node (lf 13872528070710259515448) (lf 9002893911361545863218) (lf 13872528070710259515448) (lf 13872528070710259515448)) (lf 11544059948))) (node (node (node (lf 13356032135) (lf 16643981336) (lf 13356032135) (lf 13356032135)) (node (lf 62125695672337) (lf 14966128676) (lf 62125695672337) (lf 62125695672337)) (node (lf 68725987057693) (lf 909828289731313720) (lf 68725987057693) (lf 68725987057693)) (lf 9445859000902036996286)) (node (node (lf 117108525670547) (lf 113261241024556) (lf 117108525670547) (lf 117108525670547)) (node (lf 103916399648923) (lf 909832140035276850) (lf 103916399648923) (lf 103916399648923)) (node (lf 7449944167) (lf 14495907876) (lf 7449944167) (lf 7449944167)) (lf 3178801)) (node (node (lf 778273) (lf 131955623329876) (lf 778273) (lf 778273)) (node (lf 7047012421) (lf 115455969452114) (lf 7047012421) (lf 7047012421)) (node (lf 7718199347) (lf 828755796904312874) (lf 7718199347) (lf 7718199347)) (lf 3260777)) (node (node (lf 1400875) (lf 6980100108) (lf 1400875) (lf 1400875)) (node (lf 119311307530389) (lf 134148203610124) (lf 119311307530389) (lf 119311307530389)) (node (lf 1153058410180837560) (lf 972886383511781432) (lf 1153058410180837560) (lf 1153058410180837560)) (lf 14228676692))) (node (node (node (lf 13624369291) (lf 100066027552796) (lf 13624369291) (lf 13624369291)) (node (lf 4094107699) (lf 1004413778718703654) (lf 4094107699) (lf 4094107699)) (node (lf 1135028616763703452) (lf 945863683820109892) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 3260675)) (node (node (lf 12282159239) (lf 9150548925446248644652) (lf 12282159239) (lf 12282159239)) (node (lf 68723570860077) (lf 118760075132988) (lf 68723570860077) (lf 68723570860077)) (node (lf 8121098345) (lf 882808885621522468) (lf 8121098345) (lf 8121098345)) (lf 3260741)) (node (node (lf 1237135) (lf 954876377143345230) (lf 1237135) (lf 1237135)) (node (lf 8634058124478159274122) (lf 134153237332072) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 112434676557187077582389332) (lf 118759872757808) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (lf 3375481)) (node (node (lf 8633913990596238000266) (lf 103364025901116) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 9003002018649834406084) (lf 14496399372) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 68727732084829) (lf 909830485801779260) (lf 68727732084829) (lf 68727732084829)) (lf 85771570872336)))) (node (node (node (node (lf 1335429) (lf 10469212184) (lf 1335429) (lf 1335429)) (node (lf 59927477723149) (lf 105014500835364) (lf 59927477723149) (lf 59927477723149)) (node (lf 136354006221012) (lf 846767999343362086) (lf 136354006221012) (lf 136354006221012)) (node (lf 9445872513900345000124) (lf 990910678565617734) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 13892706443) (lf 6715389554328785485864) (lf 13892706443) (lf 13892706443)) (node (lf 100617327796375) (lf 122607492284464) (lf 100617327796375) (lf 100617327796375)) (node (lf 1925349) (lf 134154915315828) (lf 1925349) (lf 1925349)) (lf 3391773)) (node (node (lf 14698111123) (lf 138550143057966) (lf 14698111123) (lf 14698111123)) (node (lf 1564847) (lf 122608700719172) (lf 1564847) (lf 1564847)) (node (lf 13429788193594314358828) (lf 120953527566372) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3227987)) (node (node (lf 1368103) (lf 14965792804) (lf 1368103) (lf 1368103)) (node (lf 50033618231379) (lf 93461307228172) (lf 50033618231379) (lf 50033618231379)) (node (lf 16712130803) (lf 134154915053616) (lf 16712130803) (lf 16712130803)) (lf 286744))) (node (node (node (lf 1613957) (lf 11677319192) (lf 1613957) (lf 1613957)) (node (lf 1071961176664260774) (lf 111057050353700) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 9224371956933029675162) (lf 828760197903614002) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2105583) (lf 120953527664732) (lf 2105583) (lf 2105583))) (node (node (lf 5570256915) (lf 8855401018067335692328) (lf 5570256915) (lf 5570256915)) (node (lf 66524279021593) (lf 12818645040) (lf 66524279021593) (lf 66524279021593)) (node (lf 7852597349) (lf 828755793682972708) (lf 7852597349) (lf 7852597349)) (lf 3162407)) (node (node (lf 103914654638229) (lf 12483035194) (lf 103914654638229) (lf 103914654638229)) (node (lf 1026937276495052932) (lf 990902975072010314) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 62129722695729) (lf 882796793409601574) (lf 62129722695729) (lf 62129722695729)) (lf 3473761)) (node (node (lf 57727112241189) (lf 122608163454988) (lf 57727112241189) (lf 57727112241189)) (node (lf 8929206032956583854226) (lf 118758664650764) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 136905775554777) (lf 1098997068280528946) (lf 136905775554777) (lf 136905775554777)) (lf 963864889196724268))) (node (node (node (lf 9664774276) (lf 1135024762163740696) (lf 9664774276) (lf 9664774276)) (node (lf 91882494582086001678942224) (lf 134153237332004) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 12839492374438441861148) (lf 101165002719288) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 8658067553)) (node (node (lf 116558702747794) (lf 11543511084) (lf 116558702747794) (lf 116558702747794)) (node (lf 102816351084699) (lf 105015306682418) (lf 102816351084699) (lf 102816351084699)) (node (lf 6912794663) (lf 134148203610148) (lf 6912794663) (lf 6912794663)) (lf 3391797)) (node (node (lf 188431) (lf 131955757547606) (lf 188431) (lf 188431)) (node (lf 1663051) (lf 14497079404) (lf 1663051) (lf 1663051)) (node (lf 16443662515) (lf 846774590507466800) (lf 16443662515) (lf 16443662515)) (lf 3244397)) (node (node (lf 102816082665643) (lf 134148203995148) (lf 102816082665643) (lf 102816082665643)) (node (lf 117112149942421) (lf 118759604289548) (lf 117112149942421) (lf 117112149942421)) (node (lf 8255332443) (lf 972892980581646392) (lf 8255332443) (lf 8255332443)) (lf 1597536))) (node (node (node (lf 15944059559941) (lf 117658213859356) (lf 15944059559941) (lf 15944059559941)) (node (lf 7852236851) (lf 1098983323579875366) (lf 7852236851) (lf 7852236851)) (node (lf 778327) (lf 1098986071150985284) (lf 778327) (lf 778327)) (lf 3178765)) (node (node (lf 1261038684137005078) (lf 9298140892434703007788) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 8389107741) (lf 891820484734795844) (lf 8389107741) (lf 8389107741)) (node (lf 108807751488355205487820840) (lf 103361072824356) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3293511)) (node (node (lf 2214830105) (lf 1117005965339394126) (lf 2214830105) (lf 2214830105)) (node (lf 14765605060) (lf 134148204101727) (lf 14765605060) (lf 14765605060)) (node (lf 139104933028069) (lf 909834881834975280) (lf 139104933028069) (lf 139104933028069)) (lf 3506553)) (node (node (lf 26941055131661) (lf 122608835264582) (lf 26941055131661) (lf 26941055131661)) (node (lf 9003002017000365523092) (lf 91269397528612) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 68727329366077) (lf 118759873151036) (lf 68727329366077) (lf 68727329366077)) (lf 9297933711458680799248))))) (node (node (node (node (node (lf 155653) (lf 116557896908816) (lf 155653) (lf 155653)) (node (lf 59927477723179) (lf 14497079444) (lf 59927477723179) (lf 59927477723179)) (node (lf 119311441748119) (lf 107762072191012) (lf 119311441748119) (lf 119311441748119)) (node (lf 114852675792889672658288700) (lf 1098981670956892220) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 9887652997286160605194) (lf 138548935098396) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 7852236837) (lf 882810541734133802) (lf 7852236837) (lf 7852236837)) (node (lf 1585337444088922204) (lf 111060607369290) (lf 1585337444088922204) (lf 1585337444088922204)) (lf 3326221)) (node (node (lf 153935386247193) (lf 9298239971626505338924) (lf 153935386247193) (lf 153935386247193)) (node (lf 139100905906333) (lf 945863680263340100) (lf 139100905906333) (lf 139100905906333)) (node (lf 16040943819) (lf 107759387836452) (lf 16040943819) (lf 16040943819)) (lf 3244363)) (node (node (lf 6509830161) (lf 981901273442500692) (lf 6509830161) (lf 6509830161)) (node (lf 16040714443) (lf 101165002326028) (lf 16040714443) (lf 16040714443)) (node (lf 1135043461982863588) (lf 107759387836464) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 3473789))) (node (node (node (lf 1597575) (lf 11274616856) (lf 1597575) (lf 1597575)) (node (lf 1540269) (lf 14965669924) (lf 1540269) (lf 1540269)) (node (lf 51133398278219) (lf 101165002326064) (lf 51133398278219) (lf 51133398278219)) (node (lf 1056887) (lf 990902975675990090) (lf 1056887) (lf 1056887))) (node (node (lf 1187857) (lf 95668786282536) (lf 1187857) (lf 1187857)) (node (lf 9076653869361651826838) (lf 107758515421232) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1990887) (lf 134150351650920) (lf 1990887) (lf 1990887)) (lf 3359007)) (node (node (lf 1286173) (lf 113261912113206) (lf 1286173) (lf 1286173)) (node (lf 680003) (lf 1004418178912763974) (lf 680003) (lf 680003)) (node (lf 16175194347) (lf 6936741474914936373286) (lf 16175194347) (lf 16175194347)) (lf 3424599)) (node (node (lf 127005338443943) (lf 6375637004) (lf 127005338443943) (lf 127005338443943)) (node (lf 102158438020455122562727954) (lf 108856349065228) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16577880247) (lf 6936804531906789441586) (lf 16577880247) (lf 16577880247)) (lf 13087506460))) (node (node (node (lf 1237127) (lf 12482723864) (lf 1237127) (lf 1237127)) (node (lf 26941189365777) (lf 14496292900) (lf 26941189365777) (lf 26941189365777)) (node (lf 68725987057755) (lf 990889784489246770) (lf 68725987057755) (lf 68725987057755)) (lf 2056415)) (node (node (lf 14161191059) (lf 783720899605282860) (lf 14161191059) (lf 14161191059)) (node (lf 16644513960) (lf 134148203995184) (lf 16644513960) (lf 16644513960)) (node (lf 7315693605) (lf 97859890708516) (lf 7315693605) (lf 7315693605)) (lf 3457321)) (node (node (lf 990879889489084564) (lf 116562057658446) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 98531217821735768159698950) (lf 1098989372571549770) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13577380161132323242032) (lf 846770192460939306) (lf 13577380161132323242032) (lf 13577380161132323242032)) (lf 3228003)) (node (node (lf 57727649128485) (lf 111057050353676) (lf 57727649128485) (lf 57727649128485)) (node (lf 64327135158341) (lf 103358119936012) (lf 64327135158341) (lf 64327135158341)) (node (lf 136905641107641) (lf 7305757431078695960632) (lf 136905641107641) (lf 136905641107641)) (lf 1135014320024813612))) (node (node (node (lf 1138699) (lf 94568469331996) (lf 1138699) (lf 1138699)) (node (lf 133603213631667) (lf 860285396503117862) (lf 133603213631667) (lf 133603213631667)) (node (lf 16980353243) (lf 909830488754569276) (lf 16980353243) (lf 16980353243)) (lf 17249050865)) (node (node (lf 1677910023) (lf 9150512896649229615148) (lf 1677910023) (lf 1677910023)) (node (lf 9224227824150620029082) (lf 891813887665029176) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15503777959) (lf 846777889042399268) (lf 15503777959) (lf 15503777959)) (lf 3506491)) (node (node (lf 1319055) (lf 138553095848026) (lf 1319055) (lf 1319055)) (node (lf 12175328519691862294538) (lf 122610311299164) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16309182643) (lf 882806686598234160) (lf 16309182643) (lf 16309182643)) (lf 3441009)) (node (node (lf 129204227498123) (lf 105014501736486) (lf 129204227498123) (lf 129204227498123)) (node (lf 134704738771141) (lf 103361341259788) (lf 134704738771141) (lf 134704738771141)) (node (lf 16980598971) (lf 101162318364728) (lf 16980598971) (lf 16980598971)) (lf 16913031292)))) (node (node (node (node (lf 155655) (lf 131951059927056) (lf 155655) (lf 155655)) (node (lf 59926672416805) (lf 12819005544) (lf 59926672416805) (lf 59926672416805)) (node (lf 9076798002144061571270) (lf 14496727076) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 139105067245757) (lf 945863680867319876) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 5301739535) (lf 9298113862040845713436) (lf 5301739535) (lf 5301739535)) (node (lf 93696104730989123407855638) (lf 122610043404330) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1585337444088922144) (lf 990907376675291218) (lf 1585337444088922144) (lf 1585337444088922144)) (lf 3522833)) (node (node (lf 6107144219) (lf 113261375242286) (lf 6107144219) (lf 6107144219)) (node (lf 1135011022429847708) (lf 990899676537126980) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 15772246187) (lf 108858899480612) (lf 15772246187) (lf 15772246187)) (lf 3359055)) (node (node (lf 319523) (lf 9150666042126304673878) (lf 319523) (lf 319523)) (node (lf 131405532717255) (lf 115458653700108) (lf 131405532717255) (lf 131405532717255)) (node (lf 1135043461982748884) (lf 1098987168514752560) (lf 1135043461982748884) (lf 1135043461982748884)) (lf 3441023))) (node (node (node (lf 1335443) (lf 783720896249823256) (lf 1335443) (lf 1335443)) (node (lf 91277957943850287122169870) (lf 105015977410596) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 104576584825608357357895706) (lf 111060607123504) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1007727) (lf 118761349546066) (lf 1007727) (lf 1007727))) (node (node (lf 1225005488064806924) (lf 113260972589096) (lf 1225005488064806924) (lf 1225005488064806924)) (node (lf 3825655833) (lf 111063492804656) (lf 3825655833) (lf 3825655833)) (node (lf 1925315) (lf 846767993437601828) (lf 1925315) (lf 1925315)) (lf 3522847)) (node (node (lf 10478164998020239958042) (lf 131953610063926) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 1728707) (lf 1098987168514957382) (lf 1728707) (lf 1728707)) (node (lf 16040943823) (lf 91266444820518) (lf 16040943823) (lf 16040943823)) (lf 3391835)) (node (node (lf 6715398561535624495238) (lf 12818186252) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 118211795902611) (lf 134148203511820) (lf 118211795902611) (lf 118211795902611)) (node (lf 2039929) (lf 8117414167024857743410) (lf 2039929) (lf 2039929)) (lf 878297596391964716))) (node (node (node (lf 13355835527) (lf 14630469656) (lf 13355835527) (lf 13355835527)) (node (lf 62125695688721) (lf 6979837988) (lf 62125695688721) (lf 62125695688721)) (node (lf 68725718605853) (lf 846777894948012088) (lf 68725718605853) (lf 68725718605853)) (lf 2023615)) (node (node (lf 14161240211) (lf 819749696624312364) (lf 14161240211) (lf 14161240211)) (node (lf 94905178124558541550600218) (lf 882803389875388466) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16443547845) (lf 108856349163556) (lf 16443547845) (lf 16443547845)) (lf 3326251)) (node (node (lf 270363) (lf 138552290541646) (lf 270363) (lf 270363)) (node (lf 1035941177349128326) (lf 990907373118521426) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1990771) (lf 93465468076074) (lf 1990771) (lf 1990771)) (lf 3178857)) (node (node (lf 10920940896786848227364) (lf 14967046156) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 121510599237843) (lf 14495907852) (lf 121510599237843) (lf 121510599237843)) (node (lf 9445854497302812229816) (lf 972885284000137272) (lf 9445854497302812229816) (lf 9445854497302812229816)) (lf 12483584058))) (node (node (node (lf 11476787339) (lf 9150359765465805717532) (lf 11476787339) (lf 11476787339)) (node (lf 1089971177395601554) (lf 1004410480183771174) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 14832803997) (lf 103364025974844) (lf 14832803997) (lf 14832803997)) (lf 3187075)) (node (node (lf 5838921751) (lf 9298113870836938735660) (lf 5838921751) (lf 5838921751)) (node (lf 4094124077) (lf 101162049855544) (lf 4094124077) (lf 4094124077)) (node (lf 7047274537) (lf 101162049536036) (lf 7047274537) (lf 7047274537)) (lf 3178821)) (node (node (lf 1269903) (lf 136355548954736) (lf 1269903) (lf 1269903)) (node (lf 15772377291) (lf 1099000919389798492) (lf 15772377291) (lf 15772377291)) (node (lf 8389599349) (lf 101162317971504) (lf 8389599349) (lf 8389599349)) (lf 3539313)) (node (node (lf 6862972516324592599178) (lf 105015307042866) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 121510330671253) (lf 118760543928332) (lf 121510330671253) (lf 121510330671253)) (node (lf 16846119099) (lf 882808888305942588) (lf 16846119099) (lf 16846119099)) (lf 119857706958938)))) (node (node (node (node (lf 1106053) (lf 981863890047156240) (lf 1106053) (lf 1106053)) (node (lf 33538124849165) (lf 9932996703) (lf 33538124849165) (lf 33538124849165)) (node (lf 9076798001593970114710) (lf 134150351650852) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139104664395965) (lf 107759388131396) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 11745239183) (lf 1080949679992864796) (lf 11745239183) (lf 11745239183)) (node (lf 135802102669491) (lf 1098971775352168490) (lf 135802102669491) (lf 135802102669491)) (node (lf 942187) (lf 120960775782492) (lf 942187) (lf 942187)) (lf 3473689)) (node (node (lf 12550643867) (lf 11677728814) (lf 12550643867) (lf 12550643867)) (node (lf 516143) (lf 122608700686404) (lf 516143) (lf 516143)) (node (lf 13429734148749317144620) (lf 14496366628) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3490127)) (node (node (lf 1466531) (lf 1135026961187078234) (lf 1466531) (lf 1466531)) (node (lf 1974417) (lf 9932996620) (lf 1974417) (lf 1974417)) (node (lf 8121147479) (lf 120960775323696) (lf 8121147479) (lf 8121147479)) (lf 13087408144))) (node (node (node (lf 4630618117) (lf 963864884028997656) (lf 4630618117) (lf 4630618117)) (node (lf 131403384971431) (lf 122608700391460) (lf 131403384971431) (lf 131403384971431)) (node (lf 120410684874907) (lf 9932963888) (lf 120410684874907) (lf 120410684874907)) (node (lf 115457138689183988937637950) (lf 14496399464) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1187983) (lf 131952670539816) (lf 1187983) (lf 1187983)) (node (lf 3825541145) (lf 14967046192) (lf 3825541145) (lf 3825541145)) (node (lf 8929278100447367282850) (lf 91266444738596) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3260709)) (node (node (lf 103914386186389) (lf 981884780768084022) (lf 103914386186389) (lf 103914386186389)) (node (lf 15369674949) (lf 118760812568650) (lf 15369674949) (lf 15369674949)) (node (lf 16040714415) (lf 846767996390572070) (lf 16040714415) (lf 16040714415)) (lf 3375457)) (node (node (lf 1384489) (lf 97862910623756) (lf 1384489) (lf 1384489)) (node (lf 8929206034056162730178) (lf 93461709930508) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 13872496543863466164280) (lf 9002902918560800620594) (lf 13872496543863466164280) (lf 13872496543863466164280)) (lf 13087637548))) (node (node (node (lf 11342585991) (lf 16912449560) (lf 11342585991) (lf 11342585991)) (node (lf 62125695639569) (lf 12818677796) (lf 62125695639569) (lf 62125695639569)) (node (lf 68725718556701) (lf 945857086750343224) (lf 68725718556701) (lf 68725718556701)) (lf 2105473)) (node (node (lf 117108525670533) (lf 116559775957036) (lf 117108525670533) (lf 117108525670533)) (node (lf 138001394393267) (lf 118760075051058) (lf 138001394393267) (lf 138001394393267)) (node (lf 7986815079) (lf 120952453464100) (lf 7986815079) (lf 7986815079)) (lf 3211569)) (node (node (lf 221207) (lf 136353669906516) (lf 221207) (lf 221207)) (node (lf 22012280900) (lf 120960775348316) (lf 22012280900) (lf 22012280900)) (node (lf 16577896691) (lf 846770195682263082) (lf 16577896691) (lf 16577896691)) (lf 3342697)) (node (node (lf 32438747504683) (lf 12818677772) (lf 32438747504683) (lf 32438747504683)) (node (lf 134705007206611) (lf 118759201587212) (lf 134705007206611) (lf 134705007206611)) (node (lf 8389615731) (lf 891813888537444408) (lf 8389615731) (lf 8389615731)) (lf 14362894422))) (node (node (node (lf 13624500363) (lf 102265050841116) (lf 13624500363) (lf 13624500363)) (node (lf 3825623077) (lf 1004423674323501094) (lf 3825623077) (lf 3825623077)) (node (lf 1826911) (lf 118760410349636) (lf 1826911) (lf 1826911)) (lf 3285391)) (node (node (lf 14429642887) (lf 9298122878036193493036) (lf 14429642887) (lf 14429642887)) (node (lf 68723570860061) (lf 990895278490615868) (lf 68723570860061) (lf 68723570860061)) (node (lf 66528037642281) (lf 891816085010481188) (lf 66528037642281) (lf 66528037642281)) (lf 3293509)) (node (node (lf 1564823) (lf 8855392031758801862734) (lf 1564823) (lf 1564823)) (node (lf 1663173) (lf 134148204068959) (lf 1663173) (lf 1663173)) (node (lf 139104933028083) (lf 103361072824368) (lf 139104933028083) (lf 139104933028083)) (lf 3408249)) (node (node (lf 8633913991695749628042) (lf 107762072412228) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8117540287063797563540) (lf 134154915053580) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 68727732019261) (lf 945859282820808764) (lf 68727732019261) (lf 68727732019261)) (lf 92368640737296)))) (node (node (node (node (lf 1597573) (lf 85768349646872) (lf 1597573) (lf 1597573)) (node (lf 12617883818) (lf 105014769303588) (lf 12617883818) (lf 12617883818)) (node (lf 136354006221012) (lf 91269398069286) (lf 136354006221012) (lf 136354006221012)) (node (lf 1153060609606779068) (lf 118760544239686) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 11745222791) (lf 94569274638376) (lf 11745222791) (lf 11745222791)) (node (lf 135801968418983) (lf 105015708942384) (lf 135801968418983) (lf 135801968418983)) (node (lf 1990885) (lf 120956212019292) (lf 1990885) (lf 1990885)) (lf 3440925)) (node (node (lf 12550627467) (lf 927837187193028654) (lf 12550627467) (lf 12550627467)) (node (lf 1597507) (lf 1098986069003329604) (lf 1597507) (lf 1597507)) (node (lf 1957999) (lf 1098999263142838308) (lf 1957999) (lf 1957999)) (lf 3277139)) (node (node (lf 88859811084653856798556166) (lf 14967046207) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 63228026200147) (lf 3221520396) (lf 63228026200147) (lf 63228026200147)) (node (lf 16712130791) (lf 120953259130928) (lf 16712130791) (lf 16712130791)) (lf 1335320))) (node (node (node (lf 13221666949) (lf 1116988373152940056) (lf 13221666949) (lf 13221666949)) (node (lf 1071961176664260750) (lf 122609103093796) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 9224371956933029609626) (lf 846774596413128754) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2105567) (lf 1098999263142936668) (lf 2105567) (lf 2105567))) (node (node (lf 5570453523) (lf 1080956277062631464) (lf 5570453523) (lf 5570453523)) (node (lf 136901614297257) (lf 12818677808) (lf 136901614297257) (lf 136901614297257)) (node (lf 7047258181) (lf 846770192460890148) (lf 7047258181) (lf 7047258181)) (lf 3211559)) (node (node (lf 121506840682645) (lf 131953878499386) (lf 121506840682645) (lf 121506840682645)) (node (lf 1630279) (lf 1004423676739420234) (lf 1630279) (lf 1630279)) (node (lf 70926084186161) (lf 909818391173873702) (lf 70926084186161) (lf 70926084186161)) (lf 3490145)) (node (node (lf 31339370061863) (lf 107764957872140) (lf 31339370061863) (lf 31339370061863)) (node (lf 8929206034056095482002) (lf 93465468026892) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 136905775554745) (lf 9003001997752602951730) (lf 136905775554745) (lf 136905775554745)) (lf 963877534184423468))) (node (node (node (lf 92368641507460) (lf 119853210615832) (lf 92368641507460) (lf 92368641507460)) (node (lf 11216124826914660876304) (lf 134148203995172) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 12839492372788973043740) (lf 101165002752056) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 8658034801)) (node (node (lf 116558232961156) (lf 131952938975276) (lf 116558232961156) (lf 116558232961156)) (node (lf 138001260109979) (lf 105015306715186) (lf 138001260109979) (lf 138001260109979)) (node (lf 16040911047) (lf 828760191729549348) (lf 16040911047) (lf 16040911047)) (lf 3359031)) (node (node (lf 778255) (lf 136353804124246) (lf 778255) (lf 778255)) (node (lf 58829979639883) (lf 14496399455) (lf 58829979639883) (lf 58829979639883)) (node (lf 16577880275) (lf 945853783786012720) (lf 16577880275) (lf 16577880275)) (lf 3260781)) (node (node (lf 96218878664843) (lf 134155384815628) (lf 96218878664843) (lf 96218878664843)) (node (lf 134704470319253) (lf 101162049536012) (lf 134704470319253) (lf 134704470319253)) (node (lf 8255135803) (lf 990910677626093624) (lf 8255135803) (lf 8255135803)) (lf 16107462768))) (node (node (node (lf 24740957921293) (lf 119857237147676) (lf 24740957921293) (lf 24740957921293)) (node (lf 7852154917) (lf 1098969576328912934) (lf 7852154917) (lf 7852154917)) (node (lf 778319) (lf 118760544567366) (lf 778319) (lf 778319)) (lf 3195149)) (node (node (lf 153933775577110) (lf 1080958476085887020) (lf 153933775577110) (lf 153933775577110)) (node (lf 68723570745373) (lf 1004411581708681284) (lf 68723570745373) (lf 68723570745373)) (node (lf 1925227) (lf 103361341259812) (lf 1925227) (lf 1925227)) (lf 3424585)) (node (node (lf 2214830097) (lf 1135020364117311566) (lf 2214830097) (lf 2214830097)) (node (lf 1695823) (lf 9932406796) (lf 1695823) (lf 1695823)) (node (lf 139104933028053) (lf 945863679390810160) (lf 139104933028053) (lf 139104933028053)) (lf 3187075)) (node (node (lf 59926672416811) (lf 111060607295562) (lf 59926672416811) (lf 59926672416811)) (node (lf 9003002018649834291348) (lf 9932505124) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 68727329235005) (lf 1098997068951617596) (lf 68727329235005) (lf 68727329235005)) (lf 95667175669776))))) (node (node (node (node (node (lf 286725) (lf 117657408552976) (lf 286725) (lf 286725)) (node (lf 59926403964941) (lf 14967046292) (lf 59926403964941) (lf 59926403964941)) (node (lf 135804250415303) (lf 108861583835172) (lf 135804250415303) (lf 135804250415303)) (node (lf 114852675792889672121417788) (lf 972886384317087812) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 9887652997285959254020) (lf 927827291588378652) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1387172460931514418) (lf 882798991828877354) (lf 1387172460931514418) (lf 1387172460931514418)) (node (lf 1585320401457348640) (lf 111060607402058) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3375377)) (node (node (lf 1269787) (lf 9298276000423524368428) (lf 1269787) (lf 1269787)) (node (lf 103916332482716) (lf 1004418178778546244) (lf 103916332482716) (lf 103916332482716)) (node (lf 16040943787) (lf 1098986069003108388) (lf 16040943787) (lf 16040943787)) (lf 3260747)) (node (node (lf 10805813393) (lf 9298140914424935563348) (lf 10805813393) (lf 10805813393)) (node (lf 13893197967) (lf 103364025614348) (lf 13893197967) (lf 13893197967)) (node (lf 1135043461982863572) (lf 1098986069003108400) (lf 1135043461982863572) (lf 1135043461982863572)) (lf 3539325))) (node (node (node (lf 1204363) (lf 92365419511832) (lf 1204363) (lf 1204363)) (node (lf 1433647) (lf 105015306240036) (lf 1433647) (lf 1433647)) (node (lf 67626072694859) (lf 103364025614384) (lf 67626072694859) (lf 67626072694859)) (node (lf 1056879) (lf 111057923014730) (lf 1056879) (lf 1056879))) (node (node (lf 26939175854093) (lf 100066832859176) (lf 26939175854093) (lf 26939175854093)) (node (lf 9076653868811560468630) (lf 122608700391472) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1892547) (lf 134150351650924) (lf 1892547) (lf 1892547)) (lf 3408159)) (node (node (lf 51131384569869) (lf 116560447045686) (lf 51131384569869) (lf 51131384569869)) (node (lf 1614019) (lf 1004423676470984774) (lf 1614019) (lf 1614019)) (node (lf 16175194343) (lf 828753594659766310) (lf 16175194343) (lf 16175194343)) (lf 3473751)) (node (node (lf 100616656707719) (lf 14965571596) (lf 100616656707719) (lf 100616656707719)) (node (lf 102158438020456222074355730) (lf 14495809548) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16577781975) (lf 972878686527619122) (lf 16577781975) (lf 16577781975)) (lf 11275624488))) (node (node (node (lf 1368199) (lf 13825064984) (lf 1368199) (lf 1368199)) (node (lf 62125695688749) (lf 14967046180) (lf 62125695688749) (lf 62125695688749)) (node (lf 53332555816989) (lf 97866467835954) (lf 53332555816989) (lf 53332555816989)) (lf 2056383)) (node (node (lf 12013723795) (lf 9150368781461153497132) (lf 12013723795) (lf 12013723795)) (node (lf 1531963) (lf 134155384815664) (lf 1531963) (lf 1531963)) (node (lf 7852564549) (lf 101158828245028) (lf 7852564549) (lf 7852564549)) (lf 3162411)) (node (node (lf 990895282853224602) (lf 13825212494) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 127008023109831) (lf 1098989367538212938) (lf 127008023109831) (lf 127008023109831)) (node (lf 13577380161132323209264) (lf 882798990016774186) (lf 13577380161132323209264) (lf 13577380161132323209264)) (lf 3260771)) (node (node (lf 57728185999397) (lf 115455096930316) (lf 57728185999397) (lf 57728185999397)) (node (lf 64327672045637) (lf 107756703318028) (lf 64327672045637) (lf 64327672045637)) (node (lf 141303956054201) (lf 972880885953560632) (lf 141303956054201) (lf 141303956054201)) (lf 11678277678))) (node (node (node (lf 2885787659) (lf 8043555121041219354652) (lf 2885787659) (lf 2885787659)) (node (lf 133603213598867) (lf 860288695038050342) (lf 133603213598867) (lf 133603213598867)) (node (lf 14832853149) (lf 945859285773598780) (lf 14832853149) (lf 14832853149)) (lf 17249018097)) (node (node (lf 3691192343) (lf 9298086849239174463532) (lf 3691192343) (lf 3691192343)) (node (lf 9224227824150619963546) (lf 118760075100216) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1108016365720617126) (lf 882806686598234148) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3522875)) (node (node (lf 1564833) (lf 16107044960) (lf 1564833) (lf 1564833)) (node (lf 14698537163) (lf 120959097733212) (lf 14698537163) (lf 14698537163)) (node (lf 9224480056519836713138) (lf 891813885987192880) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3457393)) (node (node (lf 102816082649227) (lf 122606956216362) (lf 102816082649227) (lf 102816082649227)) (node (lf 119311307415701) (lf 118760409694220) (lf 119311307415701) (lf 119311307415701)) (node (lf 16846315739) (lf 1098979471933636664) (lf 16846315739) (lf 16846315739)) (lf 113260637192270)))) (node (node (node (node (lf 155659) (lf 136349106503696) (lf 155659) (lf 155659)) (node (lf 33538393350157) (lf 9932963935) (lf 33538393350157) (lf 33538393350157)) (node (lf 8191327264458147414166) (lf 120956211920932) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 139105067049149) (lf 990910678431400004) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 5301985295) (lf 981870487116922908) (lf 5301985295) (lf 5301985295)) (node (lf 93696104730989123407757334) (lf 990885382885965866) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 843877) (lf 115458653880402) (lf 843877) (lf 843877)) (lf 3375385)) (node (node (lf 6107389979) (lf 116559910174766) (lf 6107389979) (lf 6107389979)) (node (lf 138551150084252) (lf 1004423676336767044) (lf 138551150084252) (lf 138551150084252)) (node (lf 1126030764498567338) (lf 111057654333476) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 3408207)) (node (node (lf 352291) (lf 9298239994716249522262) (lf 352291) (lf 352291)) (node (lf 8781650092016033906830) (lf 14496727052) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2023543) (lf 118760812396592) (lf 2023543) (lf 2023543)) (lf 3473791))) (node (node (node (lf 7158066364012550996100) (lf 819749693805658136) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 91277957943850287122137102) (lf 122608163455012) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 138003542139091) (lf 115458653700144) (lf 138003542139091) (lf 138003542139091)) (node (lf 1007711) (lf 1098993765584797778) (lf 1007711) (lf 1007711))) (node (node (lf 10035244966473436872716) (lf 116559507521576) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 8120639543) (lf 122609103093808) (lf 8120639543) (lf 8120639543)) (node (lf 1925283) (lf 882796790993436708) (lf 1925283) (lf 1925283)) (lf 3178789)) (node (node (lf 85837127663781805736280076) (lf 136351656640566) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1613893) (lf 945866978798223434) (lf 1613893) (lf 1613893)) (node (lf 16040943791) (lf 9002812839971183280166) (lf 16040943791) (lf 16040943791)) (lf 3244381)) (node (node (lf 8486285992611741450374) (lf 6375735308) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 133605361361107) (lf 91262686642188) (lf 133605361361107) (lf 133605361361107)) (node (lf 66528306077753) (lf 846774593728774194) (lf 66528306077753) (lf 66528306077753)) (lf 819749701120606252))) (node (node (node (lf 11208417415) (lf 786456) (lf 11208417415) (lf 11208417415)) (node (lf 26941055115281) (lf 12818645028) (lf 26941055115281) (lf 26941055115281)) (node (lf 68725987057749) (lf 882806691967041592) (lf 68725987057749) (lf 68725987057749)) (lf 1958111)) (node (node (lf 14161436819) (lf 9297978762848117375020) (lf 14161436819) (lf 14161436819)) (node (lf 94905178124557991190806554) (lf 1004410480989077554) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 16376438980) (lf 111055640854564) (lf 16376438980) (lf 16376438980)) (lf 3359023)) (node (node (lf 270359) (lf 117661971955796) (lf 270359) (lf 270359)) (node (lf 1035945575395639430) (lf 1004423677276291154) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7852679251) (lf 93465736511530) (lf 7852679251) (lf 7852679251)) (lf 3211625)) (node (node (lf 12416524455) (lf 120952655151116) (lf 12416524455) (lf 12416524455)) (node (lf 119311307530437) (lf 6979715084) (lf 119311307530437) (lf 119311307530437)) (node (lf 1121531563521802424) (lf 882806689014251576) (lf 1121531563521802424) (lf 1121531563521802424)) (lf 13087752250))) (node (node (node (lf 13624270987) (lf 9297933718055750565916) (lf 13624270987) (lf 13624270987)) (node (lf 1089973376418857106) (lf 909832139229970470) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 139103053717661) (lf 103364026007612) (lf 139103053717661) (lf 139103053717661)) (lf 3219847)) (node (node (lf 12282159251) (lf 963864884700430380) (lf 12282159251) (lf 12282159251)) (node (lf 4094124061) (lf 1098983324787834936) (lf 4094124061) (lf 4094124061)) (node (lf 7584161893) (lf 101162317971492) (lf 7584161893) (lf 7584161893)) (lf 3195205)) (node (node (lf 1564827) (lf 138554572243056) (lf 1564827) (lf 1564827)) (node (lf 14698504331) (lf 7248609375) (lf 14698504331) (lf 14698504331)) (node (lf 8121131093) (lf 1098979471933243440) (lf 8121131093) (lf 8121131093)) (lf 3277173)) (node (node (lf 8633913991695816810658) (lf 97866467762226) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 134705007206549) (lf 108858899480588) (lf 134705007206549) (lf 134705007206549)) (node (lf 9298289549712696230074) (lf 972886383780216892) (lf 9298289549712696230074) (lf 9298289549712696230074)) (lf 1117012562409111587)))) (node (node (node (node (lf 1138821) (lf 756690501989793816) (lf 1138821) (lf 1138821)) (node (lf 59927477723173) (lf 14966489196) (lf 59927477723173) (lf 59927477723173)) (node (lf 136903762043093) (lf 91269397610534) (lf 136903762043093) (lf 136903762043093)) (node (lf 1153060609606975708) (lf 1098986069003436100) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 13892722831) (lf 1134992876326617116) (lf 13892722831) (lf 13892722831)) (node (lf 101717107859607) (lf 1099000916034355242) (lf 101717107859607) (lf 101717107859607)) (node (lf 106994141370981130044981282) (lf 14496727144) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3490073)) (node (node (lf 14698127515) (lf 131953073193006) (lf 14698127515) (lf 14698127515)) (node (lf 1564859) (lf 107764958199876) (lf 1564859) (lf 1564859)) (node (lf 13429788193594314407980) (lf 14496399396) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3539279)) (node (node (lf 3020234789) (lf 9298239996915272777818) (lf 3020234789) (lf 3020234789)) (node (lf 16107815056) (lf 134150351650828) (lf 16107815056) (lf 16107815056)) (node (lf 8121147447) (lf 14496366640) (lf 8121147447) (lf 8121147447)) (lf 94568939094040))) (node (node (node (lf 4630814725) (lf 1116987273641295896) (lf 4630814725) (lf 4630814725)) (node (lf 131403384971407) (lf 108858027065380) (lf 131403384971407) (lf 131403384971407)) (node (lf 9224371956933029675210) (lf 9932996656) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2105595) (lf 134154915053672) (lf 2105595) (lf 2105595))) (node (node (lf 1319057) (lf 136350717116456) (lf 1319057) (lf 1319057)) (node (lf 8120639529) (lf 120959097602096) (lf 8120639529) (lf 8120639529)) (node (lf 1876069) (lf 91266713174052) (lf 1876069) (lf 1876069)) (lf 3309861)) (node (node (lf 121506572230805) (lf 9150666024534118629430) (lf 121506572230805) (lf 121506572230805)) (node (lf 14295801989) (lf 122610043666506) (lf 14295801989) (lf 14295801989)) (node (lf 8855513644349823500462) (lf 846767996659007526) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3408225)) (node (node (lf 26940786663461) (lf 105015708942348) (lf 26940786663461) (lf 26940786663461)) (node (lf 8043744303020015894674) (lf 828755793682972684) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 13872528070710259417144) (lf 909824988512075826) (lf 13872528070710259417144) (lf 13872528070710259417144)) (lf 927836092177694764))) (node (node (node (lf 11342585989) (lf 113256140750872) (lf 11342585989) (lf 11342585989)) (node (lf 11215841098488869093392) (lf 7248535588) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 12839492374438441861204) (lf 118759605043256) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 8658067577)) (node (node (lf 85771907383428) (lf 117659287601196) (lf 85771907383428) (lf 85771907383428)) (node (lf 103916399583387) (lf 122610043469874) (lf 103916399583387) (lf 103916399583387)) (node (lf 7047274567) (lf 6979715108) (lf 7047274567) (lf 7047274567)) (lf 3244337)) (node (node (lf 221199) (lf 138552693194836) (lf 221199) (lf 221199)) (node (lf 22012559430) (lf 122610312216668) (lf 22012559430) (lf 22012559430)) (node (lf 16846332147) (lf 118758665191466) (lf 16846332147) (lf 16846332147)) (lf 3178861)) (node (node (lf 90068884478223274941366282) (lf 7248535564) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 121510330785941) (lf 97863783038988) (lf 121510330785941) (lf 121510330785941)) (node (lf 8389615707) (lf 972888582535069752) (lf 8389615707) (lf 8389615707)) (lf 14631329882))) (node (node (node (lf 909820593553129611) (lf 113260167282716) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 7852204083) (lf 105014501376038) (lf 7852204083) (lf 7852204083)) (node (lf 794719) (lf 990899680093896772) (lf 794719) (lf 794719)) (lf 3318163)) (node (node (lf 14429905047) (lf 981879283209945132) (lf 14429905047) (lf 14429905047)) (node (lf 4094009373) (lf 122608163815484) (lf 4094009373) (lf 4094009373)) (node (lf 7584161833) (lf 118759872757796) (lf 7584161833) (lf 7584161833)) (lf 3342661)) (node (node (lf 1564815) (lf 963883576398102606) (lf 1564815) (lf 1564815)) (node (lf 1810635) (lf 134155384815720) (lf 1810635) (lf 1810635)) (node (lf 136905641320661) (lf 103361341259824) (lf 136905641320661) (lf 136905641320661)) (lf 3424633)) (node (node (lf 1417261) (lf 122608701046852) (lf 1417261) (lf 1417261)) (node (lf 9003002018649834406036) (lf 7248609292) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 70926889558109) (lf 990910677894529084) (lf 70926889558109) (lf 70926889558109)) (lf 8855193839290336739344)))) (node (node (node (node (lf 1138823) (lf 1080949679992307736) (lf 1138823) (lf 1138823)) (node (lf 12617883818) (lf 122606955348004) (lf 12617883818) (lf 12617883818)) (node (lf 16644776150) (lf 1098969578476568614) (lf 16644776150) (lf 16644776150)) (node (lf 1139548161054572732) (lf 1098987168515063878) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 13892706439) (lf 774711501327269928) (lf 13892706439) (lf 13892706439)) (node (lf 7010591510958326464662) (lf 122607894986800) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1876163) (lf 120956212052060) (lf 1876163) (lf 1876163)) (lf 3473693)) (node (node (lf 14698111115) (lf 9150512897748741242926) (lf 14698111115) (lf 14698111115)) (node (lf 565315) (lf 1099000917779185732) (lf 565315) (lf 565315)) (node (lf 7584211023) (lf 7248609316) (lf 7584211023) (lf 7584211023)) (lf 3391829)) (node (node (lf 88859811120682653817520134) (lf 9932890124) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 63228026216531) (lf 101158828146700) (lf 63228026216531) (lf 63228026216531)) (node (lf 16712130775) (lf 7248609328) (lf 16712130775) (lf 16712130775)) (lf 548888))) (node (node (node (lf 1105927) (lf 12214255640) (lf 1105927) (lf 1105927)) (node (lf 1071961176664227982) (lf 115455096930340) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 9224371956382669815962) (lf 882803393432158258) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2105535) (lf 134148204101736) (lf 2105535) (lf 2105535))) (node (node (lf 10134659219) (lf 9298239969427482083368) (lf 10134659219) (lf 10134659219)) (node (lf 12416630952) (lf 7248535600) (lf 12416630952) (lf 12416630952)) (node (lf 7047258149) (lf 118758664650788) (lf 7047258149) (lf 7047258149)) (lf 3227943)) (node (node (lf 121508719763613) (lf 136351925076026) (lf 121508719763613) (lf 121508719763613)) (node (lf 5839118407) (lf 111057654505546) (lf 5839118407) (lf 5839118407)) (node (lf 70926084153393) (lf 118758396723238) (lf 70926084153393) (lf 70926084153393)) (lf 3514795)) (node (node (lf 57727649128487) (lf 107758515421196) (lf 57727649128487) (lf 57727649128487)) (node (lf 1744981) (lf 93465736462348) (lf 1744981) (lf 1744981)) (node (lf 136905775325369) (lf 1098976173398753330) (lf 136905775325369) (lf 136905775325369)) (lf 94568939520044))) (node (node (node (lf 11275387012) (lf 1117024657037197336) (lf 11275387012) (lf 11275387012)) (node (lf 1466419) (lf 134155384815652) (lf 1466419) (lf 1466419)) (node (lf 14832853205) (lf 1098979474081218616) (lf 14832853205) (lf 14832853205)) (lf 8658034785)) (node (node (lf 954848892909928580) (lf 136350985551916) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 138001260044443) (lf 1099000916571226162) (lf 138001260044443) (lf 138001260044443)) (node (lf 16040911015) (lf 846774590507466788) (lf 16040911015) (lf 16040911015)) (lf 3424567)) (node (node (lf 86441664369572614215221262) (lf 138552827412566) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 12175328519692063694914) (lf 14967046252) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16577880243) (lf 118759201587248) (lf 16577880243) (lf 16577880243)) (lf 3309933)) (node (node (lf 129204361732267) (lf 12819005476) (lf 129204361732267) (lf 129204361732267)) (node (lf 121510599237829) (lf 101162317971468) (lf 121510599237829) (lf 121510599237829)) (node (lf 16980599027) (lf 118759604682808) (lf 16980599027) (lf 16980599027)) (lf 16107724912))) (node (node (node (lf 80999653353768227677749252) (lf 10469769244) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 4094107685) (lf 1099000915765919782) (lf 4094107685) (lf 4094107685)) (node (lf 1827035) (lf 990900779605524550) (lf 1827035) (lf 1827035)) (lf 3244301)) (node (node (lf 1261038684137005078) (lf 1116987273641721900) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 103916399599773) (lf 909834889686761540) (lf 103916399599773) (lf 103916399599773)) (node (lf 7315742795) (lf 1098981670956531748) (lf 7315742795) (lf 7315742795)) (lf 3457353)) (node (node (lf 6509830173) (lf 9150666037728258162766) (lf 6509830173) (lf 6509830173)) (node (lf 12322920488879339945998) (lf 91269397528588) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 136905641205973) (lf 118760409694256) (lf 136905641205973) (lf 136905641205973)) (lf 3219847)) (node (node (lf 33538124898341) (lf 122609103700042) (lf 33538124898341) (lf 33538124898341)) (node (lf 12618104422856248672278) (lf 97866467393572) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 68726792364093) (lf 990895279094595644) (lf 68726792364093) (lf 68726792364093)) (lf 100065222246416))))) (node (node (node (node (node (lf 548869) (lf 119856431841296) (lf 548869) (lf 548869)) (node (lf 33538393350181) (lf 120956211945564) (lf 33538393350181) (lf 33538393350181)) (node (lf 119311441649815) (lf 111060607123492) (lf 119311441649815) (lf 119311441649815)) (node (lf 114852675792886373586534460) (lf 972888583340376132) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 9887652997286160605188) (lf 8043735265026314502172) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 1387172460931514404) (lf 1004410480452206634) (lf 1387172460931514404) (lf 1387172460931514404)) (node (lf 12987084341976450695200) (lf 1098989369685868618) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3440913)) (node (node (lf 1946378259) (lf 100067235512366) (lf 1946378259) (lf 1946378259)) (node (lf 138551150198956) (lf 118760409915460) (lf 138551150198956) (lf 138551150198956)) (node (lf 16846250187) (lf 118760543928356) (lf 16846250187) (lf 16846250187)) (lf 3293515)) (node (node (lf 10805805200) (lf 1135023662652194900) (lf 10805805200) (lf 10805805200)) (node (lf 16040714439) (lf 107762072190988) (lf 16040714439) (lf 16040714439)) (node (lf 1117027414004498644) (lf 118760543928368) (lf 1117027414004498644) (lf 1117027414004498644)) (lf 3359103))) (node (node (node (lf 1335435) (lf 1080956277062172696) (lf 1335435) (lf 1335435)) (node (lf 26941189349415) (lf 122607492284452) (lf 26941189349415) (lf 26941189349415)) (node (lf 50033349713947) (lf 107762072191024) (lf 50033349713947) (lf 50033349713947)) (node (lf 1056863) (lf 1098989367538286666) (lf 1056863) (lf 1056863))) (node (node (lf 10035244966473436872716) (lf 7896026211044618059816) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 1515577) (lf 108864469516336) (lf 1515577) (lf 1515577)) (node (lf 1892515) (lf 91262686642212) (lf 1892515) (lf 1892515)) (lf 3440927)) (node (node (lf 10478020867438799962124) (lf 117659958689846) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 1630403) (lf 108858899685446) (lf 1630403) (lf 1630403)) (node (lf 16175194319) (lf 882796790993518630) (lf 16175194319) (lf 16175194319)) (lf 3539287)) (node (node (lf 127005875314855) (lf 105014500835340) (lf 127005875314855) (lf 127005875314855)) (node (lf 120410953392339) (lf 6979616780) (lf 120410953392339) (lf 120410953392339)) (node (lf 16577781943) (lf 9002839868166017318962) (lf 16577781943) (lf 16577781943)) (lf 13087604776))) (node (node (node (lf 1630343) (lf 14227767320) (lf 1630343) (lf 1630343)) (node (lf 26941189333009) (lf 120952655151140) (lf 26941189333009) (lf 26941189333009)) (node (lf 68725718605909) (lf 97866467868722) (lf 68725718605909) (lf 68725718605909)) (lf 2023663)) (node (node (lf 14161207443) (lf 9297942734051098345516) (lf 14161207443) (lf 14161207443)) (node (lf 94902964506261946789871642) (lf 860290894866645042) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 7852564517) (lf 103358119936036) (lf 7852564517) (lf 7852564517)) (lf 3195179)) (node (node (lf 990895282651873428) (lf 131955220676686) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1035945575865442498) (lf 1099000918181838922) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 13577380161132188991536) (lf 891806189405732906) (lf 13577380161132188991536) (lf 13577380161132188991536)) (lf 3309923)) (node (node (lf 57728186064937) (lf 14497079308) (lf 57728186064937) (lf 57728186064937)) (node (lf 1531287651155091538) (lf 108856349163532) (lf 1531287651155091538) (lf 1531287651155091538)) (node (lf 1153058410315284696) (lf 846777891995222072) (lf 1153058410315284696) (lf 1153058410315284696)) (lf 13087653934))) (node (node (node (lf 5033271307) (lf 774704904257503260) (lf 5033271307) (lf 5033271307)) (node (lf 837769598262853778) (lf 860290894061338662) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 139103053766813) (lf 118759873478716) (lf 139103053766813) (lf 139103053766813)) (lf 141304157634800)) (node (node (lf 5838675991) (lf 8855392013067104190508) (lf 5838675991) (lf 5838675991)) (node (lf 9224227823600260169882) (lf 122610043519032) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7584161895) (lf 891813885987192868) (lf 7584161895) (lf 7584161895)) (lf 3350935)) (node (node (lf 1826977) (lf 16643981408) (lf 1826977) (lf 1826977)) (node (lf 15772278987) (lf 120953527591004) (lf 15772278987) (lf 15772278987)) (node (lf 2007157) (lf 118759604289584) (lf 2007157) (lf 2007157)) (lf 3482023)) (node (node (lf 129205167055019) (lf 12819005488) (lf 129205167055019) (lf 129205167055019)) (node (lf 134704738771093) (lf 107759119400972) (lf 134704738771093) (lf 134704738771093)) (node (lf 16846315707) (lf 972885284268572732) (lf 16846315707) (lf 16846315707)) (lf 1080980466318344227)))) (node (node (node (node (lf 286739) (lf 138548129792016) (lf 286739) (lf 286739)) (node (lf 59927477755949) (lf 14966489192) (lf 59927477755949) (lf 59927477755949)) (node (lf 9076798002144061571222) (lf 9932963876) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 141304224719037) (lf 118760409989188) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 9731956875) (lf 8855419025868775440412) (lf 9731956875) (lf 9731956875)) (node (lf 101717107957927) (lf 1004423674591936554) (lf 101717107957927) (lf 101717107957927)) (node (lf 876645) (lf 115458653913170) (lf 876645) (lf 876645)) (lf 3408153)) (node (node (lf 10537361555) (lf 117659421818926) (lf 10537361555) (lf 10537361555)) (node (lf 516155) (lf 107764958167108) (lf 516155) (lf 516155)) (node (lf 68727060930605) (lf 111057922768932) (lf 68727060930605) (lf 68727060930605)) (lf 3440975)) (node (node (lf 1368227) (lf 1080983764853325914) (lf 1368227) (lf 1368227)) (node (lf 1974479) (lf 120956211920908) (lf 1974479) (lf 1974479)) (node (lf 8121147507) (lf 111057654333488) (lf 8121147507) (lf 8121147507)) (lf 3506559))) (node (node (node (lf 1089541) (lf 11543085080) (lf 1089541) (lf 1089541)) (node (lf 91277957943849737030778894) (lf 107764957872164) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 121510733439131) (lf 14496727088) (lf 121510733439131) (lf 121510733439131)) (node (lf 974959) (lf 120960775422044) (lf 974959) (lf 974959))) (node (node (lf 1225005489071464462) (lf 117659019165736) (lf 1225005489071464462) (lf 1225005489071464462)) (node (lf 31339772715033) (lf 122609640030256) (lf 31339772715033) (lf 31339772715033)) (node (lf 1990851) (lf 909818389160312868) (lf 1990851) (lf 1990851)) (lf 3195173)) (node (node (lf 10478164998020038606860) (lf 138550679928886) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 6778691653) (lf 1004418179181199434) (lf 6778691653) (lf 6778691653)) (node (lf 16040911055) (lf 972878685722312742) (lf 16040911055) (lf 16040911055)) (lf 3277149)) (node (node (lf 8486322021408760414342) (lf 14965669900) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 133604958691475) (lf 91266444738572) (lf 133604958691475) (lf 133604958691475)) (node (lf 13872528070710259515496) (lf 9002857882564526833714) (lf 13872528070710259515496) (lf 13872528070710259515496)) (lf 878301994438541356))) (node (node (node (lf 13355901063) (lf 16107044888) (lf 13355901063) (lf 13355901063)) (node (lf 62125695672361) (lf 6980100132) (lf 62125695672361) (lf 62125695672361)) (node (lf 53332555767837) (lf 891813891221798968) (lf 53332555767837) (lf 53332555767837)) (lf 1958079)) (node (node (lf 7748434236364146507923) (lf 102266124582956) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 103916399648939) (lf 891817741525762098) (lf 103916399648939) (lf 103916399648939)) (node (lf 1892455) (lf 115454224236580) (lf 1892455) (lf 1892455)) (lf 3457327)) (node (node (lf 270351) (lf 14227865684) (lf 270351) (lf 270351)) (node (lf 8486466157489704943750) (lf 122609640210514) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7852679219) (lf 972878685990748202) (lf 7852679219) (lf 7852679219)) (lf 3228009)) (node (node (lf 12349415590) (lf 122610311200780) (lf 12349415590) (lf 12349415590)) (node (lf 134704738771155) (lf 7248150540) (lf 134704738771155) (lf 134704738771155)) (node (lf 1153058410315055288) (lf 882806689282687032) (lf 1153058410315055288) (lf 1153058410315055288)) (lf 13826023502))) (node (node (node (lf 11476885643) (lf 95667980976156) (lf 11476885643) (lf 11476885643)) (node (lf 8929061901273685835922) (lf 909818390569893926) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 16980353181) (lf 1098981673104474172) (lf 16980353181) (lf 16980353181)) (lf 3252619)) (node (node (lf 14429642899) (lf 8855401020266358947884) (lf 14429642899) (lf 14429642899)) (node (lf 8389107771) (lf 882808887433527356) (lf 8389107771) (lf 8389107771)) (node (lf 8121032805) (lf 1098979471933243428) (lf 8121032805) (lf 8121032805)) (lf 3227973)) (node (node (lf 1826971) (lf 138555109113976) (lf 1826971) (lf 1826971)) (node (lf 15772246155) (lf 14966161512) (lf 15772246155) (lf 15772246155)) (node (lf 8389566549) (lf 882808885621522480) (lf 8389566549) (lf 8389566549)) (lf 3252619)) (node (node (lf 8633859947400709554314) (lf 105015709696056) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 134704470204565) (lf 14496366604) (lf 134704470204565) (lf 134704470204565)) (node (lf 2072701) (lf 972888582803505212) (lf 2072701) (lf 2072701)) (lf 9663873040)))) (node (node (node (node (lf 1204357) (lf 783712100156669976) (lf 1204357) (lf 1204357)) (node (lf 59926403915789) (lf 134155385077876) (lf 59926403915789) (lf 59926403915789)) (node (lf 14564376788) (lf 828753600833847334) (lf 14564376788) (lf 14564376788)) (node (lf 1153060609606975676) (lf 972888583474593862) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 11745222795) (lf 9298239962830412316700) (lf 11745222795) (lf 11745222795)) (node (lf 135802102669463) (lf 105015306240048) (lf 135802102669463) (lf 135802102669463)) (node (lf 1892581) (lf 14496727148) (lf 1892581) (lf 1892581)) (lf 3522841)) (node (node (lf 12550627475) (lf 136351119769646) (lf 12550627475) (lf 12550627475)) (node (lf 1564855) (lf 107759388057668) (lf 1564855) (lf 1564855)) (node (lf 13429788191944845590572) (lf 120953259130916) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3162451)) (node (node (lf 88255274378863047984037892) (lf 1135039055815114848) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1728595) (lf 91262015537164) (lf 1728595) (lf 1728595)) (node (lf 7986667575) (lf 14496399408) (lf 7986667575) (lf 7986667575)) (lf 107213926793240))) (node (node (node (lf 1220741) (lf 1135001672419213336) (lf 1220741) (lf 1220741)) (node (lf 855780147877691534) (lf 111063492804644) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 8191345281055680184474) (lf 134150351650864) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2105591) (lf 134154915053676) (lf 2105591) (lf 2105591))) (node (node (lf 1204243) (lf 138549740404776) (lf 1204243) (lf 1204243)) (node (lf 8120639513) (lf 122610311200816) (lf 8120639513) (lf 8120639513)) (node (lf 7315726437) (lf 93461709930532) (lf 7315726437) (lf 7315726437)) (lf 3326245)) (node (node (lf 121508719730843) (lf 116560715481146) (lf 121508719730843) (lf 121508719730843)) (node (lf 15369543813) (lf 990902981514461258) (lf 15369543813) (lf 15369543813)) (node (lf 1974385) (lf 972885282792177702) (lf 1974385) (lf 1974385)) (lf 3440993)) (node (node (lf 31338833174565) (lf 103360468844556) (lf 31338833174565) (lf 31338833174565)) (node (lf 8929188018558074372242) (lf 846770192460890124) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 13872528070710125199416) (lf 9002920932959310135346) (lf 13872528070710125199416) (lf 13872528070710125199416)) (lf 927848737165393964))) (node (node (node (lf 92368641507460) (lf 1135020364117164056) (lf 92368641507460) (lf 92368641507460)) (node (lf 11216124826914795126824) (lf 14966161444) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 12839366271999406669852) (lf 990893083024130104) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 8658067569)) (node (node (lf 954848892909928580) (lf 119858310889516) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 138001394393259) (lf 990889780932476978) (lf 138001394393259) (lf 138001394393259)) (node (lf 7047274535) (lf 7248150564) (lf 7047274535) (lf 7047274535)) (lf 3309873)) (node (node (lf 778267) (lf 14362083414) (lf 778267) (lf 778267)) (node (lf 22012559428) (lf 14967046248) (lf 22012559428) (lf 22012559428)) (node (lf 16443662547) (lf 828760191729549360) (lf 16443662547) (lf 16443662547)) (lf 3195245)) (node (node (lf 90068884532266470469812234) (lf 14966161420) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 134704470319301) (lf 1098976173398310924) (lf 134704470319301) (lf 134704470319301)) (node (lf 8389615675) (lf 909828286778523704) (lf 8389615675) (lf 8389615675)) (lf 1335392))) (node (node (node (lf 15944059559947) (lf 116558702215196) (lf 15944059559947) (lf 15944059559947)) (node (lf 4094058533) (lf 105014501408806) (lf 4094058533) (lf 4094058533)) (node (lf 778331) (lf 107762072485956) (lf 778331) (lf 778331)) (lf 3350935)) (node (node (lf 963870385950048390) (lf 8855419034664868462636) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 8389107757) (lf 1098983325056270396) (lf 8389107757) (lf 8389107757)) (node (lf 8121032745) (lf 990895278289027108) (lf 8121032745) (lf 8121032745)) (lf 3162439)) (node (node (lf 8191210140627507527822) (lf 981897974907617358) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1810629) (lf 134153237332076) (lf 1810629) (lf 1810629)) (node (lf 139104664576213) (lf 1098981670956531760) (lf 139104664576213) (lf 139104664576213)) (lf 3449251)) (node (node (lf 26941055131685) (lf 108861584040006) (lf 26941055131685) (lf 26941055131685)) (node (lf 9002984002601856041108) (lf 134148204101644) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 68727329366109) (lf 118759873118268) (lf 68727329366109) (lf 68727329366109)) (lf 94567664025616)))) (node (node (node (node (lf 1204359) (lf 774711497837576216) (lf 1204359) (lf 1204359)) (node (lf 1417386) (lf 12818186276) (lf 1417386) (lf 1417386)) (node (lf 16644776148) (lf 93468420866090) (lf 16644776148) (lf 16644776148)) (node (lf 1153060609204125884) (lf 118760812642378) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 13892968591) (lf 8855211866882985787432) (lf 13892968591) (lf 13892968591)) (node (lf 9076653869361651925158) (lf 122608163455024) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1876131) (lf 1098999265290518620) (lf 1876131) (lf 1876131)) (lf 3490077)) (node (node (lf 14698373275) (lf 9150666020136072118318) (lf 14698373275) (lf 14698373275)) (node (lf 581699) (lf 909835982755938374) (lf 581699) (lf 581699)) (node (lf 7584210991) (lf 134148204068900) (lf 7584210991) (lf 7584210991)) (lf 3424597)) (node (node (lf 100617059377319) (lf 14966489100) (lf 100617059377319) (lf 100617059377319)) (node (lf 63228026183699) (lf 103358119837708) (lf 63228026183699) (lf 63228026183699)) (node (lf 16712130743) (lf 134148204068912) (lf 16712130743) (lf 16712130743)) (lf 1597464))) (node (node (node (lf 4765048839) (lf 1080963973643681816) (lf 4765048839) (lf 4765048839)) (node (lf 8781505959233624260750) (lf 122609640030244) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1810525) (lf 891810592686915634) (lf 1810525) (lf 1810525)) (lf 2056439)) (node (node (lf 10403094675) (lf 6715398563727063498796) (lf 10403094675) (lf 10403094675)) (node (lf 16644513974) (lf 14966161456) (lf 16644513974) (lf 16644513974)) (node (lf 7852630117) (lf 93465468026916) (lf 7852630117) (lf 7852630117)) (lf 3326247)) (node (node (lf 121508719730837) (lf 138550948364346) (lf 121508719730837) (lf 121508719730837)) (node (lf 6912860231) (lf 111063493083210) (lf 6912860231) (lf 6912860231)) (node (lf 13577380161132323242088) (lf 91266713714726) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3539297)) (node (node (lf 57728185999399) (lf 108858027065356) (lf 57728185999399) (lf 57728185999399)) (node (lf 51132995625029) (lf 97859890708492) (lf 51132995625029) (lf 51132995625029)) (node (lf 141303956283609) (lf 1098976173398786098) (lf 141303956283609) (lf 141303956283609)) (lf 107213927219244))) (node (node (node (lf 11275468934) (lf 6346436651858344083484) (lf 11275468934) (lf 11275468934)) (node (lf 3959873587) (lf 860280998456541222) (lf 3959873587) (lf 3959873587)) (node (lf 139103053766869) (lf 882808890990297148) (lf 139103053766869) (lf 139103053766869)) (lf 8657969249)) (node (node (lf 116558702747780) (lf 138550008840236) (lf 116558702747780) (lf 116558702747780)) (node (lf 7010609527555859234970) (lf 882810542673657912) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 16577781959) (lf 990889780730806308) (lf 16577781959) (lf 16577781959)) (lf 3359035)) (node (node (lf 1319067) (lf 14630518874) (lf 1319067) (lf 1319067)) (node (lf 12175256455500754599946) (lf 134154915053663) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16846315731) (lf 1098976173398310960) (lf 16846315731) (lf 16846315731)) (lf 3342701)) (node (node (lf 102815948431499) (lf 9932890148) (lf 102815948431499) (lf 102815948431499)) (node (lf 134705007239381) (lf 118759872757772) (lf 134705007239381) (lf 134705007239381)) (node (lf 16980599019) (lf 118759604715576) (lf 16980599019) (lf 16980599019)) (lf 16644595832))) (node (node (node (lf 9887580933094851559428) (lf 131951865233436) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 7852236857) (lf 105014769352746) (lf 7852236857) (lf 7852236857)) (node (lf 1827031) (lf 1098987170662613062) (lf 1827031) (lf 1827031)) (lf 3260685)) (node (node (lf 153935386189846) (lf 1135001672419639340) (lf 153935386189846) (lf 153935386189846)) (node (lf 139100906021037) (lf 909834883244310596) (lf 139100906021037) (lf 139100906021037)) (node (lf 7315742763) (lf 118760409694244) (lf 7315742763) (lf 7315742763)) (lf 3539273)) (node (node (lf 2214797329) (lf 9298239990318203011150) (lf 2214797329) (lf 2214797329)) (node (lf 12322920488879339913230) (lf 9932505100) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 139104664461525) (lf 990899676335603760) (lf 139104664461525) (lf 139104664461525)) (lf 3391869)) (node (node (lf 24741897609229) (lf 115458653806674) (lf 24741897609229) (lf 24741897609229)) (node (lf 12618104422856248573974) (lf 101165002326052) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 114852675792889672658419804) (lf 9003002003250161090620) (lf 114852675792889672658419804) (lf 114852675792889672658419804)) (lf 102264245534736))))))
set_option maxRecDepth 524288 in
private def p27048 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x64c0a44e71862e39c277ec0fd1df71cdc348c7770d2108ee0d581af09ba08ea77cc0c301b9015e11b809b0126015a352c6a502b93bde25185828d831ddc36046dd8eee1b7277ac5290a913bce0898140869f0144271834e9de3026c04b802c9ddf0934127880a9ddb32241e18c72876f0cac1db4eeb811e05da774c65d089e3b740be8ee78e7e04ac350c6e90d413b9608685db073210a2771c5e305c13a267448128891711d4245433980720ce2770c5250a4612ca76fc7370eeb1ddc3ba4edd88ea05f422784869db725444ac839912c13b6631b863f0c290ede2b183b69daf198c30b43b7819a0eda76ac3290a1612ca171c31505c51b2e37386ca9da7030c1dc4ed189c23b32767c47f08313b3602281ae9d9711f423f83b289c3138426e86509d93092c48b4ec7841e08645cd4ec58656030c1db4ec38bc60b8a73fc6631cfd3b0619583b69d7f00dc02e4ebd854603c402e4ebb830a0c042378eb685cb0c541724eb9862a178c1724eb78226051275ac50b00e607c2756c6550ad6180a11ec319047901f603284ff00fa3ab40eb4eb384723ac6298852d0965075e0c6806503ad39b61028e6c9d5f0e0c1b84ead8e9a19e2755c63f0c6a173a754c0331d4d01a60c6806903ad3a9e26083309cdb130427f831d031a019401981d71cda0cc2379c7310de53a9630983df0b093a8e25084a30bd938fe2718e3e9d43060c04486898e721d9c34480ae9d3f147c189824b011208aa74ec4750cbe122238dc4bf0e353a6e74686610ca13a6612487fa9d2f131c2618e149a0b340c25f8d049d2b03341dd428b86220a2a749c47f1c8a00b408781768d9b1e243664e918e6a3a3e3c086989d1b177c2ee84b29d17140c29a41ad831e06b271fc18f1c7d3a260aa80ac9d0f042c2154e858a3e09242a24e838bca0eb421c473b8e7a1cea740c5db021a0b2273fc5230ca139d623e83150bd61942735c57b0c3105262b180cd04d5051e0a3815f02911b1624a86c50a2d174603784a7094a12840f98117005900f601e8ddc8b9b174431b85cc9cd3198c30a4de18d721ac26ecc5e10c29353e39087890d191d662fb85168cdf19bc3ac8512807b00f46ef4701838607dc66e403d807a33a2335c49d092e0d2a01ec03d0e0213346ec866a8d8b1d543bd87408cd71c042668e691bc22f640188d4f0d8a19ac3568e7504f636926a7c03d1baa01cc6a784ff0e021334734818900c6075c1628e6a9cfb14e42894e7b89fa144a01ec03d006e315201ecce9007a1c046f0849f093a00b413d8c55018236920cbc4ff040a144a01ec03d19d200c45ec403d808a34bc01e81969cf30d446e54e7785aa05da6e2c6ef0d731dbc3ac419783161c046f084b5093e12646748ddf0372065c0fa8201042a09ec6e28d4e807b33a46ef80471ba213540228d2f0d5a19ac35c803d031606e40ce82890e820c7c38084b5099a39dc24a84fd06e6375273bc01f1bc2127c24d854f04d63692736ce6d0d891c063808e7718a937160f88dc5059e3692380c4cb0e02372a73bc4cb1b96377424f849d092e2b9457383511ba2011c1a58037071200b405f80b500b139d66ee84b5093e127424d849715ca2b9c66e8c55036606e4141803b018234bc136826b1b8a011414c81ad05a200b404b817702720352739c27b1bc139c62d480f505411c063808e711ba91c06380803519d11c0618e84b5092e018c014801d1bbe377467484fd06a239a46e8834b06f60d84380866b0d5a1d5466e84f50a2539c67388dd106a23772738c497005200741c0834a9cdf1c04736c77b0dd539ae24d8027004a132c6f08ce904f609b46d24e69842e2f626eccddf09fa0c8467484cb1bc212d424d80630052009462a8bd9042e39a41bb8ddb0bee394c3aa866b0e020d8c210842307723762734cddf09fa0c842658de1096a0fac1ec8ddb1bb217dc2118e530d8e0d8a733c01d002a0162732c7010ef61ab2731c5a901ea103a730c17d02ba121c35187890e65397e380877b0cf139760738593020216d472dc6950e7a1de272cc3e700c1395e0b18161047a191c15145198a5208f206fc31101ca165414685b50db61e243b840d98bc210e2030c0df002e036202fc0610026017a28ac519091e145272ac0bf01a9394e27e8516817f02fc05e81769ab30c6411d461f890214cc1c6461d8c3a18d430f46bf8326356233bc6770d7d1be639886f89ca31dec38046f78cd61bda3a6c77b0d891c6e2fc85168ce719cc38d466d8cda1d32383c5170d8f1c043bd8754846f0c6411b46758cea1c1a35dc6bb0efa1b1a727c77b0d71393619283389c97030c1e880dc9c931ce4723c7670d11391607780f30059390e07880ed005939062f08115087138fe02881ae8b17014c02a802c8b0b162c24d85849b93372449682a91169372615682b5114936be6d782b7055a20f26d7c92d055621425d9cbbd1766085c6a64bbd841608240fb8bbc996f2e6c66b8205196d369e68a8cd104222e925d5cd2119b208445d54da3842e082c5e84d59818215641354cdd8312065a026ccdb009a337467e82731b5d336e66d827f04e209f46704ce399c609fc13e8cd899bb09d41408cdc99df331c13d8d58809b013466dccef04f20a0c66d4cef99de09dc6d34ce3998a0a0c6b6404d99c6368c13d8dc88093012402681768407080c1078215196d) (q (ReplayFast.packedGroup 6 0x103a7dbc109061e05ec7db8127014a3ed434c4fb78d363ed634880f89f2b14cc7ca4fb38a1207c27d8c179025518162ea86049f5f00dc02c429d81da0a727d6c37d1f571c4439c4eb785fa3ada087c10f01a2050a7d4c25f1d013e9e22681811f413e9606082669f4703d42084fa19e023e7e7538602923b022c044891c9f3b0eec1fc4f9b8b060fe2757c6591d5d3e66778823c9f1b3e341d3863f08713e5e1958329086d3e5604f823c9f2704047c8c159015d3e3e2cb828a9f1b0e9c21b840f06da39127b8c0e51ee13e2e01b80591f13007c06a4f3d9e7a1c3a7c3c6970e293af60578ebd02553e1631b86391ef53e0e34f86e2891311442444f8183b635627bfc30f0dbe19c416480e104ba0a827bec10b08513de60cf8239046e191c7bc4f7b833e08f47bcc17105453dde271805106993b1e04f8ec69eeb1a0c37a4f738a660e527b8c2ab1e6d3dbe03981ee9edb00dc735802c9ea705f47a98edc9ed70fbc7264f69806e3d9e06080da9ecb126425485869ec71cac39a40ad811602b27b0c10f0222162a7a2c1091e893d7e087811100593d161798f448ed713d43b546878d0e02ba7aec1131d713d6e2458f539df6040a74fc51f01121ccc39c86cd1c8e1d9474f8f5301593d66341875e9eaf16843284f558a420df22aec55d0ca13d4e10285429ea319b4357478582261e127a7c03301093d3602380589e971cdc37d83549e9319647804ea184963a823c2c1d90f0a3d1e32082e49e8b175c1654f43899639327a0c19f054605c428c4f3f8e8a3cf639183fe9e33178408a8f189e77038407d4f399e12150a79bc1831e6b3bf42454f3381a6050a798c237047a14b40f846878d221a1a797c08d06fd3cb62f5843c9e570cf42cb80eb07fd3c3e28e8f0e9e53024c3c2c1d91ab11a8635087849e4f04342ed82ca97732ee410b8d54885704342154f2583e6087a791c1d1043d3c8602281ac9e3f02bc723873909153c2e78580fa9e3b045421d4f1b8a3a0df278cc36508753c5e6f085169e233c441be4f1586d201d2312c3650a8f047c2f5843a8a83151c31285409e27024c6ac4f1186b20de2768c0931da13c3e045837c9e1b147419e837e9e173a3c3474f098ed2122a783c33d06a93c1608585d51e070e642144ee59e021da639d87689da314a46ac4ec78a6635623b5c0af0ed6151275ece470d393ace33986f09d5f3c043028ea78ec21cd2344c6891dfd3a6636586a89d0f039c07e4e7f87c20182735c041008605da3b5c68b0ed51c4e2ea87129cc3022c0574e579992131466c478f8cb21144780478d8786309a3c5cbcd1b3a08146a547898a5208e2372c6e50e7d1e1e066856304d91e061948eae8eff11d4730423b831e08ea3bec3171d791dee18c8eb28eef063c768407d840a01f2243c65d090d1d6625f875881bf0ac406f476f88ee3b923b6c5df1cfd1d9e10a8ec68e7b094c74c4731863a3a9a389c4771d0d1c060b28e568dd319847354361897a1c02115c313045507560c681d4851b0c44146419d831606720cdc18b033508b6189822c84530c4c114434386420d82117c313045d0cc618e8330863f0c7c1a143a186460e821d2c323074910ae23b842a86fb11ec1be46a38dd21a8a372c6e90dc91a5e37486968d171ba4345469f8e7a1a7a373c73d0e251a5639e86948d6f1b9c35b46838dce1a0a340c7310d011d963b387648e231d9c38846fd8ece1bf2367c7670d9d1b0e3b386c28e3f1ddc38f47238eee1c8a37dc7770df51d863c0877e8e571e04395471d8f021c72370c7810dc11b663c086d88e871e243a146718f1219c2394c7890e511c863c487208e171e2438546df8f121b7a36dc7890db51d263b0876c8e5f1d84397472d8ede1cb2381c76f0e051b563b786d48cfb1dbc33e46d38efa1b4a355c77b0d5519a63bd86688e2f1dec38b46338f1a18ca3a3c78f0c651d163c586328e871e1c31944958e8a12523a0c74309291aae3a084948d531d2424a46a78e8e12520aec6a902b91a8e355815c8d331a9c0ae46718d460572008c671002119a63348010891305f423a84890e6a1e0434c810902550b3618782cc858f0c3c16342c9861e0b22165c30f059510a623b842887fb11e41fe43ff88f20ffa1bfc47b06fd0d7e190835e86c70c841b1435d86420d721d1c32307453c0623a8486890711d4241448588ea1212771c3151dc50ce6192833881b311f406c4ecd831e3b3276ac1911da93b0e18a8ec29da70cac7694eff83063a72034c50100d13a562b18e948cd7011c3354e81861e3a02741c47d1d05146618c85189c83119c7204239863208e211fc319047d0e36240838c83d706440f541ef832207ba0f6c19103d910d623e843486e30ca41b8429f862e0a7a151c31705450a9618b82a487670cac1d942e7862a0b9a170c31505c10b7e18a82de835f063c0d741b1831e06c20f8c19103e1099e0c9826684d7064c13543bb86560eea1dac32b076906ae0c781aa869b0c9c1a6441388fe104a208c47f0821103e23f840e853b0c5c14e42a1862e0a82137c19304dd09a60c9826884db064c13641f3832207ca1a5c32706950d1e193834686930c9c1a443b986560ee2205c47f0815103623f840c887b11f421e443988fa10e221bc47d086d10ee23e843a869f0c9c1a74ecb86563b2a75ac1911d69398e23f8e628293) (ReplayFast.packedGroup 6 0x16ac20e488b808e0d22303c6590c0d221e4458443110d418e27e8a6d898229b2830c18f039d121e23a844d0ad2121c76f85b0a0bb0f5c19c50558cca173a827c0b50729410601f819aa07f124c1d14f519ea2337281ec067010140e620f902d0cca1942816c41f0b3a105a80bc2cf04d90d0e03384fd06853f2e27f820503ad3a6614781ae96ef16a47ec470780ce13f4383834296870c5c0d982bc966f06d466e4adf8b863a9256dc0bb0aa20e8a568c4ff0a2d2b3e3a4875a956b1bd41984a7f9c9e066a536c331144b371428949ef87860cc24d8c9b119b927ae012826693bb0c5418b8fa4936329b435a49a7842e33723acc4ff0eb119be4d3903d0cdd26a6033842306c519be4d48a25134e40b4567866f06a22b22337c9b113522a5c4f589dd144a12f44f7837319ba2b6c56886b10a7213f433749b19352277401889b094b3378428949a9935227ae56f89a69353289452c89ef13d6277425e8cdd0d5a1ad43588e510d021ae453f905d0a72408c27e85150b5617bc4d489a7062e0c641b9837716622cdc02285f703622d0c24b84a307c6160253fca5913de26a44f589dd144a12f44d5837306ee2aac53f8ab495db02142258e5294ff394c27e8fca94b3274c4d389ef135227ac4ee8a25097a2aec0e18cdd0d6a1a041b98b3f00ce02040519059142127be53f89ee935327744d38a5903ea402453f89a903ee26aa53fc9a703ea40244ee820903fe29fa52cc9eb13ba289425e89a714b2337456fc1b3200929664ee8a25134e40b452c8351208209cc5704a598d621ae452c8aa0954f0d4455349ef934e07d480489dd135208044f749eb93ba00d4139827b13ba269c31e83170c960c64022904103622b7c4f58aed092e128c80b83ef0b9e161a52cc9dd144a12f458a8e7d09fe13f45bb4a25934e410457489dd04e641524eeca4d14a6277427f84fd1d3127764d38317063201140d884a3207e26844ee904f144a00cc517849714a6287c81c84b7000e001482e87550d56153c19c83ef14b1417e1218914a0bb12dc4d385390a2607d40fd8211201226a281fc64f0c7a29344d08a53207e286c102821f0a92287c82dc53911b5415e82b875ca07f293481f8a4d134e40240fa9033146e13f403384b70a261d7434080810146277482cc0451f5d415e340903a8d931b243408a5e9523092c41c49ef9576269c0fa900903ee2a424f5c9eb13dd3a6650d9033146d27ae139903d13d52dde541903315f901a62808e9900d12d965bb83c516c9415681e8ad8a0130c5418b831903da40240f550538e221c92828c66d09f1413e18a8317018209ba826c0e71faa412e72d80fca093092c48650478952160a822c55701860f6c76050438026007c06d5041839a401281fc539143d40f618a8317063209a413384a3003e06c281dc065010140e618b8319099e40de02281b0a06b12840d85033862a0c64818c50b00e607ca817c64502da0f341ee8438a05b0c5c18c902989c601440d85009894200740d84fcb80ce3f2c04250078b56107a533c06714cd29e62008a77808e0d3253ac067010929b6379833094cf1ad434080848a231ae42884a19a01602024d3c9a71431299625b8e7c94c715641344a5f80ca02124f1c02501b5269e80481b3200e298c13b827b13c6299c53c8a7714ca29d425e8a6d134e00c466e8a5f201719f43584a6d862a402c0304a5f862a0c6409189a7010a018c032806714be29b428581f294cb401c5318273205229927b5c03b1ed540ae2e182bea0530c5c15f5027806e406a811c6af0cda1ac435c84bd041614e481150258b560afa811c513092213e2810c4011d89407e01b901d87b6406e06180daa033132c1f18338a02f00dc1f38f429ed7132c7b54a7794ee085c4d350158bde048c184501380763932808c4cb06713b4e2ab8ed2a01f0c5c15e500d8c7a0c5c32582bd0b91402650c900714c60c5c1399008a01715ec1845009857a2992803c315062e3e944f15005862e0c640d5c04503551d0e18785d70e850ec6251834b0761400e0c8818f04710ec61d88412a00319942a4455d8ac215727c0c02d1de23e027ffc5770afe3ac27fecd59047a07740d184b29ff7164c2d74f55811a3d527fcc67309293fde31b86470a913eb60c1808b1f5a122a7fac18502893fce08f85eb08713e8632c8fa09eb706047ad4091811e02440164ff18bae0b227f7c5a705493fb632c84431e0102b60c180ac9fd7060c2454fe981ce164c1fe4ea79d4e181a7f3c7370e721dd43b285b50c5e14fa7f2c3cf08253f8e2258449130d3f8615880ca9fbf3f7c10b821119a93f7e5e6820b174d3f767ee8bc104162e727eec217042233125eecbdd041233b27edcd1d1b3a08245fa48f9824a2e32432c86511f211144364865888611444324da79b4e3f6c10b820b17953f6e6cb820917e13f6607a84129d5f17547574fd7830204027eac5930b61032e0728fce818f032c06381769fa700e402e4fd1802a007402e4fcf8cba3f360c08f349f97112c1b14fc9862a044c0bb4fc7822a0dac21d4fc588d63ccc087802c9e2b044404c8f149a87331c5e181ff1a853e3e0758f8e9f8704e405f4f5d9f4a01322edc3011eb910ae2ed842a9e33118c78c4fc188de186a7dfc30304453ef60898ec29f77042c224812a9e3f060c78f468782f61a1c0814fb9874e))) (q (q (ReplayFast.packedGroup 6 0x23da0ebc00b017214041a78a3b141e12dc144845706ee13f403383210ace193431d8549141e12dc23f81d7160a134c552854d0a7239f43aa8e510d560d8c3f383990fd1115e27e806708fa1bd4377868308ad0d3e28080b90016084410c8a9f027e0d3a280c00b01720f84280816704222aca280c4fd1669059e00580b907d60ef450784b70512059c5978aad16020c8c29c8a251d51059e32485670c76002c05c83e10b8e0fac1de8a0f051210fc58480670ace12dc0b390630dd61bd437785391ca21a0c35c8aaf06860d8c81e80850e36109c045817b1d79134619086ad0d6a1bcc1988b05163a134c2a686aa88e711f435a86b10d02115e35c80850a2e048c2f78470876b422459a439f897a33721b0c13f08fa0fb4846434f80c202e2144c3d520d1075e31d847f0c92059c20b85c682cf0cc41de8ecf01d32c245b089ef169102e600580b906ee27d41a88a0e816f19a41cf86aa801f14dc1ca400b941e075c0058a0913fa003c05b80b9a12e27e205bc35113e9003e50b8a0f140a12e405b8a010a9a0f0405c89f909aa003a05cc47f09020d1c267800f801e13f450a40b788fe11f41e683b48017075c1b0800b016e02e40089095141e18ec32485c708e611f44cd8b611692108c3f6816709a102e61b081d7001602dc84a8a0f017203a45b084b9169215341de8a0f09d2003c0b3c4fd16b903a65b086430c7611f45a483c1084618547658b5c817316ac1f28ece816f2cd4008c3e52111002e1b081d7141e28b484e8011063a12ec019800b016e2cbc5a383bf0a9a0cc437580b90d56062451d40b988fe120426b84d514e20d3c59040b7941e12ec05b8033077e26a47378330816f283c84e80b680170d840eb8a2d0022283c84e800b016f425c1a88b228017075c0058361145a0044507909706a22c82005c36103ae28b40088033141e12ec1df83310dd61c5c7278493092218ec23f816702de1924280842308b60e8c00580b701722a5456e8a5d006e10742e486ed01aa29f40a281b9033a0b3c14482668173124c0eb8361145a00441df8033141e12ec19886eb0e2e108c1d180b71ca2019c1af86f10e5e1d2437a86830172019c23f803720ca15c42fa80d50246021403f84570412022c78f40b98926075c1b08a2d00220efc0198a0f09760cc4375871708460e8c05c83a101d202dc728806706be1bc439787490dea1a0c239803720ce15c42fa80d5024601fc22b808b0306122c39989990ce100460088b00801f108c19089a90e0a19d433986a7001e0e8a269c47f0902135c26a8a6b069e2bea268c3c10846153425c832113521c1433a87490ce61a9c2b883a10746134426984d50be217d40748f3e80232c7484e8b050782153450784b900ce18ec3248a8b0b92425c57d84d50dda29ac0c5803f14e62b3456a801094e71bb4535818b006e019c0b3816f01820354091814514e6099c55b8ad5806228ca539c32114e52ade14482bb00be028c519807f037219e4727819c94e70b141678a87146607fc03440118642116c05d8010945b075c5b08037148a09ec56a907f01820fc406d46ed806e1b2e0e6906c86c30d845a6909d16a90d860eb8a2d141e2dac53986cb161a12e41de83310dda19b437a868316ae16ac59d8b0d00ce12041b08537072a028c0408ab7041229221b0c36109f20d440d98b25008e3afa5abc1d7145a1b2c1cb83f1151711fc20e4a7380662c34365c3e516a90d8623f848109ae1354539834f1649075e0eb83610d960de2516d08916a927a632f8f388ed31da42a146cb8996404a1b0d0891409075e0eb8a0913fa0d8450a445b88462b6a1b0c067077a283c25b84fd06c228041eb89f500660cc437586f50dde394434186b906c6116c516436189fa283c4d48e510eaa0d8422dc21713c10d8627e84b71cfa27a20ebc3e716aa283c1de83ef07b60f9c22d8a8b166a14041b08b05084626a438487050d9619cc56d8acd15da0b140eb81ff14650d8628084bb00660cc437586f51ca21adc4d48a3f06c22aba576c55914a303041364a2d80ce2bb222dc3db07de0ef45078a511466292451f8a3b097600cc198842300ce1bac37a86f10e2e1a0c3978adb144e1564060826d059e28b4092808505ee116a528c3e707de0ef450784bd0062294458483310dea1adc66e81c3156529461048ab2941f41cc5289079141d2c4e2ac901695eb081452f8f750e611d162d787750e8929465288b1316ae42241f28a0e802319cc0084a5196ea29441de908694a32bd401a8a50969f3b7c2da4af5a0ee283c5ba8b4f0a9a131419886f10e9215c48408b6316de17e457a813f1cfe2d5a5a7cb4f16ae427450746998e461a6284ec3d120d1426e07381810cb2426677e8f00a10f0f0c8438a0e9d9717dc4c243b5876a3b2c00b849b1c99425e23f8481111542561ec9068a1270f3419c4759840a1d62848c47d0902423e039850b06e142363098470a1171564136508988fe105a843d069169d4216221884aa1070b3c18350818bee2dba83bc47f0b5641da83fc47f08fa3a5283ec47f08fa12041a38349094200741b849b1806a26c283dc03b07ca036a83cc3e716ad41de20e8b56a0eb172420e507388fe105c5ab50718ed21512837c14d091541b6022805c8ea31d243a8506b851e0af2834c47f08fa030c1da4e9586563a52833c47f20cb) (ReplayFast.packedGroup 6 0xf345bb4b3b99da14e46754b3591a20cf446a453f8cb614fa58cc2d500de3cc202bc05d00ae00747358b0585aa07c254ec65d0be5293e15688c894970cf41ff48eb9136092446048e989ee227a3a2c8eb0ad623a219bc8c104961fda043c337160a021c1078cf8810f0cdc582808711b517ce5a7848a810f33e431c80870c8233ac2f988df0c2e15e459745f399d614ec24c84970bde17cc2fe85f91a2e347c1bb83751a022e9c68680331632073c54e88dd0e8a0894125853507221fda3a2ca4f1496146c460819f119216543a24a9d893215f455f8a9d1ed2303a58ccb19113640f40dd82490cf232cc3a68a9f034a32fa597c8dd16530adc4174087810e2cbc67c820f1652190431c861b11bd2cbe67c85fd1a2e2ca668985c3164b0f7c20f4b238b86107a043c6410c72185c5918cf8810716542da4001810e00040414b23841e237c2fc8d1e964309344594b1d8fee2c66129889a961b3b7c245476380c6020229fc5950a7e16d43ba87629613024c11b4b05866e3472580c7390eca14fa57dc233039d2b764b582b7109d2b6e122891688af342c22b84cb15ab0d44681445799da18e43238d210b92115a566c4f111b92b161198534957f233c17788de920b15bc2b68904956703141354aaf81ce3f32335c04706950cde55483368bf714cc4f04337a0b60cdc1bb8ab2866f2abc5d486410c72186c68c81250cd6132c19b83331a4217ec43688eb028e0f0480d8d108cd7340c1bc83830cd60d446854ab7872214d21c3c38713c12ace6818351154a342a557c6410c7233ec29c8aaf19e2132c1bb861719fa33dc481c5f712052abe5598387155d2ace3358aaf86a233ca556c391044a14d2554caa9041e08345d44aa9973e084467d4aa5870e19aa54fc499092e08cc0d6801d03dd2a7632082e105c608cc54cc06f03dd2a5611981ec80d30c840344a8fa0063e02545ceb11ff92a1e1288e9e8f03140c3c04289897e0a220c6c4c10319121e32a848694fb070c8114a7388863aba538cfdf1fb529ae32c8fa689130bbc2444777a00a1dda0b7c0c902dd269e01889a694c300cc1984a5d8982394a52bc4451fc51e1617e8784949311ac7994a2588923c120d2c205144903c607881a491df16a44774a458996417251fc3d1204128ee2328fc68f1f05f43c7431d863a3aa2519c3db1da511f623e8e40945b0c1c513c30d02260b9a512c06509fe0752511cf3103d5037605f80dc943b00dc06d4a178b523e8a504c46114110a2e2ca828a942b3c047d5837e94130e9c502c1150871280601c805893fb191c32085651dc127e6027834893eb05a40b081428763007c07783b093df140c1b849e588d611941dc49e189b60d2a4e5c04b02ed06960d282a29353244c48589190cb23eb24cfc3c51935266e26b819a933330fc13d8c7e932b311413d8ca2930319bc0dc81b715d105be0b7816d11ef15741364095890202540bb48ef9fb203d41e78410912f1cb438c4889889e324a142c25f0509221e29584b28fdb143c32b85428fd3022c28e837e801f0d0c27e837b001e144a3f3c6390c8218523aec6610b8d1d4608482ed0cba05f422286f99dce3c02377c17d025504b60be812c8d9719747ea46ab88da050a280c5010d4f001c4e5467d8aae0eea33ac04500b119262ac85828beb221c44445018a0202e22f8c2cf054114061f3908889a7108c81f89a889a31be435a4473818203721dac64d0c7615221cec0390d950d862bd830c82cf0ef420b40e9839a3b3205cc007133d02163a884f8802304fc030400b8172225a003c00700162782003c0e90016001c5228a0f212228741b08a49010a0044519408589fe081403284b7063a00cc0b38a5d148a427451f83bf1d5239b437586f50dde0b1438b86830d722bb40428517144e112c56d43618a022912144c5f70ae10636019831d09fe08140c687410d561b1433e86eb14be114c7544167863a0f143ac8dc51d5103a65078007142a41f4594835116ba004458c400b800e002c50780e920fa2aa2074c37306a22a9205cc995088a265a005ca0f03ae1ac435c8209097a001c84880b913ca002c50a40b9a122087c326863b0a92283c0eb86b10d72082425e8375017203a41b040b9a122087c0eb86b10d721ad43798209006212f41de9091066202e41f28b5d01d311f429c8e7d0a2a23ec47b84ff08862a3a05ccb19150e002e27f8e7c800f283c00580b9000e12f4018816703ae03a41448361a1122d72144ca0f031212f4018820903ae03a423983b481d31ad4379828907d60fb41f080e882cf002c05c80070062283c25e8189155a2afc27e821708e60e7454f813f06c22b140b3806088e713f4033828908e60ef41f583ed09a10e7601884bd134e06cc0e281b904ee2a74530906b15310e6e06080d483af00c425e820903863372003c00b0172075c507864d0c761524019828914ae001c1bb8b04800f0ddc25b8033000e0004002847f16022a9426984fd0a72084473e87551ca21aac1b1854d073a0e6c58e83ed130114061f0908888af16b446e434f86623dd404241d794ae02e40058a0f0c9a18ec2a481d7069e0ef41f583ed168e2b1458e85390422418a1a7c2891476115c1a7853921122aca22bc4fd096e120455782111cfa1d74340903d01460e521a7c47f08fa288c52e821106c2088c47388ef0732)) (q (ReplayFast.packedGroup 6 0x180630086290b612e7665c8b9d03ee2ed265cc20903f232e229fc4f10a7d3ce60728aac9e673cf41bf43fd87320ff26a7c35119452d760e7819f12551c9e0c280948e4b039c7328d4f02010cde5ae833687ff039419e859707fe1c9439387110d2e3c340a7810098f731cc63d83511929037e55b80de9ddf1aec4644e6581ce374e19e859307fd342632f848a97c7197c2414995932a303a4ccc99918092f565ae833711b523ae59088eb11b52ade1228dcf1dde244a44fc84f01bf091441c4087963205da02bc497156e14cc24f8057113e399406f820704160824043866b17c62f546848bf0810f127c02b80df113e021c6e981ce810f18e424f8e6500ae037c104820b040e227c24b864700a6073c0d88be3177a2fc404380f5083a105c2be85c89e2302fc07b4f0585b205da580c4f116013bbe0c0851b1601378e12289129baf165415885b49ba708cc5de4dcf848a13c448b4b018cbe2c0424540df81be236a552c0c902ed037e24f889f01be0a9c55282bb1aa320bc46480e517b72364556c65f1f992a9606f882f11ba236432d82a71eb5037e24f889f01be191c31c85c90996015c0e78e65014606cc24c84971aa22a946e78aad17b5373e29c8dd306a2373a6a8c0df093e227c32386390b9215e42be856700ae173c7328641082e127c24e882f11b2234c46f865f0302122c13e82ab089a1cdc53588c90e3e175c2ea8e71078e233c46b8261072e047c2c5836d0879037e24f889f165e2a940e781990c8e037a5edc499096a378c5ed89a700621ab435a874d0d02069481e8d511bae08cc7b740df905e237446c865b09e2037c7e7803d1192038420f841d082623bc1e684cc9da7107c1d3841c956f126424b8ab71cc93b3e08f8117077139961ca853316ba399446d4ecb81ea0a8a75ec4d509f100461f080109d5f10fc2424e659cca2d3233ac0390ce929fe53f86ac9d53287470dc01f00b12fd670883511c352f565fa8bd517d13a7e32086391cfb0c0430d45118a221ac2732cf7316b9394e0c1848b1c9202a2720c4d9208137160cf82be97db1cec3738483091610fc0a78f1096c303245b04bb18afa171a44fc057113e06d45d88057113e236c0e088d90cbe2a7e7ad882e913f227c02b8a9f0416226a44fcb2111d6227a54fc5fb00ae226c45987f5177a2a7c104853311562c64049864f0c9a2a9405a88b117da05dc32f833d01c222bc07a8823114a34661558fcc829700c40a5903a9a2f00c4000814ba0163372098ce6506c504be097814b02612ec61058bbd04122a7c5d8414d8cba3d6a081c5b70ef21a5407fc103029a03fa5eac35117d92c760a9812a95f709ec5ea47f5840e082c35ec20917c517ee3fa8b1d11b517c632c848888af0d2c04d823684ab30fc02885fa810f126424b8647008a08cc54a85f10361015e02b80870d7a095457d805316c6126424b86390c8e073c1198a9503620b3c738834d08ae132c83a8da695f7015c35e825516c62bec5ae4cf3883e10741e5841299db0ab43fe4cb384a2203242ec1170b15095635e8057010e191c3fa8b2101262d8c42e8a9f19e606ec05a825500ba005479882cf053e342a49ac1c7037632ca42ecfdd19d920fe42e82b7055a20fa42ec935055621725aecb5d04a209143fd4adb95ba091456d8d11856e20e2685c8a50556208a15cc8b30572213a5b7c8b5049e25aa5b5c24f0a1e22da5b1cb6316d51af602b80870d7a2dbc24c8497154a115c6d38ab71a1302cc05a8055039a193c3268b19161205dc265849d06ee0ccc3f384171c8a07941834cf1866613325b7c6bd010e015c55281cd0932115c01c8e6700b233c40f78b6f16b933c6327864d0a662c648278e6a8d7b021c02b805f1b4e1af45528647083e107467884cd1fa60f3467ec0430825115e67e8a7106a2115c1088ba08d7b369c05980b50932125c2e186bd156d33f65d182111a151af62668039073a1af2679ccb504222e5a3fac7f51dde09443f94cf191de0b02660c4630c292c865908245049e228a65fc11f05cd2c8659088b2987f01440d64b999a2a07ec65e4b759a2614e468a4b6f94e214e45b5ccc103f22ea25b1c21103f62e6258cc16b163208da5b0c2d104d92d5e5ab848496bb417c4054b21848224523facb211dde1fd24cfcc77133e328a5abc7370e6a1a4474780fd02a60394095887096ab13dc6754b4f8caa15ac2d84b499a2606f46584b3b8b86133256ac04500860a92527c65d00fb0604245405791b6021c02b807c9337293c46e44579a3a2b54685407d93362cec22b81cf169e2cbc29c8ba70146073c31c86470b9215e42658307061a34041628123169200cc03e8233197d115e55284571a392d3e19b882f033e2cd615588c893372cec44d82b3105d1aee0728fcc83371aec0cd46bd80ba0956327864d003a39ac5a78b0880af021c5a680a30932125c02b81b3039a1af46598aa51a1200fc26c8ab7044a09540cd46bd810e2d3402b8499092e14e455b8aa51a16073465a803f0366028c112899b04ab1af436a825480af23ac29980570a722a9405a8d09166a2d541ce8b09073a193c3268647057a3f4c07a8b771cd60a9416a878680af1264327864d1a3a2a9405a8d0b06a2340c01c839d00ad2d562668d130b860b0a5a7c2d51e612d367b983369693126424b853507220cda5a3c41d083e) (ReplayFast.packedGroup 6 0x23478688d5082a3e8a753c8df20162362255c4ab0a6910f616688d90302197c24587370d223a9c7ec82ab1182232421e80fa9f83190431c8fc0887b0a9c166853711d6191c07888d9030210f432f848b0e661b345a6851b02b2038407382a1054623540cc822f03a2176c3c38b77072227827eccea7059a23640c0853711d610f432f848b0e6e1a445948b4d0c9e190432686390c8e03f407080e501ce232446a82bb01e20a8415184e11d760e443c3834b16ed3a9e46988d90302197c24587370e3e1a4439988df089a15bc1e387b10f660e5c75382a70556232407d88df030211d4323815902a6427c4678abf1fb13a9e16688d311b2237c22681810a6e23ac32f848b0e6e1c7c2b783c7072e2ca432390992136039446a88c916ee0aec0788386887b236421e82cd0cbe14dc4758b290c72191c753857b1a32232415d85c89d4f218c0c0865f11be114417c86079e021cdc39a86911d1e42a221ec86311b2060432f88d3089e3b7439b87350d223a3c30380611d4e0b340c0844f0cbe3b7439a8e8f21420a9c85388cf055623243d987b111821ccc38587370e3e2ca402b864104e209fc1e38397213e10f4468852f0a5612cc2b98263189110f6189865f011a3d543bf8359020a042c21e509f859a14dc475864701e2015c32786410c9a18e407080e705420a8c46a826309c22ddc84f84b2a153060475350a782120bb4095460791b2218c46988df0cbe3b7439a8761089e0be42b7830d00c2181c852c53918d5428632f8f52a133060422690989df73bec780509d8c8218e4236908d8aee1852594cb2911b1422623581469653060446e909d211a2ca4844846d030242843f3508991ba237c2b59088a13b2374846909d11b1428e0c78193053d4276431817916524274850c5672113196c8444edf9dbe16ca84ec65b10c605e4594909111be1864174909c8c33190431c84690c31424617c9090a13f14ac4f0509d963a425621f87e6963b05e478087370e6a1a447478b1d01f94246228856b1d5b3ab4780508d91b2237446981810cbe122c39b8775165215b4843508989161cdc3ba908789e216ca5a6c5371699221e2978886a103107c73142cd859a14a446d472582fe1c923dec6470f7941fe227848520fb3bec07d506981ea41a45bb50798f7a1efc259506b85f2218a502cc970a7232521d6c3ad140941a62b182a4859b2364166882e8f7b105483542cd80ae41d43de9069059a197c68cc0e51a310b360c08d09169214cc32387b31d621ccc38586df0e6e1c8c46888c9033e0aec83b8b0905460a7c46a81d101c209741318f0d1496233c0aa862905991ef6417805711ba14cc468853120d214b432381811f8e1cdc3918e6511aa1ef43dbc19f01ea19ac15287b716ed41de0cf82bb1d9541d62998529072910f621e88d6a0e71ec43d984b2a0d70ea4079c40f081603cc1a547bf86560c9c20547bd9fc223223dbc1930656158c2594797833e1c023cac7950f2e12ca3dac7b50f6e12ca373c7bd0f7e12ca2dac5930cbe17cc2da814f0ef21b9c78650698a52236c417889b11b20acc833c65f1eb53bf60c08efd1db941966ee81c319d1417e1d4841e91d313c44744d3d8ac60fda5a4c191031e2c222dbc5b71691188e72284108b6f070c0da8d3c8b6716dc31185b2a0bb184c2c2505b88d21f9a825c8090486244a820c56b0cba120c756c7370e6a1dd43b085b10c523ab2096c12d090940fe1808616a07701ac0f75017887a05a42094b99a02e2e62811c18101ca3dca810ce8f0ddd3cce046859781d6165a350c6030d4204aa300c56b0c01165e19e85971e652d5e20e8b57083d405e0fb820b1aa92ef60728b629763039c5b1c6591f9909361e6841280af09341c9805696af0e9c5bb4a73977a2d8a243c181090e15a43148a6a9353114422684430fe2200c5048806849b26a402b824d0fee14a440487ef0a4e060432086390c8e20043fd808d14e6203c0a68b57101929ce0c086410a360bdc32c848b0e6e1ccc38f870b06fe0cec19e880514e620345d88803089a15bc80583c705560e5c5bb87fc976318e432384151761402e32c8f5a94e70cec0c0865909161cdc3ba85ab056e032c2b587fd0b62285c3148f3f083e3e843f88a090886201a4d4c057049a14a480590170486245c2948243122620e40bf86410c72191c4d48b57123126a629482431226149c485808b02fe190428d85ef05ee196479f89a91fd621bc1ac87391c8e02a41088a7312220454232843aa02f402c46c8183105e093432086390c8e405c46f88dd16af15e42e486150c2e0a9c15d843f08de0ba45ab501780ae060c2938529093618e428d86470cb2230404488d111ba3fac7d68f3f0e6e1ccc1ac88630d221c2c1bf833b067a235407f82a70556172446484cb16ee39c41bc80cd13c9402e02b85291ffa090c41c814d12253ff6417814d11b13f8e82585b09fb70b3c0f64fd98bae3dfa0a6c2b702993f1e32e848a9dcf3b9c2424fa78e6e1c7c1e34f81804a007c0504f739dfa1212126c0570a5209061268f730fee09043fd4f738fe609367b9824d048e23027b9c89b0486228a7b7c7371d5e18527b4c0f505493cfe17c878f08a23cf639b87350d223a3c753c0fb02a61bba748c65d0ad611443c782f91d4d229e07388a69973067c0e7412d9d2204b25dac65f155d)))) (q (q (ReplayFast.packedGroup 6 0x2cc05a865b0c9e193410f822306120b540bb810381c23f3c081896896ab259c476896b10a2259c06f851b0c8e197c83382a71b5e245c24587370e661a4436680fb02b2038415181991e4608ba5a6c41f00792c7629a84dd039d2b6e2ac826a956f19744b24a4b84f6311a504cddf0a723772491c3ab081d23b60be81811031232e6d7803c918714140f947c38302213a3e0c4db068d1c8624b87208f73206417c88528f6f220c22289628c471efc31147b58fbe0adc3cf40fd81fa21423d6c21f04460bf40f947ab909a05e443e47a7883e107432387ab0f4e104c1e684cd1dc11dce0c8821e8e43126429a44ab8afe1f9a1d7c6410c8e12bc2b283af0059129625284aa81e7193c320864d0c7203ca373c78106f108d62c9833d06fe1c3c38587230e6641bc52540878c9e19341198235010d1a7e327864d066e40ec73b461981920b44133448780960d2a0e9c50503dd04a612f8f8e824f01bc0bb40f389c206c206fc24101be03cc373889e81fb214c594881881bf1b9c07988eb090e1b9c3b980df0d3e03f44b587db0fba049c7fe8241060224ec0e982e912ca060432e86410a360e444a3909b1f8e25643998a090dbe3c9c4b041278dce037c24380fd0fba1f6c34f8ffd090e03f412080f306020cdc20f8b9881fb121c373824101be03cc094896b15b621fc4b2817905ea19740938b1d125610fc22289610f862564073904d01fa159c34686190e420c147f483971fe504a6373824101be03cc4b58adb10fe25440948964890f1b9c120877301be1a7c07986410a3625b44b58adb0caa0bdc3d6848712ca06042f98443072225844a38a0921362562243c96d05ee25ac4a8848712c91eb64b6896b10fe2ca44b247a79fca10723cdc2b716511dce37380df01e62452373c3930d3f03cc120869f0db31fbc12188388d3f03cc1208597029a412a2cbc91704862032143c1790caa15ac8054127830219742cb87371e0210fc2ca81270ace1f9a093c1790b623f8c3bc877302a61a7c36c812704120a1a2f9c56b0cba3ab2127c11f049d16d6222810b0efd083632e90908253197409440df848203cc29b8adb01e6090412285b510de037c10682411d760cdc6e78ab7042207ec5dd45b581e6090412285b5120e091448b80cb122516d6120824501e6245c48982450cb604a448681810a6e0bd458e843f088a24443e1890f01ce3cd219bc50503d9037e0798241048a246428780de841b14dc19b41298302113c3738edd1dfa083439a81531d1e04a229fc01d01363cc2079c53f01e614a44b2453f848203cc4b384f114e10b3602180f68573082c1048b92820713c42b58102850b1b64142424f88ba3a0a079c0f310a203cc294884f01e6015c120824f10461e7c3cd8eb1057220f415f8daf0b2a13c432e851b0a7e17cc6ee850f02fa107c429909d10310ae62788533108a14b4298864719721edc15385b5109103ce29480f312d603cc02b865f05720b3449682ab0f4d1eae75384128f4f060432f82cd125a039479a42cd8a6614b4298864719721edc1538aaf12b50ae6120852916dd03ce079852905720b3415382b116b90b360798529059a032c49542cd857214cc02b852d0a621eac12042b981e614a412082b9058622cc0ca8b5481e7015c120907516920b340c08fc70e6e1c8c29885330a36191c3d382a7056232e43e489231d6213c45808e650a1e084449380f3125d1e9e0c082411f8e1cdc3ba865d0a361eb42788b010b66020c28782110ace1e9c49747ad80ae090483a8b49059a14b429885330f57191c3db87a9883a369a166c1811f8e1cdc391824f0a6214cc28d8647059a22ac2788b011d6239945b58211115e03ce07987a78f4e1f9a079c5570aee107c07947a788d2107c5f747959fba2f72373cefd02a63ba21d6c4610759165e0728fb4887b1f74166c24f0f4d09065a6843d048214942938523059a015c31c851b0c8e1ee43ca88e111861b9c04685750f7a172447682bb0b2e232a3cac057169a10f43dc85250a4e148c16686390a36191c3d685cf0b9210542ba857b0f561e543da87a90f822cd60c0865921351eb628d82cd087a14942938241169a1ee402b82bb0f5a1ef484c47ad8a4a149c291851b0c8e1ed43d487ad1e661eac20a87b120f11ee63dc88d88f7705fc84f47b9969a18e4323882f11a61ee43dd85cf0b9215642b988df0cb2105c7ad8e7116691eee1208b4d05761eec07288c88f772d3415387b903023e8c46f8573212a3dca3dcc43d0a4a148c02b9072848309041c9843c8f571eec3dc8ee08f531eac3d48ee084830b34120509f867a039c797870f0d2203ea84dc33d2136122a21ec43d11b54086227817f090a41fc39a81532041426e7d58f2ea133230446888d51e66232282fc4a3095214d2805c0e50b2a3f8a7fec46f1ec23fd27ecc46f0fcd2a661708a9905c53e8e32c90988f5f19642288b1c8f5b1ebc3d68ee08f8719041d38b77086a136c1b28e8a8f831f043e184b29d4f417c2084b4d9ffa2372350c4530d412ca632a8b28887b10f44174b2982fa424221ec2cd11b214dc4758b4d0302197c59486390c8e122c39b8723087a3a9c2bd83910b92171c15d84151192235479588d09d4f0b3429b88eb087a3a9c15388d90302197c24587330e162d3432382ab119203c41c882cd11822ca432388d113c2) (q (ReplayFast.packedGroup 6 0x34ac0db8cd484ab137412a48798372349240fc18120f9203600b801f00b91e3665b878d176607fc5e747d780de0b6406481208f730064010805c8f6b011c4f047ab99a236540dc8d288717136c1c5866a8dcb011437247a78c82191c209816908711e7660983c318110a1e1438c368e2b2f340dc8bac8d171a2c38a47698cbe1da45f1479981ce249a2a1c65f1dca150a3c7c4dd15891e3665b820117651c9644c889d103e3f84450468b8d1632f41028ba48e2b35545f881ff1a291c466268c5d0786314a387c4bd1c791c3626084bb1a391bbe25e84c30992384a372c4dd03591b8672b84c709923612096c17d02591b2e12488388d53259412489128d2b2ddc20e468b84022ee233bc23303a519367088e37078638aa04ac193012918ce10b8f168c03158c75341fd83fa350a101ca73048107f61018d4d03fa335a2f9c8c11eaa2342126c41f049a10722e9c2b1201516b647687aa8b232f8410b8cf88b1f342427890708913322c1e18c7488bf361c6ca83511af90a2e08584450ddd052e5e58d9519a2352425e814a850f1e3461642359ace36542d68d98829707fc0a5422f83b6087a10ec1d905fe0872106c78f0dca3d120c6c2ed1d023e0c7dd41538cba2c34365414d8c9e193428281f30d2a01ac0bb41018516054c16440f388be1852041c569089a3e82034c0df00d23bf406f87731dd6149c28d808301e6214c42888450f3e19542b58839109a060c7f5909b0e6e1ccc42487750e163cbc19d81011ee636ba080c5b10b2a3dcc41e40f381063bac293851b02fe08bc0a6891b12d22d544898945056e15ac189847b041a24e417785d701e60cec1bf870f0e1a1c5438886910df61dd437087610d1618cc08083530c061804054858f0b22054c0c682ca81e7037c0a6822f01060adc7758527128a1c944ab87d90ee63dcc079414d829a08be041817f01be3bac3b985270a361f7c4b3896f1292247432c848b0e661c2c1bf833b122e1ed484d8f3712b624b407087a68107020c3f7808301be3a0c77585270c82146c406880f1012060411a89a90ea217ca106c0691e6a037a034c0690106037c10f8e67118501a606f806905fe2daa07ec1910435032e3c38b7680d301a442680831dd6149c594806912ce2d544b4856b02fe0adc43e904d12ae251448987d90fae0a1c49482b70a363dcc19d80ff1f0e3cba034c0df01063bac2938b2903ea06cc28d88ed1e7e19740658853108a206441c879d0f321ee404584510ad63a44244878f142a1cdc39987350eea1b34385876106fa180c2e980fd055a2e6427e84d5096e1aa40348677045e00fc0ce40cb8a36020c775852716523cfc32e8ebb041a1e843d1886f10ea02247f582b70ad6032c39b873310e21dd43858fd506fe21e419d8f728f4f1e9c50b420d9e7e0adc10647b59b5e1ed4293851b166a3dce50b80f50f4d083679f88ed041a3aee32e8ebb1eb53cfe476885111023cfc4b74b2990123a0c3f8880f1652203279ac2fd04453bf61818fc09dd7020c5488eeb1c6a0adc6e78ab71eb53bae0418a911c6a196c15b8f5b1b9d399673287fc9dd30bb417788829237022c044891a81e70afc0794edda0922542764c1790fe13aee15b885290f7110c43d4ead92320bbc48440f3839e01140794095812a00b2496c96f177a24b2753c0cd077108d640687fb10022024402808d0cba08d2741c80d056e1fba72ec2b71cb93996732892a9cf3092c4374e7792da092c48c4ced99da2032732c24b120d397632e8f3702b2394a6e7c8091b9e259271ac80d1d9225aa548c84f15221fba6e7c24b12250eee22e83bb07ed2f76320863921192cd615b894912ce245c4ad8b3512dd2eee0a283e102812e363208647202d2d76605803117192d5632a8968968f374473c8ddc81070e4c041485d86a23132081c0e11f990256327864d018a2a92041c095109e037c041818502060e4442e4103812a2b74070896b1f9e259204ac0df010606143b980550c8218e428d81031b5e0a9c3da8f61012a05c472180ed01ea12941c18b4700ea2134428884903be11d432e84f110862d5442983030c36050423680da96ab164c2b587430ee23fea5a3c2b7168d0256327809510b92d1e4b387218cbe0b1e0c0848b0e6e1a4479d41038106014c28d839113c2417c3908103109a214432e84f116aa160c42288530ad616cc6f28e350ef20afc5a38bec82070e4406f8083030a217404182c716aa196c08142c78722037c041818500aa259c32f8fcd01c20b1a5aac0df06062daa42ec055058f087c11182c710b92c760ef807490bb193c32688c30d2a3baa2d7c11b10b9129610f850516390b1e25287730c8e087c28281df059e2c740e682bf1c860a92041cb5501062b744278ab71eb62592041cb5501be196c0418b5d109a206447684f109161cdc39987750dbe2e6411182e905fe210c0848f2305960b1c31482750b5d2e66476881910a61ee42b584510b5e18a47d04b5d81060adc5aa475185d2088a041cb550cb6037c041884d11da13c424587370eea16cc2b3856d01fa2dac3f382ff1032210c423875108be212a041cb5501be2d745b582ff01052dbe15081cd0549020e327864d016602d40418177043e1a5603788c28107196c0708fcf10fa13c40bc8e5d0202255c34a80f50ef2020c4944b6b8446037a5aecb5501be) (ReplayFast.packedGroup 6 0x1cf460d8bf9172e2a946574935976624d46544c1b842232d2552c393016602d402390970702222c1a584a100ba3f441b8837511d6088c10f89c720660b545528ff297f300bc02e4b97925a2ebc5cb8cac975f011c7e94b978e7a019c05980b5008e028c84b80810d061bd45cb8baf036a13243378331077a29fc60d4baf808e2e5c75f8c0e972f06f40e18ebf17f11cf65cb81b50e792e5e5d781c3172d22ae184804c914722cc45188ab1a123eac4d34f8f8556229248dc45d12353e3607282b11fad3e1e2ab85889f073264605827b18813c1614c8f049efb18d42b24f758cc2173a7b4c499208d3d5e49582ab109d248e2ce89228e1b191c31c85ce8ddf1bbc3868d03096e34027a5c5730af212ca69fc2f9127d123e2478a90996b34fc0de81c3196934fe68e81b51a7d3c2635c85149c6311a41fd4d3b8b3a103a69cc90d04922542656cd39195a06f46804d39838606d469c4caf995e070c0da8d3a995f34340de8cae8e7b06f45d342478e7a2454123880a99532ecc65481bd19d50eee1dd83fa9767070c5d94cb78a5201a2624c1c70382344a61dc7871ce12f3e049823c96b33d2c684476789ea197c65b421383063f1a103c2e90426081c55442138ece335c1098bce968709042a44b318b523da2364c6c91f952bc61c089f895cb0e043d54ad384f60a0c61d4ab198de09dc6244a89833e08f2520c3990c563c22065c0cb1ce1280e24c84a90b11271e00a8f248a2f38bc29c8e3082cb271c5588b591482085c01881650cde0c5418c81b512b61ab435a874d0d020694544903114ea2cc20b2cb59138e290426183151eae2bc409183091eea0c140fa85ef02e605d40b2816d062e145c501875f1f4a1adc569895b04e62d0c57241a5844e06927bac315063213fc27e8a8920622cc27b9cee910e53d5e5018a41062a0c5c7d2827715a53d361e28a609e8b0c5418445558a02155279fc47f1ead3cd62948f338cc615220a7c0f50b5239c4152819f058502c605f80da815702ac0a780b09e5f0c4407286a28e3b3c041e4871d0e693cb616182a29e231eac50b4beb892e128c2c4410185de0402093c1eb00d6049a543c65f150e32ca58ac60116ed2c3e7888176961b3dd403f4afd97d631e2564c4c10976131471e4aa5881205da11fc191047d2a8650b892d12912a0e18b80ed154a29662cf82a0945f3d7c0a049bb9dc215220fdc9bb043e07ea4ddca2f154226ec52c8319062a40c457e8b1509fa07ec0fa826f0a722c3a52ccaa10cde06d4517426f898629644ad41fb95422c540fd89bb04220c5c4648315119e0c640f684a903d600941378ac883f72c545508a83161a07ec7964ac984be2b22796c31911812d3e012801501a92c363378227150529fe05f8a1c85b70b6c0b749cf8a423cca3b8cb0d16fd123e1558e64891b001c4e741d58af61d720cdc54d074501960328771091e12340cd81d48ee333743b886ad09221d340ea477194fe3372080c2ad04be16542eb81010ee22d3a080c6db0dbe040278bc92d013e1eaa784c4491ef93bf62ce840a9de315f42ba84b29dd70c642988650823b118c4bb4119823a0462772c11f1dba0edc2f582e2823304640164edd823e3cb2765c46308693b2623b847908ea262275dc47b08f211d41b289749d6711ec23b847512ed3a9e01c8f4c96a70f145a94e91806e3d3272bc9c51cae26fc2518e90957b075c55e4e9194f2272238dc2150e353a162b7870686bf11ec23b835e9caf27144ce89bf147e272271dc47708ea38ea44bc47708f215341d0445588ee11e42a683c108aa225c1d0445588ee11d42fb83c108a938b623b84790786153471687309c7717dc22a4e2d9d660e821aec47b08ee13f41ae4e2b9c5627621afc06706bd38ae0eb8ac296d711bc5b54d9589fa0d8a59bc4c9166d35962b98579110d355618b859f0ca10a362c68647051a066411e47ab80a21eaa61ec59d0b91012602481b097d7300c13d8c3c97cb2f945f5835117dd1eae271834a8b6f16dc3d54d4d85ae3eca698cd310471157e2ae82688ab7157c2ad86509a63025c0f845558aaa154c3284d2b8bc60b9a2ffc5d5088e17fa692c0d101a63bc2573c659089a15bc2eb8f9f09052b965738ae502ed33f62cd8599096532f681e8e5f068532de7848e849967197c7f54c8b8cc218524c0c5730eb922664c08a2890f3167420847f38fe622ca0e2cedd100506fe43c8899038a06fc65347c1868e1f0463ac4df0ca11fce451824b0fe530fe23e85e1208a18525f1cf77047a14cc3e04bb9a00600b4778804504792ece0da81c11a6108fe0c7823e93170ca4192837892fb262c19e897c8cfb0fec33e83f2975b389c71d84231c592e66251858695732374659896a890f128c24348799ad221e46624aa795422a9c55c4b6b860618725aac4690c39163e32d858e966b190431a8548965313f41058a64961b04946124ac590c222dc17988a8932f08cc372496d8cbe19644b64893931e265c22588928d531aa4458454189ea15023c6ca730f191e3e282878e8e1b13243864ab782fe3b2254ac65b156d28ee2cf9076935316a483449a78a423cba4b7c50515290ec62d083b092b7130c4d343ad8bca0eb24a4c5a91d9524b62718c3e924f17a451d491d86023ef205bc323016d246e7cb8f8c91db35a46b183511ac922760238cfc9133))) (q (q (ReplayFast.packedGroup 6 0x7e63e2818f03222c243e281f9072a063c0c8878885e334ac182423f8f621f8417887ca83f3027c299823e83ef06442ec81f7173e07e465d41f783ee08245db45d98322350a2eacdff19ee09ec6d545b5882a21e22c9c5b90b7e19422c0c6470c72171a2b4c59b09c913be0b1816b0285016e01c805a89d333bc6bb44c98892114c2278992895f1dc4618417d82fa05ec404449d848e1fca21ec0f50b5233cc50b4429803615d42be8a8a884f06145dd422d8a3e066411644258b3e0a8a210c46d07f10d565ce8354874b060c543435b90ba313a1aacd41198a07fc5e0434181262a2219fc52121350cae129876a86530cf44d343278b3e172a12bc25719fd0c9619281c1037632c2192ccd1036e34a214fc59f053d0c6e08982de85e737b41a88df684af341c1a88d12843b11e423b83a4837f13244d8412b9ce63692032c03100c904361fb861307e5041e1f68378820b132466e40799dda326203bc5c9005318fc30b4023926a06fa00dc01b06360c94193832b0f221f1c18980230fc63ed43ec847500ee1e8c0be810503ea087403c83911d9600a41c987cf0faa1f74222865f1a12285484d877f17da1ccc19f87d301c21c2c209837d0b1a16741ad87470fbe17642128b0109e2382c26086c4820b008c3f187b31f82006c3e381050f9e023429087d900ee1e8c0be84751f6a0c4c193832b0216111424287330e16269c338833d01c21f4c1c984130fba16741228fc6820b0e447da40778046041c3f1402980461f8c76587d51f6a0414085810d0f461f3423783011fe9008e4c5802300ee00a43d1846b0ade1f42011c7d900521e8c21f8443004501de4c58fb502561f443ec865908ea00a43d1807700361f1c1898325064e0cac1c987dd0a3e087423287d507221f3c2418bed0e6e1ccc3a3871f0e1616347868f1b0fa6104c3cf80e1030219c421383c6825700a43d1846b131500a601487d880ef0ca419585d71c5d00a603c80290fbe195403b801b0f8e0c4c194832b08ea05f42288f010e661cec3a387431c5d01e600d87c70a3e14843ee838f0f9d00a610e87d90cb200a409587d500f21f4c00d87c7062616d4073879e843b006c3e38089011a1e4c1c887ce82571f64194832b1dba17c43e640298fb205f432c832906561f440148edd0f9a042417985d71fc900a63e887d902fa0c9c19587d500521f4c5bb87c90f3e039483f402988a205f432c8a251ec63c0200dc02900361e8c195832902563b743ea810b0fc61f6432c82f902fa112c37c412b8052006c3e687e30f4617c43ec40b795fa26641a889948037006c3e884691315006e3ec80290f46113c05b87b302fa006c4c5839308c61f743ea8e9d02161cd474782f5025502de01487a30fb205f41928329043a1f341bc843f1d5e1cd474790a68053041c05b8647003600a44c5843f1f761f543f182570fba195c04987850f9a0c9c195846b0fb21f4424187370e661a44394876f0fa62ddc209879f0f920384107c2ab1fad02de00d802901261e143e68fbb0faa04343f182570fba195c70c87cf0a3a175c1928f1303a21f645f686e30ea20b2a014c01b0726006c08387e3041e1ecc70c87cf012600a4194832b0fba147432b850f0682067c5848bcf1e62191c76e87d513160bdc05b843f0c0a0b3c3c1829f0eca0aec06f87ec86831ecc08387e30fba143c70c87cf0a3a10f44c5843f0ed21f6212bc3930035083e00d83930fba1f243ec865f1a321e7a083c325065211bc1bc40b78f6602dc10386bd19f502de3d982071ae902a65698ab080f3105403c40838a3a27a200dc01b0a523f8a03cc59d0f7d01de193832b0b2a164c3e48b770fa5006e192832900360de2011cf970fa9006e00d8fe3200211bc3f187d90f26060c70c87cf08ca1f547f687391c8e1cd43b085d50cb211ac3e887df0ad2020c2ff82e900463f543d940238432083c056401b9fc61f643c981831c321f3c3d18eaf0e72391c21f80a900f201dc72981f50a6e022c11280af003606cc80082570da21b5c3798ef51ca21f7c3ec87a31d5e1ccc39487370df61cfc257849d064a0ca419586630fc6008c27484ef016e1f442388581083e15a4210864d1b2a388205bc43f0f220ef422e83310faa0d4c08585d50e260d6c2148341016d008e23d879106360c9c19583551e0e0d043e9866916ee041c3e48f2f0f3d006e011801b00b53fa63328ef4815338643e787930fb2060c04580a91c8e1ce42424e538f4638643e787931fc61f6404587b300f640043ef865d1ca53f962b786a09be737cc6fe83bf1bd13f8e70c83949fab0bbc11081d90f993f1e2c787de9f833b2c3ea4fbd830602bc723873919653b2e194832b0bc23b2a7ddc4651f2d38662998e189c5f1f342ea8edd0fa938661938329013e0e32706ce191c1a0d447174fb58046006c02c4f97822a3e5a30fc09f0c3d3ece8458787019203627d1c497094626ea78bcf171ab13e861c787aa9f3f17840ea83b89de73bcc1418ab09de7304c13c8bfc9d7f11a41fc4cad9f2a278411e4ca98ca210c465448a39146017c1c887aa9147228c0238f9513c208f4049805e9147228c02f4ca98ab60ee258ec2fd1de52a9608d8b1c91472a941c9833b0722208c35481811145306e33085c90b9e15ec20b4bf9872219aa5d9c4df0b3a29da5cbc50905ae07ca552c92d008e) (ReplayFast.packedGroup 6 0x5dc04a802503ca03dc183826700361d742018564812b08940fc81f5039a2f3c02b87690c82191c049805300aa0c642c58095018e15942e18da6849308940fc81f5039a2f3c02b87690a5a14c43238f951a861fd41868305003609243ae4d43844a07e43fa81f516123c4c0d1819f01d2190402b87690f9215642b98a2c9a6b07d406f8bcf0346067c074841b9b5e1e5215cc3bd0835084615c8b7b04223042697c5bb0b821942673c1e718e933966728ceb06a2339a104cbe50412095a124c05300aa08940fc81e5059e162c12483b1082d34ae01280f69a530b540bb4d258b7a17143284243920e090c3fe4d2385622132689c245120d341e4a4841c99ff05a42d781268ba30d2433584070ba205da048c58b012201d267ec63d0c9e152267dc0fd0b5e0b9237cc4e50df133de3e4900099a709448008dae999f198c2a4805701be1d442b987c8999b0f1470142519eae333412882ab0ff933363f78251109d2fb615b8bec9983066433781770dae012265dc6610c2d32c600f87a2995718fc31a85c89953011c3d58cac994f06cc02f4c9181ee05da132c265096531d63c9874295533e541ca47f58fea2aa2638c40706912fb648b824512d52efe060802c87af132c1eb8f86906706140898142906312a4134482d905a20ac41889cf10652eee66c8da31b412ee63688412976f046421c4bab9b32334413d8d5c973f087c16a8222973b1e547ee8d6a91cb07d43c688e51d692cde4ad86bd9bc21af2587cc990502302a580c03120792bde5fd8281186d136610b84fd04dd04c627e81308317361c69484d903152b4e6658d4703fe2f1a567cd6719d206d469748f3867a361a472cff3211d15762ae826a919b24544a3833f12b1231e28383708e8323cc47288c7139e23320c5cd971b2236346948d9303163662381ccd9199a335c6538cd3199e062e0c5800c892b088c10f830905ae046a190c7870a8e3a52006c4bf09fa0c84211854d0e821254381867300192b1e08c836d00e9289e1418c368237194430a8f4481db046c08b802c819f03b406742e1944e0b82558c185135d02a60548c00951f079408d8f471ab12a2e16787868d3311ec18880eb0d323caa543c2d902ed095612a8f1712592a0e20780ef01b529fe57b827b158d1a9e01b86a68913122453f8c91078a31c253fc3bf078231e2244c489193d292e36880d313e928be32e8dd71cb63e32512c06f02ed287611988c2943305dc3cf86a6941f36746c183510f6a36223eecbcd178a0d443da8bc6800f001c3ee44db800e136a3ecc0070fb1164e00385928abf001c2af49fd800e32a24f4c0071e09276e0038b0e8163001c0584127800e049a4ebc0071dd5272e0038a7e9383001c54148f7800e23da2adc0070ab51f0600387c08093001c02449bb800e355206ec00701b926e600390388abb001c2ae49b1800e3f0a4d7c0071f91031e00380c68ecf001c3b349a5800e39aa3b6c0070ed9138600384e08eef001c3bb4743800e1d0a353c0071ca902fe00380be8ca3001c3284177800e05da246c0070fba0d2a0cdcde11cf502e60188a18800f001c0cd848d0d4e004405c463b87ba105a280c3e92021001e28089b10c76001c4dc463b850618ea4c6c1f1095209b24bfc0131f11190e1f08a1c8c77001c4d244d39ca21c5c26944818446087c0f0830888ff0aac49443b5806e03520cdc501076900366ca800d03350ed64d883b5000e26ba1dac3b5141e001c21f86430c7611fc240861513ae14e42fb9097131a25fc19e89c09363001c4ed49a788d215ec76c498b8cb23cda4c0ca4b1821248e0e7805e8b431684077840c910f1784660485d96620afa3f9cb9b177e09ec5e847ed9ada331413d8d568fc7147c4f447e1986e308413d8bfa8fbf119408a87ce8fbb013c4e547d98ece050a3eac18508d61f4e3cf81428fa301cc28581ee8f9f06140a1409d813a00b23e6c6130aae3b3c761468983061a222d0c40b142e168413547cb81961eac4a447c98c8e18e42e447c78606051a3e2c03b01860f6406d44db89b631d200dc01b1e951efe00d8fa28f7b006c7cc47b380363bc23d7c01b1375046600d81188f4b006c51747a380362ee23d0c01b1a491e7e00d8f5e8f27006c67e47918036359204ac01b012916be00d85ae8f0b006c7b047838036221a3bfc01b13f91dee00d8ffe8ee3006c5474091803602423b7c01b15151dae00d8fc48ed3006c758476780363db23a8c01b1dc11d1e00d877a8e87006c74d471380363a4a37cc01b1d191b5e00d8e428da3006c722458b8036162a016c01b005912ce00d84b28d8b0bbc7d4420b84162eaa35ec5f70a29080e119821f0405082e104820b17ed1a7e2a68759159e0a22301c56f089a180a338cc5903722ffa334c41501ed080610087a48c9b0ba477946058cde15522ffc1810ecd03ce2f080f2847f00d459b4087810e08fa082c0350209166620a8922875f14a4544431b898a3d3217dc5991301092625883ae847f141434f41fd89461ef20fbc2f90f5d03f607e87b103ee064c0c881fd1dc61f2c17585fe8043008400c8058840307e412487da83fb064411f85ff031e080411f85ff03220bec65d8d53041607f217dc1f90bfe064411381fc847f1f842ff81f50326064417d823f06361e822ffc0fd0f6117660198a5e8403348c65582011a69)) (q (ReplayFast.packedGroup 6 0x365c6be8d491cda2f2a72acad51921394e0848fb099bf0a0c13c8cde9c8b213415988b09c870a8485186d69c67088c5cf83089c5f087c0f98e21843e0b3c1114e198ac63b3c3c3410d85fe1e1c08648b7856e254a172c2ff03e5099607e826505c922a60648176837740f47ac8e7a836f19bc0db81bb143d040645a88a51152040445b492f925e214a705c87d05da24e25b1c5af16c509960f0826505c534fe7748d3e9c071b442074dff80aa162c36880c708251efe33187bf0a92148c00d858096c701bc0f9494b87e6031c33e414d829a087a3ccc94b048a19645b186bb0f3137b6331861b164a3b5a6f1d0610cc633f47fb87bf19ee1db400d4de1816a02cc0bb4cd399a619426ebc6650f7d372683588de9b570b4c1344d7583723052567c41d083e0f445bb4325864a2b3a6b6cce318492ac61868ab1060d354e1868d60832f415c0cb42f185e20c32695c41d0b520932270c66f09c1344e4fc8d129a5327d40698cca9a2724b47f78346906720cc1834d0781fa05140a380370f3d33fe08c8436999705a403a86d6997f0094038830a99630edc03c4c91862e1b5c016817701920a92497c8b7055e24ba4a5c94b125e25744e7891886172694648414f829e0c2a15ac2b3056a21422d2c5a509c91c5638a8b9a98e30c540bb489180ae2f1466481ff1a891106220889097eb02fc06383f68b9f172480c85ce97db10f420e4bc787c616125e1c07102320dc2003c00718e205da2fdc05713562aec10b8a1e85c30b0c6834127824e0c5c17082d50bf50a5e7888b3083db1eac5984127862e07b40938509052d2a1e18b80f5150e39c2590cbcd178a2c161a88bc694e7335466583511991220e17a82f71105081e02b8207198e2f0c10b8d749257167407b489f90ba1072447c06f160921ee03983788feb16a415f411382260c1a156c881055a21c23cac5550ab60fda005c00b08a2110c44746d98fce1d0a06fc63f1961015e06f805700bd165e694812680af037c02b83931641090e3c985c681bf369c3ca80df00ae07d4539887b2002015c3ca904b0b2e1fd40fa8e670db210740f781eb1fc21284167889f039a2cc4121489f839e39c481b487b9cce074a3edcbf51c651f0e228887a8f2b0e4c06f4245907a212441c89cf1089037e02b81f517aa015c5f68d130f86091444f81f5016a02cc3ca81cf14e6402467f817701c2037c2cf80f5183625b440f40df81be227a3e1c05717da0aec0fa87f5054e227c65f8a7305c225943e18da70b86171449580e50d763f5c4b686911edd09160fc82450fb5344e6f18964997f015c12289131e72241a5f6c1f500ae2f5465f8057113e2fb45ce4cbf9b4e10740fa8a730322015c15f831701ea02d40598cff02ed0b8628482e0996314342d145eb8bd632fa61dc11702ee03141734a23803a34aa306c405083917ee0bb8297852e1942296ce711eed0b8616b81ec842330ec731414f8fbe17b206fcf570556344a04ac60d1aa5015e04a814f00ae3b4402f4057812a228c0a7822503f21fd40fa85fb1e262c2431c864100ae037c298852d008a1ddc3b482e10422006c3768e99073a02da4f2c5a30ca10b86183826305c114fe2508ecc802700740094507934e07520a7c095029e017a104c2d51d6a0c2c09b8378829f0e4c10481f5012a1fd40a7830108de3ad41bc8fd305f7011429f414f83ea1fd418281f5012a17ec104822503f21fd416781e705ae27941c8814f0c8e015c06f82330a621da41528b3100360bec4fc85070ac9053e511814f0f51288e33089ba93cb02543fa820905ae07d42fd8093057a084411e87770f2a19846e442118a6235b2104c1f5012a17ec04987f504223ad418588a31fa220340f88a23143a1e8c25084a900723b34104837908d627945d1cb77082d08463fa82d503ea02542fd8319174606144d2805d006e08425d1c7f503ea0c325d0c231054906be27081ae8b432e8c5d0447f8292168204ac09514e507f623f884c812b07f479a80948027004c6584cd39e7e169425940958fea07d418382cf03fa025428c81cf02e236ac77a4095812a07f429481a3033e03a4669879497472e8c1a88ba6987b107c61e84169b5718dc3328b6f057d3696223895e9a4724a4691896692c7110422689629b4706043f74d958aca031c1d480f69adb08940fc80df0a5a359600d87c89abb19844434d57818e3b026aacb87172a0f0c5c54d538c2219426a6c46906f1350e2348ed89a6b04f40c34ce789b60d2a2d1c5a70b4612ca128c119087507f604a81fd039e1e540cf82508a0f0c343f38e7f07960ce405b441b844a07e4298852d0f661602124c5070ca107f604a81cd1551025604a805300aa024c11281f9063207f40e7819f083602d4673878502ee092405f80db13b610541f785cc99cf0c643538210903f207c03e424986ee27d20fec05300aa024c11281f906321fd40fa81cd1f2a2c645e7805701be1da472682bb049207f40c289db0fa902563fa81f51a6a350c04a8ce703ca01cc1bc846f060d339e04a8185044a07e43c2805300aa024c18c87131b4e1dac20b40959a6a350c04a81cf0466068c3fa81f51b4e339c6a3c1e50609339e11281f9063235342c984cd061a339c18240959a6a350c0298093044a07e418c87f503ea073415d8b19179e191c32080570a6214b43b48249030a) (ReplayFast.packedGroup 6 0x139e4518b46864305bc16188a3056a2d1a08fc2910f0e3a5408f8de085f73bf443c83d314950b0641085f1105109161598f8e841306a42b441b7843e3b3c111418b8a7238420b7cfd100be082401b880d00ba41b406d8047008605bc0c583e7058216d4212839105f60c640db824515350bee40683b5016602d401b805d008626bc17d42c1841200dc02e8047101a05bc0c5907b056a23b20c5c16f041200dc02e8047101a036c160818a85f7269416dc1331eb90b062e683ef08bd062e775816f841200dc40680db03160f9c83d8643054e0ed402f80b3016a017402189af077a048c83687b9014632c416182bd0b3e171456a88b502de294409986410dc21ba41c8905f05f607d46248715117600046e186831569062e104880d076a017c05980b5006e017402189af01b60ef4023906d0f720b0c15e859f15aa22d45768787026a0fc41b9818a8413082416d82c120322bda160c209007241b47e9804305820b6c2128baf0046017c40688790e1a1e8c1c8824518450b6e15e82c1064217142de805f072208247e980b5062e2b544d284e705b6105a273c05f016a08247e98317134a0b0419085bd15aa171480c837306ee0a9c021880d0f7200e48368baf0166028c65883bd0b6a0f342f381f50446087c1d48b9f1d322f74184812309d6209c61984ed09ce1c0c68b8b7e89d730cc2758d750e05179e2f388c5028e217c61948c585a22d845588bdd11ed179e3c68207010e3a62190c2bd04122ebc1608fd3008621e41b98377101a00e4836859f15aa0c84462908b1d62179a462cfd30b3e2b54406803920da16041fa87a30672126424d8e2f04da179e41e8b428413179c02f880d118a082461782c10b86105c12a85b90b7e0e440598047070e38fc2038ca90cd6008c2508e8d043e1e3444d4aa18c12178446383789203182c2c448fd984e0efc6164255862e03d44a48e711bc2422c70c82d904aa2dda462caf70412017c1608391057a0c5c617841701ea378446289491ce21eac474ce1916ed231618b8c2f082e03d46f0859f0b8a1f8416dc3171c3222745bb838705b6339a11dc23b161121a670c8de084130b0402f8cb1185e105410483df079e15ec2df85b918660e441bc888b11ca21a43c088c7154e1942434c7df1fe60c24111885f895e21a427a885e8bcf30cc6138351185109167c78244875302d405983170b3e39541d48de08413017c1c88c2f101a0b0420a80b5016632c43f0820904d6099c25185e7062a3b3418582d91612417c6928af684130b04619805f185e32c457b83170fc20e442e282911bc208241ba8dab1da108261bc8d4d08d638cc10488db09ea226a1d4cb6104da0b6411042c18582107c61742c187520b04450d019185d0b0645082c1056a308a450c3a91142017c1c8841d11de1eac17048a180be0e4422f805f01660b0c55045ff95b61564279c0c9018a31c413443a989e60ea43dc8baf1a7a30ba1d4c3a909e70b0457b43a9985e203418b8cb100be02d40598c330722107407a81770fc217fc1fc83a90f0e3b0c5b0883d09e517fe20e85a9101a32c41e5846b08ba2fb43d5889d024232b4710883d11d220d446288a1120217fc47e4a6594ca350241ec78d059e081a154c2b3055220f2778c6610b912bde57b8c229ddb087c11182ff20613bae15a8d669dd31ecc00d84708a07417c2aa42498a060922693c1f51a4d3b861208f1311d53b5e2f185889da3231c4f789ba916b0c5c45a4ea38482004c47549979d9a08ec3bb81d91d4522f607f81811df522d637688bd05490ad615a8823056e22d20d7c045132e26ec0d74ecf83b20c2245ec037117a0e6a765c0c307693b0e710826c9d8314242828d2e9d6338848454b8790ea3d54437496b955a208a435c035170d13de27b886b12d53abe43588b293cb0c5c4f24e9d9d8201e26d5c43307f1223e0ee8daa8a7f02cc05a8de10b2e223c29f8b1884131e3410482069d373b1c75a861e855f0abc44d4dc3806a370a69ec0390dae34aa5c6cddd1bbe14e445943bb9a7a0eea550c04719522a841a442af91920abc417442f8c9e0dd4238842f17193a663288bcf172d34e669c88ac9d2700cc5bd4b8780622e1a746c1f3062a194416e8de0885f100c2178de09cd7011c1c346358c7e18d42e34d278fa21e32624c8b1104625b47ad4bb1915a24941578846917b06143b348a79f9a1aec45348bb9a4e360245ccc4920c9209e45c88bd11762ec44134dc98ed208f26e1c033173537066e18dc706a23702435c4f509e222d2279c147095e21a443584f310bd349e69381b9199108ee80280450356024c11d477da0da1df26d5c1a9096532c61c9805e97770ef46584b438b6e226a3ddc1610281082e1058bba8a4314843dd46038cb2180a214cb49085107fe2ee8e6a80cb07fc03247a581fa1e92441c8831b911f361e987cc8f7b400c3de4af580ae2d0a532c03315e9226602b8a648edf2d243b7474796921d1a12dc05704b5096602b8258836f06dc44c4a8f8ac236aa04bc097151d08fe02b823e8b3303bc2cc4b4996920082270c19909c139ce32d8fe69cdb0be47f24e6b8c7e3e7a4f4c31713d11b2610286c884df085c1374ae785de2b9a61fc467187d090602b82409aeb35d46194c5d8506317272dccc91b06085c5e2426580ae2fec61a821716fd045e08b82649a93))))) (q (q (q (ReplayFast.packedGroup 6 0x31cc64483bf192508063b48200848b1e74601423b9916086e3f386f884132fdc57d8ba8840308243a141d58bda34ba054c64d015106ae32f8657130d04f60b487ba826f04f409b817682df0c5c02e829c81bf191c06f411f892e3bda080c26d20be23da02ec0c51151008e011816f1962080402e8fd300be3f44406897f1d4602d483d8223026605943b3405d804600dc0d5810100be02d40598023006e2034836805d076a010c4d781d5084a047c1f3900d05b6378208fc023006e41b402e8043084a05bc451811e83ab05bc011803700ba010c02f880d076a32c475182bd062e378409982228383106c5e74101804600dc08081ab901a036a080c023101a0ed402f80b3016a00dc02e8043135e41b415a82c302de139c1f383d1083a0b8444e8fa50c9601340998de0804732c40808fd302de3a8c406805f035640640118339082e40b420f837706e6126c44e81d5077230f465587df087619847194023820206ac80c805f19623f4c0b78043007241b41ee81c10046086c20a84250f9232ac5e78c8b0d52208c4b6828e84370ad410d8c58838304040d583dd079a0ef480c805f19623f4c0b78ea3044602d405180411fa21ee401c906d054e0b0c15e85bd03aa16ac20a8e550a9615841318c8b06120dcc09181c1104e208c4588bb5115d070602b8caf196a1cf403384fd000219e433f86831ca21d243af836311322eb41448c9a8357040401c906d02de32c40d583390936132c0ea80230b9a07020eaccb11fa605bc7518043101a3f443dc805f007241b416183a9057906ae080805f19623f4c0b78043007241b445181ab0046070421288790b9a1c342bd8bcf0d52208c1c882450f31070615a8b8c8357040402f8cb11fa605bc7518223016a0104021880d1fa21ee401c906d0586403c15e89a50b3e0ea40ea8e550aea158c16883f4820304040e0841f101a105c02f816f11460abc2e18255047606ac0118823048a0d6a11dc1010382107c02f82af0b86105c40682550b7e3f443dc816f114608ec16081d903ba0a840118bcf0a6235941ad8bb1116224bc1228ae710410a861508222858308ec18c85bf048215545e785931d9a142424b8ed703e10abe08081c1082e0abc658816f020234e402f88a3016e0b0415e81ab0292008c685871085830c5c07a886916ed0abe08081c1083e203402f816f11460abc15e87c9179e3b342518320855f0c6408081c1082e017c0b788a301ea2ddc6f08e19016d0a860cc8ecd09ba18147668777092e24020e0c16f114631ea0d7c057105d06a602b88d2823f0af449a8d0b168d040608081af0af606a408f816f114632c40e081ab0d5224d44b68c7b10461054147c245114d07060d781a9101a04042bd85750afa32c40b7805f023e080405a80b3063208ec6e487691d9a128415084150b260c2c16e85ed051e07041848c5918962b140e18bfe854332c40b7810100be047c10081af0afa15d43b48319035220347e8857b016a02cc45182a11e52088c184828f05f60c2c09b867c8543015c1578b46838309140e082c1104906be40681a9196205bc45181af11d60a5605b81c79c42099a0d7c1a90202047c40685cd082a0b343e48cab00be02d4059831904762f3c18581af1d9a1984251826b038e3ca40268309026e04547ce41c78a7e01320d4c101038e15ec02f8cb102de047c2cf80b303521aa44b68295126a0a8c1638822852b32c40b788a318f623ac2cf877d062e1b9479084a10b26271c11182d7043d06a60b785750afa0c5c658820100ae37243b481a91ab21ecc44785090b2622e444d41c7996205bc02f8101023e167c2e487c90ca6071c49a82a3179e208c070881f0d51071e02f8cb102de0c5c45181c711d63c8405b84a3053237845b08222838f047c08087c90b3e017c05980b513823f442e6841518361df418b8d59038e3ca414a82990f0e378427b83f8852b1df405a82a102d2292445541c7838e27a44c641c7854205a4524830d009907060e381c1181d0a3e08a8460823f0a5408084150b86017c0b788a319620af418b828f11d602dc148811f1bc20fe4111846905a10a3e147816f00be040414a85c30b8a0af45848bcf0482076482d83911fa2088c18487df08d63b441bc428f82de040414a82bd051e170c45180b685a30b4409b830885830b0440a42959962040415e859f062e05bc4518a17101a075402f820109d60a54354896d1fa20a9c05a83bb043e3b040f98b1d0b5a32c40b78391173e378407088cd1f9a1b2c4b543bb877602da14ac59f062e075420d8f1304122f3c276829507f6378427bc46b1c6513ae0b782bd062e32c4100810100be09044758f13179e0a3c0d484ed09d60fea276cec10f6513ae235845d1f063b04774432184d602da10dc4f71d5d0406190841d0586017c0b788a309da086c1c8810108d2088c10f8d4d1dda423c76987a70bc20fe45e7860f0eed04060b788a300be0b0c190841d09da086c15a8cb1020206ac354893512da208c35d88a4820332c4333816f1146017c1618321083a13b410d823b03b213ac49a810089d73b344cb849709463b4c22e8f9a86b70d6c62c421b816a02cc18b8e7101ea2ddc27585631bc22d8410d446188c21f3a276c2b5064210741618cb100be02d4059816f1146015c12088eb1e263394275872503863162275ca870195) (q (ReplayFast.packedGroup 6 0x143643288a887570eac31f86470a1a1092573cd7d077e3642564c87f1cf21fc2288c31505ee1442562d03503e52afe6f085318a62278a55ac3e500c12a9e1bb89871fe902f655383e50672125c8168417006e2fe405e4aa78c9a41ea1a7c033069d2a6e08c83b895130c4446440ed81da3ae2511ca230765067631b82930ab9038e071819c87a30f447624a8780760f947b341b5836a357a0cdc4c300ae066c11f4a7f806e392a0dacdbd14fe34b467081b5150e36c41b98dbf17ae36dc29c84d8950f29fc6968ce1036a015c11f81bf077a36e46df900714f929fe6af8dbd14fe14e46df4a7f9b7e357c53f83731b6e13f46708dbd038609bc5eb4a7f99c2357c6de81c3097a015c6d881050d621ae473d83511b6e2b946d94a6d8b3e3bc2533c1cd004512464ad826f0d5e12448284a27984a289c5fd4a5f80ce29747ac8f4e916f22dc423441994be1062532c7691185297e7b58b6a807b0b0c01e4a519dbe293a014c637005110661818856807b0ad420c803c949715cc3d742c189860b02515c5e31cf928965ea87e093f324bc19849e99ad62f045328d6293c7073c01149d7961a29824e7ccab0c29271e1518b76935f00c45338406932f06cc011498d94be3d64568498b88361f824c3c785004525d601b8ea88c5f051c317886292d7042c7814969848240045ea492b937624aa4b3c59f1ef524fe32c898b02b23c7a107c0e5041d0ca66e99053065124de0308c2e917b015c1538393105e185c4b688bc926b0bf4792402b87a2406a00cc0190056036a256c4ad004e0dc2497c86b1d2524b6103883d060d24062ce8bb891f3087c11181df061123d61868d6c91d7358c0df8cc48ec723ac46845b799a235f401a8165006e1bb401185b7020a1ad422f8681008e016405180b50166052c05f8bcb03221d8c2c548598ca20a4c2af440780623372027c407009d215e237814690830ef40df40a1808202822d2c4010b491a6642088590d32215a2eac92d0ba923ae46a88c1139e2322474c46f0c39233e41788cd97b6236a463c6371ef923161f083e506f122ee56688da916b14240f7462f98ce23e4649461780ae2362220c62f153903de3308617088232ea027c04f01ed22be26a800c915716743ae48a991ea112c47f42598a7209621fbc3f506ee0fda411c05710c50bae1758822914f100c6ab460d9a4a183210dc6151db2086a452c887118e185244ec46f0289185e31c86410c2d226e16786a88c67130c319895a9133184c43c45898b9a3dd42c4489589b60d32447c6110ccd21e6776837890db0e4c7704869962a39c242fc85f089e113443648679302329242fc8ff08a6219a16ec61505ba187242ec497173120c64748e709053109420942af80ba0aba0c5c18b1c1d209e2bd8b54904b11741b68378855f0abc82f855c9047233c1768862897312e468e84bf1a3d12e625e84b9096e3482410ce291a1e09ec6da45e99fe63ad40f885e90869205671088311c5d086610c8ba6901f0c3418284690bc6322a1cdc8650735203622289608fbf281461747c38f8605fc40447c38c0a2132053c159014d1ede3e187b6875700941d58e0288ff285c23f47bb80ae23723dcc27718411e8e1208a8917a91e760cf8f948f3309045ea83190ca118160c18da28abb18142ae479597e62f4c13d8ba48efb11d423c847b12e91dde00d879313ad1dc627081b0817b036c80d80bc8e8f015c72d473d9692372217bc2f7157d1c962538dd68e2b064c5df471182e236522e8c0470ba117d60b88d28812301540484447831e3302006c3c100190a3e2fa828f088d1c0e03d80aa873723fc47a844b10cd0136365839b009913ce0b4817109e51be63cf814485d70bd4175887285ef0bac17b893e8dd3034c068802c817b02f42094239848208e45ea40c984d609a40648eb884f309e466146e584961ffa365c6e50d96300413f8c128dcb312c370cc5d17fd109631b84248d9709f41408c6e822f09ac08b82688d7b38d415b8a908d5301741334111822201d202dc04500b519fe0d087708cfb1dc40d842f385e6379a33ccd8b06a2367a32bc13902662692326c0171c35139e2738ac91a09190e7028e411a6d181618a82668bdb272c0a0445788ae40a22f3c1650f2917565988d12890f39dc40744579d8e115a04dcbe30136027c1a44457890e1eac24b84568b6319742d842338322068c1198c748b6b24dc1768876890f3b1c3d58747090e08da2b0c43f204514fe42e84188a63066433742a589ee036c36b80c105490fce69f8f72813b1afc0a483f28133026404e451194fe28aa27bc01513c513ce03a86d089d71b5c15244e795923a5a26ecccd1bd111866d28968888f2254223888c8883178c2af443b8baa337c68d82771b75109631f86470c96334a20dc4f304d50fee68889168777328c64683c318ed0ece0358a2485630ac449043a980ae2cba1adc41719ce104a1a3c60b0b250d161a28416864300cc53642fb82e2332a170c84d056e259a16ec5e306090b6e2bb857f09650b462ad83b2859b078425942c789861af466e42a98552342a160c51119b90a8e3d582a2855f0174135410787de041a14ecce3053a0abc6bb42a392920d1c4fc84df05450af613a8cc2855f0a0466342a180ba09b214ecce31ac10a3e264844d088108062cf820083ab17042aa81d484ab) (ReplayFast.packedGroup 6 0x27f2389c06513b502c603280b08e0301944e546af80ca23da2aac0650aa91a7603287c08093019402440dd80ca037234dc065137119fe03289b0818f0194063466f80ca1d9a328c0651349193e032876c8c9701943a1464580ca1c4a05fc065017d1326032865082ef01940bb428f851e295c264898508a2260a2adc06520be156a2b6c56d037518f61398c448bf70a040dd459785da05ca29ec065076607ca298c17f015d03260648ee28a2334c439e44bb8ed23c4a257cf5109f111062c784f108810c5e00a8025062d08be0328b4900aa1e1415f8de1045e1b5a18cc701012505be3c781ce8127024c5a48f79033e05bc0ed858a862f19fc3de4315882a21a2113c4150b3a3ee20fdc4f114a106f600b82611c85069610384af1151021e0328087047a165a0cdc5590b0605f63a8900082e731ac600817d18be05cc636837306ee2e146318c69026206cc0dc805b183105f66008c2518d605f463680570a72070c1a8810518c21ac427186330d7225ac631417d983231b4612805718d606f429c835118c230040cd8c630716319c1c0863306ea222c2d28bbe82eb0f140dd4173844631ac6008c2500ae05cc62f8c6d038606fc08283bd14fa401c63341738726309402b817506ee23ec634814702e6218c633844f07c6239a0bacc25214a31b20b9c1bb18da31a430e8902825f09f41388bfc814f05ec097869b0d3a1a4472380a701f505b66088bfb0a72303a071c4151df9019633781990046073c07180650c9e05d418b82bf20023a9c1ca816586e60e3208dc17d156e2062071c16d00ca046c0b283dd07ca1f3c1f1863d0c8a18548178173157e038c327864b092a143208dc02303f6019419c849b202205cc322831502ea18f418b811b034a18541348ab10a21046e0fd80650672127c24c90110c8a0c54327863d0c960c64111821f06ee07cc08d84f7176107ee032833909320c640718cfd062a2f547338f24834b0ddc03240e393ce287c4ee8a9700ca3dac13d8ac080cb19bc52e80e3054e0c5c2fd8d5100ca19bc50584d703f612ec18b8a1f03720414357866d204a13e2071c065157607ec4d581f5141612ec33783150632287c10f82230372041481886b115561ae452640658a620c6418a80652062282c33781bd00ae07ec25d8317057e16ac0b285c301c6274c5298b3f135e06fc50881231cfe2d92071ca0b0cde06f402b84d703f612ec29c84f90ea61d3c35b86b9047e28da032c66f01c6268450d80650e961d340d28a5280cb19bc0718a1b044e019456c8a0b037a015c26b81fb09760c5c18c82bf0b5613e429e821f105622fc35d861681c7019418b82bf0cde282c26b81fb047e1abc33686ad1c9e2b640de84bb0b5613e429e821f035e185c55686bb01c5019656c8a0b0cde06f40cc81cf150226d451488a3044e019256cc2a70a610196032803f15c129760cc89e28fff0bb43ff4a379cf628da526c9af202a297206bc03707c2035a505ca0b13ba2b645b88a4d02ca224c1398ae896e329345b88a0b13ba09ec56c40d78c9a035a338c0a301010fc63388c16876b0ed427b813f07e12efe6348c65077e06fa5d8c7850f9d2a3e2e18bc694f30de41c7908e88db0aec5478d24801b2fec19c83dd1862424c616901903762bdc1ce8c33182a135c61a8189001a0dcc6154467a126125c53c402788da119c300401d804e0072076c0fd01d904c6261813094cb0644532496b898239ea224c44912d52b1e18a8c3a925f11345d8419d8c8e06723e1c2bb00451c46196892e8c0b18143e1435ba05a0d6a217ce6b085d0a960b9871084030c5c1004233863208ca00cc0190549007600e8ac68df303f437c4b63856603fa4b1c19116c511864b184609773006c6454bb58af6322a44ec1850f0a0c0c44e420d9e4608325d8c1811e912ebe07e8aa6975b088c4414ba5966a0e4c01086630c2a15dc3d74b9980760f6477c4b95981a304c1e08c08917b090422f409b880a026a286c05710c6143445e4b8d884a1e4c20e4b5583223fcc8188cfe96870fcc1794b1d81261cf258ac7ab13c52c36049876e9613103c20684df06952b4e58e834288970ef474e42e584460b9410f41bb837632621bdc217037d06ee5ca8c1306c631e465284c10376327c1bd8ca70262321c0dd8ca51826085c651836318f206fc1a8848918fe10041c0888a86f73294609821706c631e401a8ca30982028c01181b3186e33740df8d170a722c320ddcb15194a304c10b836318f200d465184c115a62c741a1837b072a028c22581ba8c670e043354363972a0d8c584444b8a7230da1b1cc13194a265c4ad86ad1ca2085c65184bd06c504c6033895b026213f410b89af089618ca58ec4bd0e12394435b8755073e13d473d4b1586ea321a0cbc4c1032d2c3635884531e112b4e5698c7f161a329401181b3182614dc58a826f17292c5665284fd16130dcc6434ad39612328c60984bd186e015c58a8b9518f2075c3568e5115a6329258acb9519322c246098ca3186e015c0eb81bf0d5e19b47d083bd1612328c60984bd0a6e307426b900709f12c266518b0918252c366a78c789613070c61b4afb86ea187a569c373190e0d8e27e8067135e18cc1b183770896327a448c27303691e2e448878b06a22b4a454c14710c5224e1f38b2290cb155c45348298da220a2005c00b1125))) (q (q (ReplayFast.packedGroup 6 0x18c40a8815b0c4e130c10b895b16020cac73d416786be397c53a413b88ee11d409285fd08b1035e008899d01ae3dac4de411d8aa202ec10e40d793a20d444e489ad00ae2754008899d07ce274429c819713860dd44e6847b137e395c0238381077e3ebc1c989728023035c4ce80d7023a27144ea801102ea0ddc22a89cc823b035c4d180d700220f6401d89d502ea11dc23a837306ee270c4e6835d0bee1c14397827b08b226cc09184728023004408e813b01ae27544e8817508aa0d4472b413b81ae273208ec0d71379004606b837513aa270c27e835d1ca21d544ce80d71392268c06b89d502ea1c6c00889b681af05d40b384bf01ae04740198e2d06621b1c378872f1c7604ec5968375169504ee06b811d02ea059c25f86c708ee11d409d837513f60f54599898308ca29fa09dc033097e0cc4378872f1c761bac3a68a47050609ec5798ad70f0e2a2c1628fcb1519047608e813b06ee0dcc59c83a713f60f6418d8b32874f04ec08e80d702ce05d41d38b2d112e1c643968e3b06ee2ce21d3c3730275096623d84750efa0e9c4b8413b823a2bfc06b816702ea28c409d8b0308aa1b5209dc375161638ec397875b05061d6413d8aef150a2a2c565411d81ae05d40b384bf0c6211ec0a8815b0c4e13f41a187091ca21a0c35b8755023a28c410b8b0112b60cac289411d86ee11ec1a187050e5e38ec33988971696291c23d83430e121a0c018821714ea281c0918b9881af059c0ba847b0782035c08e8b5316160dcc523813b1671047606b816702ea04741bb825906ea2bfa12cc47b146204ee25f82171d090476318847b02a2056c3138033023a0dd45998343197a0964384832b0d6e0414521411d842e290a06bc17502ce12fc1e283d1098a035c23d837515fe1c1c02b8aa281af0f44262817502ce12fc23d80331c5a035c1ba813b0f3d035e08e89ff01ae11bc23d847708ea0dd41c88463165a204c446807b0e0d035e08e847708ea264c232839101ad04ee1e884c5023a0ef420b840314fe00dc09d81350e4e194402c411d88f611dc23a811d12f513161e283c1077a05d40b38b0b09a200cc716902716950f462b78174878b05d42b7816702ea12fc1e0847b06ee0dcc52383d116710f061de817502ce12fc23d85f7078a0f04262831b16060dcc51e83d1165913161e285f7097e11ec583837314860f44599431b82ce05d42fb843f097e11ec18d87ff10d2277c1b984c490d311ec1b99013093628fc51a83d1163d1ffe57c886906f10c6e2fb84bf0636409c4f9431b86e611ec18d879f93be13164fd83d1842e1c1a18dc47b0076404c24d849f07a2100c18d8a390e0e015c510431b88f600c410b8707167a00fc5378a7f008a1bb482c879f157d059e0b38b1706e62d045b68a55157a1ab4728835e82cf2d6c0ba84c50ffe2c9c18d8b51080221a45a081670d8d21a620083810ef90c6e0ba84c507861b1c44b8b410ce60dd4378831b16cd1ffe1a88b6c8dab0dd458546c786be39bc53046c1838606fa268c3c5140d05d60ba8b78832f065c1ae42598686065e363896a82eb296c23d89d9042e00c40ba80a3197a2d140cb83731635065e0ba8b73158614e401181b30146276401882170986337435886d504b2089405980b500aa1b040cb8b2b15262d7c1c885d082eb05d45b941b9836604c20bac9d902ea2c6c1bb837316d22d1409881b30372016c53d417593b200c410b847b02ea2da41ba8ad3168905d64ec8e2b0d6a1bcc18e817506a23a44595403f89aa11ec23c81b9007e3374268831e8d830d445b9413d827a296235dc46b08ca21a420b45ed8ffe1fc20bfc17f0e6e1ce43488e471f250c660ac8530856706143c285ec8397107c6b34195908e0e4c0fc890d12a2065445b8953039621dc0308179129e107c5028440839706540e588d312a622dc1c98951004608bc44e84f10b0a25542b58de48397254c45b839312a2211c02b894f030211020cac94f0632234c1c989510cbe015c423807d0e6e1b0435d88ad09ea0acc0ca81ca8d770e4c4a888470cbe015c4798aaf0d76253451d892491e7211c15382ab124a28ec3ce82a3129a105c47989428633253c423839312a2197c03e87370d2234644928b63115a067c15d831893730bb4729454380ae143c2a1462f840e18ba160cc970582302a4daccd11b2e2f2c6c981311b1926c61208d5917a914460d1851084370084753821a8ceb19d40e7442388462e224d5cbff037609ec61c49a590c605ec3fb49a1992606ec1e08c88930b04c45ff446d96fa2dec0dc8b9080cb0194236486580ca2192393c0650e4d252e0328a229207019465f465780ca195a1d9c065076503de03280f690b3019442c489580ca2252157c065055d226e032889a914f0194453460d80ca183236cc0650db113b603284ec8d53019435445ed80ca17b21a3c065068d0b4603282d086b701941ad41d580ca0752150c065054123ee0328bf480bb019402e413780ca04da47bc0651d810406032810084930194124450380ca140a473c0651d3122fe032894a915301946ff482b80ca37823ecc06519a50c2e032830a800f0194003409580ca02523e0c06519cd1db60328d2e8ecf019469245d180ca17423a9c06514311a9e03286a6891b019424644db80ca136a3a1c0650fb1164e03285928abf01942af473d80ca) (ReplayFast.packedGroup 6 0x14cc7df891d066e09043c68b2f184609040ab40db81b63efc12086410c7203bc04780210bde048c0e784e1008a11bc74f896f0f1a28043778197165e15cc6f185790ed23a2c1bc41978f1a358c6b58d411782370c4c640db88de03bc04780db0afe2e941ca40db811e1934077846f1f7e065c74f82410c8e036c84589f5041239ac5b782bf0b86117a104cf4301dd065e7df824101de00dc0abcb23185d051661287b917f503be5b5846f01de065c0a2808f0fce3ccc5ea8af681df055c30e81390266023c01080ef0c9a1d0a077cf1501de0eca0f6c7151c85055e04781570729065e2378197166a39a20cbcfbf08de023c4748301072a3b1c74d8eb51d4e0de20bace9b0729054633089ce828b05d4474830302a20514011846f0fce065c0b18dc50479065e0a18dc5163105d64748151057e023c0ab830317aa0c040a287e10f0e0a4c1488c2f02a20514047841f0842056e753824c82af3f6479941518046023c0a885bd02b6065c0ab846f0cc200840ba821a82af3f6401182bb0cc2055c24d826911d212d40cb8f3502b610640a885bd028a06cc04780950fc2048c4ca81ed1d6a015c46d85390412260441089af1a4107b627789b0832f3f64047815b0832008c330815705760514800855f1449056e5b581510b7a19840ab8023011e008459d815b12d209043b3864b0bba177c288417583461b620adc66102ae008c15d808f02b61934133415b828a1f820abc5e3207d05463ae846f1db10516474808f0cae3eba077c0431f5d035e47e8c30811f11bc047841902a202cc011805300aa023c20c8145030a261c3e9875301de1f1433f80e11db241ec1c8815701c2008c02989e30f56102c389829901ae2eaa0abcda7032d05160c280fd08de0512047c46f030a023c07e8145930e0512047c391011d035e02b83930c2e06bc40f865f11b5023e0ad830304820c0402b837906b23ad47898617035e060404786530916035c399408f82b60e4c181830106f23ad41208f13035e015c436811d02ae04cc0c281750c162294047817701c2233415389cf165d05d61bc818507261854264850302ea128424c836f091a07b43b1859f0b0e014c37441ed8b3a16a42c38b2f057e0f9c5a3417582ea16742d48425165e0afc2bf8b4c82eb1d8c61f85a306e215fc27b415b82ae061401180531a0e04cc059867f0606015406d817701c2056c0cb830102460de475a8174832f0e4c15388ce82eb0ef44f48b2f02cf269c2bd8ef082b7008c02981851a0e0c0418183791d6a1e320abc46f0f9e1f1c4c38151832204ee3c687b0823b015c3d840ef9ed61aac80840d78e1617ca061cb09069100fe33285790726008452540118a5a115a004c0c30012035c23d847708ea059c0088977111a00fc19783bd0722204c03d80ef03da11c42f789fb0e0e284a01fc009002211dc23a8167111a035c23d89770722204c03d815102b618c4313838f131e0cac0df80c313bd00460088375018600fc06b401182ea0e4c29b81670186002406b847b08ee11e423a838f110a204403d81970276004418e83210dd6124c38b83a113fd004609d847b08ea059c0ba838f110a035c1c9881100f6065c10e8537018600442b3862d02ae0544313811d0d4225ea08ecff3002217bc28a8fb30eaa27b438b811d13fd04ee0ba847b071e11d40b3888501ae0e4c408807b11c208743be80c304b227c418d897b0cc60bfc3c3894113da3bd4506825f027624c44fb85a901ea2dbc2ea431b88f611d40b388850c5a055c0a886271cd905d60ba847b08ea0e444a2421d8186035c0928a0682eb05d41b2839482eb0024196837882cf05d41c7812308ee11d40f6837508ca11bc4c789930186035c004803313f6284c287816683db0024196837901df05d41b280ee832f284c061c0ef01860024196819700c211941bc419781de030c008847908ea0fb41ed83e7086a10dc31f81691f72255a077c47708ea257a061c31f06ea004423d847708ea08740778977032e24c418d885503da167482180610696278408a8beb01b21984061873c863711d4077847b032e24c423b897706da0874008831b112621541558ae302762baa18dc47b08ea215423d84750fca07b42ce80370c4507b623a847b12f200442b381510c4e174a0cbc21d032e004473881ed1126285a0f6c21d01de065c0f640ef843a004423b8475070203bc1b28a3316ee24ca077c01101de0d9451940ef87020dd410e831b06ca0e0410e831f08ee11d43f58369205a104c0b4816101de19ba18dc0110ace11dc0a8862708ea102c77e840d0c7e05a421c831a863f0dd4008856708ee0544313847507b60f9c10e8e6302ea0e04071840b081a18fc0b4843912660c6e4c885d310b5087675d8ec8832f00441ba8aed0d7e11dc23c8475032e3fcc759838116ee26220cbc01114660d940bac47b08ea251209dc3510013035c004837300223dac01fc9fb142605d44ef40099622002400889f307ce2c1a004cb1701ae00243598a31132e256a004c72f162e035c09d8af914621354551805708f611e401881d70d5a1ad437b8681063e002433884b70062085c01f8a6920b227ca09dc1971616035c0088b1702762bbc18d8633043a182c30784da8637065c1bc421d80222fac3194197962e035c1ba8a3115fe05d623d83431ca21d5438486b70d06)) (q (ReplayFast.packedGroup 6 0x24820e1c1c3097a12ba121c27904860ddc62642439706090c6118c5911460d4462742799846015c62c82a1189a0d4462a8c4f04f20de2150cbff184631640e18b8318ae316c098837318a109e65ff827915ca0fc40df427995ca09e2121c1b3048631340198c5b18b22ffc10b839f06a21ac462786b9039e2b946118b2918a109e6735804706ea0e043198c57069216941df8c528487316c1b9837718a2315c01181b3130908462b781ba815302a473f843a837b1ecc121415380ae237a09ec28304f1032e0a981bd027a008c15383930c9a073c02282231f5e016417e8daf00721f2c06582111ce203d42008389083e3ac409b83f882a70a9c0118ff7054203c47a083930c9a399c09e841d054e008c15881bd0366009c7d780590f5a00e42548f6904ae112c0a98c7285633ddc0c942a1827a36ba114c2b1108506f6153813d1b5e008c0e78cb903320fec1c98e8301122cbc02b8605015e1a14366822903a21e320cdd059039d04f6332839300420a9c3928cf71dea152429187b3027a066c27b87ac83370a9c7fb8023033603c409e872519ee0e4c01086650a92148c3d990550a4e2cd41c386bb028e27d417e8a590f0e0d6a0cdc2a70cca3bd459a808f004504f63328ef5054e2cd4011808f0e4a0a9c67b8393004219942a485230f663fdc82a8027027a066c7388416827b0a9c7fb802301e233dc1c986650a922cd4013849b0996073c3268faf1cce19dc0de8a2d027906f62a482a71fee008c0788af50a4e3bd41c98021024609b450781bd0fb90a4e09f8d54851f039c1fe40d3830a051c06986f884d33ccc2558ba484c300cc26086b50d621a0437986b90bb21cc42298ad084b31ccc39c86df1c8e0b2c0aa80ae843b2bec1ca421b87222c52101c20300d107ee2018416837b0b140e981bd183e00b401786c883f30a3c70641ad80820e320c9c3931245057e68a81bf1c21054e13281be821b0c24710830c81bf005c32440d9844618ba06ac0371f5e195c06a40cd870a0282062cb9d11d5027630087cc807b00f40af8161105500f62ac8017007a17fc15082910bc605dc16c8cfb004500f60b8816b1055005e0a98613007a15e4307860b002e26ec0628027176a0272062c559059e2c4c0128a64813b087c1208936802f00f42bc86130c162ed40a985590c1e1afc559826b029234ec00b801f112a393463d403d82a6156401e809d0b0e0afc465409d8ab200f4135801f14c60b3c0a986130c1e182c0c9857f013a037c15f89e309761dc201ec03d02ae0a6c14989e2807b03340a9860f0c1615640c9803d01be03642c38783018a1a7445e40d981be054c2ac8b610c2615fc1db80d9021a156413680250dcd043617f82cf04820b141db8d9315ce3522062c15305fe2bb4086403d819a054c30785590c1607e401e80c505fe0b0c1208eea818b191c136801f018a06b4796403d8ab2064c06d877b007907e62ac8b6103f20a4441541f980aa03340a986130ab2064c65c806903f21e0c2bf84cb169a0edc7b380d7116d07e60348d6707261294597868b059e0cda066c5a902ae054c50b8e630f0e184c2ac80cd03f20ee41c5854683f3054c2ac860f0c16285c26d85a902ae064c2bf87830cd505d620e8bb5082d054e305860f03f207ec307861302a60e4c0fc860b0ab2064c0ba87830ed2086c5da85c3082e0a8c0658949062a138474585468437107420f88ef09b619aa0fdc9bb03f507e62ac8b6102a62acc415415382a605d62bf8579083d054e06f861306f2183c30585590326054c0ba81f9043626ea0fcc1930ab2182c307861301be0de40a9817503f2086e3a8839483f307ec0a9c5590c9a09aa06fc55901be09a40a981570536183c305885913c5054e0a981f8841333a46ed8ddf17b204c46ea41538ab2132c30781930f5d037e06f80170996393406f826105fe0b3c26580270326159c2bd83e3002e0dcc1d5878d134a266c0a941f98ab2132c0c9820881bf07e42ac84cb0326037c104c7830729037e2ac826b059e132c0c980de83f3156413582cf0996064c3a880df82ae0dcc06f41ad89c206b20bac78306ce27920a9c8d511b2054c46e40ef872600843a840db844a07e43b44027804e008a047c1cf008a1dc2013c08f01b6009c077857b02ea369c1038daf03f710742d48156801300247db41f180123dfa0e5c0090d490576004815c832f002435141759b4e081c5ce841d0fea055e307860b0991023e0ba815701de036c2bd808f1f7e2cbc30288d911b6110446e417581de036c2bd8fbf00ae2cbc0ab808f1572159c46c88db03f620ba0abc0271e65036e0138f3308de009c7df80ef011e055c0cb8175039607c4180860f0412036c42c81cd0a7e30ba104cb2f15722a5454f88d883e3055c42b41cb839603ba0bac15708de03bc0ba81cb8c16051a0bac46f0cc228ac077802709921db44dd859b0b3a073c02281b11f7e023c53b8174832f023c733878d032e009c7df80ef03e2177c7b285931b4d065e41e891c82af023c4ba40db965e072a013c0ef011e008406d852f0a560b6c0ab84f708de009c23e8f6b0dcd009e077808f0042155c3c185331f7e009c48e833709963c5478c86e6804f009c74f878682af036c0ab852b0a663efc0cb8fdb10ad065e0778559011e176c326826c82af03bc047802101b614bc29582db0f22) (ReplayFast.packedGroup 6 0xc5e19689f8862b24ac2644307840a2632182c6470c190b960368902857b05c4432429f832213b208ec82d023a1d0214dc55d05360b4a144c27517f9094664d8c77077e3232127c38b0dc506f61838027060906e632782e4830b14b414f41758fda0a8415e8cd882cb05c45d041499d8612a47174147972e088a004c0e500110506330860b0af21dda090cf33010903a61b68bd4810b054c0a081ae805f0ba45d6400580c2061405840038e220e341bb802f0e220e340018b5d000a0d6c1b98339093e40646558499092e2ee43e489e3072202d4059802300a60d2c3e9902d082e094418a88a903620c5c1c1830d03710016388838d16ba4064001802f082a0f346558175000a10d401180850726278c05a8053031e1f4c0d2821f049e026605980b513c601743eb8abf05320c2a042d0190f920d0c1c881651401001638883730719000e5ae80e9005e1c441c680051cce008475389010c761c441c680051cce00bc02c864d0b8a170c0a38003029202143288b9f024237641844085800a061c001c711071a170c002814701d200bc7538059132e1f0c2d580850e220e34074802f000a399c0108ea71202105c1ce8003209e02647ca852b066624d44b4800c810b1c441c681470ca218641b181bd006205b46078c09180a30445ca8c0d0972153426a808505110016388838d005e008c0298377016a001401387d30ee60c3a002c711071a170c1bb8147016602d42e280e900061f0c0a4821f113600141848ff3049f1c441c68363049e00c40de424f82da013e0058c0c800b02d40598711071a170c1bb81470f8617140a4821f113616f41ce80e9000a18543f382ff0a122f3c47390310a7a00940278363037a00c46078c09180a304460688af180d06f65bd827b1701052616e830c828f18740a38223034903a601181490e220e341e690930936119c001802f037a19341dc85c30b8a221c1bb809906e60e54312864101d106f6388838d0292424c24f849b079a00bc02980b50166031c4538a9b02ed05263e181490e220e345228f82834b220c18680fc8133193400dc02101320e52001c711071a0e4c01087252002148c00181a50b02006c1eb41a58c8219941c985c321260f34326849b07720ddc44383730a8e03a60d28f1d0611000e80087c3037a000c294839317f6399c40a8240800706f4388838d2002149c32387c30e4a03a433283930a6e000c2d5803116fa11b45c58b9109ae12f427c874b0e2e1934135826715b6152c24d85c706720ef41ee824f1cce0e8c5c789ef084506f6388838d2002148c392839300421994017839f00622e041d08581099606f21d0c5c304f60d8a1cfc711071a40042918529072619945fd8a011cce2bd417282230f5a061c1848b9f0ca106f60de8e4c871b21ac601405b883a016a1aec55b077107de29485271f0107b67f587391c8e14c40ac881e8283047430b82b70caa3d6a08ec7bb0282185c0f6838d00ae0e4c46d811d0302342439b869100461e1479d882a83db1964011824100ae028c7b888c90576167c7bd89688283015c43182f90bde185c18681f702e60a9c155897f169e23242cf803703d900663dd805711b2015c00c87790e76293c417401980ae0e840a0801910c505063cd882e8033008c15f839f054e0db41d783a102c605ac00c814102860ba421f90408033008c1d7819f1692015c3d0835d0b62163401b80188743054c1cfcf3506db0e7c1c1802306da2ae40d782bb06e2039430b82a700ae236c32f8f36873f0e0c1c6c0570fed0db630b82a700ae0db47ad81ae87171cec7f6438380ae0e0c417438984362d1a1c2c0bf0b150e0e1c180e50726015c15588cc87070904011834106e3015c464436d8cb6236a164c46b0671097e2eb825f05de0b221afc56b210d0d76482874484333da43f040fd843203f41a4c3e907de406406c40fd81fa08641f583e5004606cc1038cf51bee37e46fd8d7117be37d429c8b36868740041ca41b986ee0cda07ec0fd06ee036207ec349037208641ee80fd14023a9c0218395166a3fdc12681a50ecd03f610c83dd0692008c02980d30c3a0f3401c80fd06e6088c67f834286b719d402f434984320d241f28172869308640b983ef19ea37ec1408208837306e401c83730722059402c41b987060ddc1c8834904320f946fa805f1bf22f7c6f781b919e90d261bb81a5844609040d243438a1a069219bc22303490cbe261849084571c342b4421982e6018407e8aa700723aa210ac0fd0f0a3fd20d6c2150431059602381ac813302640b24035806a1cc20aec15d0d9e08aa195c06104850c964418d528643107c104431f8726185c0d7896d1ddd0ace3c280b3084e0aca108c585042109fe13f81ba863b211c155892484130c7401181b304110c764f18ce91b9637746ef8d6700ae22e45048351020a37443588ae50d7225ac6ea405b9ace016c45c821b063d016e674805b1b96377c6b381f51172041435886b913c6377418f8b290639016e10481b300b60c9218fc209168d0c765728dd4863714e468140938f2e024a188ce490a6103ce33080f2861f20cc0a34303979640643f98a8716fd02e605c895a81870e240614301838a15b471a42d98b8a199a169c4c905a61aba161c28303750ac60c287d285430a044484229845224f2104c37706e6082213cc311061e)))) (q (q (ReplayFast.packedGroup 6 0x16bc0f0834305c5044e1848b4281c7044c0718391002a064401180b3016a222c0a1894b070a091a071c015032200f40d280230b32162c039813b09c60504071413b80e2278a089c071007a06941c44071802a0644011805300aa0a9c53382bb038201c4111811305fa40c408387d4822700f40d28023002a0a9c53382bb038201c411181f5053e1bbc2e083bd0b5606cc05980b50d4e0c2400182d709b6057c22f825719ba06fc53e8e0e80e302cc05a85ff007a1f4408381130686081c18f8144802b00543b9813a802b008c01e81a500e22fac1c8866b08be015c00a82a70576087c18f4015807a01c45f583910cd6280c0118055016602d405881a500a61c346ac816f1382162c0ab8015056207e20b7c03d00462fac02981b113c5055e1ba801502223ba2038c21f00e103665e280d397ce14e45f44071804603642cc858b0b3a055c038836f105603d40b780d3016602d42ff803d0366028c516878d1d560a9c18f814a8423360c66480b91789034e011805308d6034a0b7c0b3016a17fc01e81a504220b7c0b78e6b043620940ea4211843e0d820b7c22111060bca0abc023007a069402a84f3081e05061e9837881b3008c02980b3016a03643c2814100ea1daa0a0c0230f0a20ac0298055016602d457881410f66050c38987d482870aec0d3822a82830dbc011878500a602d43b540ed910605ca06cc0b3016a1a9c01e821f005e0c34633403d8046015401e857b1e8615cc2bc80b3016a009c35380d901da0844305817281db02d4059802300aa014c01386a7007a15ec2bc85731e8603641c8866107261f040a0861302e60bac63d80ed0b262c8c0b741418722008c02a803d0af63d0c330802706f2186c00b81bd028606443e8850b0281050e17885eb095a16ba06cc76f1132088a01ec14302ae299c011803d057e2cc406c860f0c1609443b985770afe2c740fa80b3016a009c35385ef083a2d740d98c2f0fbe01a416084fb13c9094659880b3016a009c3538393083a369c3ef88da81b302cc05a80270d4e11a420e80d882af050c2bf8577016602d401386a700460e4c1c8846904a21dbc111821f039e21e43c7901904860ad40ab4251828615fc1778b2f04a2037c10342ef816602d401386a7048509466d78b2f1ce21ea20a1c02710ba008c02a8f43016602d4353805307220d2c20f8c7a800f0e440118053016602d41a58143000d054e1c9805711b6208c3dd81530c2e11442788c9a834b0bbc0118055099639341bb8f6b04a20bec14f821f061e069217dc02300aa132c1c88e4d04a20d24533837306ee3dac02980b5072619242c182bf0cce12c42a984eb16de0bec28187d303b6351a128c02300aa014c1bb8f6b20c229141b98cff20320942177c02300aa29141b9837720323dac02984a719fe0946011805500a602d43e9839300171f7c0058c92848f0e4c3ef8f5682870e4444584df02d2050c80c8a45081d050e26f8391111605a425380230f0a011c02a8119028612845e18378828711c41e983df081d046e0a18487004e2b2408d8e350d7a373c54a8f5282370ef4177811b048e094424442ef8286121c0138ac91112373a123c143090e009c5648247089e373a123c5b90286121c2bc85ab048e008402b8c9d193614e425b85150eae19b427c84cf09aa192c1e887b518f909460a18487004e2b2424e8dcf089e2224606901903761f9c0a8861d04f6019462141438ade06ec1de81430bde2f546e7860507b625b422682ef0e3a324c1cb83d9065a170c1288243091e0e5c7f983bd193a14e476d8e211ce1046e6e78397038a2a441ed8487004e046c56481c5089e12140e280271592113c5ea9027072e2a4439b87350e3e3a3c1e389b90ace0f6418083dd8bc60bfc65d43db889a15bc7d3892e87b32424372893a87af09cc62343d590320aac43843d18f22192a1e2c57301b6192a1e0cbfb037e309a1dfcb55211d0ede03c8194875f18843158544842b014c02a898701660854158867f01210eae30b9067035d0e9e023889484230bac2f18882828717bc10840778cc201da089c46b0286044c8444239843e08e20fbc1f70abd0bbe2b785d705de29aa1d1c51d0cbe3eb2131cbed1b5d07de13381f70d5107ce254826303e5035632680d4870314e4105c05711b5007e690836b07020dcc1c08e37003e06ec7d783e5016638a41c0803917ee007c1d1802303660e9c091820a874f03740dd43a3816a2802105c20b135d0e860bb80c715350e0600f83811f5e06ea1c0cbf71c2a007c71b80a31c7a008c05980b500aa368410581d70d6a1a041a88e1d074218cc1c084a1094e2f0c00343a187422fda00fc1bb1c6e011c70e801f1c7a0d4483d8e1487432c04714436b89861c3a16dc2bb08390ad66a183a1004e0e4c6d782b515ba11a42d3906105b60e8c05980b506f21a9c1b588be87473dac3ef43a18b5236ba1cfc41d04110e767c88fce851318048404281935606ec1408288871b32dc799428f889218a4147438b83f620aa150c38106f1065e0cb873e84ff00b40d087bc84c32cc4815412b854204aa0d6c1ad0b2104f609e8cee813b0f4c04e4205840a0982066c0b30199007613f86e0802b005400e436d8e220e32079c57b01e50af61e782bc83ef0e4c0fb436380ae01ec0bd8e8884773b6411d42a582c20a921a1c361101d) (q (ReplayFast.packedGroup 6 0x2e419886f50d0602040008063024600b40f588b500ba16bc171882b0da2105c1a1841c817302d4059802300aa0e4401e807f004a0e4c002805711b601be1de8417205a01bc20986170e4206ba01ec0250726001402b88db005e00cc05a80b300460154029800709ce06cc051803d0172018c04086810d6a04145ba40b9832200b41c280c700f100f602b80330322028c19886f50d060204031802d11f606a2002c02f000a00f401181b31b2e0dec668403d816a02cc0118055072200f403fcca90ba100f605a80b3004601540298007002a00f41e583e108d6009403f8bed16ee0b6c1a18d6c80ff02d4059802300aa014c0038015007a0f8423583751a9a009403f8daf057e0c9203fc8830686309201ec02f0066001c273800506621bc43a486f50d0602d4059802300aa014c00a843f072206441c980a3032a254420f8417205a01bc112851f0b5617444548b7700c6020403f81230b5a19e401e8543129d00f62b8854b0a9a153c20d8d5a800b02cc0118055000e0ef401e806f000a0a1a037c191004602cc05a80c7071601bc2c5403d877a02cc0118055000a30ba017c0b50166008c02a8053000e005401780b9007a2f1205cc025072602e45f8838117dd02e6012839300ae236c1c1802f077a02d4059802300aa0e440c88417205a1744454805b8c2e06bc39083b2807b0ef4003802300aa02cc05a8b7f17a2037409a83c317960e2c5e4402f804a064401181b3016602d41c9802f00c60e1401e88db019e06fc06c403d80ae2dfa017c025016a02cc0118055072206cc017803d195217446d3403d8726028c05c88da805f008c0d9802f00ae2c82017c393014616840df821117ce0e045f44025816a02cc011805500a6001c00a802f007a018c037805b044600940fa800709ce008c0d983930146048c235813f01a6345c0718951069e084418d8d0081c7001c122838b04ad034e00380230366034c149838b17c9034e1c980a312a202e606781bf01a60842012c37501662a94012806303ea001c2738391004606cc05a839301461a9c1b688f908d2118c308835d020202e40408d5512a2033c0df8afc819f2e9c5d48539173502e61b686830d021bd435a8cdd048a0c5c57e405b8446064401e81e31cd6008c00384cd0722222c05a80b300aa014c00a802506ea2a9401785d10766102402d87d901c20e4c308821b054e0c241da846b00f22544038c847155a253a02dc3911116398c00386351b5e0afc104403d805e051c05a80b30322008c02a8053005a031c0178391007a18dc02d85d11c06222a02dc0b501660644011805500a600b402e8385000e02da01ec0b50166008c02a8053000e0644016805d070a0e443e080b6805f008c00384cd072206440298055016602d411281dd03b62c34016838500ba031c1d888c7005e15943238b8d0bce0eda017c007004602cc31f8641047a0d0453385c91b5e016a00ac39103220de405c8073211e179421885e916aa133458640078046014c02a80b3016a00f40d280070b0a047c7b48015005e063c038839106f202e4039908f178610c43b58447036e17a205cc39106f201cc847802d018e2eda038c03d034a00bc53380070b0a0ef401181b30f1a087c5978085018900be00a803d000e16141de8f69023e0694011805300aa06cc1c980a313c60a9c15f802f043e1e3446d839106f21ec43358bc311de20ac20e80e102be052c29d81af1f9a185a017c007002a00f42c281a50046014c02a80b5032200bc3e9887b0dd100be00a8007007a02cc05a86a7005e01c41868153184901c605980b50d4e06444f18007057e00f47b4802300a6015411188f9036e04340168963018e033a00ac0b9007a001c2c2846b002a008c02a89e3057e0c3418488f90ee601c205cc03d000e16142358015023e008c02a80b3016a063c186830911f206dc2d7844680e316bc36b882a802b008c02a803d000e16141f680b500a61e941ef802f007a001c08f83910cd606941794007807a008c02a80b3016a00542df85b90b8641840388beb0162280c05c8417000e0acc774842f1cea0fcc0b94007802a02e40388417007a280c0118055016602d40588beb0b8641842dc85bf00a60e4c1c88007115200940ab8b131ce2073c3c781b10b26155433e81e5029d02e601e81a506f202e40118055016602d403880b1002a170c8308053056200f45f585b90c66038c18485af10560af47f98391211e087a071c023016602d411080731152105a05cc02300aa02cc05a8071016200542e1906100a60ac401e830d01d901c601180150b8641842dc85bf0b5600f40d2805300aa10541ef83cf07ce0ac41c8837904921ecc0388343039e239419b81a3034e0472038c03d034a00541ef837907220f3c011805300aa02cc21483bf043d00560118055016602d403880b1007a2fac00a8191034a014c0d980a301c60aec4e0858b00c60ecc07a834d17ca117c02b8c970172095a071c03d00e2280c5f580150046069402981b30726028c1c8866b17ca117c02b86ef04ae345c0918113005e0bcc18682d7036e06c429a876d13c501c62ba857d002a0644011803d034a014c02a80e31daa1ecc1c881070cd61f54038858b03d2044a038c02300aa00540c8807101c615f42ba8ed50f66014c08387d5072219ac755803d034a02cc05a805d0226) (ReplayFast.packedGroup 6 0x3cd43278e6b08fe2a64175407185d20e4c02f8b350042032c11180711106333c6f68f3306ee39ac22f40719bc6220a037ce6b11d900ae77a802a80cf132c06f40638cca173a02ec115044e246c0b08a4880b70c4c0ae40559f0a3bd2029c29d15ee05d4060829a809f132420283a6807b05cc0978242805f131c1b5402d902a087c0ef89ea80572cd4047400f8002003a012c343104d005615180f5106205da005c7e30106242a003c1f3059a09b2002cf0f1f563bfa001c08904961a22000c02300060004003805300aa06cc05980b50726028c0028a670576087c3c6823707221ec4005814b0b8a0abc3f080bf0e0219a43a9400b8016001600180070b9a008c02a80b3016a0014058841500a641843a986a700021ba40888af100c6009c09183bd00560f8405f907b0b56028c2738015010a00946bf8d831b0a35145e2869f1af50096590803313ad00160018007004641840298055016a00941bb87d302a20dcc0024025804641840298055005e1f54001802f02ce001c2e684150046418405980b5004a01742c5800505ca0dd41fc802d0f0d001601180071956418400283090d9500be00180070b9a008c830800100a6015405980b5187a1984017803d08e20dd4012811900ba024201ec4170002008c0298055016602d43c2864506ea01d2017c003000e173461e8661082e008c830805300aa02cc05a87d3004a013c244802f0079013e2018563074100f60d488f4805f088c1c9802300aa014c83080b50fa6254400180070b9a30f433083090b5e00b441580e1063a01c2016c02320c2001c65580010b5e0b9c415829913c5009600382808007000c00ac001043d000e1c9800300ae236c1c88025159a0052012c05711a100561c980030706185c02b88db0cbe06bc0c0848b0e6e1bec1ab832d16b20cec399870b067a230402b8f5511ba23541ac8a2f06f210f446440058002008c05980b50b5e2b1c04840038726000400180050722001c00a88db107e0a8c01282351b0e285c4be40258546107420f89c7079a1e2a00ac0b500460154029800700020e440018393000a1e34830899b11b23de4151865f1182147c00a883511c601f40c0808d067e1ccc47886cd045a252200ac2350b1e2fb456787d30b5900161aa88bb1ad1000e0008007004606cc1c980a3054e087c3c688db000a139c005882f11ba000c2788179179a345c66a400b8002087c153878d07260eac46d40058002008c10f82a70f1a1ec41c988db06ee0dcc10a85ad0756000e46e844111b1000600a839300ae000c46d8001016a008c0c880b3018e016c2c54003832200140008003004602d405980c70b160dcc55283b3004a3b2c3c380071f05000e1bb802300a6015405a87c50fa5000600180070002173400280b3016a002c01383770d4e26841fb88b70485002e0018007000217340118191002a02cc05a800b0706024c0ed83851b5e090a005c003000a0ddc1b9802300aa06440298cff002a015c05a839300160ba437c822311b60e6c28b400b800a03f400a80230006001c00085cd00d2000c00080070b9a08241c98667000a0ddc1b9802300aa06440298cff002a02d44f182e115ba145c5ba84610f6e22dc095810f0535000605980b5004601540298191000a0ddc00587d3017e1e144158027054e000c1b98cff065a001c00086350b0200bc18a833b0ca60d4c37f86fd0d2e1ce407f884d0906421442940018046064400587851056038402a8053016a00141bb8baf05d2009c001837319fe00540e880b30726199c15f8e63052200041208383024d00060918023000e0a9c02b8391036602d4051822f1d6e00b43ca80010cf61b4c12d402d805a21244288845065220e2016caad01fe24e434686df1e4e257a005ca670046001c1538003000a0ddc02a819100a602cc05a839300163b643ae86a7057e26841fb8c9112a2211c4a783b30cbe040a005c023000600141bb837300aa06440298cff016602d41c986a70015000e002837706e6008c02a819100a633fc00a80570722001c05980b5072601fc0168333118a0ac401e8a6700ce088c04082d900de16ac2de8003057612040db889b092a14d42678867132a14e40e1804e80df02d4059802300aa0e4403f806f0079020611d806f8d2a0afa033ca67054e005402b800506ee001c05980b50726236c30b81af0a1a197c7e6861d01c2021a01ec00506e600b446282430046015405a80b3072201fc01e841d16ee36ba01ec00506e600b446283770322008c0298055056233fc003841501320a02016c0b50166008c02a839100fe005400283771c9a126c20b8b770046107c2d58057000e015405980b5072602c420d800310ce26644ca84d50a7225440e18b94802b00141c880070046015405980b5005a005403f803d1c9a126c5d180b1131500f6002801506e60ccc462800c805f3bf415d8712805b008c002837306ee06440d980b3016a031c2c583b3136a00961e681fa802b00141b98377004606cc4da4005800e008c0298055036602cc05a80a3002a0dd40178005004a35e403387470421009600280250726015c46d818b004a0e4c02b88db016a02cc0118055072201fc0378025035202d4059802300aa014c003801506ea00946a68084800b00bc01280b50166008c02a8053000e139c0c880a30066001402b8383007a))) (q (q (ReplayFast.packedGroup 6 0x9c2bd800b00c20364002876d02ae07fc12a400b807e15e42b9857b0b1204ac002810106ce0702002c5730af2008400286090c2619841bb8101024e13242c9859d03bd001604680c9004e047c06c85730af2016c07780db0222146c309843f0af6159c2f7800b05da027424287370e661a44391871f0e161ca410783c7072e02b448a8909120e242c00287e906b20cec76e8b7712220a3c48740ad872e1214399870b00c20224056824b000204844a3837f1eaa0cec1ac8b771dba3b6a056c0890622121204ec02700b615e42b9811101b6032404689131c162514231809d015a0a9c0fe8521138e255a056c0db01de045408880748017047c43e8187090a1cdc39987390e3e1c2c72383c910ea21fc437800b170e02b41d28a5e811b03242b9857900b603bc06d81110a3610fc06c80270ace047c05f80d70322037c06e865f090a346404687370e66034c50a871f0e160cec1e3837d072e0d6476e8b77018e02e2064c0cb0ae615e402d80ef01b610fc01380c9103620740018816819315cc2bc805b01de213c0bd85730af2016c06d843f019103ae32f81ec8193213406588390cbe05f202dc6090cc213242cd85930eda26ec30985730af215ec013805b022e018419582711881016e2bc86090cc21324095859d0eda26ec30980d90ae615ec01382eb0192074428581e71dca065c02d82f507aa0caa02dc86311822a2407181931192235446b808901d6042c0e5805b0e56290206cc1710cc203642bd89bb063a05c406c876d03b503662bd85730af203bc4a8894f0cbe036c08e80d903da211a0becea11e0105c6013857b0bc6182c030817c819b03cc40640c38576259a02ec41500b9012e0b8804a80db01b4066406980d2008a025c04b0185078631f830482bb057401141df874e0bca096c10b088a04b2089c14f0ad6044a063c399018d00ae0158dcc835303d40bb41a38bf6300a0a5c573029606a406d84e503460aa419541db8b2608220e2c3730c3e04020e1c15715b507068088378837308c43b7417d8b6a05ca049c9950702219a010c02102f90006000809280c70004031405d804201720d6c00106b506a601083c4800f0084003411b8002046a074c00101d10696000823881ab000406a419b804209fa0adc00102b5065e00089688037000400d4195800208720c9c0011349064600085ec831f00044ba418b80022aa20c3c001159106060008a0082f300844144175804213aa0b7c001091d028600080a082bf0004302415d80021e8a0acc0010f31055e000864c82a7000435e414f8002121a0a5c0210401051e01087be828700842fa4141800234d209dc0011f1504de0108742826b00045ea412f80421eca095c0210f25049e010879082430004732411f80022ada08ec001038904660008a90822b00046e74113800238d2088c0210f05043e0008e66820f00843bf410580421daa081c0210c950406000839481eb00040c3405980020162076c0010ff1038e00087f681c3008425940df80021fea06ec00110010366000880281af000440540d380021ff2067c0010fe1032e00087ee818f000440240bf8002202205cc001100d00860008020816b316c1eb8c108167197c153825310c239e402b80a5110213c41098a9d1ce61cdc2ca86fb0eea21c41af879d103221d472e83a314be0d5a052c2bb10e23dc440c40a39b36360466a8d9d1a962f341028104813300e401b81b301ae0f02049cac90b2e0f62048cde30719021e7bb81ce810700047534081808e01fe0008fae80fb11a4134407590fa2514045868680e30904090406f85761ea403780f50b522dba037c2bb0726009c49682a7010a018e30288dd0fee20bc46c8a4f0e72391c1ce405f857e005202ace3108023afa015c1bf19d5003e5f08e01035a33e40158dfd01fa37a40118375036637c44ad86b7001d00ae67c8173087e03f46f48be100aa371c700899700560dec80f8df2801f1304384875f001d01560b982a7006b008c000819a80570cb426e86ed1c0233e469980350dea1adc11f8d72802b0e4c02f8ff7005641540108cf70e4a400429187b3082e399c1c78fe9014219ac0318665166a193400a83790f021e9c201843302ee061c03a80cb12d223b2015c39300be073c7d0839306b601bc02a802b00fd01be1c9805f06b6073c0228faf048636bc65c83791a4e2cbc10f8a7916ae31ea015c0710726017c20e835b00de10f40158daf0cc601f41868dc080ff2d1c1d4845e802b0e4c02f8ff7166a399c3329055071e3fa48008cf7014239ac1ef8417011e1aec0c3801480ab0e4c02f8ff7166a193402a866520aa3fa467b83df082e01d60478eb11ce1015602a80719f42064a02ac06f0726181421f805f1fee19340e7835b043e011411180711dea015479a81d90462194c03a8cf3026e08242088d23055a08a403f838f0c0e083408481590d3101d677a8653043e076402a843f1fee2cd40708075168e01fe13c83930c0a032c6768d23055a08a422f8be51e020424052819680eb087c0e7823103b2107c59284cd0ede099c15240718726017c7fb81cf008a3ebc111821f06b6399c0dc8071073e10f456281b1059e047c140407184c631ea037c2e9044601c41c98ff700ea3fa4800896900c601ba03ac07100ea01f6235832080eb0e7c44182e91fee2cd46f680271e66) (ReplayFast.packedGroup 6 0x101c35886b91cf60dcc6c6400b805a01c400a82a7021e00cc0168ff700163ccc03182070f1a03540f780290431002e1c7810f006600b40d985370a4a39ac50781d30fba002c539826f083e13fc1de837b1a8900ce0168031036614dc2d5866520022bd42938e6b141e1f741978a72805b00b48008ff7002a07340878157029200cc01c8175057d00ce016803301ea00540ab8223021e052406a81cd043e400402d903100da0b5415f817716622bc420e8c7a80b700b400a8157021e05240e69001113e0e3c016801502ae043c0a49001007e0a5c15f403f806206cc29b888b0fb62f9412b84d91c2e0d447034033802a00b40ab810f029207348008ff7036614dc3d682bf09f612840ba8b3115aa00e420e834d17ca095c13787da805b00b47358ff7002a299c08781570576052465b8b3115aa10740c0845e805b087c1118523005a043c0c088c30f5a0b5407a8650805b18e459a808f1cd6149c01881b30a6e00b450787dd14e64094197402d844618e459a808f01aa087c73585230a4e32dc0ab802d021e028446187ad05aa03d4185817718f6170c59d8403020d00c600a8a710a6e06cc037807500621364019803f005e3dac650403f80b614dc0d9806f00ea00c426c8e39135e049401f800e806301bc03a803100b600cc0d9853714e20dcc7118e25058e256c71386b10d7214542f78a8f1c3d01d65e68071044603545c8406f99aa01c411180d5181d016e1bb803280a73fa4186806f00bd00ce0d9853700a600cc7098be71c1213f41378d008067016c0fa805306f20e3c11180d5006601d464a4033836606fc0198ba680eb043c1118adf01aa087c59a83bd07761a6c20b85291186100c0508b9f028205da019c1b30a6e00cc0df8d1c806700cc1bd90631a19016e029807100b614dc0d98d9d1b1e13f41378cd480b701c45e64053871e0dd4029805b0446035463b81b3172201d41bd8c0e80eb0ef464a8b23133d016e538805306ea06cc29b8071179a36046cd8033039a028c66a908f00e61f441bd82c70bd23cd428c8d9f203e13bc42f40539b3a01c4111803f81aa3282014cfdb0c9e420a005c66b08bd002602b86c0800b00d41214003804e002403080050006000433088870016000433088ab0b020b4403c884680170004002875d06ee3b62004c507000b002c001c003000a009c28389368007000c00440058cc2008c002814700522bd2002c03f004604d412080c306e203941058057004e047c0028661055606f407c85e30d1a056436d859d051a235404f83ff11a100fe00181150202008c0008f951d8e06840ee823303021332001c003004e047c00282e9007e40840f6865f00ea05fc0298485019a254201fc02300b6009c0008661007e051c43f403f9966197c0bf80a5064e0f52001c027023e0004330803f0006051c43f865f01663dc42e5859f10e100fe00282e9004e047c000866100ea03fc7ad868f0d22197c74787370516121421f8615007e2cd44b04075800a0ba400082a702a210fc79e848480b700240058003004e16b4000807700a60a9c67b40539fd21a1c0458089071e242a004c00b0006009c0048053116239145b1868700ea1a4c04486c312263e540cc81c909ea3fa44b24053801600240018053054e1a1c04489131fd207340c54053801619840048003004e16b400282e90002054421f8e7f014e090c0dd807b04ea2364443846905fe257c4a7818d12710026001800505d2015c01188d905fe24e400482bb00a6024408a405380460aec51d8167082d002649481fd0011002e4268003004e16b4002805300160bfc00282e9108e210c079810910961114773400b80b6014c00180270b5a001417480010cc20b7421f84850e72391c03e80f3105e002c425407d8e06234a02dc003004e16b4000805700fa113c24287351d1e429c02d407d80fa06bc427808d007e212a046ccb30e661b7c00282ff05d2210c7918f2680fb01f442340538006009c2d6800505d20004330844f090a1cd439c8e8f1c8e429c145836310860f740294077800a0ba481081ed0cbe254420a80f312b225840738f0b0515016e42183dd105d014e44388d6807f00046ae4003804e16b400282e9000219842f7803f10c60bfc02d80cf10e601dc046887f1966197c39c8e47012a21840528151087e21fc06785ad000639844378875031614cc02940958e721d9472387370df613d42a080ab06ae0ebc2608033060e0962046c07700b6009c06785ad000219847f4886f011202bc7238739090a10fc59a861480ef016c0138001004601dc0488b35054e0aec64588710ac2206203bc027019e016c2d68005000221fc0c380b302a204040ca85330136025202dc02710f900fe013887d0cc2000401381f505ba10fc02b85ad019e121439b87390d22391c40c831901f500a600282ff004e00043308f331bc63fa43f382bb00fa0ddc07a8417099a07dc08384030299002e03d812c800b008c00280010c3a00a43ae8027087e0aec07b80a8800b01dc000c00b203200fc2c98001071e043c55040018202002c013813b007e164c2ef85e10bc615e42dc8103068e170c00285730af6008c0ab810f068a306c1dc814b02f2081c0008098807f15cc2bc811101de0402005c005001615cc2bc80ef01b603642bd802700c230bc010c11b0231002e2bc857b0672)) (q (ReplayFast.packedGroup 6 0x3611185c3164a016c19b400b800a01641214009800a002400980fc8013002401b8f67077a001401389970446004c0df8deb1ade02340074009800a0b0c6368a27001e088c046400581aa0014004800b001a406401c89971e86291428083bd11420dcc00a8b911942326c0988c82802b265c00a85390122073400b84d91901005e25e818917022df45c58b8f1712135c191855108b613f47fc40159726311c64e8c85191e00540eb400d80ce1f0c0e1400b805e002c4ca87e110ce14e40dd827b1702009c4cb8407065e1ac42b58f08801700140058c2f02ae060402080170936158c19c83f5059211a4086400b800a00240ab81810016010c0ce8a67001a056a00bc26b1d8601e2006c7c304ce0b3c047400b801200140c080430106055c011800d093609ac15d8d2a801306b4002c00b000a299c00b82bf1662002406a8997004e00c420e8c731082417403f80208063009c4cb8c27185e0ae40df400b800a002406a86ef0b86009c4cb836d19ba30bc2d58c9714fa3252002c0d5002e002c05a8031009e14e40198004806316ac01380b50986265c1b68cdd001629f4027400b984609cc6104009802e035408787e105022bf47c180b7132a002c00c8a670a7e0ef4004401994ce171403f804c802f055c011803115b6005c1538a6705762c4c0138eb1011e018a00bc15700622b6c589908b058a005c06a836d1d62008c7bc830d00e200640918c1f0d922dfa018c99701aa01f4013836d00621ab4727808b02ae0674533810f057e014c14882cf151609b425181f31f2a08943358413083a2eec0df86428117035403e8a6702ae02163e18267059e014e047805280fb17ec121405d800a09f41398da880b309f40b9404f8c7a3162026ce6b0446087c5cb804e8007244c026891301be016432f8183012e01f417488390006246402e82fd10de114430340038006037a03ec223012d017648c805d121217c4437405d81be016402e890d089a3bfc39a87611212175c756860280bb060c0428909004632cc39b87330dba1b7c394846b1d5a022c04c805d00fa24442218f271d0210ac0e8825d06b2050c52c407d924e0eb40e781a7025e33c4070405d92120274483807d00b902664848023054e0aec04e890700bb0174094890e8117242465987330dbe008c04582bb120e026412f408b88d6242465987330dbe060c2eb80230132097c7f882cb120e09740e8859f01e207c452c808b02d205840a1890b06d2041204ec9071212244412786c4809b0fec026865d1eb620e2026c04d0cbe3d6c41d4085810a246204dc2b70009021606f891700b202140c183fb0881025e01388c0810b016465987370eea13c42f7809707f616ca028c225206100d65878208806300bc66e4025806a00c40128084806b03541114011802201442718185037206c2018c0350062020405e8a72803301c400c405588ba015204cc1551f79024e4ca8ab502720f9401d80b080db17ec6074061854200fa010c02100d9009e10380d504c900960138e59004a018202ac05506f1002e00580928043002c01040978016044a04ac00b0389024600588b2811f002c0d2408d80160e02044c00b0415006e005801a80ff002c0c5407d801605ba03dc00b111d01e6005815c80ef002c0a940758016053a039c00b1ead01c6005813480df002c090406d80160472035c00b02310196005811480bf002c41f405980162452026c00b123d007609d801d009a0fbc449805900b616da02cc223027204cc10f804d01a20fb41f7837900e604da026c04d0016009c2c285bb11260a9c01b901d1506015c174813f01d20bf402c800b0b0a008c15d82a700be01944b68959155e213a032c00b12c9017e0af8567054e017c4ab884d1d0e1a3c49482851271017e02f8517089a214a02fc00b12da0a9c5578517089a257202cc00b12a206ac4a78847155e253202bc22300b501367b588930b6e00764498da68027081c1118013003a289c005886305f2236c030802501da20dc07588fe803b016c02680370039004e0058223004e015c00980230482016466d801d026a0bdc0608037012e066a02cc22300ae016c0094057804e088c10388de8027289c14e8019002617e40188d98804b009c012806500be015c19a84691db2016c02c8083185e010c1264065835a015a02fc0270275015e013805702763afa02bc05f00ae002c074805280af017c7188065082a014c013805680cb017c71881670839017e0138eca80b7002c074405780ae2cbc765824280ab0d9401f40538fc2289c6138c3315ee0d446148c2f001639ac011806502ae06741698667083a015420f403f80160402019c00b15b900c605e8081003200c410b8747160a3f7a018c893132e02f40168d85050603546b7402d837e0ef40c74029827a13a413b81b48033367461a8d970102362405e83511b05005605d84d30d59002e00580228027335c66385f919b1002e014800b1fd214a47fb8013003200540e687890a323e540b5816300d6041403f841f00be13bc0b2837508ca0a2401f401980163fa479a8015054e00b400c806300a6081a016c00b1e6a06da014c00b0a52004c0c0400b805a01c40058015054e0604021810f005a3fdc59a8303005240641bb815b191640040e9878d01c620bc46f893f11b100a601881b30a6e369c6cb8cd1096e) (ReplayFast.packedGroup 5 0x8c000800500b600040028089048200cc0d786170cbe026c68c87bb00060dc2002c015004a004a000c023044603540028013007200040ab8083003600a40334005800a001c00081cd02ae002420e8eb104c100260038157039a000400480b71c423b0c13389a90839002610f822300c2011c0878001007e078403d801f0059001e0d681cf0002088c00382090092021c5728379006a41741e98e630011001e111821f039e004c00080071d4a0de4572803d0016014c006400b8002087c02880590013019402f4007839e004c0008203043e13341408e21000e00f4036800f0345001e08784e302ae1abc1338007002d0006011800b000200740088581003201240ab800880330204000c0190022002c15d82a702ae00e40c08041005e00047a1803b002a009c015804f177a0082017c1c71f05006600880490022002c0e68157021e011c5d98223043e00642e088f70002007c016800d00d200c43da87c109de012c21681d4803f00dc1c384c8803302147c140118022002c01282bb205606cc2d581f502ae043c041818100ae088c10f804100860064006826701261f844cc88670a723af43a783730d7239ec0264019843e088c01b87670a0a007c02e8b9f03510046012800b057640ac0ab8295021e0062005c00b04460354121400b8446278c06a8011001601940394011843e03544f18045021e06b40ab8055005e087c01b804505fa017450e806309421264254800700220a042c9804880ab0bfc0008a6d00c500be07a821f006e278c1848481021a2e7c140805517d600bc0c28e71082e012202ac055025e01ac2718048801f0d44007406b8b260f7c37340038186000a034c1b70005019e04a8002800b00146054007844a001a032c00502d9018e1128ac480bb08943d640599972000a02bc0050971014e1128076809f089403a404d800a301a024c00504ad00f60028ce4807710a40014037844a2e5a019c22500e100c66568002805f0894024402d9f2a000a015c22500dd00a61128068804f08940354021844a019200fc2251185005e7c28002802b00146684013800a2fea007c005180900360ec80028017067c00140098076006a002c005001a002c00e8009004e265c7b5802d00b900360048005007a015c0a2400b8012001401482230026003c046801f04f636b2004c0090016007401b8f6707de0ef40028027132e0034007827d005500360058025000a088c004901f0d7e398c01b8f6707de00740068023011a021c3ed400d8012002c01b8f6707de0ef4012801d000a265c062827d1ae1002e00480050446002c006805b185d))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27048 : (runProg 6 (evenMask 217) (s27048,get4 s27048 0) p27048).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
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
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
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
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4681 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4701 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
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
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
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
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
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
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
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
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6221 := (m.poolC false [17, 51] [30] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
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
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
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
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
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
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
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
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h10 h26 h32 h36 h44 h68 h70 h76 h82 h88 h90 h96 h100 h102 h104 h112 h116 h118
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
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
  have u4 := (R u68 Z141 68)
  have u15 := Z724
  have u79 := Z725
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s27048 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4851 u32 32) u96 96),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1083,(R Z6148 u10 10),Z1083,Z1083⟩,⟨Z2217,(R (R Z7042 u10 10) u82 82),Z2217,Z2217⟩,⟨Z3199,(R (R Z7730 u116 116) u118 118),Z3199,Z3199⟩⟩,⟨⟨(R Z270 u38 38),(R (R Z5146 u32 32) u96 96),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u26 Z1303 26),Z6302,(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z7147 u10 10) u44 44),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3378⟩,⟨⟨(R (R Z590 u4 4) u44 44),Z5415,(R (R Z590 u4 4) u44 44),(R (R Z590 u4 4) u44 44)⟩,⟨Z1536,Z6540,Z1536,Z1536⟩,⟨(R u49 Z2719 49),(R (R Z7254 u82 82) u116 116),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3661⟩,⟨⟨(R u15 Z765 15),Z5840,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u104 Z2004 104),(R (R Z6888 u10 10) u70 70),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨Z3012,(R (R Z7528 u88 88) u116 116),Z3012,Z3012⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4925 u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R (R Z1126 u70 70) u88 88) u118 118),(R (R Z6179 u82 82) u88 88),(R (R (R Z1126 u70 70) u88 88) u118 118),(R (R (R Z1126 u70 70) u88 88) u118 118)⟩,⟨Z2295,(R (R Z7082 u10 10) u88 88),Z2295,Z2295⟩,⟨(R u63 Z3232 63),(R Z7811 u44 44),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z349,Z5206,Z349,Z349⟩,⟨Z1390,(R Z6362 u88 88),Z1390,Z1390⟩,⟨(R u113 Z2530 113),(R (R (R Z7170 u10 10) u116 116) u118 118),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3458⟩,⟨⟨Z669,(R (R Z5587 u32 32) u96 96),Z669,Z669⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6572,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u63 Z2826 63),(R (R Z7292 u82 82) u118 118),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3716⟩,⟨⟨Z949,(R (R Z6034 u70 70) u82 82),Z949,Z949⟩,⟨Z2104,(R (R Z6907 u70 70) u82 82),Z2104,Z2104⟩,⟨(R u127 Z3056 127),(R (R Z7566 u88 88) u118 118),(R u127 Z3056 127),(R u127 Z3056 127)⟩,(R (R Z4146 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4990 u76 76),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1183,(R (R Z6214 u44 44) u82 82),Z1183,Z1183⟩,⟨Z2349,(R (R Z7102 u10 10) u44 44),Z2349,Z2349⟩,(R u127 Z3254 127)⟩,⟨⟨(R u65 Z440 65),(R (R Z5316 u32 32) u96 96),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1444 u76 76) u90 90),(R Z6398 u88 88),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u49 Z2547 49),(R (R Z7200 u82 82) u118 118),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3510⟩,⟨⟨(R Z718 u70 70),(R Z5683 u112 112),(R Z718 u70 70),(R Z718 u70 70)⟩,⟨(R u36 Z1772 36),(R Z6623 u118 118),(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨(R Z2882 u40 40),(R Z7399 u88 88),(R Z2882 u40 40),(R Z2882 u40 40)⟩,Z3765⟩,⟨⟨Z981,(R Z6068 u70 70),Z981,Z981⟩,⟨Z2142,(R (R Z6947 u70 70) u88 88),Z2142,Z2142⟩,⟨Z3110,Z7633,Z3110,Z3110⟩,Z4310⟩⟩,⟨⟨⟨(R (R (R u68 Z193 68) u76 76) u100 100),(R (R Z5062 u32 32) u96 96),(R (R (R u68 Z193 68) u76 76) u100 100),(R (R (R u68 Z193 68) u76 76) u100 100)⟩,⟨Z1273,(R Z6240 u88 88),Z1273,Z1273⟩,⟨Z2381,(R Z7119 u10 10),Z2381,Z2381⟩,(R u127 Z3291 127)⟩,⟨⟨Z512,(R Z5393 u112 112),Z512,Z512⟩,⟨Z1495,Z6458,Z1495,Z1495⟩,⟨(R u113 Z2635 113),(R Z7226 u82 82),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3591⟩,⟨⟨(R u79 Z743 79),(R (R Z5744 u32 32) u96 96),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1894 u38 38),(R Z6688 u44 44),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2956 113),(R Z7501 u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3823⟩,⟨⟨Z1058,(R (R Z6104 u10 10) u82 82),Z1058,Z1058⟩,⟨Z2175,(R (R Z6989 u70 70) u116 116),Z2175,Z2175⟩,⟨(R u127 Z3153 127),(R Z7681 u44 44),(R u127 Z3153 127),(R u127 Z3153 127)⟩,(R (R Z4550 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R (R (R Z4855 u32 32) u96 96) u112 112),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1088,(R Z6156 u10 10),Z1088,Z1088⟩,⟨Z2230,(R (R Z7047 u10 10) u82 82),Z2230,Z2230⟩,⟨Z3209,(R Z7745 u116 116),Z3209,Z3209⟩⟩,⟨⟨(R u15 Z308 15),(R Z5174 u112 112),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1341,(R Z6330 u44 44),Z1341,Z1341⟩,⟨(R Z2478 u40 40),(R (R Z7158 u10 10) u44 44),(R Z2478 u40 40),(R Z2478 u40 40)⟩,Z3395⟩,⟨⟨(R u15 Z621 15),(R (R Z5443 u32 32) u96 96),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R Z1549 u90 90) u96 96),(R Z6552 u44 44),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u113 Z2744 113),(R (R Z7262 u82 82) u116 116),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3670⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5853 u112 112),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u104 Z2010 104),(R (R Z6893 u10 10) u70 70),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R Z3016 u90 90),(R (R Z7537 u88 88) u118 118),(R Z3016 u90 90),(R Z3016 u90 90)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4936 u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1150,(R Z6186 u82 82),Z1150,Z1150⟩,⟨Z2318,(R (R Z7086 u10 10) u88 88),Z2318,Z2318⟩,⟨(R u63 Z3237 63),(R Z7817 u118 118),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R (R Z375 u4 4) u40 40),(R (R Z5247 u32 32) u96 96),(R (R Z375 u4 4) u40 40),(R (R Z375 u4 4) u40 40)⟩,⟨(R u26 Z1396 26),(R Z6368 u88 88),(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨(R u113 Z2534 113),(R Z7176 u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3464⟩,⟨⟨(R Z693 u10 10),(R (R (R Z5604 u32 32) u96 96) u112 112),(R Z693 u10 10),(R Z693 u10 10)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6596 u118 118),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u127 Z2841 127),(R (R Z7315 u44 44) u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3733⟩,⟨⟨Z961,(R Z6042 u70 70),Z961,Z961⟩,⟨Z2112,(R (R (R Z6915 u70 70) u82 82) u118 118),Z2112,Z2112⟩,⟨(R u127 Z3063 127),Z7578,(R u127 Z3063 127),(R u127 Z3063 127)⟩,Z4254⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z5006 u32 32) u76 76) u96 96),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1189,(R Z6220 u82 82),Z1189,Z1189⟩,⟨Z2355,(R Z7106 u10 10),Z2355,Z2355⟩,(R u127 Z3258 127)⟩,⟨⟨(R u65 Z449 65),(R (R Z5341 u32 32) u96 96),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1470,Z6410,Z1470,Z1470⟩,⟨(R u49 Z2551 49),(R (R Z7205 u82 82) u88 88),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3524⟩,⟨⟨(R Z723 u70 70),(R (R Z5730 u32 32) u96 96),(R Z723 u70 70),(R Z723 u70 70)⟩,⟨(R Z1813 u100 100),(R Z6656 u44 44),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R (R (R Z2907 u88 88) u116 116) u118 118),(R (R Z7406 u44 44) u88 88),(R (R (R Z2907 u88 88) u116 116) u118 118),(R (R (R Z2907 u88 88) u116 116) u118 118)⟩,Z3774⟩,⟨⟨(R Z995 u4 4),(R (R Z6083 u44 44) u70 70),(R Z995 u4 4),(R Z995 u4 4)⟩,⟨(R (R Z2162 u10 10) u44 44),(R (R Z6953 u70 70) u88 88),(R (R Z2162 u10 10) u44 44),(R (R Z2162 u10 10) u44 44)⟩,⟨(R Z3119 u116 116),Z7642,(R Z3119 u116 116),(R Z3119 u116 116)⟩,(R (R Z4428 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z5085,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1283 u90 90),Z6255,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u102 Z2391 102),(R Z7124 u10 10),(R u102 Z2391 102),(R u102 Z2391 102)⟩,Z3317⟩,⟨⟨(R u15 Z525 15),Z5401,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1500,(R Z6482 u116 116),Z1500,Z1500⟩,⟨(R u36 Z2655 36),(R (R Z7233 u44 44) u82 82),(R u36 Z2655 36),(R u36 Z2655 36)⟩,Z3620⟩,⟨⟨(R u79 Z747 79),(R (R (R Z5749 u32 32) u96 96) u112 112),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u102 Z1901 102),Z6699,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨Z2977,(R (R Z7509 u88 88) u116 116),Z2977,Z2977⟩,Z3831⟩,⟨⟨Z1069,(R (R Z6116 u10 10) u88 88),Z1069,Z1069⟩,⟨Z2179,(R (R Z6999 u70 70) u118 118),Z2179,Z2179⟩,⟨(R u127 Z3164 127),(R Z7694 u116 116),(R u127 Z3164 127),(R u127 Z3164 127)⟩,Z4681⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4879 u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1092,(R (R Z6162 u10 10) u118 118),Z1092,Z1092⟩,⟨Z2240,(R (R (R Z7051 u10 10) u82 82) u118 118),Z2240,Z2240⟩,⟨Z3219,(R (R Z7761 u44 44) u118 118),Z3219,Z3219⟩⟩,⟨⟨(R u79 Z331 79),Z5186,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1370,(R Z6342 u118 118),Z1370,Z1370⟩,⟨(R u49 Z2514 49),(R Z7162 u10 10),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3434⟩,⟨⟨(R u79 Z646 79),(R (R Z5459 u32 32) u96 96),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6559 u116 116),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2775,(R (R Z7281 u82 82) u118 118),Z2775,Z2775⟩,Z3684⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5864 u112 112),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u104 (R u102 Z2060 102) 104),(R (R (R Z6898 u10 10) u70 70) u116 116),(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨(R u63 Z3023 63),(R (R Z7552 u44 44) u88 88),(R u63 Z3023 63),(R u63 Z3023 63)⟩,(R (R Z3930 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4944 u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1167,(R Z6195 u82 82),Z1167,Z1167⟩,⟨Z2338,(R (R Z7091 u10 10) u88 88),Z2338,Z2338⟩,⟨(R u63 Z3244 63),(R (R Z7844 u44 44) u118 118),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R (R Z379 u4 4) u40 40),(R (R (R Z5264 u32 32) u96 96) u112 112),(R (R Z379 u4 4) u40 40),(R (R Z379 u4 4) u40 40)⟩,⟨Z1404,(R (R Z6382 u44 44) u88 88),Z1404,Z1404⟩,⟨(R u113 Z2538 113),(R (R Z7183 u44 44) u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3491⟩,⟨⟨(R Z697 u10 10),(R Z5628 u112 112),(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R Z1737 u38 38),(R Z6610 u44 44),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u127 Z2850 127),(R Z7340 u116 116),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3756⟩,⟨⟨Z969,(R Z6050 u70 70),Z969,Z969⟩,⟨Z2125,(R (R Z6930 u70 70) u118 118),Z2125,Z2125⟩,⟨(R Z3094 u44 44),Z7596,(R Z3094 u44 44),(R Z3094 u44 44)⟩,(R (R Z4270 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z5010 u32 32) u76 76) u96 96),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1198,(R (R Z6224 u82 82) u116 116),Z1198,Z1198⟩,⟨Z2364,(R Z7110 u10 10),Z2364,Z2364⟩,(R u127 Z3263 127)⟩,⟨⟨Z492,(R (R Z5365 u32 32) u96 96),Z492,Z492⟩,⟨Z1479,Z6418,Z1479,Z1479⟩,⟨(R u49 Z2595 49),(R (R (R Z7210 u44 44) u82 82) u88 88),(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3545⟩,⟨⟨(R u15 Z730 15),(R (R Z5735 u32 32) u96 96),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u36 Z1821 36),(R Z6667 u118 118),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u49 Z2932 49),(R Z7431 u116 116),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3797⟩,⟨⟨Z1023,(R (R Z6091 u70 70) u116 116),Z1023,Z1023⟩,⟨Z2166,(R (R Z6958 u70 70) u88 88),Z2166,Z2166⟩,⟨(R Z3123 u116 116),(R Z7655 u44 44),(R Z3123 u116 116),(R Z3123 u116 116)⟩,(R (R Z4528 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R (R Z5116 u32 32) u96 96),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u26 Z1289 26),Z6264,(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨(R Z2397 u112 112),(R Z7131 u10 10),(R Z2397 u112 112),(R Z2397 u112 112)⟩,Z3323⟩,⟨⟨(R u79 Z555 79),Z5406,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1509,(R Z6514 u44 44),Z1509,Z1509⟩,⟨(R u36 Z2664 36),(R Z7238 u82 82),(R u36 Z2664 36),(R u36 Z2664 36)⟩,Z3637⟩,⟨⟨(R u79 Z751 79),(R Z5819 u112 112),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1923,(R Z6706 u116 116),Z1923,Z1923⟩,⟨Z2986,(R (R Z7517 u44 44) u88 88),Z2986,Z2986⟩,Z3858⟩,⟨⟨Z1074,(R Z6127 u10 10),Z1074,Z1074⟩,⟨Z2183,(R (R (R Z7029 u44 44) u70 70) u118 118),Z2183,Z2183⟩,⟨Z3183,(R Z7709 u116 116),Z3183,Z3183⟩,(R (R Z4757 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4910 u32 32) u76 76) u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1096,(R Z6170 u82 82),Z1096,Z1096⟩,⟨(R (R Z2291 u76 76) u112 112),(R Z7057 u10 10),(R (R Z2291 u76 76) u112 112),(R (R Z2291 u76 76) u112 112)⟩,⟨Z3226,(R Z7787 u44 44),Z3226,Z3226⟩⟩,⟨⟨(R u79 Z341 79),Z5195,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1381,(R Z6352 u88 88),Z1381,Z1381⟩,⟨(R u113 Z2526 113),(R (R Z7166 u10 10) u44 44),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3452⟩,⟨⟨(R u79 Z657 79),(R (R Z5463 u32 32) u96 96),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6564 u118 118),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2779 u38 38),(R (R Z7288 u82 82) u118 118),(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3701⟩,⟨⟨Z917,(R Z5886 u82 82),Z917,Z917⟩,⟨Z2084,(R (R Z6902 u70 70) u82 82),Z2084,Z2084⟩,⟨(R u127 Z3045 127),(R (R Z7560 u44 44) u88 88),(R u127 Z3045 127),(R u127 Z3045 127)⟩,(R (R (R Z4077 u32 32) u76 76) u96 96)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R (R Z4955 u32 32) u76 76) u96 96),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z1177 u88 88),(R Z6203 u82 82),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2344,(R Z7095 u10 10),Z2344,Z2344⟩,⟨(R u127 Z3250 127),(R (R Z7849 u116 116) u118 118),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u1 Z424 1),Z5300,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1414,(R (R Z6390 u88 88) u116 116),Z1414,Z1414⟩,⟨(R u49 Z2543 49),(R Z7190 u82 82),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3498⟩,⟨⟨Z709,(R (R (R Z5659 u32 32) u96 96) u112 112),Z709,Z709⟩,⟨(R Z1762 u100 100),Z6615,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2872,(R Z7359 u116 116),Z2872,Z2872⟩,Z3761⟩,⟨⟨Z974,(R Z6060 u70 70),Z974,Z974⟩,⟨Z2134,(R (R Z6941 u44 44) u70 70),Z2134,Z2134⟩,⟨Z3100,(R Z7626 u44 44),Z3100,Z3100⟩,Z4290⟩⟩,⟨⟨⟨(R (R (R u68 Z189 68) u76 76) u100 100),(R Z5046 u76 76),(R (R (R u68 Z189 68) u76 76) u100 100),(R (R (R u68 Z189 68) u76 76) u100 100)⟩,⟨Z1205,(R Z6230 u82 82),Z1205,Z1205⟩,⟨(R Z2372 u38 38),(R (R Z7115 u10 10) u116 116),(R Z2372 u38 38),(R Z2372 u38 38)⟩,(R u63 Z3267 63)⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R (R (R Z5369 u32 32) u96 96) u112 112),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨Z1490,(R Z6438 u116 116),Z1490,Z1490⟩,⟨(R u49 Z2610 49),(R (R Z7214 u82 82) u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3564⟩,⟨⟨(R u15 Z735 15),(R (R Z5740 u32 32) u96 96),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1871,(R (R Z6682 u44 44) u118 118),Z1871,Z1871⟩,⟨(R u113 Z2947 113),(R Z7490 u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3813⟩,⟨⟨Z1051,(R Z6099 u70 70),Z1051,Z1051⟩,⟨Z2171,(R (R Z6977 u44 44) u70 70),Z2171,Z2171⟩,⟨(R u63 Z3136 63),(R Z7673 u44 44),(R u63 Z3136 63),(R u63 Z3136 63)⟩,(R (R (R Z4540 u32 32) u96 96) u112 112)⟩⟩,⟨⟨⟨Z258,(R (R Z5142 u32 32) u96 96),Z258,Z258⟩,⟨(R u26 Z1295 26),Z6290,(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7136 u10 10),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3372⟩,⟨⟨(R (R Z586 u4 4) u10 10),Z5411,(R (R Z586 u4 4) u10 10),(R (R Z586 u4 4) u10 10)⟩,⟨(R u26 Z1519 26),Z6535,(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨Z2669,(R (R Z7245 u82 82) u116 116),Z2669,Z2669⟩,Z3649⟩,⟨⟨(R u15 Z759 15),(R Z5833 u112 112),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R (R u102 (R Z1975 u70 70) 102) u118 118),(R Z6711 u118 118),(R (R u102 (R Z1975 u70 70) 102) u118 118),(R (R u102 (R Z1975 u70 70) 102) u118 118)⟩,⟨Z3002,(R Z7523 u88 88),Z3002,Z3002⟩,Z3863⟩,⟨⟨Z1079,(R Z6136 u10 10),Z1079,Z1079⟩,⟨Z2187,(R (R Z7037 u10 10) u82 82),Z2187,Z2187⟩,⟨Z3195,(R (R Z7725 u44 44) u118 118),Z3195,Z3195⟩,Z4798⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4852 u32 32) u96 96),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1085,(R (R Z6150 u10 10) u44 44),Z1085,Z1085⟩,⟨Z2219,(R (R Z7043 u10 10) u82 82),Z2219,Z2219⟩,⟨Z3200,(R Z7731 u116 116),Z3200,Z3200⟩⟩,⟨⟨(R Z271 u38 38),(R (R Z5147 u32 32) u96 96),(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R u26 Z1306 26),Z6310,(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨(R (R Z2475 u40 40) u44 44),(R (R Z7149 u10 10) u116 116),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,Z3380⟩,⟨⟨(R (R (R Z591 u4 4) u10 10) u44 44),Z5416,(R (R (R Z591 u4 4) u10 10) u44 44),(R (R (R Z591 u4 4) u10 10) u44 44)⟩,⟨Z1546,Z6547,Z1546,Z1546⟩,⟨(R u113 Z2738 113),(R (R Z7255 u82 82) u118 118),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3665⟩,⟨⟨(R u15 Z767 15),(R Z5843 u112 112),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u104 Z2006 104),(R (R Z6889 u10 10) u70 70),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R Z3013 u90 90),(R (R Z7529 u88 88) u118 118),(R Z3013 u90 90),(R Z3013 u90 90)⟩,Z3877⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z4926 u32 32) u76 76) u96 96),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R (R (R Z1128 u70 70) u82 82) u88 88) u118 118),(R (R Z6180 u82 82) u88 88),(R (R (R (R Z1128 u70 70) u82 82) u88 88) u118 118),(R (R (R (R Z1128 u70 70) u82 82) u88 88) u118 118)⟩,⟨Z2300,(R (R Z7083 u10 10) u88 88),Z2300,Z2300⟩,⟨(R u63 Z3233 63),(R Z7812 u116 116),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z353,(R (R Z5211 u32 32) u96 96),Z353,Z353⟩,⟨Z1392,(R Z6363 u88 88),Z1392,Z1392⟩,⟨(R u113 Z2531 113),(R (R Z7171 u10 10) u116 116),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3460⟩,⟨⟨Z671,(R (R Z5600 u32 32) u96 96),Z671,Z671⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6580,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u127 Z2834 127),Z7296,(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3719⟩,⟨⟨Z950,(R (R Z6035 u70 70) u82 82),Z950,Z950⟩,⟨Z2108,(R (R Z6908 u70 70) u82 82),Z2108,Z2108⟩,⟨(R u127 Z3057 127),Z7567,(R u127 Z3057 127),(R u127 Z3057 127)⟩,(R (R Z4148 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R (R Z4991 u32 32) u76 76) u96 96),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1185,(R (R Z6215 u44 44) u82 82),Z1185,Z1185⟩,⟨Z2351,(R Z7103 u10 10),Z2351,Z2351⟩,(R u127 Z3255 127)⟩,⟨⟨(R u65 Z441 65),(R Z5323 u112 112),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),(R Z6399 u88 88),(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,⟨(R u49 Z2548 49),(R (R Z7202 u82 82) u88 88),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3512⟩,⟨⟨(R Z719 u70 70),(R (R Z5725 u32 32) u96 96),(R Z719 u70 70),(R Z719 u70 70)⟩,⟨Z1791,Z6626,Z1791,Z1791⟩,⟨(R Z2883 u40 40),(R Z7400 u88 88),(R Z2883 u40 40),(R Z2883 u40 40)⟩,Z3769⟩,⟨⟨Z983,(R Z6071 u70 70),Z983,Z983⟩,⟨Z2144,(R (R Z6948 u70 70) u88 88),Z2144,Z2144⟩,⟨Z3113,Z7634,Z3113,Z3113⟩,Z4312⟩⟩,⟨⟨⟨Z194,(R (R Z5077 u32 32) u96 96),Z194,Z194⟩,⟨Z1274,Z6242,Z1274,Z1274⟩,⟨(R u102 Z2382 102),(R Z7120 u10 10),(R u102 Z2382 102),(R u102 Z2382 102)⟩,(R u127 Z3292 127)⟩,⟨⟨(R u15 Z517 15),Z5395,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1496,Z6459,Z1496,Z1496⟩,⟨(R u113 Z2636 113),(R Z7227 u82 82),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3595⟩,⟨⟨(R u79 Z744 79),(R (R Z5746 u32 32) u96 96),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1896 u38 38),(R Z6692 u116 116),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2958 113),(R Z7502 u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3828⟩,⟨⟨Z1059,(R Z6106 u10 10),Z1059,Z1059⟩,⟨Z2176,(R (R Z6990 u70 70) u118 118),Z2176,Z2176⟩,⟨(R u127 Z3154 127),(R (R Z7685 u116 116) u118 118),(R u127 Z3154 127),(R u127 Z3154 127)⟩,(R (R Z4552 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4856 u32 32) u96 96),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1089,(R (R Z6158 u10 10) u116 116),Z1089,Z1089⟩,⟨Z2236,(R (R (R Z7048 u10 10) u44 44) u82 82),Z2236,Z2236⟩,⟨Z3210,(R Z7756 u116 116),Z3210,Z3210⟩⟩,⟨⟨(R u15 Z309 15),Z5177,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1364,(R Z6332 u44 44),Z1364,Z1364⟩,⟨(R (R Z2479 u40 40) u44 44),(R Z7159 u10 10),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,Z3399⟩,⟨⟨(R u15 Z622 15),(R (R Z5456 u32 32) u96 96),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1550 u96 96),Z6555,(R Z1550 u96 96),(R Z1550 u96 96)⟩,⟨(R u113 Z2745 113),(R (R Z7263 u82 82) u118 118),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3680⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5860,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2015,(R (R Z6895 u10 10) u70 70),Z2015,Z2015⟩,⟨(R Z3017 u90 90),(R Z7538 u88 88),(R Z3017 u90 90),(R Z3017 u90 90)⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4937 u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1153,(R Z6190 u82 82),Z1153,Z1153⟩,⟨Z2319,(R (R Z7087 u10 10) u88 88),Z2319,Z2319⟩,⟨(R u63 Z3238 63),(R (R Z7835 u44 44) u118 118),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R (R Z376 u4 4) u40 40),(R (R Z5260 u32 32) u96 96),(R (R Z376 u4 4) u40 40),(R (R Z376 u4 4) u40 40)⟩,⟨(R u26 Z1397 26),(R Z6370 u88 88),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R u113 Z2535 113),(R Z7177 u82 82),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3467⟩,⟨⟨(R Z694 u10 10),(R (R Z5605 u32 32) u96 96),(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6599,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u127 Z2846 127),(R (R Z7317 u88 88) u116 116),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3735⟩,⟨⟨Z964,(R (R Z6046 u70 70) u88 88),Z964,Z964⟩,⟨Z2113,(R (R Z6916 u70 70) u82 82),Z2113,Z2113⟩,⟨Z3071,Z7584,Z3071,Z3071⟩,Z4256⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z5007 u32 32) u76 76) u96 96),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1192,(R (R Z6221 u82 82) u116 116),Z1192,Z1192⟩,⟨Z2358,(R Z7107 u10 10),Z2358,Z2358⟩,(R u127 Z3259 127)⟩,⟨⟨(R u65 Z450 65),(R Z5348 u112 112),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1471,Z6411,Z1471,Z1471⟩,⟨(R u113 Z2575 113),(R (R Z7206 u82 82) u88 88),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3525⟩,⟨⟨(R u15 Z726 15),(R (R Z5731 u32 32) u96 96),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1814 u100 100),Z6659,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2912,(R (R Z7408 u88 88) u116 116),Z2912,Z2912⟩,Z3793⟩,⟨⟨(R Z996 u4 4),(R (R Z6084 u44 44) u70 70),(R Z996 u4 4),(R Z996 u4 4)⟩,⟨Z2163,(R (R (R Z6954 u44 44) u70 70) u88 88),Z2163,Z2163⟩,⟨Z3120,(R Z7647 u44 44),Z3120,Z3120⟩,(R (R Z4470 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z5086,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1285 u90 90),Z6256,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u102 Z2392 102),(R (R Z7125 u10 10) u116 116),(R u102 Z2392 102),(R u102 Z2392 102)⟩,Z3318⟩,⟨⟨(R u15 Z531 15),Z5402,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u26 Z1505 26),(R Z6483 u116 116),(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨(R u36 Z2657 36),(R (R Z7235 u82 82) u116 116),(R u36 Z2657 36),(R u36 Z2657 36)⟩,Z3632⟩,⟨⟨(R u79 Z748 79),(R (R Z5750 u32 32) u96 96),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u102 Z1905 102),Z6700,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u26 Z2978 26),(R (R Z7510 u88 88) u118 118),(R u26 Z2978 26),(R u26 Z2978 26)⟩,Z3832⟩,⟨⟨Z1070,(R Z6118 u10 10),Z1070,Z1070⟩,⟨Z2180,(R (R Z7004 u44 44) u70 70),Z2180,Z2180⟩,⟨(R u127 Z3166 127),(R Z7695 u118 118),(R u127 Z3166 127),(R u127 Z3166 127)⟩,(R Z4694 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4894 u112 112),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1093,(R (R Z6163 u10 10) u118 118),Z1093,Z1093⟩,⟨Z2241,(R (R Z7052 u10 10) u82 82),Z2241,Z2241⟩,⟨Z3222,(R (R Z7766 u116 116) u118 118),Z3222,Z3222⟩⟩,⟨⟨(R u79 Z334 79),(R Z5187 u112 112),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1371,Z6347,Z1371,Z1371⟩,⟨(R u49 Z2518 49),(R (R Z7163 u10 10) u44 44),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3436⟩,⟨⟨(R u79 Z647 79),(R (R (R Z5460 u32 32) u96 96) u112 112),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6560 u116 116),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2776 u38 38),(R (R (R Z7284 u44 44) u82 82) u116 116),(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3686⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5865 u112 112),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u104 (R u102 Z2072 102) 104),(R (R (R Z6899 u10 10) u70 70) u118 118),(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨(R u63 Z3024 63),(R (R Z7557 u44 44) u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩,(R (R Z4008 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4946 u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1168,(R Z6196 u82 82),Z1168,Z1168⟩,⟨Z2339,(R (R (R Z7092 u10 10) u88 88) u116 116),Z2339,Z2339⟩,⟨(R u63 Z3247 63),(R (R (R Z7846 u44 44) u116 116) u118 118),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u104 (R u68 Z386 68) 104),(R (R Z5265 u32 32) u96 96),(R u104 (R u68 Z386 68) 104),(R u104 (R u68 Z386 68) 104)⟩,⟨(R u26 Z1408 26),(R (R Z6384 u44 44) u88 88),(R u26 Z1408 26),(R u26 Z1408 26)⟩,⟨(R u113 Z2540 113),(R (R Z7185 u82 82) u116 116),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3493⟩,⟨⟨Z703,(R Z5643 u112 112),Z703,Z703⟩,⟨(R u102 Z1755 102),(R Z6611 u44 44),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u127 Z2852 127),(R Z7350 u116 116),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3758⟩,⟨⟨Z970,(R Z6051 u70 70),Z970,Z970⟩,⟨Z2130,(R (R Z6932 u70 70) u88 88),Z2130,Z2130⟩,⟨(R Z3095 u44 44),Z7604,(R Z3095 u44 44),(R Z3095 u44 44)⟩,(R (R Z4272 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R (R Z5011 u32 32) u76 76) u96 96),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1201,(R (R Z6226 u82 82) u118 118),Z1201,Z1201⟩,⟨Z2367,(R Z7112 u10 10),Z2367,Z2367⟩,Z3264⟩,⟨⟨Z503,(R (R Z5366 u32 32) u96 96),Z503,Z503⟩,⟨Z1480,(R Z6430 u44 44),Z1480,Z1480⟩,⟨(R u49 Z2596 49),(R (R Z7211 u82 82) u88 88),(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3546⟩,⟨⟨(R u15 Z731 15),(R (R Z5736 u32 32) u96 96),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R (R u36 (R Z1840 u4 4) 36) u40 40) u44 44),(R Z6675 u44 44),(R (R (R u36 (R Z1840 u4 4) 36) u40 40) u44 44),(R (R (R u36 (R Z1840 u4 4) 36) u40 40) u44 44)⟩,⟨(R u113 Z2940 113),(R Z7442 u118 118),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3800⟩,⟨⟨Z1025,(R (R Z6094 u70 70) u118 118),Z1025,Z1025⟩,⟨Z2168,(R (R Z6966 u44 44) u70 70),Z2168,Z2168⟩,⟨(R u63 Z3125 63),(R Z7658 u118 118),(R u63 Z3125 63),(R u63 Z3125 63)⟩,(R (R Z4532 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z5127 u32 32) u96 96),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u26 Z1290 26),Z6280,(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2401,(R (R Z7132 u10 10) u44 44),Z2401,Z2401⟩,Z3324⟩,⟨⟨(R u79 Z556 79),Z5407,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1510,Z6519,Z1510,Z1510⟩,⟨Z2665,(R Z7239 u82 82),Z2665,Z2665⟩,Z3639⟩,⟨⟨(R u79 Z752 79),Z5820,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u104 (R u102 Z1951 102) 104),(R Z6707 u116 116),(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨Z2992,(R (R Z7519 u88 88) u116 116),Z2992,Z2992⟩,Z3859⟩,⟨⟨Z1075,(R Z6131 u10 10),Z1075,Z1075⟩,⟨Z2184,(R (R Z7030 u44 44) u70 70),Z2184,Z2184⟩,⟨Z3186,(R Z7720 u116 116),Z3186,Z3186⟩,(R (R Z4773 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4917 u76 76) u112 112),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R (R Z1123 u70 70) u82 82) u88 88),(R Z6174 u82 82),(R (R (R Z1123 u70 70) u82 82) u88 88),(R (R (R Z1123 u70 70) u82 82) u88 88)⟩,⟨(R (R Z2292 u76 76) u100 100),(R (R Z7065 u10 10) u116 116),(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨(R Z3227 u118 118),(R (R Z7789 u44 44) u118 118),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z5197 u32 32) u96 96),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1382,(R Z6354 u88 88),Z1382,Z1382⟩,⟨(R u113 Z2527 113),(R (R Z7167 u10 10) u116 116),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3454⟩,⟨⟨(R u79 Z658 79),(R Z5484 u112 112),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1659,Z6567,Z1659,Z1659⟩,⟨Z2806,(R Z7289 u82 82),Z2806,Z2806⟩,Z3703⟩,⟨⟨Z940,(R Z5934 u44 44),Z940,Z940⟩,⟨Z2089,(R (R (R Z6903 u70 70) u82 82) u88 88),Z2089,Z2089⟩,⟨(R u127 Z3049 127),(R (R Z7561 u88 88) u116 116),(R u127 Z3049 127),(R u127 Z3049 127)⟩,(R (R (R Z4078 u32 32) u76 76) u96 96)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4964 u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1179 u88 88),(R Z6204 u82 82),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2345,(R Z7096 u10 10),Z2345,Z2345⟩,⟨(R u127 Z3251 127),(R Z7850 u116 116),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u1 Z426 1),(R Z5307 u112 112),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1429,(R (R Z6394 u88 88) u118 118),Z1429,Z1429⟩,⟨(R u49 Z2544 49),(R Z7191 u82 82),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3500⟩,⟨⟨Z710,(R (R Z5660 u32 32) u96 96),Z710,Z710⟩,⟨Z1765,Z6616,Z1765,Z1765⟩,⟨Z2874,(R Z7374 u116 116),Z2874,Z2874⟩,Z3762⟩,⟨⟨Z975,(R Z6062 u70 70),Z975,Z975⟩,⟨Z2135,(R (R Z6943 u70 70) u116 116),Z2135,Z2135⟩,⟨Z3101,Z7629,Z3101,Z3101⟩,Z4292⟩⟩,⟨⟨⟨(R (R u68 Z190 68) u100 100),(R (R Z5047 u76 76) u112 112),(R (R u68 Z190 68) u100 100),(R (R u68 Z190 68) u100 100)⟩,⟨(R Z1208 u32 32),(R Z6231 u82 82),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R Z2373 u38 38),(R (R Z7116 u10 10) u118 118),(R Z2373 u38 38),(R Z2373 u38 38)⟩,(R u63 Z3269 63)⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R Z5370 u32 32) u96 96),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1492,(R Z6442 u118 118),Z1492,Z1492⟩,⟨(R u113 Z2632 113),(R Z7215 u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3572⟩,⟨⟨(R u15 Z739 15),(R (R Z5741 u32 32) u96 96),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1885,(R (R Z6683 u44 44) u118 118),Z1885,Z1885⟩,⟨(R u113 Z2952 113),(R Z7495 u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3814⟩,⟨⟨Z1052,(R Z6100 u70 70),Z1052,Z1052⟩,⟨Z2172,(R (R Z6979 u70 70) u116 116),Z2172,Z2172⟩,⟨(R u63 Z3140 63),(R Z7678 u44 44),(R u63 Z3140 63),(R u63 Z3140 63)⟩,(R (R Z4542 u32 32) u96 96)⟩⟩,⟨⟨⟨Z261,(R (R Z5143 u32 32) u96 96),Z261,Z261⟩,⟨(R u26 Z1297 26),Z6291,(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z7140 u10 10) u44 44),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3373⟩,⟨⟨(R (R (R Z587 u4 4) u10 10) u44 44),(R Z5412 u112 112),(R (R (R Z587 u4 4) u10 10) u44 44),(R (R (R Z587 u4 4) u10 10) u44 44)⟩,⟨Z1520,Z6536,Z1520,Z1520⟩,⟨Z2700,(R (R Z7246 u82 82) u118 118),Z2700,Z2700⟩,Z3654⟩,⟨⟨(R u15 Z760 15),(R Z5834 u112 112),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1977,(R (R (R Z6884 u10 10) u70 70) u82 82),Z1977,Z1977⟩,⟨Z3003,(R Z7525 u88 88),Z3003,Z3003⟩,Z3866⟩,⟨⟨Z1080,(R Z6139 u10 10),Z1080,Z1080⟩,⟨Z2188,(R (R (R Z7039 u10 10) u82 82) u88 88),Z2188,Z2188⟩,⟨Z3196,(R Z7726 u44 44),Z3196,Z3196⟩,(R (R Z4802 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4853 u32 32) u96 96),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1086,(R (R Z6152 u10 10) u44 44),Z1086,Z1086⟩,⟨Z2223,(R (R Z7044 u10 10) u82 82),Z2223,Z2223⟩,⟨Z3201,(R Z7736 u44 44),Z3201,Z3201⟩⟩,⟨⟨(R Z272 u38 38),(R Z5168 u112 112),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u26 (R Z1311 u10 10) 26),Z6311,(R u26 (R Z1311 u10 10) 26),(R u26 (R Z1311 u10 10) 26)⟩,⟨(R (R Z2476 u40 40) u44 44),(R (R Z7150 u10 10) u118 118),(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,Z3392⟩,⟨⟨Z618,Z5417,Z618,Z618⟩,⟨(R (R Z1547 u90 90) u96 96),Z6548,(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨(R u113 Z2739 113),(R Z7256 u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3666⟩,⟨⟨(R u79 Z786 79),Z5846,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u104 Z2007 104),(R (R Z6890 u10 10) u70 70),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R Z3014 u90 90),(R Z7530 u88 88),(R Z3014 u90 90),(R Z3014 u90 90)⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4933 u76 76) u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1129,(R Z6182 u82 82),Z1129,Z1129⟩,⟨Z2312,(R (R Z7084 u10 10) u88 88),Z2312,Z2312⟩,⟨(R u63 Z3234 63),(R (R Z7815 u116 116) u118 118),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z356,(R (R Z5236 u32 32) u96 96),Z356,Z356⟩,⟨Z1393,(R Z6364 u88 88),Z1393,Z1393⟩,⟨(R u113 Z2532 113),(R (R Z7172 u10 10) u118 118),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3462⟩,⟨⟨Z691,(R (R Z5601 u32 32) u96 96),Z691,Z691⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6588,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u127 Z2837 127),(R Z7308 u88 88),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3721⟩,⟨⟨Z951,(R (R Z6036 u70 70) u82 82),Z951,Z951⟩,⟨Z2109,(R (R (R Z6912 u44 44) u70 70) u82 82),Z2109,Z2109⟩,⟨(R u127 Z3061 127),(R Z7573 u44 44),(R u127 Z3061 127),(R u127 Z3061 127)⟩,(R (R Z4210 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R (R Z5004 u32 32) u76 76) u96 96),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1186,(R (R Z6216 u44 44) u82 82),Z1186,Z1186⟩,⟨Z2352,(R (R Z7104 u10 10) u116 116),Z2352,Z2352⟩,(R u127 Z3256 127)⟩,⟨⟨(R u65 Z446 65),Z5325,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1447,(R Z6400 u88 88),Z1447,Z1447⟩,⟨(R u49 Z2549 49),(R (R Z7203 u82 82) u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3517⟩,⟨⟨(R Z721 u70 70),(R (R (R Z5728 u32 32) u96 96) u112 112),(R Z721 u70 70),(R Z721 u70 70)⟩,⟨Z1808,Z6627,Z1808,Z1808⟩,⟨(R Z2884 u40 40),(R Z7401 u88 88),(R Z2884 u40 40),(R Z2884 u40 40)⟩,Z3771⟩,⟨⟨Z985,(R Z6079 u70 70),Z985,Z985⟩,⟨Z2153,(R (R Z6949 u70 70) u88 88),Z2153,Z2153⟩,⟨Z3116,(R Z7638 u44 44),Z3116,Z3116⟩,(R (R Z4326 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z5083,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1280,Z6246,Z1280,Z1280⟩,⟨(R u102 Z2383 102),(R Z7122 u10 10),(R u102 Z2383 102),(R u102 Z2383 102)⟩,(R u127 Z3295 127)⟩,⟨⟨(R u15 Z518 15),Z5396,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1497,(R Z6474 u44 44),Z1497,Z1497⟩,⟨(R Z2645 u116 116),(R Z7228 u82 82),(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3596⟩,⟨⟨(R u79 Z745 79),(R (R (R Z5747 u32 32) u96 96) u112 112),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u102 Z1899 102),(R Z6694 u118 118),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2961,(R Z7503 u88 88),Z2961,Z2961⟩,Z3829⟩,⟨⟨Z1063,(R Z6112 u10 10),Z1063,Z1063⟩,⟨Z2177,(R (R Z6996 u44 44) u70 70),Z2177,Z2177⟩,⟨(R u127 Z3162 127),(R Z7686 u116 116),(R u127 Z3162 127),(R u127 Z3162 127)⟩,(R Z4634 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4857 u32 32) u96 96),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1090,(R (R Z6159 u10 10) u116 116),Z1090,Z1090⟩,⟨Z2237,(R (R Z7049 u10 10) u82 82),Z2237,Z2237⟩,⟨Z3213,(R Z7759 u44 44),Z3213,Z3213⟩⟩,⟨⟨(R u15 Z320 15),(R Z5183 u112 112),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1366,Z6335,Z1366,Z1366⟩,⟨(R u49 Z2509 49),(R (R Z7160 u10 10) u116 116),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3432⟩,⟨⟨(R u15 Z634 15),(R (R Z5457 u32 32) u96 96),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R Z1552 u90 90) u96 96),Z6556,(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,⟨(R Z2750 u118 118),(R (R Z7269 u82 82) u116 116),(R Z2750 u118 118),(R Z2750 u118 118)⟩,Z3682⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5861,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2029,(R (R (R Z6896 u10 10) u44 44) u70 70),Z2029,Z2029⟩,⟨Z3018,(R (R Z7541 u44 44) u88 88),Z3018,Z3018⟩,Z3884⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4939 u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1154,(R Z6192 u82 82),Z1154,Z1154⟩,⟨Z2327,(R (R Z7089 u10 10) u88 88),Z2327,Z2327⟩,⟨(R u63 Z3239 63),(R Z7841 u116 116),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R Z377 u40 40),(R (R Z5261 u32 32) u96 96),(R Z377 u40 40),(R Z377 u40 40)⟩,⟨(R u26 Z1398 26),(R Z6372 u88 88),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R u113 Z2536 113),(R Z7178 u82 82),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3488⟩,⟨⟨Z695,(R (R Z5606 u32 32) u96 96),Z695,Z695⟩,⟨Z1712,Z6607,Z1712,Z1712⟩,⟨(R u127 Z2847 127),Z7331,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3745⟩,⟨⟨Z966,(R (R Z6047 u70 70) u88 88),Z966,Z966⟩,⟨Z2115,(R (R Z6918 u70 70) u88 88),Z2115,Z2115⟩,⟨Z3086,(R Z7586 u118 118),Z3086,Z3086⟩,Z4262⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R (R Z5008 u32 32) u76 76) u96 96) u112 112),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1194,(R (R Z6222 u82 82) u116 116),Z1194,Z1194⟩,⟨Z2360,(R Z7108 u10 10),Z2360,Z2360⟩,(R u127 Z3260 127)⟩,⟨⟨(R u65 Z452 65),Z5351,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1473,Z6412,Z1473,Z1473⟩,⟨(R (R (R Z2593 u82 82) u116 116) u118 118),(R (R Z7207 u82 82) u88 88),(R (R (R Z2593 u82 82) u116 116) u118 118),(R (R (R Z2593 u82 82) u116 116) u118 118)⟩,Z3536⟩,⟨⟨(R u15 Z727 15),(R (R Z5732 u32 32) u96 96),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1815 u100 100),Z6660,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2920 49),(R (R Z7409 u88 88) u118 118),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3794⟩,⟨⟨(R u68 Z1004 68),(R Z6087 u70 70),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2164,(R (R (R Z6956 u70 70) u88 88) u116 116),Z2164,Z2164⟩,⟨(R Z3121 u116 116),(R Z7649 u116 116),(R Z3121 u116 116),(R Z3121 u116 116)⟩,(R (R Z4472 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z5087,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1286 u90 90),Z6262,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2393,(R (R Z7126 u10 10) u118 118),Z2393,Z2393⟩,Z3320⟩,⟨⟨(R u79 Z550 79),(R Z5404 u112 112),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u26 Z1506 26),Z6490,(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u36 Z2659 36),(R (R Z7236 u82 82) u118 118),(R u36 Z2659 36),(R u36 Z2659 36)⟩,Z3633⟩,⟨⟨(R u79 Z749 79),(R (R Z5751 u32 32) u96 96),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u102 Z1906 102),(R (R Z6703 u116 116) u118 118),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u26 Z2981 26),(R Z7511 u88 88),(R u26 Z2981 26),(R u26 Z2981 26)⟩,Z3847⟩,⟨⟨Z1071,(R Z6119 u10 10),Z1071,Z1071⟩,⟨Z2181,(R (R Z7007 u70 70) u118 118),Z2181,Z2181⟩,⟨Z3175,(R Z7700 u44 44),Z3175,Z3175⟩,Z4701⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4904 u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1094,(R (R Z6164 u10 10) u118 118),Z1094,Z1094⟩,⟨Z2271,(R (R Z7054 u10 10) u88 88),Z2271,Z2271⟩,⟨(R Z3224 u118 118),(R Z7768 u118 118),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u79 Z335 79),(R Z5189 u112 112),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1375,Z6348,Z1375,Z1375⟩,⟨(R u49 Z2524 49),(R (R (R Z7164 u10 10) u44 44) u116 116),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3437⟩,⟨⟨(R u79 Z648 79),(R (R Z5461 u32 32) u96 96),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6562 u118 118),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2777 u38 38),(R (R (R Z7285 u44 44) u82 82) u118 118),(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3688⟩,⟨⟨(R u26 Z875 26),Z5867,(R u26 Z875 26),(R u26 Z875 26)⟩,⟨(R (R u104 (R Z2081 u100 100) 104) u112 112),(R (R Z6900 u10 10) u70 70),(R (R u104 (R Z2081 u100 100) 104) u112 112),(R (R u104 (R Z2081 u100 100) 104) u112 112)⟩,⟨(R u63 Z3025 63),(R (R (R Z7558 u44 44) u88 88) u116 116),(R u63 Z3025 63),(R u63 Z3025 63)⟩,(R Z4058 u76 76)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4950 u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1171,(R Z6199 u82 82),Z1171,Z1171⟩,⟨Z2342,(R (R (R Z7093 u10 10) u88 88) u118 118),Z2342,Z2342⟩,⟨(R u127 Z3248 127),(R (R Z7847 u44 44) u116 116),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u104 (R u68 Z397 68) 104),(R (R Z5266 u32 32) u96 96),(R u104 (R u68 Z397 68) 104),(R u104 (R u68 Z397 68) 104)⟩,⟨(R u26 Z1409 26),(R Z6386 u88 88),(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨Z2541,(R (R Z7186 u82 82) u118 118),Z2541,Z2541⟩,Z3495⟩,⟨⟨Z704,Z5650,Z704,Z704⟩,⟨(R u102 Z1756 102),(R Z6612 u44 44),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨Z2855,(R Z7351 u118 118),Z2855,Z2855⟩,Z3759⟩,⟨⟨Z971,(R Z6054 u70 70),Z971,Z971⟩,⟨Z2131,(R Z6934 u70 70),Z2131,Z2131⟩,⟨(R Z3096 u44 44),(R Z7610 u118 118),(R Z3096 u44 44),(R Z3096 u44 44)⟩,Z4282⟩⟩,⟨⟨⟨(R u68 Z179 68),(R (R Z5032 u76 76) u112 112),(R u68 Z179 68),(R u68 Z179 68)⟩,⟨(R Z1203 u32 32),(R (R Z6227 u82 82) u118 118),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R Z2369 u38 38),(R (R Z7113 u10 10) u44 44),(R Z2369 u38 38),(R Z2369 u38 38)⟩,(R u63 Z3265 63)⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R Z5367 u32 32) u96 96),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1481,(R Z6432 u44 44),Z1481,Z1481⟩,⟨(R u49 Z2597 49),(R (R (R Z7212 u82 82) u88 88) u116 116),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3547⟩,⟨⟨(R u15 Z732 15),(R (R Z5737 u32 32) u96 96),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R (R u36 (R Z1843 u4 4) 36) u40 40) u44 44),(R Z6676 u44 44),(R (R (R u36 (R Z1843 u4 4) 36) u40 40) u44 44),(R (R (R u36 (R Z1843 u4 4) 36) u40 40) u44 44)⟩,⟨(R u113 Z2943 113),(R (R Z7481 u44 44) u118 118),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3810⟩,⟨⟨Z1046,(R (R Z6095 u70 70) u118 118),Z1046,Z1046⟩,⟨Z2169,(R (R Z6969 u70 70) u118 118),Z2169,Z2169⟩,⟨(R u63 Z3127 63),(R Z7662 u44 44),(R u63 Z3127 63),(R u63 Z3127 63)⟩,(R (R Z4536 u32 32) u96 96)⟩⟩,⟨⟨⟨(R Z244 u70 70),(R (R Z5140 u32 32) u96 96),(R Z244 u70 70),(R Z244 u70 70)⟩,⟨(R u26 Z1292 26),(R Z6282 u116 116),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z7133 u10 10),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3326⟩,⟨⟨(R u79 Z557 79),(R Z5408 u112 112),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u26 Z1517 26),(R Z6524 u116 116),(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨(R u36 Z2666 36),(R (R Z7243 u44 44) u82 82),(R u36 Z2666 36),(R u36 Z2666 36)⟩,Z3641⟩,⟨⟨(R u79 Z754 79),(R Z5824 u112 112),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u104 (R u102 Z1952 102) 104),(R Z6708 u116 116),(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨Z2994,(R (R Z7520 u88 88) u118 118),Z2994,Z2994⟩,Z3860⟩,⟨⟨Z1076,(R Z6132 u10 10),Z1076,Z1076⟩,⟨Z2185,(R (R (R Z7034 u70 70) u116 116) u118 118),Z2185,Z2185⟩,⟨Z3189,(R Z7723 u44 44),Z3189,Z3189⟩,Z4781⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4918 u76 76),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R (R Z1124 u82 82) u88 88) u118 118),(R Z6176 u82 82),(R (R (R Z1124 u82 82) u88 88) u118 118),(R (R (R Z1124 u82 82) u88 88) u118 118)⟩,⟨(R (R (R Z2293 u76 76) u100 100) u112 112),(R Z7067 u10 10),(R (R (R Z2293 u76 76) u100 100) u112 112),(R (R (R Z2293 u76 76) u100 100) u112 112)⟩,⟨(R Z3228 u118 118),(R Z7796 u118 118),(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨(R u79 Z344 79),(R Z5204 u112 112),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1388,(R Z6356 u88 88),Z1388,Z1388⟩,⟨(R u113 Z2528 113),(R (R Z7168 u10 10) u118 118),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3455⟩,⟨⟨(R u79 Z659 79),Z5486,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6568,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u63 Z2814 63),(R (R (R Z7290 u82 82) u116 116) u118 118),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3708⟩,⟨⟨Z941,(R (R Z6031 u10 10) u70 70),Z941,Z941⟩,⟨Z2095,(R (R Z6905 u70 70) u82 82),Z2095,Z2095⟩,⟨(R u127 Z3050 127),(R (R (R Z7564 u88 88) u116 116) u118 118),(R u127 Z3050 127),(R u127 Z3050 127)⟩,(R (R (R Z4079 u32 32) u76 76) u96 96)⟩⟩,⟨⟨⟨Z88,(R (R (R Z4980 u32 32) u76 76) u96 96),Z88,Z88⟩,⟨(R Z1180 u88 88),(R Z6211 u82 82),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2347,(R Z7097 u10 10),Z2347,Z2347⟩,⟨(R u127 Z3252 127),(R (R Z7852 u116 116) u118 118),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u65 Z434 65),Z5311,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R Z6395 u88 88) u118 118),(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,⟨(R u49 Z2545 49),(R (R Z7197 u44 44) u82 82),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3501⟩,⟨⟨Z713,(R (R Z5661 u32 32) u96 96),Z713,Z713⟩,⟨(R u36 Z1770 36),(R Z6619 u116 116),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨Z2877,(R (R Z7389 u44 44) u116 116),Z2877,Z2877⟩,Z3763⟩,⟨⟨Z977,(R Z6063 u70 70),Z977,Z977⟩,⟨Z2136,(R (R Z6944 u70 70) u118 118),Z2136,Z2136⟩,⟨Z3107,(R Z7631 u116 116),Z3107,Z3107⟩,(R Z4298 u112 112)⟩⟩,⟨⟨⟨(R (R (R u68 Z191 68) u76 76) u100 100),(R Z5054 u76 76),(R (R (R u68 Z191 68) u76 76) u100 100),(R (R (R u68 Z191 68) u76 76) u100 100)⟩,⟨Z1235,(R Z6232 u82 82),Z1235,Z1235⟩,⟨(R u102 Z2379 102),(R Z7117 u10 10),(R u102 Z2379 102),(R u102 Z2379 102)⟩,(R u63 Z3270 63)⟩,⟨⟨(R Z510 u90 90),(R (R Z5371 u32 32) u96 96),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1493,Z6448,Z1493,Z1493⟩,⟨(R u113 Z2633 113),(R Z7216 u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3575⟩,⟨⟨(R u15 Z741 15),(R (R Z5742 u32 32) u96 96),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1892 u38 38),(R (R Z6684 u44 44) u118 118),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2953 113),(R (R Z7496 u44 44) u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3816⟩,⟨⟨Z1053,(R (R Z6102 u10 10) u82 82),Z1053,Z1053⟩,⟨Z2173,(R (R Z6980 u70 70) u118 118),Z2173,Z2173⟩,⟨(R u127 Z3151 127),(R (R Z7679 u44 44) u116 116),(R u127 Z3151 127),(R u127 Z3151 127)⟩,(R (R Z4544 u32 32) u96 96)⟩⟩,⟨⟨⟨Z268,(R (R (R Z5144 u32 32) u96 96) u112 112),Z268,Z268⟩,⟨(R u26 Z1299 26),Z6292,(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7141 u10 10),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3375⟩,⟨⟨(R (R Z588 u10 10) u44 44),(R Z5413 u112 112),(R (R Z588 u10 10) u44 44),(R (R Z588 u10 10) u44 44)⟩,⟨Z1534,Z6538,Z1534,Z1534⟩,⟨(R u49 Z2706 49),(R Z7247 u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3656⟩,⟨⟨(R u15 Z762 15),Z5835,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z2001 u40 40),(R (R Z6885 u10 10) u70 70),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z3005,(R (R Z7526 u44 44) u88 88),Z3005,Z3005⟩,Z3868⟩,⟨⟨Z1081,(R Z6140 u10 10),Z1081,Z1081⟩,⟨(R Z2212 u44 44),(R (R Z7040 u10 10) u82 82),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3197,(R Z7727 u116 116),Z3197,Z3197⟩,(R (R Z4827 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4854 u32 32) u96 96),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1087,(R Z6155 u10 10),Z1087,Z1087⟩,⟨Z2224,(R (R Z7045 u10 10) u82 82),Z2224,Z2224⟩,⟨Z3203,(R Z7743 u44 44),Z3203,Z3203⟩⟩,⟨⟨(R Z273 u38 38),Z5173,(R Z273 u38 38),(R Z273 u38 38)⟩,⟨(R u26 (R Z1314 u10 10) 26),Z6312,(R u26 (R Z1314 u10 10) 26),(R u26 (R Z1314 u10 10) 26)⟩,⟨(R Z2477 u44 44),(R Z7151 u10 10),(R Z2477 u44 44),(R Z2477 u44 44)⟩,Z3394⟩,⟨⟨(R u15 Z619 15),(R (R Z5432 u32 32) u96 96),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R (R Z1548 u90 90) u96 96),(R Z6551 u44 44),(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨(R u113 Z2743 113),(R (R Z7260 u44 44) u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3668⟩,⟨⟨(R (R (R Z810 u76 76) u96 96) u112 112),(R Z5849 u112 112),(R (R (R Z810 u76 76) u96 96) u112 112),(R (R (R Z810 u76 76) u96 96) u112 112)⟩,⟨(R u104 Z2009 104),(R (R Z6891 u10 10) u70 70),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R Z3015 u90 90),(R (R Z7534 u44 44) u88 88),(R Z3015 u90 90),(R Z3015 u90 90)⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4934 u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1130,(R Z6184 u82 82),Z1130,Z1130⟩,⟨Z2313,(R (R Z7085 u10 10) u88 88),Z2313,Z2313⟩,⟨(R u63 Z3235 63),(R Z7816 u116 116),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R Z374 u4 4),Z5241,(R Z374 u4 4),(R Z374 u4 4)⟩,⟨Z1394,(R Z6366 u88 88),Z1394,Z1394⟩,⟨(R u113 Z2533 113),(R (R Z7174 u82 82) u88 88),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3463⟩,⟨⟨(R Z692 u10 10),(R (R Z5602 u32 32) u96 96),(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6595 u118 118),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u127 Z2840 127),(R Z7310 u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3724⟩,⟨⟨Z952,(R Z6038 u70 70),Z952,Z952⟩,⟨Z2110,(R (R (R Z6914 u70 70) u82 82) u116 116),Z2110,Z2110⟩,⟨(R u127 Z3062 127),Z7577,(R u127 Z3062 127),(R u127 Z3062 127)⟩,(R (R Z4212 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R (R Z5005 u32 32) u76 76) u96 96),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1188,(R Z6219 u82 82),Z1188,Z1188⟩,⟨Z2354,(R (R Z7105 u10 10) u118 118),Z2354,Z2354⟩,(R u127 Z3257 127)⟩,⟨⟨(R u65 Z447 65),Z5326,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1468,Z6406,Z1468,Z1468⟩,⟨(R u49 Z2550 49),(R (R Z7204 u82 82) u88 88),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3519⟩,⟨⟨(R Z722 u70 70),(R (R Z5729 u32 32) u96 96),(R Z722 u70 70),(R Z722 u70 70)⟩,⟨(R Z1812 u100 100),Z6628,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R Z2885 u40 40),(R Z7402 u88 88),(R Z2885 u40 40),(R Z2885 u40 40)⟩,Z3773⟩,⟨⟨Z988,(R (R Z6082 u44 44) u70 70),Z988,Z988⟩,⟨(R (R Z2159 u10 10) u44 44),(R (R Z6950 u70 70) u88 88),(R (R Z2159 u10 10) u44 44),(R (R Z2159 u10 10) u44 44)⟩,⟨(R Z3118 u116 116),(R Z7640 u116 116),(R Z3118 u116 116),(R Z3118 u116 116)⟩,(R (R Z4328 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z5084 u112 112),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1282 u90 90),Z6250,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2384,(R (R Z7123 u10 10) u44 44),Z2384,Z2384⟩,(R (R Z3316 u96 96) u112 112)⟩,⟨⟨(R u15 Z519 15),Z5400,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1499,(R Z6476 u44 44),Z1499,Z1499⟩,⟨(R u36 Z2653 36),(R Z7229 u82 82),(R u36 Z2653 36),(R u36 Z2653 36)⟩,Z3613⟩,⟨⟨(R u79 Z746 79),(R (R (R Z5748 u32 32) u96 96) u112 112),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u102 Z1900 102),(R Z6695 u118 118),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2965,(R (R Z7507 u44 44) u88 88),Z2965,Z2965⟩,Z3830⟩,⟨⟨Z1064,(R (R Z6114 u10 10) u88 88),Z1064,Z1064⟩,⟨Z2178,(R (R Z6998 u70 70) u116 116),Z2178,Z2178⟩,⟨(R u127 Z3163 127),(R Z7692 u44 44),(R u127 Z3163 127),(R u127 Z3163 127)⟩,Z4661⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4858 u32 32) u96 96),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1091,(R (R Z6160 u10 10) u116 116),Z1091,Z1091⟩,⟨Z2238,(R (R (R Z7050 u10 10) u82 82) u116 116),Z2238,Z2238⟩,⟨Z3216,(R (R Z7760 u44 44) u116 116),Z3216,Z3216⟩⟩,⟨⟨(R u79 Z328 79),Z5184,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1369,Z6336,Z1369,Z1369⟩,⟨(R u49 Z2510 49),(R (R Z7161 u10 10) u118 118),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3433⟩,⟨⟨(R u79 Z645 79),(R (R Z5458 u32 32) u96 96),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6558 u116 116),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2768,(R (R Z7270 u82 82) u118 118),Z2768,Z2768⟩,Z3683⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5863 u112 112),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u104 (R u102 Z2059 102) 104),(R (R Z6897 u10 10) u70 70),(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨(R u63 Z3019 63),(R (R Z7543 u88 88) u116 116),(R u63 Z3019 63),(R u63 Z3019 63)⟩,Z3885⟩⟩,⟨⟨⟨Z35,(R (R (R Z4941 u32 32) u76 76) u96 96),Z35,Z35⟩,⟨Z1155,(R Z6194 u82 82),Z1155,Z1155⟩,⟨Z2328,(R (R (R Z7090 u10 10) u44 44) u88 88),Z2328,Z2328⟩,⟨(R u63 Z3241 63),(R (R Z7843 u44 44) u116 116),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R (R Z378 u4 4) u40 40),(R (R Z5262 u32 32) u96 96),(R (R Z378 u4 4) u40 40),(R (R Z378 u4 4) u40 40)⟩,⟨Z1402,(R Z6380 u88 88),Z1402,Z1402⟩,⟨(R u113 Z2537 113),(R Z7180 u82 82),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3489⟩,⟨⟨(R Z696 u10 10),(R (R Z5607 u32 32) u96 96),(R Z696 u10 10),(R Z696 u10 10)⟩,⟨(R u36 Z1726 36),Z6608,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R u127 Z2849 127),(R Z7338 u44 44),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3746⟩,⟨⟨Z967,(R (R Z6048 u70 70) u88 88),Z967,Z967⟩,⟨Z2119,(R (R Z6929 u70 70) u116 116),Z2119,Z2119⟩,⟨(R Z3092 u44 44),Z7587,(R Z3092 u44 44),(R Z3092 u44 44)⟩,Z4264⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R Z5009 u32 32) u76 76) u96 96),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1195,(R (R Z6223 u82 82) u116 116),Z1195,Z1195⟩,⟨Z2361,(R Z7109 u10 10),Z2361,Z2361⟩,(R u127 Z3261 127)⟩,⟨⟨Z455,(R (R Z5352 u32 32) u96 96),Z455,Z455⟩,⟨Z1478,Z6414,Z1478,Z1478⟩,⟨Z2594,(R (R Z7209 u82 82) u88 88),Z2594,Z2594⟩,Z3540⟩,⟨⟨(R u15 Z728 15),(R (R (R Z5734 u32 32) u96 96) u112 112),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1817,(R Z6664 u116 116),Z1817,Z1817⟩,⟨(R u49 Z2921 49),(R Z7429 u44 44),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3795⟩,⟨⟨(R (R (R Z1018 u82 82) u88 88) u116 116),(R Z6088 u70 70),(R (R (R Z1018 u82 82) u88 88) u116 116),(R (R (R Z1018 u82 82) u88 88) u116 116)⟩,⟨Z2165,(R (R (R Z6957 u70 70) u88 88) u118 118),Z2165,Z2165⟩,⟨(R Z3122 u116 116),(R Z7650 u118 118),(R Z3122 u116 116),(R Z3122 u116 116)⟩,(R (R Z4524 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z5091 u32 32) u96 96),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1287,Z6263,Z1287,Z1287⟩,⟨(R u102 Z2394 102),(R Z7127 u10 10),(R u102 Z2394 102),(R u102 Z2394 102)⟩,Z3322⟩,⟨⟨(R u79 Z551 79),Z5405,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u26 Z1507 26),Z6495,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u36 Z2661 36),(R Z7237 u82 82),(R u36 Z2661 36),(R u36 Z2661 36)⟩,Z3635⟩,⟨⟨(R u79 Z750 79),(R (R Z5752 u32 32) u96 96),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u102 Z1907 102),(R (R Z6704 u116 116) u118 118),(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R u26 Z2984 26),(R Z7512 u88 88),(R u26 Z2984 26),(R u26 Z2984 26)⟩,Z3854⟩,⟨⟨Z1072,(R Z6122 u10 10),Z1072,Z1072⟩,⟨Z2182,(R (R (R Z7028 u44 44) u70 70) u116 116),Z2182,Z2182⟩,⟨Z3177,(R Z7707 u44 44),Z3177,Z3177⟩,(R (R (R Z4740 u32 32) u76 76) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4906 u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1095,(R Z6168 u10 10),Z1095,Z1095⟩,⟨(R (R (R Z2290 u76 76) u100 100) u112 112),(R Z7056 u10 10),(R (R (R Z2290 u76 76) u100 100) u112 112),(R (R (R Z2290 u76 76) u100 100) u112 112)⟩,⟨(R Z3225 u118 118),(R Z7771 u44 44),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u79 Z340 79),Z5191,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1377,(R Z6350 u88 88),Z1377,Z1377⟩,⟨(R u113 Z2525 113),(R (R (R Z7165 u10 10) u44 44) u118 118),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3439⟩,⟨⟨(R u79 Z656 79),(R (R Z5462 u32 32) u96 96),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6563 u118 118),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2778 u38 38),(R (R Z7287 u82 82) u116 116),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3697⟩,⟨⟨Z887,(R Z5870 u112 112),Z887,Z887⟩,⟨Z2083,(R (R Z6901 u70 70) u82 82),Z2083,Z2083⟩,⟨(R u63 Z3037 63),(R (R (R Z7559 u44 44) u88 88) u118 118),(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R Z4060 u76 76)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4951 u76 76),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z1176 u88 88),(R Z6202 u82 82),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2343,(R (R Z7094 u10 10) u88 88),Z2343,Z2343⟩,⟨(R u127 Z3249 127),(R (R Z7848 u44 44) u118 118),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z406,(R (R Z5267 u32 32) u96 96),Z406,Z406⟩,⟨(R u26 Z1410 26),(R Z6388 u88 88),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R u49 Z2542 49),(R (R Z7188 u82 82) u88 88),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3496⟩,⟨⟨Z707,(R (R Z5656 u32 32) u96 96),Z707,Z707⟩,⟨(R u102 Z1757 102),Z6614,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2859,(R Z7357 u44 44),Z2859,Z2859⟩,Z3760⟩,⟨⟨Z972,(R Z6059 u70 70),Z972,Z972⟩,⟨Z2133,(R Z6935 u70 70),Z2133,Z2133⟩,⟨(R Z3097 u44 44),Z7611,(R Z3097 u44 44),(R Z3097 u44 44)⟩,Z4284⟩⟩,⟨⟨⟨(R (R u68 Z188 68) u76 76),(R Z5035 u76 76),(R (R u68 Z188 68) u76 76),(R (R u68 Z188 68) u76 76)⟩,⟨(R Z1204 u32 32),(R (R Z6228 u82 82) u118 118),(R Z1204 u32 32),(R Z1204 u32 32)⟩,⟨(R Z2370 u38 38),(R Z7114 u10 10),(R Z2370 u38 38),(R Z2370 u38 38)⟩,(R u63 Z3266 63)⟩,⟨⟨(R Z507 u76 76),(R (R Z5368 u32 32) u96 96),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1482,Z6435,Z1482,Z1482⟩,⟨(R u49 Z2598 49),(R (R (R Z7213 u82 82) u88 88) u118 118),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3550⟩,⟨⟨(R u15 Z734 15),(R (R (R Z5739 u32 32) u96 96) u112 112),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R (R (R u36 (R Z1844 u4 4) 36) u40 40) u44 44),(R (R Z6680 u44 44) u116 116),(R (R (R u36 (R Z1844 u4 4) 36) u40 40) u44 44),(R (R (R u36 (R Z1844 u4 4) 36) u40 40) u44 44)⟩,⟨(R u113 Z2946 113),(R Z7489 u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3811⟩,⟨⟨Z1048,(R (R Z6096 u70 70) u118 118),Z1048,Z1048⟩,⟨Z2170,(R Z6970 u70 70),Z2170,Z2170⟩,⟨(R u63 Z3128 63),(R Z7664 u116 116),(R u63 Z3128 63),(R u63 Z3128 63)⟩,(R (R (R Z4538 u32 32) u96 96) u112 112)⟩⟩,⟨⟨⟨Z249,(R (R Z5141 u32 32) u96 96),Z249,Z249⟩,⟨(R u26 Z1293 26),(R Z6286 u118 118),(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z7134 u10 10) u116 116),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3328⟩,⟨⟨(R Z562 u76 76),Z5409,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u26 Z1518 26),Z6530,(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨(R u36 Z2667 36),(R Z7244 u82 82),(R u36 Z2667 36),(R u36 Z2667 36)⟩,Z3642⟩,⟨⟨(R u79 Z757 79),(R Z5828 u112 112),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u104 (R u102 Z1961 102) 104),(R Z6710 u118 118),(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨Z2997,(R Z7521 u88 88),Z2997,Z2997⟩,Z3861⟩,⟨⟨Z1077,(R Z6135 u10 10),Z1077,Z1077⟩,⟨Z2186,(R (R Z7036 u70 70) u118 118),Z2186,Z2186⟩,⟨Z3194,(R (R Z7724 u44 44) u116 116),Z3194,Z3194⟩,(R (R Z4788 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4921 u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R (R (R Z1125 u70 70) u82 82) u88 88) u118 118),(R (R Z6178 u82 82) u88 88),(R (R (R (R Z1125 u70 70) u82 82) u88 88) u118 118),(R (R (R (R Z1125 u70 70) u82 82) u88 88) u118 118)⟩,⟨(R (R (R Z2294 u76 76) u100 100) u112 112),(R (R Z7068 u10 10) u88 88),(R (R (R Z2294 u76 76) u100 100) u112 112),(R (R (R Z2294 u76 76) u100 100) u112 112)⟩,⟨(R Z3229 u118 118),(R (R Z7809 u44 44) u116 116),(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨(R u79 Z346 79),Z5205,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1389,(R Z6360 u88 88),Z1389,Z1389⟩,⟨(R u113 Z2529 113),(R Z7169 u10 10),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3456⟩,⟨⟨(R u79 Z660 79),Z5506,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6571,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u63 Z2815 63),(R (R Z7291 u82 82) u116 116),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3710⟩,⟨⟨Z948,(R (R Z6032 u10 10) u70 70),Z948,Z948⟩,⟨Z2102,(R (R Z6906 u70 70) u82 82),Z2102,Z2102⟩,⟨(R u127 Z3051 127),(R (R Z7565 u88 88) u116 116),(R u127 Z3051 127),(R u127 Z3051 127)⟩,(R (R (R Z4080 u32 32) u76 76) u96 96)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4988 u76 76),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1181,(R Z6212 u82 82),Z1181,Z1181⟩,⟨Z2348,(R Z7098 u10 10),Z2348,Z2348⟩,(R u127 Z3253 127)⟩,⟨⟨(R u65 Z437 65),Z5314,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R Z6396 u88 88) u118 118),(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨(R u49 Z2546 49),(R (R Z7199 u82 82) u116 116),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3506⟩,⟨⟨Z716,(R (R Z5662 u32 32) u96 96),Z716,Z716⟩,⟨(R u36 Z1771 36),(R Z6622 u118 118),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R Z2880 u40 40),(R (R Z7395 u116 116) u118 118),(R Z2880 u40 40),(R Z2880 u40 40)⟩,Z3764⟩,⟨⟨Z979,(R Z6067 u70 70),Z979,Z979⟩,⟨Z2141,(R (R Z6946 u70 70) u88 88),Z2141,Z2141⟩,⟨Z3109,(R Z7632 u118 118),Z3109,Z3109⟩,(R Z4300 u112 112)⟩⟩,⟨⟨⟨(R (R (R u68 Z192 68) u76 76) u100 100),Z5057,(R (R (R u68 Z192 68) u76 76) u100 100),(R (R (R u68 Z192 68) u76 76) u100 100)⟩,⟨(R u26 Z1236 26),Z6234,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2380,(R Z7118 u10 10),Z2380,Z2380⟩,(R u63 Z3272 63)⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R (R Z5372 u32 32) u96 96),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1494,Z6454,Z1494,Z1494⟩,⟨(R u113 Z2634 113),(R Z7223 u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3589⟩,⟨⟨(R u79 Z742 79),(R (R (R Z5743 u32 32) u96 96) u112 112),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1893 u38 38),(R Z6687 u44 44),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2955 113),(R Z7500 u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3817⟩,⟨⟨Z1057,(R (R Z6103 u10 10) u82 82),Z1057,Z1057⟩,⟨Z2174,(R (R Z6987 u44 44) u70 70),Z2174,Z2174⟩,⟨(R u127 Z3152 127),(R (R Z7680 u44 44) u118 118),(R u127 Z3152 127),(R u127 Z3152 127)⟩,(R (R Z4548 u32 32) u96 96)⟩⟩,⟨⟨⟨(R Z269 u38 38),(R (R Z5145 u32 32) u96 96),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u26 Z1301 26),(R Z6294 u88 88),(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z7144 u10 10),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3376⟩,⟨⟨(R (R (R Z589 u4 4) u10 10) u44 44),(R Z5414 u112 112),(R (R (R Z589 u4 4) u10 10) u44 44),(R (R (R Z589 u4 4) u10 10) u44 44)⟩,⟨Z1535,Z6539,Z1535,Z1535⟩,⟨(R u49 Z2707 49),(R (R Z7252 u44 44) u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3660⟩,⟨⟨(R u15 Z763 15),Z5836,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z2002 u40 40),(R (R (R Z6887 u10 10) u70 70) u88 88),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z3008,(R Z7527 u88 88),Z3008,Z3008⟩,Z3874⟩,⟨⟨Z1082,(R Z6147 u10 10),Z1082,Z1082⟩,⟨(R Z2214 u44 44),(R (R Z7041 u10 10) u82 82),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3198,Z7729,Z3198,Z3198⟩,(R (R Z4838 u32 32) u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27048 ok27048)
