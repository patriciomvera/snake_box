import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s20889 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 13087506460) (lf 57349) (lf 57349)) (node (lf 1466531) (lf 1098983321566609416) (lf 1466531) (lf 1466531)) (node (lf 7583965201) (lf 12349390886) (lf 7583965201) (lf 7583965201)) (lf 8121147479)) (node (node (lf 756683911430455428) (lf 1135023667417153620) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 129205167055019) (lf 1004418176765280294) (lf 129205167055019) (lf 129205167055019)) (node (lf 9224371956933029675210) (lf 909830491170488380) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 1153060609606975676)) (node (node (lf 88520417976457) (lf 9298140883638609985564) (lf 88520417976457) (lf 88520417976457)) (node (lf 100617327796375) (lf 1098983325056270396) (lf 100617327796375) (lf 100617327796375)) (lf 1925351) (lf 3473695)) (node (node (lf 14698111115) (lf 13825343566) (lf 14698111115) (lf 14698111115)) (node (lf 1035945575865442498) (lf 90169349013516) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 7181262891) (lf 3514795))) (node (node (node (lf 1597579) (lf 13087719478) (lf 1597579) (lf 1597579)) (node (lf 56628540153895) (lf 990896930777956364) (lf 56628540153895) (lf 56628540153895)) (node (lf 8929188018558074372242) (lf 11409391658) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 1693423836756623464)) (node (node (lf 13624254603) (lf 102264245534736) (lf 13624254603) (lf 13624254603)) (node (lf 59927477723149) (lf 1098983323848310826) (lf 59927477723149) (lf 59927477723149)) (node (lf 6510321693) (lf 8560181066288524214332) (lf 6510321693) (lf 6510321693)) (lf 2023663)) (node (node (lf 12013723795) (lf 1008898683024703528) (lf 12013723795) (lf 12013723795)) (node (lf 67623924949035) (lf 127556167467088) (lf 67623924949035) (lf 67623924949035)) (lf 7315693605) (lf 3309875)) (node (node (lf 103914654638221) (lf 1008906378532159542) (lf 103914654638221) (lf 103914654638221)) (node (lf 6107553867) (lf 8117477196528920117260) (lf 6107553867) (lf 6107553867)) (lf 7449731119) (lf 3482023))) (node (node (node (lf 10000343173) (lf 16913031292) (lf 10000343173) (lf 10000343173)) (node (lf 8486322024707295297670) (lf 105013293219860) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 121510330785941) (lf 1507436) (lf 121510330785941) (lf 121510330785941)) (lf 9445854497302812360888)) (node (node (lf 95118293049477) (lf 589848) (lf 95118293049477) (lf 95118293049477)) (node (lf 96218744414351) (lf 884831) (lf 96218744414351) (lf 96218744414351)) (node (lf 1008927827197329564) (lf 1044946171204337738) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 17249050873)) (node (node (lf 116558702747794) (lf 1135001672419442732) (lf 116558702747794) (lf 116558702747794)) (node (lf 8389107771) (lf 134155384815724) (lf 8389107771) (lf 8389107771)) (lf 16040927463) (lf 3506497)) (node (node (lf 1319067) (lf 9298167936022699835476) (lf 1319067) (lf 1319067)) (node (lf 761937) (lf 134150351650836) (lf 761937) (lf 761937)) (lf 7986896947) (lf 3441021))) (node (node (node (lf 13355835527) (lf 123158389325896) (lf 13355835527) (lf 13355835527)) (node (lf 1044928033423917192) (lf 122606553006116) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 16711950549) (lf 14764703824) (lf 16711950549) (lf 16711950549)) (lf 70926889558077)) (node (node (lf 9731956875) (lf 116558702215196) (lf 9731956875) (lf 9731956875)) (node (lf 837769598262853778) (lf 105015978426428) (lf 837769598262853778) (lf 837769598262853778)) (lf 12986944728738600452128) (lf 3457297)) (node (node (lf 10330320810210796666888) (lf 116560447045686) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 21475328032) (lf 9127690248) (lf 21475328032) (lf 21475328032)) (lf 62129453998121) (lf 3162451)) (node (node (lf 2214797329) (lf 860280996443275272) (lf 2214797329) (lf 2214797329)) (node (lf 8781650092016033906830) (lf 103365099356196) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 112434676557187077582389332) (lf 927831143100301328)))) (node (node (node (node (lf 155659) (lf 963877533110681628) (lf 155659) (lf 155659)) (node (lf 10773348921001831055364) (lf 1004392886252634124) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 62128917192721) (lf 115459861659686) (lf 62128917192721) (lf 62128917192721)) (lf 16712130791)) (node (node (lf 92368641532038) (lf 9663873040) (lf 92368641532038) (lf 92368641532038)) (node (lf 8633913990596238000266) (lf 1099000915765919782) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 9224371956382669815962) (lf 108863999836230) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 1056887)) (node (node (lf 87970662170760) (lf 95668786282536) (lf 87970662170760) (lf 87970662170760)) (node (lf 9076653869361651925142) (lf 1004418178912763974) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1990891) (lf 3195173)) (node (node (lf 33537319477269) (lf 14227996756) (lf 33537319477269) (lf 33537319477269)) (node (lf 8486466157489704943750) (lf 93467883945996) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 16846250155) (lf 3309923))) (node (node (node (lf 1089541) (lf 14228414548) (lf 1089541) (lf 1089541)) (node (lf 88859811084653856798556166) (lf 105012756578316) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 6241820755) (lf 108863597101106) (lf 6241820755) (lf 6241820755)) (lf 136905775554745)) (node (node (lf 13624500363) (lf 123154966773776) (lf 13624500363) (lf 13624500363)) (node (lf 103915460059277) (lf 14966898758) (lf 103915460059277) (lf 103915460059277)) (node (lf 68725718556701) (lf 990895278289190972) (lf 68725718556701) (lf 68725718556701)) (lf 1958079)) (node (node (lf 14161436819) (lf 113261241024556) (lf 14161436819) (lf 14161436819)) (node (lf 138001394393267) (lf 1044950575089516626) (lf 138001394393267) (lf 138001394393267)) (lf 16443580645) (lf 3506487)) (node (node (lf 121506572181645) (lf 9150539925943575281722) (lf 121506572181645) (lf 121506572181645)) (node (lf 1053962173398212802) (lf 76973062357004) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 16040911055) (lf 3309941))) (node (node (node (lf 11074183301) (lf 981891933365026870) (lf 11074183301) (lf 11074183301)) (node (lf 57727112241161) (lf 1044940126843371540) (lf 57727112241161) (lf 57727112241161)) (node (lf 16443416725) (lf 12617121852) (lf 16443416725) (lf 16443416725)) (lf 16980599027)) (node (node (lf 774704907479523466) (lf 16643981336) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 855780147877691534) (lf 105015709941810) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1135030266232471708) (lf 9003002010946742485066) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 3162371)) (node (node (lf 1237015) (lf 9150593961442522431532) (lf 1237015) (lf 1237015)) (node (lf 8389107741) (lf 6051198663690790535176) (lf 8389107741) (lf 8389107741)) (lf 16040911047) (lf 3195205)) (node (node (lf 1826977) (lf 105013293342740) (lf 1826977) (lf 1826977)) (node (lf 761869) (lf 909808495837659156) (lf 761869) (lf 761869)) (lf 16846332147) (lf 3383707))) (node (node (node (lf 7305658333200028598407) (lf 136352529055816) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 32438747504683) (lf 1044940127917113380) (lf 32438747504683) (lf 32438747504683)) (node (lf 16644751572) (lf 120960372670546) (lf 16644751572) (lf 16644751572)) (lf 68726792364093)) (node (node (lf 11745222795) (lf 136349911810076) (lf 11745222795) (lf 11745222795)) (node (lf 8929061901273685835922) (lf 12819300432) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 17248821469) (lf 3293461)) (node (node (lf 1946378251) (lf 12483166266) (lf 1946378251) (lf 1946378251)) (node (lf 21475885088) (lf 8117414143935113560072) (lf 21475885088) (lf 21475885088)) (lf 108807751456828358694338600) (lf 3424599)) (node (node (lf 6509830161) (lf 122607895642120) (lf 6509830161) (lf 6509830161)) (node (lf 5436465169) (lf 120957285662756) (lf 5436465169) (lf 5436465169)) (lf 139104933028083) (lf 89619862257680)))) (node (node (node (node (lf 1204357) (lf 837764099630121004) (lf 1204357) (lf 1204357)) (node (lf 774711505958748292) (lf 14966423564) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 12470512451469814947858) (lf 134151559610406) (lf 12470512451469814947858) (lf 12470512451469814947858)) (lf 16577880247)) (node (node (lf 5033271307) (lf 92368640737296) (lf 5033271307) (lf 5033271307)) (node (lf 24741897609229) (lf 105015709876266) (lf 24741897609229) (lf 24741897609229)) (node (lf 53332555816989) (lf 120958627840080) (lf 53332555816989) (lf 53332555816989)) (lf 2105591)) (node (node (lf 1812111379) (lf 116559507521576) (lf 1812111379) (lf 1812111379)) (node (lf 12416630952) (lf 1099000917913403462) (lf 12416630952) (lf 12416630952)) (lf 1990819) (lf 3162407)) (node (node (lf 85837127663781805736280084) (lf 136354072559706) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 57729796874311) (lf 120955675049996) (lf 57729796874311) (lf 57729796874311)) (lf 8389501035) (lf 3309929))) (node (node (node (lf 73733) (lf 14631329882) (lf 73733) (lf 73733)) (node (lf 127005338443943) (lf 860277698713649172) (lf 127005338443943) (lf 127005338443943)) (node (lf 7852499029) (lf 11946262578) (lf 7852499029) (lf 7852499029)) (lf 17249018101)) (node (node (lf 3020038157) (lf 8265069165716397735952) (lf 3020038157) (lf 3020038157)) (node (lf 95119165653132) (lf 778320) (lf 95119165653132) (lf 95119165653132)) (node (lf 139103053766869) (lf 8560280145480326545468) (lf 139103053766869) (lf 139103053766869)) (lf 8658067553)) (node (node (lf 46731190542357) (lf 11543642156) (lf 46731190542357) (lf 46731190542357)) (node (lf 7010609527555859234970) (lf 1044956072647655516) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 1892455) (lf 3440955)) (node (node (lf 8117288054694580748428) (lf 1008922871206674504) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 8634058124478159274122) (lf 97866467393556) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 62129856946281) (lf 3449251))) (node (node (node (lf 4764803079) (lf 927843788759089210) (lf 4764803079) (lf 4764803079)) (node (lf 128104447402149) (lf 1004393987374891044) (lf 128104447402149) (lf 128104447402149)) (node (lf 12618104422856248672278) (lf 134153036005436) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 16846315739)) (node (node (lf 1140973579) (lf 116555749425176) (lf 1140973579) (lf 1140973579)) (node (lf 8781505959233624260750) (lf 1004413779524010034) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 778327) (lf 1044956066809086032) (lf 778327) (lf 778327)) (lf 3293443)) (node (node (lf 12282159251) (lf 116559910174766) (lf 12282159251) (lf 12282159251)) (node (lf 139100905906333) (lf 93467615510536) (lf 139100905906333) (lf 139100905906333)) (lf 15503777959) (lf 3342661)) (node (node (lf 1237135) (lf 127556167467103) (lf 1237135) (lf 1237135)) (node (lf 44535523139655) (lf 9002956945263654748180) (lf 44535523139655) (lf 44535523139655)) (lf 16577880243) (lf 3539327))) (node (node (node (lf 22541666230281) (lf 1008919579315667022) (lf 22541666230281) (lf 22541666230281)) (node (lf 58827831894059) (lf 1099000915631702052) (lf 58827831894059) (lf 58827831894059)) (node (lf 67626072694859) (lf 127558113624156) (lf 67626072694859) (lf 67626072694859)) (lf 139105067245789)) (node (node (lf 13892968591) (lf 954848888547246108) (lf 13892968591) (lf 13892968591)) (node (lf 1396180759362289702) (lf 120959098355804) (lf 1396180759362289702) (lf 1396180759362289702)) (lf 942183) (lf 3490073)) (node (node (lf 6107389979) (lf 14227767368) (lf 6107389979) (lf 6107389979)) (node (lf 696393) (lf 990866690986868744) (lf 696393) (lf 696393)) (lf 1117020816129425576) (lf 3490139)) (node (node (lf 15100813457) (lf 909832137216704520) (lf 15100813457) (lf 15100813457)) (node (lf 62128917192783) (lf 8117414159328276348964) (lf 62128917192783) (lf 62128917192783)) (lf 139104664461525) (lf 107214597963800)))) (node (node (node (node (lf 1204359) (lf 11678277678) (lf 1204359) (lf 1204359)) (node (lf 1026915284114751620) (lf 860290892316508172) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 133605361361107) (lf 111062083518506) (lf 133605361361107) (lf 133605361361107)) (lf 70926621122665)) (node (node (lf 5033517067) (lf 94567664025616) (lf 5033517067) (lf 5033517067)) (node (lf 59926403964941) (lf 945860936517435434) (lf 59926403964941) (lf 59926403964941)) (node (lf 68725718605853) (lf 1098999267706437724) (lf 68725718605853) (lf 68725718605853)) (lf 2056439)) (node (node (lf 10134659219) (lf 1008898681950765096) (lf 10134659219) (lf 10134659219)) (node (lf 16644513960) (lf 111063493083210) (lf 16644513960) (lf 16644513960)) (lf 860261) (lf 3391789)) (node (node (lf 121506572230797) (lf 138553498501216) (lf 121506572230797) (lf 121506572230797)) (node (lf 5436416009) (lf 990893082487259148) (lf 5436416009) (lf 5436416009)) (lf 110016824881924623630630956) (lf 3285391))) (node (node (node (lf 2483200005) (lf 1597552) (lf 2483200005) (lf 2483200005)) (node (lf 6715398561535624495238) (lf 105015709696020) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 14832804051) (lf 1507408) (lf 14832804051) (lf 14832804051)) (lf 16712114361)) (node (node (lf 95118293049483) (lf 11543085080) (lf 95118293049483) (lf 95118293049483)) (node (lf 61026049810471) (lf 14765514844) (lf 61026049810471) (lf 61026049810471)) (node (lf 123709890928797) (lf 1044943972181082182) (lf 123709890928797) (lf 123709890928797)) (lf 1056889)) (node (node (lf 10182981046451145187332) (lf 837764093523214380) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 9224227823600260169882) (lf 127556167499880) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 7047274535) (lf 3375425)) (node (node (lf 8117414157133615890572) (lf 1117015860944044104) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 893003) (lf 115458653700116) (lf 893003) (lf 893003)) (lf 13577380161132323209296) (lf 3219847))) (node (node (node (lf 10134560903) (lf 117658683621448) (lf 10134560903) (lf 10134560903)) (node (lf 128105521160357) (lf 891817740586237988) (lf 128105521160357) (lf 128105521160357)) (node (lf 9076798001593970114710) (lf 13556645962) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 9298289549712696230074)) (node (node (lf 5301723147) (lf 8264916049926136627228) (lf 5301723147) (lf 5301723147)) (node (lf 11289920815357025861650) (lf 1044940128856637490) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1827031) (lf 134148204101712) (lf 1827031) (lf 1827031)) (lf 3293449)) (node (node (lf 14429905047) (lf 954858784151896110) (lf 14429905047) (lf 14429905047)) (node (lf 138551150084252) (lf 108860778528776) (lf 138551150084252) (lf 138551150084252)) (lf 66527500754985) (lf 3342663)) (node (node (lf 2214830105) (lf 1004384089891045384) (lf 2214830105) (lf 2214830105)) (node (lf 1071978770998051014) (lf 93469494558756) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 9224480056519836713138) (lf 10939924496))) (node (node (node (lf 79791760605864921497911300) (lf 981901280086278228) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 96218878664843) (lf 1004400584578973734) (lf 96218878664843) (lf 96218878664843)) (node (lf 121510733439179) (lf 134155988795496) (lf 121510733439179) (lf 121510733439179)) (lf 141304224719037)) (node (node (lf 10035389081661512728588) (lf 8265096193911231774748) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 101717107957911) (lf 134155385372788) (lf 101717107957911) (lf 101717107957911)) (lf 1925349) (lf 3490077)) (node (node (lf 14698127515) (lf 917576) (lf 14698127515) (lf 14698127515)) (node (lf 47834057990151) (lf 6051198665889813790732) (lf 47834057990151) (lf 47834057990151)) (lf 136355080077480) (lf 3408225)) (node (node (lf 417827) (lf 1004418174752014344) (lf 417827) (lf 417827)) (node (lf 7583965257) (lf 990882085223497764) (lf 7583965257) (lf 7583965257)) (lf 1117027414004498644) (lf 117660831105048))))) (node (node (node (node (node (lf 155653) (lf 878301993364799516) (lf 155653) (lf 155653)) (node (lf 1351717) (lf 1099000913752653832) (lf 1351717) (lf 1351717)) (node (lf 62128917192777) (lf 103365233573926) (lf 62128917192777) (lf 62128917192777)) (lf 8121147447)) (node (node (lf 79174032212100) (lf 981902379597906006) (lf 79174032212100) (lf 79174032212100)) (node (lf 6862972516324592599178) (lf 1004423674323501094) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8191345281055680184474) (lf 990895284463304764) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 1153060609606779068)) (node (node (lf 720655664502898824) (lf 9298167905236374257692) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 135801968418983) (lf 108864469598278) (lf 135801968418983) (lf 135801968418983)) (lf 1990887) (lf 3490079)) (node (node (lf 14698373275) (lf 136353267253326) (lf 14698373275) (lf 14698373275)) (node (lf 963883583311200390) (lf 7453223273088327909388) (lf 963883583311200390) (lf 963883583311200390)) (lf 16040943819) (lf 3539297))) (node (node (node (lf 1335443) (lf 589859) (lf 1335443) (lf 1335443)) (node (lf 30239724199943) (lf 1004423672578670604) (lf 30239724199943) (lf 30239724199943)) (node (lf 8929206032956583854226) (lf 990885382684540970) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 1693423836756607080)) (node (node (lf 11476787339) (lf 9664266256) (lf 11476787339) (lf 11476787339)) (node (lf 11068316684945203691532) (lf 12819251250) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 68725987057693) (lf 8117477222917199183932) (lf 68725987057693) (lf 68725987057693)) (lf 2023647)) (node (node (lf 14161207443) (lf 95669054717996) (lf 14161207443) (lf 14161207443)) (node (lf 11585104750433446215706) (lf 12818677840) (lf 11585104750433446215706) (lf 11585104750433446215706)) (lf 958565) (lf 3326259)) (node (node (lf 121506840682637) (lf 100063074910262) (lf 121506840682637) (lf 121506840682637)) (node (lf 7181295691) (lf 909804097791148044) (lf 7181295691) (lf 7181295691)) (lf 110620845065368920025317422) (lf 3539313))) (node (node (node (lf 11074084997) (lf 107214598111286) (lf 11074084997) (lf 11074084997)) (node (lf 1384489) (lf 122605479264276) (lf 1384489) (lf 1384489)) (node (lf 134704470319253) (lf 16376070260) (lf 134704470319253) (lf 134704470319253)) (lf 8389615707)) (node (node (lf 6346382602072256233604) (lf 14227767320) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 131403384971431) (lf 1826924) (lf 131403384971431) (lf 131403384971431)) (node (lf 9298167940976811344028) (lf 111057922818122) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 17249050849)) (node (node (lf 116558232961156) (lf 8265096202707324796972) (lf 116558232961156) (lf 116558232961156)) (node (lf 68723570860061) (lf 5460866824533992112136) (lf 68723570860061) (lf 68723570860061)) (lf 16577798375) (lf 3522881)) (node (node (lf 1319063) (lf 9298167939321234718810) (lf 1319063) (lf 1319063)) (node (lf 893009) (lf 846758099175309332) (lf 893009) (lf 893009)) (lf 8255332403) (lf 3506557))) (node (node (node (lf 11208417415) (lf 10939662408) (lf 11208417415) (lf 11208417415)) (node (lf 1044936279962468488) (lf 945860936114782244) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 136354475983060) (lf 15570108496) (lf 136354475983060) (lf 136354475983060)) (lf 68727329366109)) (node (node (lf 9731956871) (lf 119857237147676) (lf 9731956871) (lf 9731956871)) (node (lf 1089973376620322978) (lf 108864470450246) (lf 1089973376620322978) (lf 1089973376620322978)) (lf 12987084341976450695200) (lf 3490065)) (node (node (lf 1261025489527685140) (lf 12482838586) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 21475885116) (lf 134149546344456) (lf 21475885116) (lf 21475885116)) (lf 66527500509225) (lf 3293523)) (node (node (lf 270361) (lf 12818907144) (lf 270361) (lf 270361)) (node (lf 5436465225) (lf 108862657576996) (lf 5436465225) (lf 5436465225)) (lf 13724918087124272316500) (lf 954870333050617872)))) (node (node (node (node (lf 9518673074317735018500) (lf 981891931620196380) (lf 9518673074317735018500) (lf 9518673074317735018500)) (node (lf 10773348923200854310916) (lf 1004393985764278284) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1728595) (lf 120957419880486) (lf 1728595) (lf 1728595)) (lf 16712130775)) (node (node (lf 92368641532036) (lf 954842291477086224) (lf 92368641532036) (lf 92368641532036)) (node (lf 8633913991695749628042) (lf 12819185706) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1810525) (lf 1044943977549987910) (lf 1810525) (lf 1810525)) (lf 974959)) (node (node (lf 87970662154376) (lf 100066832859176) (lf 87970662154376) (lf 87970662154376)) (node (lf 9076653869361651826838) (lf 1044943978019749958) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1925315) (lf 3260709)) (node (node (lf 33537050976269) (lf 136353669906516) (lf 33537050976269) (lf 33537050976269)) (node (lf 5436416071) (lf 12349177868) (lf 5436416071) (lf 5436416071)) (lf 15772246187) (lf 3342691))) (node (node (node (lf 872488965) (lf 14228676692) (lf 872488965) (lf 872488965)) (node (lf 88859811120682653817520134) (lf 122604942622732) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7852433491) (lf 11946033202) (lf 7852433491) (lf 7852433491)) (lf 16712130793)) (node (node (lf 1155085) (lf 9664593936) (lf 1155085) (lf 1155085)) (node (lf 103915460010125) (lf 13557555274) (lf 103915460010125) (lf 103915460010125)) (node (lf 8389369885) (lf 1044938474622943292) (lf 8389369885) (lf 8389369885)) (lf 9445859000902036996286)) (node (node (lf 7748434236364146507923) (lf 116559775957036) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 138001394393259) (lf 115461539594322) (lf 138001394393259) (lf 138001394393259)) (lf 15638241445) (lf 3522871)) (node (node (lf 121508719730837) (lf 9298113878533520130106) (lf 121508719730837) (lf 121508719730837)) (node (lf 981897982089117834) (lf 990868891083964428) (lf 981897982089117834) (lf 981897982089117834)) (lf 16040911023) (lf 3252619))) (node (node (node (lf 1105927) (lf 1008906383028650038) (lf 1105927) (lf 1105927)) (node (lf 57727112224777) (lf 105013293449236) (lf 57727112224777) (lf 57727112224777)) (node (lf 134705007206549) (lf 120958896275516) (lf 134705007206549) (lf 134705007206549)) (lf 16980599019)) (node (node (lf 774704907278172292) (lf 123151745351704) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1071961176664260774) (lf 860290894866645042) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1826911) (lf 1098989367538319434) (lf 1826911) (lf 1826911)) (lf 3187075)) (node (node (lf 3691192343) (lf 9298167914032467279916) (lf 3691192343) (lf 3691192343)) (node (lf 11658900734477227884572) (lf 81372987424776) (lf 11658900734477227884572) (lf 11658900734477227884572)) (lf 16040911015) (lf 3227973)) (node (node (lf 1269911) (lf 1564767) (lf 1269911) (lf 1269911)) (node (lf 892941) (lf 990873288056635412) (lf 892941) (lf 892941)) (lf 16443662547) (lf 3408255))) (node (node (node (lf 1122313) (lf 138551552344136) (lf 1122313) (lf 1122313)) (node (lf 32438613270539) (lf 105014367191076) (lf 32438613270539) (lf 32438613270539)) (node (lf 16644833494) (lf 127557442535506) (lf 16644833494) (lf 16644833494)) (lf 114852675792889672658419804)) (node (node (lf 13892706443) (lf 138548935098396) (lf 13892706443) (lf 13892706443)) (node (lf 1499191) (lf 14966784080) (lf 1499191) (lf 1499191)) (lf 1153045214564941984) (lf 3326229)) (node (node (lf 3959660571) (lf 136351925076026) (lf 3959660571) (lf 3959660571)) (node (lf 1630403) (lf 8560136001704948105224) (lf 1630403) (lf 1630403)) (lf 136904835915945) (lf 3473751)) (node (node (lf 794657) (lf 860290892048072712) (lf 794657) (lf 794657)) (node (lf 53331750412361) (lf 127554355527716) (lf 53331750412361) (lf 53331750412361)) (lf 139104664576213) (lf 107212048302096)))) (node (node (node (node (lf 1335429) (lf 927836092177694764) (lf 1335429) (lf 1335429)) (node (lf 1026915284316102818) (lf 860285394758287372) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 12470512453668838203410) (lf 12349423658) (lf 12470512453668838203410) (lf 12470512453668838203410)) (lf 16577781943)) (node (node (lf 2885804043) (lf 7600815242275805528080) (lf 2885804043) (lf 2885804043)) (node (lf 59926403964965) (lf 860290894329774122) (lf 59926403964965) (lf 59926403964965)) (node (lf 6241869909) (lf 127555697705040) (lf 6241869909) (lf 6241869909)) (lf 2105583)) (node (node (lf 3422724115) (lf 119858042454056) (lf 3422724115) (lf 3422724115)) (node (lf 136351858475176) (lf 1004418179181199434) (lf 136351858475176) (lf 136351858475176)) (lf 8929278100447367282850) (lf 3309863)) (node (node (lf 85837127663781805736280076) (lf 138553095848026) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 44535120453641) (lf 127552744914956) (lf 44535120453641) (lf 44535120453641)) (lf 8389533805) (lf 3342697))) (node (node (node (lf 1409392645) (lf 15033720928) (lf 1409392645) (lf 1409392645)) (node (lf 100616656707719) (lf 860280997248581652) (lf 100616656707719) (lf 100616656707719)) (node (lf 6241820693) (lf 12617973820) (lf 6241820693) (lf 6241820693)) (lf 141303956283577)) (node (node (lf 80999653353768227677749252) (lf 1008885488885170192) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 103365704237196) (lf 1826896) (lf 103365704237196) (lf 103365704237196)) (node (lf 121510733455517) (lf 990895279363031100) (lf 121510733455517) (lf 121510733455517)) (lf 1056893)) (node (node (lf 10182728842672787832836) (lf 136350985551916) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 9224227824150620029098) (lf 120959097733212) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 7449944167) (lf 3506491)) (node (node (lf 8117414157133615939732) (lf 116555749425224) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 663627) (lf 12349243412) (lf 663627) (lf 663627)) (lf 70926084186217) (lf 3506553))) (node (node (node (lf 2617434119) (lf 1008908582051905594) (lf 2617434119) (lf 2617434119)) (node (lf 101716168335497) (lf 860280998322323492) (lf 101716168335497) (lf 101716168335497)) (node (lf 12618104422856248573974) (lf 13288210502) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 16846315707)) (node (node (lf 3154255887) (lf 1117015860944044056) (lf 3154255887) (lf 3154255887)) (node (lf 1466419) (lf 105015306485810) (lf 1466419) (lf 1466419)) (node (lf 778319) (lf 120953527566416) (lf 778319) (lf 778319)) (lf 3350935)) (node (node (lf 14429642899) (lf 136351119769646) (lf 14429642899) (lf 14429642899)) (node (lf 103916332482716) (lf 97865662087176) (lf 103916332482716) (lf 103916332482716)) (lf 9076870068535266164902) (lf 3162439)) (node (node (lf 1564815) (lf 134153237332063) (lf 1564815) (lf 1564815)) (node (lf 100949364644900102929465358) (lf 9003001981259928535060) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 16846315731) (lf 107212047581200))) (node (node (node (lf 40133852274697) (lf 113260637323342) (lf 40133852274697) (lf 40133852274697)) (node (lf 90068884478223274941366282) (lf 1004396186532397094) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 67626072629275) (lf 14764834908) (lf 67626072629275) (lf 67626072629275)) (lf 139105067245757)) (node (node (lf 7600842263877932630150) (lf 1008892084880998428) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1396180759362289686) (lf 127556168122472) (lf 1396180759362289686) (lf 1396180759362289686)) (lf 942187) (lf 3522841)) (node (node (lf 10537361555) (lf 14362001480) (lf 10537361555) (lf 10537361555)) (node (lf 1459221260487163908) (lf 1044909887320621064) (lf 1459221260487163908) (lf 1459221260487163908)) (lf 128108541542568) (lf 3539291)) (node (node (lf 303139) (lf 1004413776705437704) (lf 303139) (lf 303139)) (node (lf 53331750412305) (lf 909817291930681380) (lf 53331750412305) (lf 53331750412305)) (lf 9298276040563618513108) (lf 13086818328)))) (node (node (node (node (lf 1597575) (lf 13087653934) (lf 1597575) (lf 1597575)) (node (lf 1368103) (lf 909832137485139980) (lf 1368103) (lf 1368103)) (node (lf 133605092909203) (lf 11409162282) (lf 133605092909203) (lf 133605092909203)) (lf 13872528070710259515496)) (node (node (lf 9597722763) (lf 774698305577123856) (lf 9597722763) (lf 9597722763)) (node (lf 33538124849165) (lf 990896932791222314) (lf 33538124849165) (lf 33538124849165)) (node (lf 6510321749) (lf 134152767570028) (lf 6510321749) (lf 6510321749)) (lf 2056431)) (node (node (lf 10403094675) (lf 92366493515816) (lf 10403094675) (lf 10403094675)) (node (lf 1531963) (lf 122609103372362) (lf 1531963) (lf 1531963)) (lf 7047258149) (lf 3359023)) (node (node (lf 121508719730843) (lf 16643981424) (lf 121508719730843) (lf 121508719730843)) (node (lf 7047028745) (lf 101164465881100) (lf 7047028745) (lf 7047028745)) (lf 1957999) (lf 3375473))) (node (node (node (lf 172037) (lf 16644333688) (lf 172037) (lf 172037)) (node (lf 8486322024707362447522) (lf 122607895740436) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 16443416787) (lf 14094368850) (lf 16443416787) (lf 16443416787)) (lf 17249018089)) (node (node (lf 86321394720901) (lf 94562832187416) (lf 86321394720901) (lf 86321394720901)) (node (lf 61026049777679) (lf 14967079004) (lf 61026049777679) (lf 61026049777679)) (node (lf 139103322218653) (lf 108858899562566) (lf 139103322218653) (lf 139103322218653)) (lf 8657969249)) (node (node (lf 117108525670547) (lf 954857684640268332) (lf 117108525670547) (lf 117108525670547)) (node (lf 1548349) (lf 127558314983528) (lf 1548349) (lf 1548349)) (lf 7449927719) (lf 3408193)) (node (node (lf 221207) (lf 138546787516488) (lf 221207) (lf 221207)) (node (lf 614413) (lf 120956211920916) (lf 614413) (lf 614413)) (lf 1990771) (lf 3375485))) (node (node (node (lf 11208302727) (lf 117660831105096) (lf 11208302727) (lf 11208302727)) (node (lf 128105521160329) (lf 1004411579561197604) (lf 128105521160329) (lf 128105521160329)) (node (lf 15101255893) (lf 120959835799626) (lf 15101255893) (lf 15101255893)) (lf 2072701)) (node (node (lf 3154239495) (lf 100066027552796) (lf 3154239495) (lf 3154239495)) (node (lf 102816619585683) (lf 105015306715186) (lf 102816619585683) (lf 102816619585683)) (node (lf 1827023) (lf 9003002015344788996178) (lf 1827023) (lf 1827023)) (lf 3326217)) (node (node (lf 963870385950048390) (lf 7822347324439237607470) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1564859) (lf 9127460872) (lf 1564859) (lf 1564859)) (lf 57731273269289) (lf 3359055)) (node (node (lf 2214830097) (lf 860277697908342792) (lf 2214830097) (lf 2214830097)) (node (lf 999912930287337614) (lf 765702101975515172) (lf 999912930287337614) (lf 999912930287337614)) (lf 2007157) (lf 13087408144))) (node (node (node (lf 79791760605869319544422404) (lf 1008922877850550356) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 129204361732267) (lf 122607895887910) (lf 129204361732267) (lf 129204361732267)) (node (lf 138003542139083) (lf 16375513196) (lf 138003542139083) (lf 138003542139083)) (lf 141304224522429)) (node (node (lf 10035389081661512728584) (lf 9150539909450900865052) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 135802102669491) (lf 105015977574460) (lf 135802102669491) (lf 135802102669491)) (lf 1990885) (lf 3522845)) (node (node (lf 12550627475) (lf 16643981384) (lf 12550627475) (lf 12550627475)) (node (lf 12027736546106405347334) (lf 81373255860236) (lf 12027736546106405347334) (lf 12027736546106405347334)) (lf 1925227) (lf 3440993)) (node (node (lf 1351843) (lf 990896930509520904) (lf 1351843) (lf 1351843)) (node (lf 5436416017) (lf 1044925280752042020) (lf 5436416017) (lf 5436416017)) (lf 1135041812513980628) (lf 119859854393368))))) (node (node (node (node (node (lf 286725) (lf 927848736091652124) (lf 286725) (lf 286725)) (node (lf 10773096719422698307588) (lf 860268902083624972) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 53331750363153) (lf 111061815083046) (lf 53331750363153) (lf 53331750363153)) (lf 7986667575)) (node (node (lf 756683911430455428) (lf 123156241973344) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 8633913991695816810658) (lf 1044957720237375526) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 9224371956933029675162) (lf 103366441926716) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 1139548161054572732)) (node (node (lf 79724123619464) (lf 774711499716657192) (lf 79724123619464) (lf 79724123619464)) (node (lf 7010591510958326464662) (lf 122608834707526) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 1892547) (lf 3522847)) (node (node (lf 1286173) (lf 119860995244116) (lf 1286173) (lf 1286173)) (node (lf 1035941177349128326) (lf 738667311950757900) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 16040943787) (lf 3162467))) (node (node (node (lf 1597587) (lf 1597512) (lf 1597587) (lf 1597587)) (node (lf 56628540203047) (lf 1044940126306500620) (lf 56628540203047) (lf 56628540203047)) (node (lf 8929206034056095482002) (lf 12349489202) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 136905775554793)) (node (node (lf 11476885643) (lf 113259361976336) (lf 11476885643) (lf 11476885643)) (node (lf 103915460059301) (lf 1564856) (lf 103915460059301) (lf 103915460059301)) (node (lf 8389369941) (lf 909830486070214716) (lf 8389369941) (lf 8389369941)) (lf 2023615)) (node (node (lf 12013756563) (lf 102266124582956) (lf 12013756563) (lf 12013756563)) (node (lf 103916399648939) (lf 134153237332048) (lf 103916399648939) (lf 103916399648939)) (lf 7852564517) (lf 3359031)) (node (node (lf 121508719763613) (lf 954865381221662778) (lf 121508719763613) (lf 121508719763613)) (node (lf 7181393995) (lf 9002920912068589207564) (lf 7181393995) (lf 7181393995)) (lf 16040943823) (lf 3178869))) (node (node (node (lf 10000375941) (lf 927848737836482614) (lf 10000375941) (lf 10000375941)) (node (lf 22542605918217) (lf 945860935041040404) (lf 22542605918217) (lf 22542605918217)) (node (lf 16443482325) (lf 108864268189756) (lf 16443482325) (lf 16443482325)) (lf 8389615675)) (node (node (lf 702640716170477700) (lf 15033171992) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 131403384971407) (lf 16376127604) (lf 131403384971407) (lf 131403384971407)) (node (lf 1135030266232520860) (lf 1098989367538090058) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 17249018081)) (node (node (lf 954848892909928580) (lf 9298113870836938735660) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 4094009373) (lf 6051162634893771505672) (lf 4094009373) (lf 4094009373)) (lf 15638257863) (lf 3547567)) (node (node (lf 1319055) (lf 1117015860944175200) (lf 1319055) (lf 1319055)) (node (lf 663565) (lf 8117414150532183326740) (lf 663565) (lf 663565)) (lf 7718199347) (lf 3539325))) (node (node (node (lf 13355901063) (lf 13087146056) (lf 13355901063) (lf 13355901063)) (node (lf 1044936279962452104) (lf 1004418176631062564) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 15034138836) (lf 884816) (lf 15034138836) (lf 15034138836)) (lf 68727329366077)) (node (node (lf 11745239183) (lf 123155772080156) (lf 11745239183) (lf 11745239183)) (node (lf 1089971177395601554) (lf 122608835559494) (lf 1089971177395601554) (lf 1089971177395601554)) (lf 106390194929471084095471648) (lf 3522833)) (node (node (lf 1261025489527685128) (lf 116560715481146) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 175930450870304) (lf 7305757404690416893960) (lf 175930450870304) (lf 175930450870304)) (lf 108807751488355205487820872) (lf 3342675)) (node (node (lf 6509830169) (lf 14966390792) (lf 6509830169) (lf 6509830169)) (node (lf 6510223439) (lf 111061680865316) (lf 6510223439) (lf 6510223439)) (lf 13724936101522781798484) (lf 1008895936393117712)))) (node (node (node (node (lf 1106053) (lf 107212853608476) (lf 1106053) (lf 1106053)) (node (lf 95119098552453) (lf 860280996711710732) (lf 95119098552453) (lf 95119098552453)) (node (lf 50033618231379) (lf 127554489745446) (lf 50033618231379) (lf 50033618231379)) (lf 16712130743)) (node (node (lf 1138699) (lf 1008885487810838544) (lf 1138699) (lf 1138699)) (node (lf 1417261) (lf 14966669354) (lf 1417261) (lf 1417261)) (node (lf 6510321755) (lf 111063023091786) (lf 6510321755) (lf 6510321755)) (lf 14093889000144529899614)) (node (node (lf 1204243) (lf 102265856147496) (lf 1204243) (lf 1204243)) (node (lf 9076653868811560468630) (lf 108864469827654) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1925283) (lf 3309861)) (node (node (lf 51129237020685) (lf 138552693194836) (lf 51129237020685) (lf 51129237020685)) (node (lf 7047028807) (lf 103363488743436) (lf 7047028807) (lf 7047028807)) (lf 1126030764498567338) (lf 3178857))) (node (node (node (lf 1409359877) (lf 14362894422) (lf 1409359877) (lf 1409359877)) (node (lf 100617059377319) (lf 1098983321835044876) (lf 100617059377319) (lf 100617059377319)) (node (lf 5704933397) (lf 120958225186866) (lf 5704933397) (lf 5704933397)) (lf 16712130745)) (node (node (lf 24740957921293) (lf 136349106503696) (lf 24740957921293) (lf 24740957921293)) (node (lf 846771849111306380) (lf 14966931530) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 139103322218715) (lf 103361341423676) (lf 139103322218715) (lf 139103322218715)) (lf 8658067577)) (node (node (lf 1220629) (lf 119858310889516) (lf 1220629) (lf 1220629)) (node (lf 102816351084699) (lf 122609640243282) (lf 102816351084699) (lf 102816351084699)) (lf 16443547813) (lf 3359035)) (node (node (lf 121508719730829) (lf 954876376337989704) (lf 121508719730829) (lf 121508719730829)) (node (lf 1053955576127045770) (lf 90169885884436) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 16040714415) (lf 3375481))) (node (node (node (lf 1006706695) (lf 107214598438966) (lf 1006706695) (lf 1006706695)) (node (lf 101716168335525) (lf 122605479493652) (lf 101716168335525) (lf 101716168335525)) (node (lf 1098999269653364884) (lf 127555966140476) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 16980599003)) (node (node (lf 774704907479523460) (lf 7516782616) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 1071961176664260750) (lf 891817741525762098) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 794719) (lf 990907372917112912) (lf 794719) (lf 794719)) (lf 3219847)) (node (node (lf 5838675991) (lf 102266258800686) (lf 5838675991) (lf 5838675991)) (node (lf 139100906021037) (lf 90169080578056) (lf 139100906021037) (lf 139100906021037)) (lf 16577781959) (lf 3260741)) (node (node (lf 1269903) (lf 105015306608690) (lf 1269903) (lf 1269903)) (node (lf 7315628045) (lf 1098959680724140052) (lf 7315628045) (lf 7315628045)) (lf 16443662515) (lf 3441023))) (node (node (node (lf 13745036271623) (lf 954876383787122766) (lf 13745036271623) (lf 13745036271623)) (node (lf 58827831877675) (lf 122606553235492) (lf 58827831877675) (lf 58827831877675)) (node (lf 16644833492) (lf 14093746258) (lf 16644833492) (lf 16644833492)) (lf 114852675792889672658288700)) (node (node (lf 11745222791) (lf 837755297430192156) (lf 11745222791) (lf 11745222791)) (node (lf 30239992635415) (lf 115461540216914) (lf 30239992635415) (lf 30239992635415)) (lf 843877) (lf 3375385)) (node (node (lf 6107144219) (lf 138550948364346) (lf 6107144219) (lf 6107144219)) (node (lf 1663171) (lf 891787498379329544) (lf 1663171) (lf 1663171)) (lf 136904835899561) (lf 3359067)) (node (node (lf 10805813393) (lf 891817738707189768) (lf 10805813393) (lf 10805813393)) (node (lf 62127843434569) (lf 11006738468) (lf 62127843434569) (lf 62127843434569)) (lf 139104933028069) (lf 94568939094040)))) (node (node (node (node (lf 1597573) (lf 981879287706239020) (lf 1597573) (lf 1597573)) (node (lf 8412490009117514285188) (lf 1004400582834143244) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 120410953392339) (lf 103365502009386) (lf 120410953392339) (lf 120410953392339)) (lf 16577650871)) (node (node (lf 5033287691) (lf 8264898028930557345808) (lf 5033287691) (lf 5033287691)) (node (lf 33538124898317) (lf 909832139498405930) (lf 33538124898317) (lf 33538124898317)) (node (lf 8389369947) (lf 12348915792) (lf 8389369947) (lf 8389369947)) (lf 2105567)) (node (node (lf 5570207763) (lf 123156577386536) (lf 5570207763) (lf 5570207763)) (node (lf 16644513974) (lf 1004423676739420234) (lf 16644513974) (lf 16644513974)) (lf 7315726437) (lf 3326247)) (node (node (lf 86322065875085) (lf 15033303136) (lf 86322065875085) (lf 86322065875085)) (node (lf 57729259986953) (lf 9396125708) (lf 57729259986953) (lf 57729259986953)) (lf 7584194605) (lf 3244397))) (node (node (node (lf 2483134469) (lf 15033983072) (lf 2483134469) (lf 2483134469)) (node (lf 127005875314855) (lf 12819005460) (lf 127005875314855) (lf 127005875314855)) (node (lf 64327672045589) (lf 13289062470) (lf 64327672045589) (lf 64327672045589)) (lf 16712114409)) (node (node (lf 86321394720907) (lf 9150593946049359642640) (lf 86321394720907) (lf 86321394720907)) (node (lf 103365704188044) (lf 14094426194) (lf 103365704188044) (lf 103365704188044)) (node (lf 139103053766813) (lf 9003002003250161090620) (lf 139103053766813) (lf 139103053766813)) (lf 8658034801)) (node (node (lf 10182981044251920580612) (lf 138550008840236) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 9224227824150620029082) (lf 122610311331932) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 7986815079) (lf 3277117)) (node (node (lf 8117414157133615939724) (lf 1135023662652096584) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 7315529803) (lf 103364025614356) (lf 7315529803) (lf 7315529803)) (lf 62129722695761) (lf 3539321))) (node (node (node (lf 4765048839) (lf 102265521045562) (lf 4765048839) (lf 4765048839)) (node (lf 128105521160359) (lf 12819136548) (lf 128105521160359) (lf 128105521160359)) (node (lf 14430134471) (lf 127556637229126) (lf 14430134471) (lf 14430134471)) (lf 16846250171)) (node (node (lf 5301739535) (lf 94568469331996) (lf 5301739535) (lf 5301739535)) (node (lf 63225878470707) (lf 945860937054306354) (lf 63225878470707) (lf 63225878470707)) (node (lf 1843423) (lf 1098999263142838352) (lf 1843423) (lf 1843423)) (lf 3178761)) (node (node (lf 12282159239) (lf 7822239238048180518958) (lf 12282159239) (lf 12282159239)) (node (lf 138551150198956) (lf 12349145096) (lf 138551150198956) (lf 138551150198956)) (lf 1908841) (lf 3211591)) (node (node (lf 1826959) (lf 860264503768612872) (lf 1826959) (lf 1826959)) (node (lf 100949364644900102929432590) (lf 1098959680724369428) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 16846315699) (lf 878287698908119056))) (node (node (node (lf 40134926016521) (lf 113262784806990) (lf 40134926016521) (lf 40134926016521)) (node (lf 90068884532266470469812234) (lf 12819152934) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 104576584825608357357961242) (lf 134155183489116) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 139105067049149)) (node (node (lf 1187857) (lf 85769423749148) (lf 1187857) (lf 1187857)) (node (lf 1396180759362191382) (lf 12819300460) (lf 1396180759362191382) (lf 1396180759362191382)) (lf 13060808272824844976162) (lf 3391773)) (node (node (lf 10537361547) (lf 14630469704) (lf 10537361547) (lf 10537361547)) (node (lf 1630279) (lf 74774039101448) (lf 1630279) (lf 1630279)) (lf 1117020816129425576) (lf 3318163)) (node (node (lf 319523) (lf 122604673957896) (lf 319523) (lf 319523)) (node (lf 62127843434513) (lf 990882084149657636) (lf 62127843434513) (lf 62127843434513)) (lf 1135043461982863588) (lf 113262784528408)))) (node (node (node (node (lf 1204363) (lf 954870335063883822) (lf 1204363) (lf 1204363)) (node (lf 30239724216359) (lf 945860934504169484) (lf 30239724216359) (lf 30239724216359)) (node (lf 8929206034056162730178) (lf 120957688315946) (lf 8929206034056162730178) (lf 8929206034056162730178)) (lf 1693423836756623476)) (node (node (lf 10403029131) (lf 8264916043329066860560) (lf 10403029131) (lf 10403029131)) (node (lf 59927477723173) (lf 105014769844266) (lf 59927477723173) (lf 59927477723173)) (node (lf 68725987057749) (lf 891816085681651772) (lf 68725987057749) (lf 68725987057749)) (lf 2056415)) (node (node (lf 12013707411) (lf 8265069178910537269288) (lf 12013707411) (lf 12013707411)) (node (lf 33539064487979) (lf 1098989372571549770) (lf 33539064487979) (lf 33539064487979)) (lf 7852630117) (lf 3408175)) (node (node (lf 88521223348365) (lf 138555109113976) (lf 88521223348365) (lf 88521223348365)) (node (lf 57729796874249) (lf 846753703007846412) (lf 57729796874249) (lf 57729796874249)) (lf 7584211023) (lf 3441009))) (node (node (node (lf 303109) (lf 16644595832) (lf 303109) (lf 303109)) (node (lf 8486285992611741450374) (lf 909832138022010900) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14295916693) (lf 14765457500) (lf 14295916693) (lf 14295916693)) (lf 17249018041)) (node (node (lf 95117487743109) (lf 1008900880973791256) (lf 95117487743109) (lf 95117487743109)) (node (lf 1360147563759878158) (lf 15570821224) (lf 1360147563759878158) (lf 1360147563759878158)) (node (lf 139103053717661) (lf 990900776921169990) (lf 139103053717661) (lf 139103053717661)) (lf 1056881)) (node (node (lf 117108525670533) (lf 1008900880974020652) (lf 117108525670533) (lf 117108525670533)) (node (lf 4094124077) (lf 1099005865245966440) (lf 4094124077) (lf 4094124077)) (lf 7986798631) (lf 3440961)) (node (node (lf 188431) (lf 1008919573745631310) (lf 188431) (lf 188431)) (node (lf 7315628107) (lf 127553281785876) (lf 7315628107) (lf 7315628107)) (lf 7852679251) (lf 3391869))) (node (node (node (lf 13355786375) (lf 119859854393416) (lf 13355786375) (lf 13355786375)) (node (lf 828755251310133384) (lf 909832139095752740) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 16711868629) (lf 13556875338) (lf 16711868629) (lf 16711868629)) (lf 68727732084845)) (node (node (lf 5301723143) (lf 102265050841116) (lf 5301723143) (lf 5301723143)) (node (lf 133603213631667) (lf 122607492759602) (lf 133603213631667) (lf 133603213631667)) (node (lf 1843297) (lf 1044956067077619804) (lf 1843297) (lf 1843297)) (lf 3178765)) (node (node (lf 13745439023113) (lf 954858786031042606) (lf 13745439023113) (lf 13745439023113)) (node (lf 1564855) (lf 120955406614536) (lf 1564855) (lf 1564855)) (lf 66528037642313) (lf 3408207)) (node (node (lf 270365) (lf 1004392885984198664) (lf 270365) (lf 270365)) (node (lf 1071978770998050958) (lf 97867541135396) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 66528306159701) (lf 837759150552727568))) (node (node (node (lf 92918464454791) (lf 116561319690324) (lf 92918464454791) (lf 92918464454791)) (node (lf 102815948431499) (lf 1004411579695415334) (lf 102815948431499) (lf 102815948431499)) (node (lf 121510733373595) (lf 8117414167024857743410) (lf 121510733373595) (lf 121510733373595)) (lf 139104664395965)) (node (node (lf 10035389081661512712200) (lf 9298113862040845713436) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 101717107859607) (lf 1044940129527726140) (lf 101717107859607) (lf 101717107859607)) (lf 1876163) (lf 3359007)) (node (node (lf 14698111123) (lf 16912449608) (lf 14698111123) (lf 14698111123)) (node (lf 12027736550504451858438) (lf 7453151215494289850380) (lf 12027736550504451858438) (lf 12027736550504451858438)) (lf 7449976939) (lf 3473761)) (node (node (lf 1368227) (lf 105012488142856) (lf 1368227) (lf 1368227)) (node (lf 7584096337) (lf 93469628776486) (lf 7584096337) (lf 7584096337)) (lf 1135043461982748884) (lf 13087146008))))) (node (node (node (node (node (lf 155655) (lf 954870333855924252) (lf 155655) (lf 155655)) (node (lf 88255274378863047984037892) (lf 860277698176778252) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 62127843385361) (lf 11140726822) (lf 62127843385361) (lf 62127843385361)) (lf 16712130803)) (node (node (lf 92368171745412) (lf 774698303697911824) (lf 92368171745412) (lf 92368171745412)) (node (lf 8633859947400709554314) (lf 122606687453222) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 9224371956933029609626) (lf 1098981675520393276) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 1153060609204125884)) (node (node (lf 87970662170764) (lf 774711502401011752) (lf 87970662170764) (lf 87970662170764)) (node (lf 9076653869361651925158) (lf 945864786217418822) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1892515) (lf 3178789)) (node (node (lf 33537051025429) (lf 123159530176596) (lf 33537051025429) (lf 33537051025429)) (node (lf 1035945575395639430) (lf 91268860657676) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 16846250187) (lf 3195235))) (node (node (node (lf 7158066364012550996100) (lf 13826023502) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 88859811120685952419553314) (lf 1044957718492545036) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1744981) (lf 103366038880306) (lf 1744981) (lf 1744981)) (lf 16712130805)) (node (node (lf 13624369291) (lf 116557896908816) (lf 13624369291) (lf 13624369291)) (node (lf 95119232770189) (lf 12819333180) (lf 95119232770189) (lf 95119232770189)) (node (lf 6241820701) (lf 9002920938456868274236) (lf 6241820701) (lf 6241820701)) (lf 1958111)) (node (node (lf 14161240211) (lf 11543314476) (lf 14161240211) (lf 14161240211)) (node (lf 103916399648923) (lf 990907379560972370) (lf 103916399648923) (lf 103916399648923)) (lf 827429) (lf 3424567)) (node (node (lf 103914386137229) (lf 1008908577555415098) (lf 103914386137229) (lf 103914386137229)) (node (lf 50033081278475) (lf 990868890010124300) (lf 50033081278475) (lf 50033081278475)) (lf 16040943791) (lf 3277173))) (node (node (node (lf 11074117765) (lf 954870335600754742) (lf 11074117765) (lf 11074117765)) (node (lf 57727112241189) (lf 990896931314827284) (lf 57727112241189) (lf 57727112241189)) (node (lf 14832803989) (lf 111063291478076) (lf 14832803989) (lf 14832803989)) (lf 8255135803)) (node (node (lf 774698310208405636) (lf 917528) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 131403384938639) (lf 16376389748) (lf 131403384938639) (lf 131403384938639)) (node (lf 1135028616763703452) (lf 990902975944425546) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 141304157634784)) (node (node (lf 116558702747780) (lf 1008900882047959084) (lf 116558702747780) (lf 116558702747780)) (node (lf 8389107757) (lf 76974940848136) (lf 8389107757) (lf 8389107757)) (lf 15638257831) (lf 3178821)) (node (node (lf 1564833) (lf 1135030259722092640) (lf 1564833) (lf 1564833)) (node (lf 893021) (lf 846758101054357524) (lf 893021) (lf 893021)) (lf 16577896691) (lf 3359103))) (node (node (node (lf 13356032135) (lf 136350381572168) (lf 13356032135) (lf 13356032135)) (node (lf 1400875) (lf 990896932388569124) (lf 1400875) (lf 1400875)) (node (lf 136354475983060) (lf 16375513168) (lf 136354475983060) (lf 136354475983060)) (lf 68727329235005)) (node (node (lf 13892722831) (lf 10469900316) (lf 13892722831) (lf 13892722831)) (node (lf 1089973376418857106) (lf 111063493705802) (lf 1089973376418857106) (lf 1089973376418857106)) (lf 12987084341976450596896) (lf 3277077)) (node (node (lf 1269787) (lf 123157785346106) (lf 1269787) (lf 1269787)) (node (lf 175930450870304) (lf 846751502105542664) (lf 175930450870304) (lf 175930450870304)) (lf 108807456308923179341512744) (lf 3359063)) (node (node (lf 270353) (lf 105015709597704) (lf 270353) (lf 270353)) (node (lf 7583965263) (lf 11006509092) (lf 7583965263) (lf 7583965263)) (lf 13724936103172250566740) (lf 1008913528579162128)))) (node (node (node (node (lf 1138821) (lf 11544059948) (lf 1138821) (lf 1138821)) (node (lf 125905692598437) (lf 12818939916) (lf 125905692598437) (lf 125905692598437)) (node (lf 50033618214931) (lf 11140956198) (lf 50033618214931) (lf 50033618214931)) (lf 16577880279)) (node (node (lf 2885787659) (lf 6346436645261274316816) (lf 2885787659) (lf 2885787659)) (node (lf 33538124898341) (lf 860285396771553322) (lf 33538124898341) (lf 33538124898341)) (node (lf 68725987057755) (lf 111063023321162) (lf 68725987057755) (lf 68725987057755)) (lf 2105595)) (node (node (lf 1543675923) (lf 11274879016) (lf 1543675923) (lf 1543675923)) (node (lf 136901614297257) (lf 122608834936902) (lf 136901614297257) (lf 136901614297257)) (lf 1990851) (lf 3326245)) (node (node (lf 51131384569877) (lf 123159932829786) (lf 51131384569877) (lf 51131384569877)) (node (lf 4899528713) (lf 9395896332) (lf 4899528713) (lf 4899528713)) (lf 7584194667) (lf 3211625))) (node (node (node (lf 2483101701) (lf 14631067738) (lf 2483101701) (lf 2483101701)) (node (lf 96218610196615) (lf 1099000914021089292) (lf 96218610196615) (lf 96218610196615)) (node (lf 64327135158293) (lf 127555295051826) (lf 64327135158293) (lf 64327135158293)) (lf 141303956283625)) (node (node (lf 1946296333) (lf 79172353982480) (lf 1946296333) (lf 1946296333)) (node (lf 103365704237220) (lf 1564752) (lf 103365704237220) (lf 103365704237220)) (node (lf 123709890977949) (lf 1098981670956695612) (lf 123709890977949) (lf 123709890977949)) (lf 8658067569)) (node (node (lf 46730922074131) (lf 123156845821996) (lf 46730922074131) (lf 46730922074131)) (node (lf 138001260109979) (lf 1098993770618060882) (lf 138001260109979) (lf 138001260109979)) (lf 134155989721252) (lf 3391803)) (node (node (lf 6936696433977169445004) (lf 1008919572671742024) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1053962173196812426) (lf 91269397528596) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 1076488969238724782) (lf 3424633))) (node (node (node (lf 2617319431) (lf 107214866546746) (lf 2617319431) (lf 2617319431)) (node (lf 92919941079177) (lf 1098983322371915796) (lf 92919941079177) (lf 92919941079177)) (node (lf 1761367) (lf 12617351228) (lf 1761367) (lf 1761367)) (lf 16980598971)) (node (node (lf 1171471) (lf 1008922871206674456) (lf 1171471) (lf 1171471)) (node (lf 1071961176664227982) (lf 1004411580500721714) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 778331) (lf 1044950569250865232) (lf 778331) (lf 778331)) (lf 3285391)) (node (node (lf 5838921751) (lf 11677532206) (lf 5838921751) (lf 5838921751)) (node (lf 139100906021021) (lf 91268592222216) (lf 139100906021021) (lf 139100906021021)) (lf 16577781927) (lf 3293509)) (node (node (lf 1564827) (lf 12819300447) (lf 1564827) (lf 1564827)) (node (lf 1695823) (lf 8117513229723985657876) (lf 1695823) (lf 1695823)) (lf 16577880275) (lf 3506559))) (node (node (node (lf 22541129293831) (lf 1008919577168183374) (lf 22541129293831) (lf 22541129293831)) (node (lf 32438747488267) (lf 1098983323445657636) (lf 32438747488267) (lf 32438747488267)) (node (lf 1794139) (lf 134154512400466) (lf 1794139) (lf 1794139)) (lf 114852675792889672121417788)) (node (node (lf 13892706439) (lf 7822257242551085383708) (lf 13892706439) (lf 13892706439)) (node (lf 65424633258023) (lf 122609640865874) (lf 65424633258023) (lf 65424633258023)) (lf 827427) (lf 3424537)) (node (node (lf 6107127819) (lf 13825065032) (lf 6107127819) (lf 6107127819)) (node (lf 1728707) (lf 8560181037701221892104) (lf 1728707) (lf 1728707)) (lf 136355080093924) (lf 3391835)) (node (node (lf 15100813469) (lf 1004411577682149384) (lf 15100813469) (lf 15100813469)) (node (lf 44535523123217) (lf 134151425392676) (lf 44535523123217) (lf 44535523123217)) (lf 139104933028053) (lf 1597464)))) (node (node (node (node (lf 1138823) (lf 1008900885470511148) (lf 1138823) (lf 1138823)) (node (lf 1026913085091496068) (lf 105015709630476) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 118211795902611) (lf 108863060230186) (lf 118211795902611) (lf 118211795902611)) (lf 2039929)) (node (node (lf 5033385995) (lf 756683909751963664) (lf 5033385995) (lf 5033385995)) (node (lf 59927477723179) (lf 105014769614890) (lf 59927477723179) (lf 59927477723179)) (node (lf 6241869853) (lf 120958627971164) (lf 6241869853) (lf 6241869853)) (lf 2105535)) (node (node (lf 5570453523) (lf 11275206696) (lf 5570453523) (lf 5570453523)) (node (lf 136351858475176) (lf 1044957722653294666) (lf 136351858475176) (lf 136351858475176)) (lf 7852597349) (lf 3162411)) (node (node (lf 103914386186381) (lf 136354475212896) (lf 103914386186381) (lf 103914386186381)) (node (lf 7047094345) (lf 134149814779916) (lf 7047094345) (lf 7047094345)) (lf 8389500973) (lf 3211631))) (node (node (node (lf 106501) (lf 1335408) (lf 106501) (lf 106501)) (node (lf 100617059360903) (lf 860285395295158292) (lf 100617059360903) (lf 100617059360903)) (node (lf 7852433429) (lf 13557497930) (lf 7852433429) (lf 7852433429)) (lf 136905641238713)) (node (node (lf 95117487743115) (lf 774711497837576216) (lf 95117487743115) (lf 95117487743115)) (node (lf 1433647) (lf 14966997074) (lf 1433647) (lf 1433647)) (node (lf 139103322218709) (lf 990900775847329862) (lf 139103322218709) (lf 139103322218709)) (lf 8658034785)) (node (node (lf 10182981046450943836164) (lf 7822239236948668891180) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 9224227824150619963546) (lf 1098999268176199772) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 7047274567) (lf 3350935)) (node (node (lf 8117414155484147122316) (lf 123152819290184) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 761931) (lf 9932767252) (lf 761931) (lf 761931)) (lf 13577380161132323242064) (lf 3187075))) (node (node (node (lf 9597689991) (lf 113262784528456) (lf 9597689991) (lf 9597689991)) (node (lf 101716168319113) (lf 1004400584444756004) (lf 101716168319113) (lf 101716168319113)) (node (lf 14430036119) (lf 13288439878) (lf 14430036119) (lf 14430036119)) (lf 16846119099)) (node (node (lf 3154239499) (lf 774704902646890524) (lf 3154239499) (lf 3154239499)) (node (lf 11289920813158002606098) (lf 990896933328093234) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1827035) (lf 127550597431376) (lf 1827035) (lf 1827035)) (lf 3211529)) (node (node (lf 14429642887) (lf 7822257252446690033710) (lf 14429642887) (lf 14429642887)) (node (lf 138551150198940) (lf 103363220307976) (lf 138551150198940) (lf 138551150198940)) (lf 66527500755017) (lf 3293511)) (node (node (lf 8191210140627507527822) (lf 1004379691844468744) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 131405532717199) (lf 91270471270436) (lf 131405532717199) (lf 131405532717199)) (lf 16309182643) (lf 774708755769425936))) (node (node (node (lf 40134926082057) (lf 963886881576763476) (lf 40134926082057) (lf 40134926082057)) (node (lf 102816082665643) (lf 14966636582) (lf 102816082665643) (lf 102816082665643)) (node (lf 104576584825608357357895706) (lf 15570141288) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 141304224719069)) (node (node (lf 10035172900632860393480) (lf 1134992876326420508) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 101717107957927) (lf 134153237889140) (lf 101717107957927) (lf 101717107957927)) (lf 1892581) (lf 3440925)) (node (node (lf 12550643867) (lf 15033172040) (lf 12550643867) (lf 12550643867)) (node (lf 47834058006599) (lf 990866692060708872) (lf 47834058006599) (lf 47834058006599)) (lf 136355080093864) (lf 3375457)) (node (node (lf 352291) (lf 945860934235734024) (lf 352291) (lf 352291)) (node (lf 6510223433) (lf 90167201890340) (lf 6510223433) (lf 6510223433)) (lf 1135043461982863572) (lf 117658683621400)))) (node (node (node (node (lf 1335435) (lf 107214061568046) (lf 1335435) (lf 1335435)) (node (lf 30239321546759) (lf 1004418175020449804) (lf 30239321546759) (lf 30239321546759)) (node (lf 8043744303020015894674) (lf 127554758180906) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 1693419988264583272)) (node (node (lf 11476770955) (lf 774698308261478416) (lf 11476770955) (lf 11476770955)) (node (lf 59926403915789) (lf 122606955888682) (lf 59926403915789) (lf 59926403915789)) (node (lf 8389402717) (lf 8117459208518689669180) (lf 8389402717) (lf 8389402717)) (lf 2056383)) (node (node (lf 14161191059) (lf 927833889731887144) (lf 14161191059) (lf 14161191059)) (node (lf 32439015923739) (lf 115461539381328) (lf 32439015923739) (lf 32439015923739)) (lf 893029) (lf 3162419)) (node (node (lf 103914654638229) (lf 7822257256844736544822) (lf 103914654638229) (lf 103914654638229)) (node (lf 1663051) (lf 909804095912099852) (lf 1663051) (lf 1663051)) (lf 7584210991) (lf 3457393))) (node (node (node (lf 9463472261) (lf 16912769148) (lf 9463472261) (lf 9463472261)) (node (lf 8486322021408760414342) (lf 1004413777510744084) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 134705007206611) (lf 15570763880) (lf 134705007206611) (lf 134705007206611)) (lf 16712016057)) (node (node (lf 95118293082253) (lf 954858784151683096) (lf 95118293082253) (lf 95118293082253)) (node (lf 1360147563759845390) (lf 1564780) (lf 1360147563759845390) (lf 1360147563759845390)) (node (lf 1135030266232520916) (lf 990902974870585418) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 1056865)) (node (node (lf 85771907383428) (lf 94565516771372) (lf 85771907383428) (lf 85771907383428)) (node (lf 4094124061) (lf 134153237332076) (lf 4094124061) (lf 4094124061)) (lf 6912794663) (lf 3473729)) (node (node (lf 10551960966120767406094) (lf 1008922872280514644) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 7315480589) (lf 9932996628) (lf 7315480589) (lf 7315480589)) (lf 7852679219) (lf 3416479))) (node (node (node (lf 11208351879) (lf 123156241842248) (lf 11208351879) (lf 11208351879)) (node (lf 1044936279962468516) (lf 105014366961700) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 16711950551) (lf 14093533264) (lf 16711950551) (lf 16711950551)) (lf 70926889558125)) (node (node (lf 5301985295) (lf 10469572636) (lf 5301985295) (lf 5301985295)) (node (lf 133603213598867) (lf 1098983324385181746) (lf 133603213598867) (lf 133603213598867)) (node (lf 12987084341976450695248) (lf 1098999263142969436) (lf 12987084341976450695248) (lf 12987084341976450695248)) (lf 3375377)) (node (node (lf 18143619751945) (lf 102266795671606) (lf 18143619751945) (lf 18143619751945)) (node (lf 1564847) (lf 127552476479496) (lf 1564847) (lf 1564847)) (lf 66528037642281) (lf 3457359)) (node (node (lf 6509830173) (lf 1004393985495842824) (lf 6509830173) (lf 6509830173)) (node (lf 1071978770998018190) (lf 12349374500) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 68727597867093) (lf 107212047974416))) (node (node (node (lf 92918464454789) (lf 1117009268907638868) (lf 92918464454789) (lf 92918464454789)) (node (lf 102816082649227) (lf 1004413778718703654) (lf 102816082649227) (lf 102816082649227)) (node (lf 120410684874907) (lf 990889780731052082) (lf 120410684874907) (lf 120410684874907)) (lf 1153060609606975708)) (node (node (lf 79724190736521) (lf 8265123215508996046876) (lf 79724190736521) (lf 79724190736521)) (node (lf 135802102669479) (lf 105015977803836) (lf 135802102669479) (lf 135802102669479)) (lf 1876131) (lf 3440927)) (node (node (lf 12550627467) (lf 116562057658446) (lf 12550627467) (lf 12550627467)) (node (lf 118211393151111) (lf 666609717912698892) (lf 118211393151111) (lf 118211393151111)) (lf 7315742763) (lf 3490145)) (node (node (lf 1400995) (lf 122604674187272) (lf 1400995) (lf 1400995)) (node (lf 6510223377) (lf 97867675353126) (lf 6510223377) (lf 6510223377)) (lf 2023543) (lf 10940022812))))))
set_option maxRecDepth 524288 in
private def p20889 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x7ec6b94d7583f635d26b0c1e91ac134ce35f8d329aab0db46aa4d5786da355a6acc5d71ab135061b68d40828307ec0a04d4786da351a002c35b000933f625a8cfc85970d7c16542d186be0b4210bc1fb042d08460fd8210842707ec10943e189b60f82141c1ff05050a1e0ff8286850b07fc142448189ae12021d8c36d07610eae1b683aa87530db41d44cf9840233e21edc4db07b50f6626d83d887bf136c1ef430786ba0c1a185c35d06150c361ae830c883b0dbc20e433986b60ce2199c35b06650cc61ad8330847f07f411f423b83fa08ea120c1fd04810a260ff828885c3080417042e584020b92212c36f0849107e1b7841e847307f411c438786d60e1a22cc4d908b10c161ae830486130d7418442e984020ba2171c20105c50b9e10082e6851707fc145438586d60e121c0c36b07010e0e1b58382875b0db41d643af86da0eba211c36f0845122626b8488890b135c242448389ae120a243c4d7090d33ce1b68cf289d71354275438986d60e226c9c36f1b25361e0ff8d869b9314b46ad4d2f840234ba68ec35d1a39371e084805f047937160b18dc38ef61bbe3d886ee9b83047c0a24dbf80760dca6dec5030be91c9e3d887269b77017c0eb4db984ee0cc26dbc2390476003427b82169b6b178c6d9c3730e9e1ea26d8c1131b3d36be223808a9b5b1ba43d4438980ce15441c44dab81da03a40134d9b899a1afc2714ced82fe33b237dc7450df511d60f58d9a881b05c4323840d08e936a6140833289cf13342734da78ef61ebe3d887ae9b4b151c2b84da380b601040404ba587720f2c5d24cdb97a610b466d4da18d221a6433f4d9f807604d46b583729b3b2f042168c6e9b37133435f84e31b3334d41b3433586b60cd26cbc4d909aa119a6cac6930d05364e26b84d9083926a62a7854b0d550b5e0fc82d691f723ec19f89a897030a845c04d918c9e0cd2210c36f08411e463c886d98eea1b626c7c36b0a8a0e126c6c1fd0a8e08ea2e0c53d0b820bbc27a822b0da61e2a19bc35b066d362e1ad864f066d36260bb81b49b0f162c05482889b0b07b405f8106859f0d7c167421983f614b410c4b8997122e3414b8b949b0714642b44d81859635fe2d585a70a252eae0fb808f04e92e865d08d7f07722eaa6bfc3b7174135f61cd851906e535ee0fd824d061209025d0cba3078e2e826bcc049027d35de0fd82ab1ae51d3e3ba874e8dd31dd43744d75808e08426b9c047043135c631c83189adf19f46b6c4450bed35ae3a886eb8e6e1baa6b4c5010a0619626b3c4f909f619621eec4d501ce0f7215ec59f01a60af26b2c0e5020d358e35983649ac3133435d840909c91a1e05f80b90d0e017c0134d5f8e2e1c1a6aecd4d0d821aaa139c1f11a95026604c82728e3f1edc38f410b8b2a164c4a54105821607140824d5b83f6012410b4d598252109236bc6d70e9133ee17b8cfa819b011c0664d5781420eaa6aac17902ea0eaa6a9c4d91a02009c0b981d69aa31ce438dc7c90e35353e3bc86f58f7e1bd23a9c7530eb5353632586490a25352e07281089a932f9c603824516b508562c185ae819b07ec10a40c98192003c066423d83fa08f26a3c0a1075933ee0fe8cfa975331941dc8c58973f2e7c1dd83b917512e7e66183cb173d351632684b50d05350e0b684769a0f136c0788d069a8302841d74d3f896a0d443424d3d878e0f245d44d3b974e0f2c6694d3981ca041269bc4cd03d634cc2728d358e821dfe3c0877e9a6707ac1b44d31808a34240134d2f8bae04a417241b98b8e144c30485f8836f06dc0e081b89a5b10dc08981369a57146c1044d298a7e01541be4d2780f21c2436bc7b90dad34960f987070411348e3b387c90dd91eae12582068f2b1eac3ca4d21834204040614d1f8cca1792367c6cf0f4e179268ec61502b20c2268dc42f022a04da68cc5250415345e09b8d158e161b9e3cc86e69a27189431786aa9a23053430081650c42343e37887810f653436224808a8c77052c30182f50c421c943e487ac828f193424241418a56084a045c14700220502044c08b001a0222315c62b0c761aaa682c36d1a09342e684813e9a0b162c05483ac800b19541994003800a000c6824d09823604640eb4d078b5a0f72166c35f05992d2626d85ad07c11a1e0ca819d0172075c08c8b488d0b1a143478686969307f40628027032a06745a44cf5840233d2682c5bf05ad1c5626d83dc8da71b4c38a47578e261dd43ab47538f921e6a365c6cb0ea51c5e3db87168f1f14dc1bd46cd8d9a1e3a3aac6cd0ea90b261af82c88e231edc3884d0383f608623bec77d0dc31e843704d0182a6055c0134cff82aa05440134cfd8c9a05e42424cfb80ce08fa396c72d0f921eea67cc11d05c917f603e807f004d17de2fe84fb0bed33de5c4829f18412f665c08bed05322f625cbc29f172d33d608e85cd05c933ce0ba8179075d33c61b683bb07963292677c2f70629081e0f9820685bb07f428182dd048133b634b868f04fa0cda675c6970d1e05dc19a48b1989e16d462648af99d222c44db83ff115d22c61fb83fb07c622c2674c3f9135f0ff41f389ae99cf1a5c34a8b7980be2d2603181d6968b093415a4b43808a0512015cb45168600ac0178b7896872d145a4803516852d16016803300722d12672c2a1052e2e22671c297053a2f62670c1eb06c9) (ReplayFast.packedGroup 6 0x39024c8c1610b2632b236fc6df07a5260e325828892a70d9c0c986f90e81076e0ed8933133622b62ca8c648f7b386c1b946e58b3a035437246b389f235cc133cc65053a2f9a0edc8ad03b6058441e883b1892099c0608e2d132e07bc6f4899d068225ac35989530f7a354425780f11322260c6ab8e428d6737a44ce86b30156079c4cd85931c4538b67168e3198ca0e7e1e38c6084cf099c4cb8de903de0584624899d068225ac6c484b90bee319c3328c6484cf2e3c0b08c49107a20ec13389531c6225ac1a0899d13360f246308d61096a1ddc4c8876d0c8e05c470c847713060e7c6834267971e079c133899a83b723a40b08c4906920cfc4ce896b03b6254c13b8d8b039a060c0bf82cd1322169c2d683b11306390e1d08c5883b722b44748e430156076c4cd4e4391d202bc5c74ce18d7e338211bc2371c830b6c013417582e605d42fe4e3f8d7a0da271ec0bb1aa537be0b58dee9c7705cc0ba80269bdf0d0c6f74e3982960592380c30105c91b8637087008ebb1dbc3ae4e3782ee362a71ac173027606ca719c6910d321a0a718cd51038a38c2717c6c31c5d1ef60bb87bd1aa206cc08e8daa887b047c21e81429c6305dc3de82771aa206bc08e82ad009236aa717c64f0d0538b635f848b1a6d38ae1d085a107a538a632983350ba317443554e278092340a710c5691c2b1b343844d5182ee38523d1ce2101f11c6e2c4828a8543195419b42678d76167c055826712660a842db879b0f461c6c3a182bd052a3762150c2a1053237646a882bc84cf1aec0b084e70eee1c6c15e82670565389632684ad0d05388e069859f0dc9387e0b5833f03251b7e36f80f883b71af40ed8e1f1c431b8439f83689c3f034c07c4e1584ee382c704c69b066d37fe0b58def8c8a0c8a6f6c1eb0d7e139a6eec1e7016237720b0c99b1bd605846f68def1bd31b0c6f44def933638244ce40fb80e603ea6f6c99b02c20cec4cb86bb1c2a37fc1a78351126607ac6ef8dd50e7e122c3cf8595091a16dc4c8859b0b3a167c32681791bde121a6e1c1e900e623262738dc302c905866f681611192384670889969c0b0b2416785a7051105864568e0511d2058449988ad015a03245c74e1d8412386e387875081fb01cc07e877d09cd386632383a108ed05860b088c9132e37b4708c6c312f607c427584b706e2262a706c07f017a04126f2c3651b9a05926ccccff061523264cd8e15133623a425088c887ab037c1ea48c98d7a077419d8d9882c3266c4748ded069a25ac0b581dd067622b46f287410df223240b0840712f505864748de50e821b8c39e86ef03ba0582464c48b1c2105864748c611192383407e80fb031a058270bc65709113856201897a9c2702f405b80269c2302bc0c94ddd86ce377407c42df8ca60b7a707c0e302110b7e0bd82df06713836039897a9c1709dc1664ded933626742c98ded18c938262c98c649c0f373c2db47c58306121a37dc66f0df61f12702c3fb12f5380e0f880e7021138061fb897a9bff265c0f5899d0d620cec24f84e50f061d0c6b14dfd82e211da6fdc05b047937e62a3823c9bef05e42434df58b3a0f4a6f9c551070d37c632184769bdf361c4c1895301e20b326f6c99b1bd70fe44bd47738306195c24346f38de61dca6f4c4bb03de13aa6f3c49f09bd37960ee8dde9bc737646f0c7410efe139a6efc6bd06cd377637187409bb703941664dd98d7e0d9a6ebc043042d353e6a781929bab1afc6cccd9909c9374e29485749ba302840654dcf8e861e8a0b0c1bd02c137363788740810b348404246df8eb61b7a6e5c5ad05990afe2d082be9b7315142ba4da9855635d26c0c7a70ef135f61248bea9af71d046a1c77f1b351c0e3a787029a7b012469dc52b042d34b66208d2b87962e2a690c05700b2075a68cc00b0e052e060df878a8dcb03e42db86e50f45020600b80808fa3148c6da47cf808608423e6c1290bae0b9a343c0450d0d1f2e2918d248f9335ec11e45c183ea17023e3c35f1b011efe69e8d3a8f7b0d6c6dc440d899e10323dcc35f1b511ede0188d7c8f630a745c040998b0202623d0c4cf1a851e0601c8d188eeb07cc6954771807e34823a2c03b1a5908160f9820484eb07dc13a44e5899a1392115c1f50455089e0fa8226845307d4114420983e60822105c1f304150b660fc82d888ef133c23b43d389a60f4a37fc7450dfd1d0e3a287428e571d1439546f38e8a1bca372c7450dc906fe3c081be8df31e0437c47378f021dc2371c7810dc51bc63c086f08e1f1cdc38746db8e6e1b6a391c7370e45002e3ba800a8ec71dd43b1479f8f421e7a3afc7a10ebd1da63d887688f4f1efc3de476f8f7e1dba397c7bf0e5d1c663df87188f0f1f243c346d18f921b423b6c7c90ed91d9e3e487668eb71f243ad47258f921c923ccc7990f4d1cd63cc87348b471ee42d147858f6e1e12364c7b70d911d863db87608d1b1f4434647978f961a323c5c7cf0d191e263e6868c8f0f1f1c34645a38f2e168a27ac78709e91e163c284f48e0b1e2c27a47038f1213d20dfc703037d1c0638081be8dff1c140df46fd8dfe06fa368c6fd037d002e368800a8d931b24005445189a21142229c4d108a50f5626983d489c7133427144df899a137a270c4cd09c1366e0f58d9a828f135c0a34d958d3636526c8c35b1b2133ee2a88cfa9ae7)) (q (ReplayFast.packedGroup 6 0x163c53185bd0856012c12085010a060ba400e811d051628c4529803b03ee15fc381837280970e341ad835d06be012c00b801900b60ba44ed85090f6e0a2c3a38a5303ee3b4a2eec35b06ba0d7c11c823b00323b2a2c7c03d03e60e3429b82090f961c34384874f0d9a0dcc6c185670bba163c3c2458d8b1a2a8c1ad835d06be27de17182e10a060064120458d8b1a1b7a4f8c09f051527b60d682ae8dbf2ce41e18b208b1b1b7c52a858d0eab27f473d825315e916361dc8aab1db216342bf89e11cf6094c548458d87722aac27a85bb0b8a0d741af858d048608e411d8e7b002e14044fb83af08f20f1c4fd458d9db200f4762835d06be16344f689e113ee0e3414982070e1a1d3c1b983c70796109c4fd8edd13a916361ae835f00b609042808ab5078e0f2c55c8eb9141d13d61dc803d140e07e41ad84f50e0a1d5438789f10486081c14682930b1a361c548825313c127c6762835d06be08e411d8e7b0096005c28089ed13e20eb41c683cf0f1d281e762835d06be14c429b824100b627b22c6c69f06b61aa41ae835f051a281c280858d0482005c1414a0786b60d7c1468293050a2a2a36fc1f91d8a0d6c1ae835f0dbe090c1258239047629645378a6b0096005c28085030a620e6c1458a530afe0ee452e83ad079e1e3c3aa8a0709e91b7e76286df16072c3476283c316051b7e36f8a6794d6297e1e18a5e940f1714531835d06be0f1c1e58a67140e10fc76ec4790142108c1d780190a020902591c537072a0d743a486cd0ad2185c18a8aa48dbf00bc59183c307960ee43ba8537072a0144383870d0e121b2c36c86cd0f1e01ec03c856703c203542d886de964700bc1ca80511db61b2c3c787750e1a1b6403c83e916453b6e29b839506ba1e342b48617062a2bd276cc35b06be3b5e2c580a905151d8e3b184109dab00bc3ba4ed38a6e1b2c3c2878f0b0215fc1e783ad16313b462bf87849d9f1ba409b4ecd8c2e0c545644d258d923492765c50305d1388628d8e210ee93b2629282089d2f044c74b4ec78e0e1b2c3c747638ec61c32005c00b0e193b161ae835f1d87154403382409d830d741af83a907563afe280801704813af60418ebb802e031275cc4791a813ade02e83869d6b172c2f9463b8d5a18ea759c35b06ba04a42eb82e89d630d6c1af8e989d5f36b42f14ead8b9a0b8a755c8eb067e25b2754c44b0352022a753c01d02853a1e74382089d4b0d74751c63f06293a8629485f89d3f0d7474ec63906292d0e0d48b429d3723741a088ea9d33027c1414e97826a34543ba4e958c2e0c52749c3950a6e0df6028837c9d2300e409a8d150411360e1c685371b053a3e22a8545070d3a362e281170821110e2218e8b823e050a744c20b1d0f178c742c7990e153a0e1ad835d05c60b8427d8011042d3a062df85e29cff010c73ec52d042d39ee1ae835f00b608e273cc59f0b6d39de1a089628d1b1d0c3464e1b9c36081a73ac503070a106a739c1ff03fa0b2a20dc41b08b117462ea85d08cdf19143374aaf804e36ac5574e7180720812737c1f109d539b616682cf04f608c4289461b8c02186a735c601029a114a734c1830cae12126c0c6b11b01399e07080e3004d39961a68d8a9cc7184c1864e61891a0e841f28cbe99cf1a4c67382ce9cbf076425586fb86861bea6a7cb55187e092c5ef472b89ce0bd439587829a63027c0ff8d30938f027c065410b938e042c4a344e383be05b42488d4f09c50bd60a5860305e92e4e5c9829f17d539765c5829f17bd271e0858597138d396e0ac84589cb307940b24e578c021872663c14b1ca1049e5d083bb0796331a091c1270246075a480c49f094212344804e55893e128424d88fc9ca7003c00b80869ca31adc464c1e51191393e0068017019539361ad817703ad38e60bb83368e0301cc71c42dd85ba1c0241dc2870b4a20ea71bc5ad01e20f7a6ecc269067a191c0b88dd906461cbc39d4e019bd238044e283f913711df61a78e368e5305dc6c845798b9a17e215ec647057915de2bb84f70af11b963be80f88c0b1aec0f486e4829f053c30281bf0e520bca370c6e101f1390e721817d05c1392e027822a956716b45594e49859207441864e4780e60592721cd2f1c860b8a722c5890511390e2ea84849c8301040414e2982a20c12711c173027606c2708c11d05c136062718d810cd937ae212844c9bab36ac1674dc386de0db42414ab381e20b3a15ec269057a2acc1914405880a370a683cd071b0e26426e5c019027d2ace397871c8df705ac32286fb03252abe13c82cc933b1b3427a499b845a0b2c16486a103a20c2a4c8c0f11b9505860b0899a92f734240a1496b86b638a2499c0411a42009a474c1cd021120f6377873d06d120ee2c5871482c337ac0b046b382f212bc0da41db83d637520b0c1db11d207b40b0883d10762acc5578c4912f624cc1a3833d133a25ac0bb864f066a362c4c880b501761acc14380e50212075c6908121004d26463278177066a07b40828d89035e12f4020898b823a050a4bdc1db11d207b40b0883d107602fc6c28105039a038407181af0082009c09d897a91d326440ed88e91c2125ee4c5837112f523a635f88e9094234da6a8c4f90a1217e2656c52d04251f1614382830b161f124cbc2110426003c27c8286932323a44ce8349133a26444cd427d84fa) (q (ReplayFast.packedGroup 6 0x3ae451e49558862293c74f8a38926f10cc21b893692a707744a94937958a290455c427184d628cc219843715362904550421f843e09ac545426d8b7e0b5c16c85e50bc60bbc6ff865f0c421ebc398426b85523ac210fc21f15450886293803d0096091c104870d0e9e0dcc1cb8ad2843f09c4293803d009607d451a8113043e091c29c8e9704121c1c386870b0e3e1ba43a78799026e0dcc0ec8397164a16fc2f285e30f0a0b6425586ad0afe1bea10fca350676087c1388ac4843f044c293803d009607d41ad835f0b7e1bdc3c08209051a24dc10f8221043a255c135826d1a311bde2df81130e0e1c34385871f0dd21e6416b82d90e8a04d42f285e305de0c7c0ec84ab0d5a064c31087af0ded09be13782228de7149c37942238a4e00f40fa821d0446349249bc35b06ba0d7c4cf895504d224da138c271157d1c1608b870484e30a4c293803d1482297410582710e0d29761e38ad694830d6c0d6867d06ad1c162e2841281fb03f457f83c315f509c602581f506b60d741af896112ca254416a827081fb299c0e381cf01fa06bc4ea870494030c7450d83b91451089602581f506b60d7c1124705856a2802112c22504461c14364857b011a0a2a500c35b13d7249419f88d493ab0a7451440fd94ce0e9407e49cf851a0a3c7588a8e8013002416c44bb84160a341478eb1151503f61ad89cf01fa28dc4b2831d13a903f6293803d06b6071c0e78965067a0cfc1a0820b125623844c6870d036602fc25d86e90e9e229c4c3813906e6079c1ff86bf01f9273e1ae89cf146e10dc56f8e9d1591273e4e789d5085a10dc2198a0107722cfc57a8b2b153a172c31c89eb148128065008ed914822c7457384f90a12289631c85f894032a8454c8a9115362a542e58eb90c7227ae27c85f88bef18e42fb49d594663b6451e83b91495273e18e835b06e2258a4afc6b90c3a0da446dc7430f691ea616c87238e461c12369c4f90a1217ca34bc35b06ba257c19f88da88ef1b4c3a843a5874a295423b8eb3009607d41ad835d06be29745358abf05c20b8c741801d0b7614241458697149e2cbc550842d0afe2bdc12b82591402273c59e469794ba28d41ad835d05c20b8c27d850906be007414585bb021a3a0c55f8a6b08ee3acc21b87a91aee1a5c55a47a9809607d450b8a0d04ae09642bf89d5139e289234bc437009607d434f86970d021ea45708a9304ae09642bf89eb15fa273e3db85390e051ea621b803b06b6199452f896d0f520cfc767458d854e3ac223bc52306b60d7428f8ead167d0e962938a5d074a11dc50789cf0b1a185c5348eb3086e00f402581f515560a3453187809557032455a81850b7a3abc68d458d8b1a2a9254bc017018d29d601f8ebc93cf004400e80c493a3091410449cf86b60d7452482e3147218fc3d0c4fb0a0615ba23bca5d074a11dc07a803d1d660d7454b89d10f42273c21b89e71d462ca24f3c2090e0e1d8408a8aab0b7a134420849cf94d60d747518b3c8f4300f4101804b04362bcc4e78aed13ce10b4555804f0dae2bdc1c7852915c618d42a287a093a32a5c01e8eb306b60d744e889cf15da2aac7568af693a300f47598a6b14ea27445948b3d155702541044a9794923a9451c4a7584b629be1ae863f062d29ae1ad835d1d5929a61ad835d1d5a2b12531cab51396025223bc24306ba0c4455240958b7a10bc08a804b03ea1c1c386870b0ec21ba43cc84110826346c09a85e30bca18040a68643093205b40ec86ad0c4234443d9804f0e6e06fc364809508ed297e21785bd1a3d29761ad835d1c2109c611282710f0929061ad835f13e11e8612e8574874b0d6c1ae8e11074a28d2379c03d0096091c3ba870d0e9e0dcc1cb8a40874b00f40258539048e3acc0fa87750e0e1c3438586e90e9e1e6452e84370f6e0dcc1cb8b1f0ec204542de8d1b026a1e1420884130bca07640a683a50c86125c3d086f302c929761ad835d14ba3ab45164a5d807a012c12387750e1a1d3c52e8a5f06b60d741af809f051614241714a5f9d662a642168373072e2a5a52ec03d0096091c3ba804b0a720d6c1ae82e30b76173402581f50e0e1e142bf8b3e94a7014452943918a6e16d41c8856694b30a4c5454a5387a20dea50dca0d1db2286a518c5370acd27862e58420809729d44f0804a940f069c06549fd8c6a15ba36bc03106e61b5c03c49e186ba0d7c6c682551549012e53a804b13c207f41ae835f1b6d27ee27b8d72933b16fc4ce49e1849a2a924edc35b06ba0d7c1428ebf05051dae36c84f48097012c28c852714d1012e0258a748ebf1d7c3b547cb889e11a23aac479083917761ae83108b1f10dc6d8458d86ba0c5227ac05100f50e8e28485f48477003400c814280971634762804b16061b7c11d8a6b0eaa00f41c685370b7e07e4028824b1db62c8c365878506e60dec218842b079e0e8c5998b2b163211e4760423b8dbe297c2df835b06ba0d7c2c78243049608e411d8e7b09ea005c280857f05162782025c58d1d8a012c5858a6915b200f475985dd1652090c21582090e1a1d3c1b9838b1641012e762804b14b22b3458681f3007a3acc2ee8b07048616f421582090e0e1c34385874f0f321edc2f28a070b221e12025c38d15463acc2ee8243009629ac595803d08560ba63de8208809717741218eb3071a14dc1ad835d06be) (ReplayFast.packedGroup 6 0x277a536c4d909b62b941c48a7a94d71c4436a42e9807a0ba2528c4d909b62942526c09f050d28fe12589e48eb31b6c3ac44c38986284652684c309b6284426b8d57077228fa533c1a909aa135c22384c08987130c50881a909aa135c53384c094d307540e4810894cf111c2614a11806e284250ec1ab011528360fb85151da11b761728338898700dc26b84db14222b0c55d83bd1aae2ab2212caad077a2b0a1dfc43f133d00de1e580368637185c6cb40b38cc6178201bc0dd0a3203741df8a4d016629b42128b2d14322a7c50686dd0156135c26d83a90af613e401b831b0e8e0dcc1e4842b166a2d042618a1c863707dc18d828d1c4d296e00e814481670efc06e8a690796293436e80b3084a2cb236ec4d909b614e429b8a5a816702cc50c8a670a3607cc26b84db063615ec1d440b3811e286453380350a36135c26d86dd0e0e081c3d58243048e27fc54380411b4603d405981850756007409f431b8e2e1e145d585c50b7a0c6c56e8a4916812836506838d161d29a61df8a191519299e14f8291153d1bb608e813e877f1bb41df84471465298e1e8837a94bf06142604a5d8a72013c12482288f57146c3d54a5b961e0e2454344c38356135426b844b0985289e1cd838d072e2c1451389f494a314e429b8a510712296a52cc42b0f6d292e0f586bf1af60da21dfca3f077e2932376c3c91495103e376816486f3103c1bc86c894a7016c0434a4f89b2136c54483891621292e1dd8b1494931734523c11d05cd291612b8dd681fb149c07e4a418086340a51ec4d709b6355a1bdc0550a7e0dea06ec0dd167528e62de8a011a3528de2138a3389aa13642324a2d830a274a514c2ab1429289e26c84db126d1b3e367874c884b136426b84db07560ea400e85090849288619c8356943b0acc4ea4a1b89aa135c25f4a1989ae136c054858b0761130e33e84c2942f173417349d38cb6131206ec9d307722c5a06cc0d901ba1b2250ac52d1ae5284e26c84d712ad283626c84d709b60e041c18501002e0ec2502c4d509b211aa500cdad0bc92756024821893a7135c26d8d57144e0f2c59d49cf89b2135c08681150226287c50a85d70849273630b8466939304746bc499f8b96364a4abc36f1ab1255630b846a926f01741c1476388a60e5431047398cae060c19b473583fa07ec12f472580ce37ca37bc54705a91bce734848502f20d5a34bc31b06ad19860c58d1a890319342404591850e140411e45818b160eba29ec351056914ee236860b08c9045e12585bd022e1d8c76a44e188be12fa25dc537072a01441bd44058e4a1ce41b2434b8a6e0e5452942d585ee08fa137c5391c9509ae29b83950ad108961ce85b50acd088e227846484430bdc172418f8b2626ca0c4c61708d104e630a8e5a81fb00f410540d7803a032a04aca67074a03f4213803d0a4e025406b81391426281450c89d50226082c383870d0e3e1ba409b818f1402288416c843f0b8a287209ccaa70272149c01e842706ba12ec383870d0ec21ba451a8113026e3a7411041398a4e00f451b8acb09761c343748225031e09aa06bc527007a109c16a80d71596273c56f84bb0e1a1c2c374874f0f321cd41b981391596109c1ae8341031104e65658a37084e0d6c0e381cf124a088c087826f027223741a581b3097202fc3308967080a2282137ca37022a2b540c7858084470d7409b834903133b342f340d78a4e00f4213804b06b60d7c1378a4f1602274c08984bb0e1a1ba43a7813706e606140c78189030e1a5c59b82ed067e25341a4822312da035c25b86ff12ce1e0c1fb84e084df28d455381130b7e149c01e826f09750b56293803d1426281450c89d5145a044c10585bf04df1c1c386870b0e3e1ba43cc826d85b21d141a185e4812b0254552426b888a2b5a112c427026e045421d8ad48443109c21d844515da2bc424b8704812b299c293803d01fa109c1d28095142628140898221145a089468a826e84430cec293803d009628a4110820b05260ee450d409594ce03f41d2826b0a4e00f4213804b03ea0b5404a8a37139228cc5258a4f052615fc2df820b0de61c1c38587850f3214f429d85e50bc6197432f87870f5a188204ac2d504d6109c04a826d167e0f0c592426d957e09ac19d8527007a012c1108a59041508862df811303ea1c1c386870b0e3e1ba43cc87450bca16443c285390dee09b204ac527007a109c02581f5139a2a3c56d8adf04420a4c3c0809515aa0f1c2c0c43915ad0b565208527007a09bc38686e905aa08940898a5d15b50b5652383c7149509be1ad835d04160824146824306aa17bc1894225884e0d6c1ae8137030a0d5c2f78314843f0074063421d8a4a16fc10482d70e3e1c1a07ec0fd14ce0e9410f8a05142e08742198437144228b433e85f6843b0e94509826f141a044c293803d00960d6c1ae835f12c225944a882d5043a0824383870f044909be089858100960d6c1ae835f12c2259413789508b0310cc21b8a21145a285c138c6391add087e10f8271146e10cc21b8ad714822b7a138c21f04e2160449b8433086210a45248a4f12aa291249bc21f04e2160451a842d086e24dc59b8b31164e255629485cb0c6a17e249bc43714822b122c0c04b048e14e449b8955148e16045208a4e8b03149c01e804b03ea16fc2158209148a1c1c3c2857b0b02)))) (q (q (ReplayFast.packedGroup 6 0x12a60ac846882c704c40f183490952358c39e87410dde1be40b142f385e61bf26bdc1d1021135be0e881068e4301e436c87209ac3011409f430783fa08041834d5f8b0a29320ddc69b0d261a020b1c1bb02c51dbe3b787969ab315042b749df8b52277a239c47307a50dde0f083769a6f1ab42ef861c9503005401080ca883310645404d25896e13aa535ca6b15d932660cc80ca810f00fc043468983fe07f456f4623993222e230fc6230d12187a691c6010c411ac63588de68cdb0d0432285df0cd9347e1a786809a33028c143475d953a1d7454f441588d610542364d1799260e346444415882a04e2688cdfb1b8d016e02d80829a1f12d46fb437780e60dda67ec6b709cd339e0ac830c99732c047024ca391ce04c44c44c9991aa04c44954a6b94d62bfa55ac6bb15691d660288e930eb201e21bbc14d06ee323669181648947128c1a4847497e704b42264377829a0ddc3008452975707943954b9d895a121a5c9c261045a0c541324b8580a22bcc5184945893e25125c1c6bf11912dce09281d69633039c04e80a114722c641ed46698cd2199464c4b6f877232325b6c18302f6108a5a0c1651a1e187259fc159061528762238a1c9303006404143ef91560fbc4c04b3d869e1a0a59dc22d06292c5e0928b169673048c2114b058c7e2c1259bc1f10d2613aa599c039040d06ee0dd819085e71c9c1794b31870a03b41644b2f889e11aa595c46d08d610e422c4b2982f617f2593c1ad06b1225e35c8b249127225c449889587e22252592c1e31bc9030e04e80c296472e141dd8bf29643016422c47cf84ae1f3a58fc18306712c762cb89ba847b019c11e4b0181d22c0217ac6b903c60bd258cc06508ae0e1a58bc32705cd29ae0168a6a96231194587c42308b12c36301814b17012c2e35b81e509cd11de23b86608187065c0614b0984b62b72583c14b11912b3e0068ace960b18e42974b038b262502567c09d032e032a202c00f159d0bd620282f49603027c1644aff9b8a139a57ec1eb15ed2bee0e8810295ef1afc6f14af38f2201e2578c63908d92bb6301862095cf01746c74ae39b4e139a570c17706691e763d7879c95bf03941644add8c7e15da56dc2c30b5d2b6607281ed02112b5e1e583b917052b561e18b9e95a7027c0634acf802e020a566c1c1039a040a565c93506822492564cb9d07763292535c04f14ba29ac03c4ac3807e031a55dc1ed035d2ad60a688c8955f01741c242d98b7e044c16c4aad80920842555c1ed02051e26089878895530b0c142468783fa1a1a4e6ce73155d13466bf8e6c829f13440a74237840208da059c51d0165089628a822485bb018c16e4781972631da302c3f50c091c060f08700892307a44e6416d892205b2278c51b09e1198628c8780806700cc33043918a2a0e42550c0ed19cd2a7e06f8e2a953b05c470c47f98c2a1fe23d5c02f0f5509be124826e8837183c20d46b383de1aca3dcc6550f712a1626b8cfc879b0f345424a9b840207fc54cc355152b0d640bb83388f5b10bc3d64a9388f20eba547ce05050505166848144951301040a14a878a82150c35542f38c060bca541c25d0a56098a540c179090929fe28284fd0add29f6032838294f7072c0e181b094f300640a98e7494ef15241c248b380c2075a1fdc3f707f60fe44594a6d83da038c0eb4a5194a20e645364a7382261782114c539045129b61cd838f197129465288b73071a2db2528c39707162dba527c5d105cd28e626d80e703ad28960f181628ff310ec72d47f78fee1fe42894a19878e0ee46514a0b867e23924f7c58b015212d41d749df8b4a144a4e6c0d308121b946b0499f8d7e34da053c0a708fa0eba4aac09f0511077e349869b0cfd064e0f8810682db05b40ef81929217077470f47838d6e395a3a1c7830e8634ca3d6c03914711e262df82d68f030e346df47678b9a17d22f0c0391a2e08222adce5709c71d9c3d644bf8a5a093410b44638d6e138a1e6c3cd15121e046cb863914f50f363c08a3707120e342aa855b0a320dcc3a6879908c62a0426a84d90b7a0f3432d89cd0bc10f363c084d509ae136c25f83cd15051e065438463150228dc1c4838d0aaa156c28c83730e8e1e045418445151216f43c483b914fd1e261788a1914e62834543478189ae136c1e6c3b714fe355c54383cd1415118e51b83890aaa14642ad838d09b2135c1b78d5914f21354231843b151216fc4aa8db488c7136426a8463133e364c30b8a890b7636d22f1c257010d156e01d84c2813307cc3c08d5f0131156627d82168aaf14b4512438989b61364554838914ed14d601e82088a6310bc2f144f184960822178c5370a72156c1788427086e10b4527899f13dd0bc653685370a720bc452784ed8c722812178c55b007614dc29c8a6d0a62136426d855714a20bc41cd838113be29f412b804314a50bc62ad803b0aae294429b853914da14d429984ed09e214c426c84db1b6a18642ac82f1070229f2178c03b06e61d343cc85e51b6a136426584db0712093454787890e4e2a4456782f105ee242a548c03b06e61d1c38f811305ae0bd46cf4a8f849a135c32189128aaf13b427885568ab7155426145578aae36d41b985591c39155e27684f10aae156c7434a8d9d0a0822536c5390a6e29b24f7c4d909b62a041c48b0893bf136426d89ef0712) (q (ReplayFast.packedGroup 6 0x3bf605789529df7060c32b83349df314a42f94ef7878619aa4dac5290add063e0c789b482fb05f40134e7587b20f6c35081d108b1385e0c18e168b431b0c2568e750b41062621381889deb039c1ef4a5b801e296a560c3c315813bce22a843908f22a4c284841c8bc7010c2f14e97834e3a5a778c1a91b5d1666050802685e7006411982e08223199428e8598821f0444087811305e529ae5358ed70e293bbe2f485ed13bd182e1ae860d0d55160605485808aa3019c2a8421f8c16190200fc011043d004e009801f018d2de65bc82408aa315441c2488980ee01d44444e4586563912776c50109f215d2775c5d105c53b9e4be8ee712e13a262928e889dd321044158ee78bbe05822e7c5d30b9e1aaa772c259028136e631f8db88b8f17242e386aa9bc3193c19c42bf9a8219542c5833681bf037c15f483d8d7a07ac2018de08c13182430385128e03079c41e87009c8f07847234dcd9b9a38fa273c6bb09cd1a2e360867e8b731a2c2dc44e783d2102427343638b3a0d8a6e3c54d0d553456543856e914b1c9416785ad1b8d228e2ae891685a307f416843ef87de345445183ed1149345620383f512dd0fbe1f789788f3b079c6cf436783ce0d9a30dc55d0b3e1e7430d41338072082468a81329dc724ac19e89649db715743104ed3924e0d1c4be40618a0601825e0cbc118ea10dc5dd4247987e091c5ef479d8f3a16e2759cc6b085a2ef2748cc69085a2eea703c587075137662ce83ed0b7134962f78d17897a1a12687c8b118910d8e35e8e0706c533de293842d022a3a42102c5450ae5002e00582049917095456e4c018a8227f207ec43701f92e7668b8eb30716322a3d6c5250f590b7609082dc95b707ac6ec4aa98b0a2b6a28fc5270a3d11060d4844094f31b0c69245a18c9a2e721eac5a107a919462c28aa88c1f183c53c44f1805e13c220cc65108312cfe3268d0e8837185459f423d8aa208f20a9c15308351ca61a787288f5307e43d44b2180ba2c825d1c03f1745091e1238c00974737a40654b9f973e0f0c5d14bd98b5a0db47698da685232f6476d8cf705222e525d1c3c507662e8a769c01f1afd246e48d83fd12313a8e02e8a769b6703f45f349bd87160e5c650436187f20fdc1f189bc82cb05946e683608bcf148c01d84371b66179a6ceced31d4636725e0c43308622f02770c0e502053b7e2c282b295b7152c56d4edd96aa30fc1248c009a4f146c1ca80511a4d3b6e5ec829319ed3b6663b8ddf96c2092c5f64d9f9b3e377a6e7cc3f07362d526cfcdcf0b6d1ef60ff81fb055d03f607e8527007a1ef25fdc115085a367a28fc51f0a322fea76acc7b086e2efa3e8c0310fa137062df85e49afb11642334441808a11046e04b4f9afa2d7c5a78b4c9afb3b546be8bd69dab092c1228c0c9da710dc6ce40d78022035a5a7c24b048e2d3a768c5bd0bc93b3e5b08b4d05262d42760cec107320e2c5ac4ec19d822d6a766cc650526306a75dcebb16b60e6c6314ebb872e0e645af4863867e3aea42fcecd10be0ff44314ecd87ee0fe44424ecb8b4a35046ff4b679d962dac1cb8b669d970e6c1cc8caa9b270b0c6c94d27805e349c1044df3840237ca762c03b086e1f42742c5d71d093b061c78c529d7f315c1c78b6098432f9c14f8b8e9273308449c4c1797d6307c1498c7697c72f8c1498c1699c7338c1cb838b18a9338e629838d18c530866718c21051e2fb275ecc150532313a672c29519ca308249ccc15189e0a4c5f048ed91da0d1419f893891db235c19e88ec9d7705ac4a94eb3872e345a30fc6b90c3e0da2757c123083d3a960f581e3119533a667489b696730ff44cf46a78d521a9c59c4bcf88562f3a10ec113043916de35e85b69d4710ac5dc4de19bc234ca70cc279016e0ac26c0c46d082e11aa592c6bd1649351634d817b16e60ce25d0c2a91ac92b8e1a88d448f071adc571878291b71aa435385850516386405181d6893b177c24e8d80824f2e841e481268c3f236c30f4def8f9a04e202ac05504551cb63968dee9d3f099417e826099fb07a467e47a78f4e19aa6f9cb73004d36ee35486a71be636ec120405b84ca097c01f805a9d2f04746b04e8793ce3582742c12908453a0e256867e9cf700fc0414e75838213aa736c4c709d5396e1bf80689caf004c00f80c49c97003475d4e4993ce0b9a715c1b5088e06ba5b9c6a90d4e04845b94b2982fe2ca270fc1f101ce041a70ec30904a60c3270cc0a51bcd1cee10081250bf91bd637a873b0d720d92702c5cd05c937fe07383da9bf7038c0344df78d360aa419a8de69be7018c6c14de78b0a0a2a6f2ccef04c1378e2948d589baf07b405f81029b8f15241c04afb83862bea0aac0e302aa01a22d7c4f70b5d35ee0e18d7a990332041dc8c849b8b04fc2264db7841e14ba6dac1ff03f60ac26d6c11d1b5916be27c85ae9b5b399c28782e491cf239c19f89689b071aa434d86a70d26360a6d3c5830759368e04e809b03ad018603083849933027464c4d938b0a0a1a6c6c0a503ad360e4d482409adf065406548e9838223a26b1c1cd0671330e0e18d6e8e5b1cb43374a6b8b0a0a123b7c3e70742330a395c1e519fa1dec3d786b702961cac5358cc6883312cc20c476983fe07f41008e488ec7053430081e30d720d246b18b250e7a1da43d787628dfb134c54e86470edd) (ReplayFast.packedGroup 6 0x1ab4322817902e20f821f1c4a50d5a19b43e087af1a6d0f861b683e11be21db43dd8ef719890f861dc83d5876633621d0ccc90772337a1b2c64503d612720c8c01500362204098c37110d502be19f80d5015e122c0988cf107c904c600a81850d2d02be19f8185015e005434b40af86da008650c8ca5076e32ca00ac0151e3a04fa00ac471027e1b0c00d8021002a0dac1b68de9032213ac73781c5018a0f6c0578807100a1f5424983a107d232fa057c01b092e04c43f1886d015e0fa45d34131892e04c20c8c40d07aa122c09f8de908e206441f08131101906461ea881f07aa04fc6f4880d07aa122c23883e301a904c619f81dd01aa1ae40b883650e821be439b8191153a04c43fa43e3867e1ae40b8836b06da11cc6ff88750eba0f8c43244739dfa1faa206c3d5003621f21eac48b08e2035400d836b06da1ad41ea81e5081a166c2ce83d910d9079606a801b06d60dbc0f2440d8c8e133c1b5836d0f161e1c37e87370f3621b46fe83e11bfe20743f183b90f610f5606a86b5091604fc6f484710c8e133c1b5836d06de0f5440184730f161bf439b8805081a39d4404447386d60db42cd859d07b220121eac33f03ba122c06a8b4901560f52238c13f01aa006c1b688791bd2202c2538b9f01560cfc1f2c1dd07ab1bd448541e58c02180c423417986d60dbc30086030f4d04fe00d846c81ab006c43f837110d1009636184b71cdd006e0b0836b06de142c09c8505106a00940bc813f06da29fc73a801b07ca03d435b813f01aa2c2c26f848d0ff5035635b84cd027e0dac1b6836f0ef61ddc37780d514a201ac0f287fb09661ff43fa855d0b3a333c66084710f0d079609f8e5910922134330884481ab1ddc3ad877b0f5e1adc3f9884310ae052c3018bab15da331c0f28f11005a1cac3ac83d480371adc266801b002a0dac04188af0e063c6c528877703d21fcc432885d1086215c3ad814b0c06167406a86d108e61e1a381cb0b19fa1f4a0f2c1e515fd19861fe8b0b0eee1d6c1d08df5037a394230dc5190cc214dc381450b88d61416012817908b6216c53f8a79003600541b581f11e3112061ff87de87cb0f94791886487cb0fac201887486ef12f42264025804a1fba09fc4b10901009630d8015004a04fc4008601029a07641f28b2f02f20dbc36184b7089a176c41283771cde1f6a1bbc377104e0f8440d850510710f960bc83e5106a1b0c25b850b1cde176c3ed88250d7201cc5a043e586d60db41ff83e50fb5186e0bc87ef0c3637a441a876307fe1f6a3b1cde9106a0dac1b683e59bfe0f9230dc179097a186c6f488348c3705341b786b703ca1e0c57f85db17e517d60f680bf1dc1142e012801506de37a425b8dc48a0b1ad430d417982f22102247cc1317be0a4c62041798fde123c41a874302f1123e0b086ad0a1e13f42fa845b104a20b43b18801091e1bc43d98def1071123e1b784b9089a116c0968505105905e66cd848f094620c40bc88008a0b053451244b38a1e13f4285850506d60dbc30086030fee04e43f84179896605e2441ca81173d200e1b5836f0c02180c40147a7910604e442447798f4e1de2791c36b06da0fc46ff88569e43385c2624953815a254a410c821027220b229ac5270a693aae0bb833094b7296c75540558a7e015278fc6990d010f961f288269e3b12b42404f1b8fbe006c00a836b1e33020c5284803900604e4404448186da0dbc2404f17895e05e21f0c5ad06d60db407883e09b87072c0e181b282f305e46e14b4986da2e7a43bc0f11691211e423813910ed2c8e50b87cd024a051a56bcad7164512761a0849c9e2b0fec48d472d956629dc167434386861cb2789c30b0a9a185475b4e5982963962672c52719c93b6e65188c69cff38ec0f681d7020e02d467f49219566369c73f43a389f20e8a48fc91f07e6248274dc3ab173d39fe68282ca9cf3172c2114e1b8bd217b42894ce5807a3392455c99507fe22aa672ce1b06e532365598d0494b70d2474d4905850e0a0c45dc589066922de12b8e7e84f7142413d489b81ce03841d6488f8172296a13ac2a71499002618e800904e90ba629382e8910f05346468e6a8ebf34bc615445181ca0b3a021c0830086097a1e9c601029a0fd42ce80d507a61d7c22847b1880239e203bc33b19ca2e2203ac7b117da0a6c5ca407180e201d44478077110d01d603a8073116d01c6482889b00e222ea673c61519cd09ee13d87c688f7161c23d83ae8ed71dac3864def8c023b6a58ccdef1a3929ae14180eb14d516362c680948aeb140c27d85748e7b34145cf46a99826309418e8c3287bb07c405083dd0d5216a458c462183da06ca2dcc6b50e7a1cfc3d7879f0b72188237fc14b0dfd3c461248620953f14641cd86d68ea71d4c54f4d8d8506028c6c64f0f9d0a04e2786c50709fe15ba785c50109f215ba168c1ff05a1374e71d81ae966b0074007813e951318d46e9488d9a122a220fbc1e303ce2232047c1f7011e1b2258ac44d08c9288e59a8a2307722c52511ca3d14453c2626c84db0301288e51183cb16692a362928a8d1da1281e0228a069e0f04542178e158b7a104a69ac51b04961eac70a826a89cf139c69a8e3e9e0b05e40f784af0365362639481771b1206cc781c04513153c061af85ab0d5506062a2838082fb06040be4599807e166277fc5450add))) (q (ReplayFast.packedGroup 6 0x109451184d509ae045421687b70ea21bac3bbca5f026d1db656e80dd098600ec2128a23084e111421c876d13ae273c5178a1f0f6e1d443758137030a1dda3b6c42715ba03743bc87510dd61db23bcc7b70ef51db656e84c301ba1db43bc877b879627fa3bcc4270076045409b8185084a288c2228ac70eef1edc3a687990a32109451184d509ae274c768476d884a288c21c8ab68ed30ee44f9416f8ea603720a7c16f029d11de23b80548ecf10942228a228def095437b4763801a372a3a9c4d509b218fc23547178a4a37020eac5bd0b7e075453246f989b2135c5688957162507565098a568393075426a81c909b6042445789f48713013c02883888bcb003454b4425884a135c26d8d57078e0f245154493895a39ba1b1c3e706c510460078080810b00fc04240438086022209ac52b026900262df851d0cca15fc2f287a50e2e1c7c004436f822a10b420843678a5218dc3b3416d893e12544c7416797fa2f5c1498c0e815b1f643a98493107e02b435e8836815b203c14a833b040207fc1b387410df21d8c3ff8353015a0dbc6f0882f02ce07040b689531066122c36184ea8ec7203c00980d3052a0cec6f4883307fe3772249c753107e0a541a884928ea71f643a98401106d1d4e32d8753106d1d6e3d587070e1217f638886cd04de0bac2fe475999ce0c523a9c0130b3e0a5419d883f0b261e722fece950ad117ee29485fa80cb0194459459d8bfa06c22c5c0a90b160a1a111c59d04451cee07780268e6f02ec55d43f587ea225209ac2591ab50006000800702691cae08a84128e07141c2a3854500d2009a380c64d0d011bf604e8d6e8deb351c70b46ef8d421a4c320400b83e6002a372c351036d15262a48dc6802b005473f46bb802a386a35bc0151ba909ee00a827a8b3300542cc417d802a05f2358c0151ba51a5e00a8e3c8d0f005471d4609802a1822336c0151b3119ae00a8eee8cc300546f9427d802a09f2323c015165105d600a81748c8b00544ef4631802a2732313c0151ccd134600a84d08c3b00546984605802a35fa11bc015046d17f600a89328be7005470945df802a1f1a2dbc0150d0d166e00a8d5c8a9700546a941b9802a06e2289c0151a99144600a8cfe8a1f0054680450b802a17f2013c015004d141600a851289ff00e427ec5bf1d11139e0a3835682cb078c0b244e58a5230021f9c09f07e5138e54d8294881b05ec20641f783d607da09fc09f027d137e5608ab089bb005415b80131b55134e1b08ce8894b3b2c77a43f39bee357a1f8c2011b590c861ca8758863f092c69342ef8a9636ea176c1fb03fe0af67668be682e305c415e42d181ce1c520bcc3ff02f10a6e3618e24852b0a540fd81ff12710a563de880e83d3034c0f483ff0dca1392009c81900260a5434483f105360fcc3f442958026206414a820103fa07fc3448e730592166c34d87e9039a0ce43ee81fb03fe07ac16887d7067a306c5f382931b3d0b4657e81fb03fe0cec1574295802607a457b8295040207fc615831d18350a5640c8013052a08040fe81ff1ce60b2434d8d6310a90a6e2528872852b07a457b84a503f607fc19d82d110a20a541578810852b07ec0ff82950c0a0a5c14e8bda852b07ec0ff829505362f6a009c0131032129443788850b3a134c10081fd03fe1a2473982c90fca0fc4350869b019e07343b483391096214c10081fd03fe1af40f38c2b1836301c18f832105da0bbc5c044cf9bc20d4a1f8c0131032129426783f10fc9133e0098819094a10241fa886e87e30fc43f044cd99ce11a2259c6bd0e010b4610081ff06620ccc0e6869b05a1129607885ad05a112760fd84ff03fa141c2b9863f04b9004e27f88190d1207f40ff8e73059207142888bd90026395c5cf40138d2607ec0ff84eb173e27b400944939cae36d2240c3fd03b50dbe0c1836e88e70054073835d02b2185470e8a390e7602740834471991a2b7a206c2db0671101e2d68da687db0cd419883e98b1229321f2cd2309c639aa1f1c6270c621aaa1f0c9870812229a1eac3a107820ecc62d43a198b20edc630436f840207fc32b833886db1224241864d09910dae4c6834911c104c60ac8615165502be1c7838d16d50056057883502620054230882a82630dc441240af82621fbc26e80af10721aec1b5836f11922c1c0a68820826304c441243658a460dca111c5951b3d02be057883904462182057c8390806101c05787e6826300541b5806b14a218fc1c7813084473c8c24041e583d2139a0c8c427044505e624d899e827f0aa4722413186d60e6464440d58b3e1d4c2db40af86d60db41f684031bfe21c200ac0151071006e00d8c5d07862ea200dc3b90766319200ac13f002a143c27e801b0be602bc06a836d0262177c2c983d5199500560bc80af002a0dc442741798c9e05e4361801b0a1e13f42fc868082f30db41a6834f110502be00d882a802b006c0c88179002a164c43e4015832205e400d80af100e0d9478b8879092a079406a86ad0c8a0054774866b0f821ebc30e436582f2006c05780d503221ab428784fd002a17cc774887b093e201c1b2849f0c8a0db41d083e1174a06b41a08ca687c319ac6a187c28743127c1d983b90ef21ac21b2c36d074105e60bc819101aa0d9441a417981aa0054057819110023c5c28784fd003617cc1f184a50bbe) (q (ReplayFast.packedGroup 6 0x72241aca0f157e0a7c52a48338e021322418c39b16c120be6268b570492300a416cc1318820a5c619407780ee3af45c44317862e123a415c3190825209e4f1839b1579209662483c3189d0a3e5f3828f1835208603a8be1171a0a7c627481f9a8e006a40ec8df094225da40dc2db06a90a666098c4105322e2a407c5250bc11dc63ac846a810b04044074081807e02043b880848c23184418647e38a7e1f8a40cc6150629202e405825c9023029414440cd8a560332407c0ff03ae142a32ac3390ca61952406ca831aee0972405c54709d91bf602286fc90133c2c5264807949a0af2402c2c304b9200e0ef831a900324dc5ce4697816a1a5a195c5890655030e32b8b1e810b00fc06180848fff154c28247fd8ace032a0adc17b0392048419c4017802e056a195c32b05091fee01b83868473017c11c41b183da06c23fbc69906520c323fac3cd09d91fce24281268c2719d430947f193b6071468c850109d91fbe36084da8f8f0844109800d0f8d1fae06b8d608fd30f3411f469d88661a723f3c69d086e336a3f2c32b06a91f8e2b2844c8fc30b7c19c86558caa14123efc04715a51f7621d8556843f1b0410f442182461082309c67b03a90eee1dd8bc887732dfc1dc8b7c8c23184c30885048b8f1b0415b80130c52171c35d47db8b0e07523eccd81025518ce314863303a9056e00e815a8faf0ff445447d58c5a18f40ea438d937a32ac1c68c9c8f67280409b4647852a191c19b40af815e1eca3e9c09f07da0a0a3e3c4f7047d1f0636086808f7b0d1c1a288f68f17068c0cc81c8846f03941af80bb02ee1ca4265823700be143c3c543e187c226223ddc39517091cb602e85510e59198634d8295007e040403e86470cc20cd23d9cca107362d92304c35f0586151c2b786090635020e204808288af115c1c147b185ee3b0a120c3cd0481031e2b380c68f4f0474013479d97de2e5c63d479b984231923c5c12102b51dee5f18c568d4b2fa460e829318e513ce22e84590d221a64352858e8413149401c82088827397462043b189e615ec209846f076113f67348ed687d7249c49783eb1251135626a82e486c30d843bd4035806a13f23c3c58707611e0e3e6877312ad1dee4d789788eef05fc0bd802689b31364727476d99c63a8c75d474587860ecc62e4743880637b238bca9506651ab63a18b0a80c709fc0bf8e090599017e031805f039118ee0e68d5519e616941ef43e5886e00e4292820919ee2a3438386ad0ec20f943a945d78252175c11042d7886e00e41b2874d0f321d1c38f81130b7e1d1438b863b05ad1da61cd824b05d11d9e1538a148ea716f41b747458a4e36c237cc43705d11aae2918dbe8d4710dc3a28d6b06c908a602082288d3b1a74214843117a11a765e78bd28d2b02940e446438c562c0c49f462b8b2a2c72242c3ad0756161c2424169820203fc0b481c880cb1a842a682d1070900de01b8064810b00dc0424549806e15222cec0370b390f8e01b83e28c3b00dc7754015806e0052305c03712f5174601b862a8b9f00dc6c645c7806e3c022dbc0371119167e01b8eae8b3700dc527458f806e34522b3c0371b45159601b85ce8a7f00dc2e344ed806e2de226dc0370c15051601b814489b300dc53644d7806e2a1a26ac0370ba1132e01b8e4c898700dc30e4123806e048a212c03712d5102601b8d20879b00dc4d443bf806e16da18dc0370b350bc601b8d12845300dc68541d7806e34220eac0370d55072601b81d682d300dc0ca8d0a81bb00dc0328384806f00dc1e183c514560ecc51e8b1a806f00dc3a98aea806f00dc51380dc806f28140b48617084a288c26a84d9006e1194223843914862be476285bd15dd00de30b84251446135426c84650c7e109c22380dd14220bc428c803b06e61d243668565006e01ac26a84d912e625dc55a88c082df102448e410f8a0613ec2b9403d8a7e1e1201bc03d021e05bc50489dd0452281430b863f0c72037401b8a710736075421b87d082df08a40e48a05005e185c31f80dd05e2092c1cd8e20807b043c2128a2309aa135c18d89dd0a4e00f426589d9077e28cc2228439140627e408a816f0e1a1c2c3748799079a04da0b7c31b021e27741148535147e05ba1dfc425144610dc2168a03077e27e218dc4c30452043c3a980dd05e2298401e839b04960ba471084270635132e2128a671445130e26a84db14d222ba1e6ca2d1da108a64f484251446135426c8465088a08a21c4c5230b1d043e0b4810f146627a4114caf9084a288c34a84d509b21a8c21c844708d62bbc51d86170c8216f47848ec5071e2b920b4c4d509b21d9c232410f8d3a090c12c84c3049a0f3406e8519007607d417884251446132c4f28389073613b4563843706ca1b5c3a387510e9a1d2438887610dd61b6c3cc86cd045209bc03d85690ace167c069860302be057430b8619021e365c3648137087205a455b8b811da2190c70a46e7854e293427c8d728d3b2b7426180dd084a288c34e869509aa135c26d803b0eda011c6d48e7d0d021ddc21384391aae13140c286f9026e1b9c3a687b70ed227fa37cc113022a1be41dc8b2c8ef30a9c6ba4777884a286c511476d8eda27fc1e589d68edb28dc56e80dd09861db43bc84d909ae1ddc086841f156d1dde3db87510dd600ec2128a2309aa135c3bb47798076) (ReplayFast.packedGroup 6 0x276e6468ed690db27dc30e82c710d92766276826089bb137416449d7858618c24e9cc0718c609245ad49d183e23b8243bc9910b0221da4e6c4331d2126de130830f1d8525f617b89f6903b01146b086ed02360cc2240c97912ee2074240433f92c60cfc46f47ab97c231345ab8c450f560144763475985fe0c52251c97d12ee128c46f45df95fa261a079c05f05fa03ca030c9910aa2177c03082c886d7093467d433386d6296c19983ba88cf1d6423349ab845a09824d3c4bd0dc918464e48d7902320c321d1c3a30c220c524bac1cd038a06ba4b5cbe718c6092c5ad473b8baa050c288811d061903ae075873a92930ff447345d5801e3a9a2e9ce1119f2175471c432f83920cbc23f45658a220c3216ac4550ac9006600c82d486671ce474283330662174c5b6494382da266248dc64f0c3922ae1fe8e2c8eaf3a1439c87cc80ab1d5c02a4125824a0b9223ec47d1155161e2c38d46818f0674063485b88923a823dec9d11511144e28986808d2b028c34a45fb884a17ea334c7bd10b5199e3348c9b0cce325a077c15701dd1f8e22e87e31bd523de5ad8be70ed2318a054c0a9128503be0778e5a90833ac44208954879323dc1e483cb192d23de5cd83c7173123ce3278352918306dc4ea868490c738e439c8e06907f13ec68147d78d32154a31dc13b032a00dc01345eb8bd617c428245658aca1072317c0c3098915361db8c5c86171544185438189ae1412185c41b070229f42a6830a8bf70a8428244d380be37e218dc62f0c4a0c6c29f85fa8913039468c447f82420b9a23ec4010fad0f6632283d8871738fc1b486b913890d262238e6e814f029c1c343419cee25f206ac975129e25e406a896e82d305a4426432786820d2419f89aa83970be419381c882d300744e681c8814f35a42a44089839623da043c087154a1774043c3c5010e0164044803f02d2029a123c3f71329060e6b385af0fa9029e1e280890202021c20481830c760f1404481010d8a13ac043805d01fe029c23e801a814f0f6c77a85a5014d060e1e284890112040404384090c76060c7298885116e18b400d896b075e029c23f8b211629060e04483c5051a021c02e803f14a6060c31f8635071623020c1cce30306091c48d883e8307338c05f828d0c72252405583c1149626dc47984d30d7a12944318183134d18ee18c8884891302241e28101010e102402e803f1ca63264065863b07a905f60be848893a319cc26b47e182f61f824e7ca35158a1a8c55148818342065c0e447e786ba0484714469d89ee36f2090c12111010eee34e87e687730ee41e583ba939b0c340bf8a169383160c1d449bd9c5a24524d7ce2d12ed228e2148bb8908f38142e68125824a048442382e28ac705842b1890f0abe25e22b1c563114526a62c183ae92f725ec1e383c9172925ee63983cb17212346148832510411f6e65188d08c831b0432045838b061f6a4b3c967178125ce525898692d7160c2c387d492cf11e46ce495388f2107a4a5c6391ad924de49b8eb70b520b424a4cbe718ce03f45db48db87b60f6471b81c503a2236a4a2c5890b0a18ca4a1c92111dd250677d8580927f369c23d81d4926712d40db491f94d60a422b9c50109f215ca48ec05d0bc523f65db843518cd23be2c08efb1dad224e628843717690fd65d9842d18750d06477834111f9071e0e381ae82df224c48f889307ea05ba48cc605059d242e6158c670d462eda47cc6a317b923de0e181ae91bb00bc4e8422387ce088a06ac3e701a91ac614a86b091b3213c4f54843872a210a3f8c2c10fe11a8e01d86a28d6f39cc35b427b89f209ea2b0c6bd0ac1134634484d08bbf1a242ef45598092156224dc5d509351f7e15387de80c703a403144938d86124a344c68901590f3610d83cc91af0d3c6c4449d893a3c32464c4271db515862b08dd884fb080413e48c197662f7c07e8c42894f395425388f881e703cc0e4488d975a2efc14f8b7a87670ecc1e18b6e8767323c1d98c949107223444148bd995e10dc5e1486b8b9a21aa0a9c15308d10f4662283d118910dce364874706e515662ac8a46878b0f145ca83c3171d0f161e288b387963192442c885187122361e0888c912b17cc336c46b1b0204e2183c3070cd9223664a83c7192122161e18c4088b30a9451044178a861514236846b0a1e116420b87029107325c1e18c90910304940e4487f957e0f2c507438b871630e236ec01d02fe1b7243ec397187d21ee5058966894f129c25589c090f305ec2f9487585c2183c171487190e22da2052c0a5051521ce46f834912f921c66588bf11a6a327a437cd8f15ce383a430c861126921b65b982e090d7172c095449b86520b8a23ac0b50176009a0b1c4750936058a434c3290b3511d623a816287170e2c61a48658a7e3a82430c34911a92176716894890b725041a488d6899f133c1ac43cd80960f3242bce2d125d21562808d408ff715243fd4163929622f44a1816311b1126e24d894487a30f44623485382fa120a428c34711d5213e19e834511b921361ae8511004e0724092830c9097005c0e44849986e0edc61e484786b60722422c2950d761a02421c51b108504c6098846a908700bc1258b8488fb028423e83aa850b162414248418b12075241fce2d123120e66198bdf053a310241bcd8f159e037222bc03708ae))))) (q (q (q (ReplayFast.packedGroup 6 0x19e01b80c300ce029418481dd85d6090c6138b57176a314410e8be0814b0abc4d588ef0035019e061806711d235ec1848b67094607c451c81dc80cf00dc061828d1c1a02dc157826111d235ec18a863d014a127c03384c509923bec22e8a5b13ba1c9405740678c2e125c232849508aa04ac0334495892a21c224bc617084e117424b8725092b294443940a583e2118413984c109d6117c26385011df60292061c03701860d641ab88e9055209840fe82350a5e1952061c359006e0a3447482a9016e098418a861706ae18f431680c3067226a434d82bf05a23b0c24a81f108c239b224ac62f092a0d8447e44c183e209cc4d6438381ea294432188f5078224da1b6cc6317ce2d6c18f8c52824b0bdc09243338d5a058216fc2a905bd0afe34d813f1bb509d60fe831504662252120c3531c9e0d643278240806f09d421389f7020a011c126824301ea23a401b8ebb0cd2276431084bd1da500de13a89f7020a09340fd8243017e083c153833311d2109c07a803714b619a201bc739057e0cc419b86990d1e1a6c2fd82d10aa60db426281f1006e116c1c1436d889a11543c14333817e0a9c4748e65084e093412180f51d760cfc334427593ee0414126824311d209d43428621098223a4310868501ea0a9c19989f884eb35ec4fb8105008e0934121827506da340c27c88330983090c18484c086db03d405f82a7098e1ce452d8bb50cd210dc628427593ee0414023824d048606ec228836d1a0613e413a88e91b1635ec3ab88338f161e1e44d801a8eaf2364260c9ff117a22c44648bb486db09344fb8d7b11d2041412180bf016e0a9c732836d03e21b0c2568a390d021e1c00d436d891635ec47484c110661a443608315061a1d5c1b6896710f62ce4473496781ea259c33449ff81ea19a24fccbc10cd127de4fb81051aee13e415580471af623a44fc81a1016a28e41d683d493f3032c05083d493ef04144fac2ab008e06b44eccdd10035145628e851518f1116622c83588b07160c44d4833906613024e7caf30ad1164e4c48593131926ee2ba8ea0935b23a44ec48e5849a35d206ac64301a922ee68c88bb0b9d12863218c4e83bb128449388df12de07744bc4363936623941b1499f933e26c24ccc2950a5e144a4cac7a11d410a865de82a11695263e2d7858e925b3c3c68e480b9016099246ac2951272189c3e982db1d3121de26a893910ed118e0b0892f125a118c46a42e385c20b8c41fc011107d0d8e1b189ac80cf07f40338026926f2ddc5fc8cbd063e337247accbb16ea2fdc18f8cd691e70d844d748ed8cfe23cc34248eb8c6a15da472c93b0b2a26ca43bc33111b202bc49340ed81da21da430c827139d19a65ab8c03009e2d5c54f8c4c894323b46c88668893f127c25048519d6e24dc283859890130984559880883031c940c08260861321444304305860a0c242a78d1088971a4434c8e3308961a023ffcad515911b3e29186ce880724c44978403124d139e73484e6894323ac250899887b7267c4ca422387b6088a255c8f5095626ea2dcc55d0b7113fe34d87fe892f32d45f88bc509fe31f2111c8e5092e263a0b4c35d02d107760ee822293e731ec61886a3177d00265ff8c0f182200245fe475d83b624521f5c3eb0eb927b6023821693d3092463c40f7837a03da4ebc73d05211f5e34087d70a25270e6548cd519a631fc0048c22932708b45594929933e261a428c34510a1222e0f181e7111513564f684d48ebb24a4491892d0eba2492063c0c9008a031a425c2e910962fba4a1c2e917d1120e24a8431890a120a214c431085231ba481ca4b125d240652588a891ff36744b946878d0e31d247cc249181123765a38249170d212e17488f9175918be317835682db05b44a1448d9e2a2bf20a1c04502850efe1df8e8682db05b42468992892b23744808903092a23fa052c28b014a028c425449f893e12ac47243bf82760efa48ccc69085631d23adc51b0eb5114e16d84528667022c19948fd996e2dc45fa8d3519a1136626c85e491c7392c4f448dd8942238a42dc63510b5218e682886291731a2448c48698d1e21a23f0c0230fc11fc629288dc80130a5c0044585839a1fc213dc68904f50b162c282c48f4f08043d3475b84921d6a20bc507082d20de2a288368c1307f43044237816a08da00ac35d0029198607f866090d31a6c43448458d822112343cbbb0d4630b20dac6870369227e09e813b004d1ac60f786b0858b0b1468c489d913a0ff41ff889e913b227420089468d5b22e4356892e877f086c02583be828b01240a248e38956270a1edc48d0942238a1c3c71507b616a41c347ad8f5a317a300cf2106ad156e18782610586360a150c249175d05fe47e8c60800b0a8400281c1039a05fc17d80691099114e6768026829b18040a6855b08a50876016821c822f33546668c7f19a22dc408b8bf4813332fc5fa8c2319aa02645e542df85be0d5a3d5c22f13ad18c6117863087a30f443d544cd899a0c524c0c01113010ca617d832903a90f7e07583de93db0d6c17049eb84f213722dbc5b7035d27a605689e70b3127961308318914b1b0c737481d903a296a078c0ef08d50186761899100c103b645280ed01e20e0a030c0610aa213dc598443f887e3ad24efc45b1bd518ee0ce863a9387125c4e148db9dae236a4eec33f0901) (ReplayFast.packedGroup 6 0x41208bc105004218b431e803700ca06540d480bf008a07b46a5811b052a0c3c6bd810909b228e431383f10b06047c3e983ed10a6045c0c18d028237019401b81a7020903c60b689c280cb008401b810501e201946d780f1166a0114065808b1ac2117408d811f08c21d8c09482a7103a343c5b384ab189504a61468617055e09842ad87251dea120c24a40f1966a0114065808b08c20c3c12182ab055209840308a5101e20d344ee40f194a22cd402280cb05560aa46b0811f0dda022c21383570c5e39a407840dd80f21e4413540218042041205bc2870506162457040659b5e1a12011c4b70d09008605b8d7b11d200dc09a8023052a011403287eb09b207b405a81a915b21e9c23a8a390d0a1f4c1f6811f090a24e4565802080cb00dc05f8d61004602dc02286ed04aa04d415780a90ec6022c6bd8315061a1a4403283490cd902de0118037016e1fac0d48685016a07b437e8295008a35ec56c810909b228e431387a7113e047c45d8485022e340c27b80dd14a2190c7738cdf076e332a08bc261127215445288926816f00dc05f8023016e093408b80450dda1dc208bc08b06920c543488610816f011405f86ed04c20abc05b826111d20c544d583f311de0b442a88274816f022c02286ed11d207c4701834914f21544347833514b6343c0578978804700dc0d387eb1ac2046408d87631d2e0c54011825503ba0c3450e8da08047069c3f583150556098411a81a71ac2047c74b802302361fac15582a9016d03c61118942816f022c05b84271b5e11ac273844f0a5e19544ee822300ce045a05bc1f1069229e43478a20806f00dc31f81050252122c01b80b704aa09640aa80f1062a23a46bd84d9026220240b1c939120504c66c7813081e3055409480371e1602dc12a8259017e02f4157831511d2060455989f102c603c413e4181806e3c2c40f41639b223bec2624155806e3c2c701881e825302dc01b8f0b02aa1a1412a825911d2188406b8129062a0c240b188091a8e00820b1c68511d21884184893902c611342358455030104a66bd88e91e161e840f88e031cde21bc6a386910d1e121c09489df161d055601b8259016e0abc05e80bf1e1609546bd8155062a08cc236846b089a339c22a8dfb04f908ce3428a5b13b600820aac8e9017a0a540f882731cde04244f8868f01c60cd422983148253277c23440b7820a00dc05b825504b204a431f849d08da11ac3d08f0b062a05646738b1709b20554119834f0f9a0dda119c46b19ce11b419d8353064a060422a8232830302ac20a84a506c20af4231415586aa0d6416d8474825307c470188370c7e127478583151a8e05540c0846919ce04e40948e8508ea16841ac418183e2116c53c8355164e0d643b9844d017602d423a89570a22048c3fb80e51a321c5a077c6af1cbd02de01b863f1e16127412a82a915be02dc05e83150a220604236846b19ce03bc1a687cd0467113425881cb9a82006a077c7a1062a339c58b80bf06ae1b1c0ee87f7065203bc4c74181893a18fc18a825505522b7c05f81f11c0606041ab86c3114a29e433a84690b1e18542d786128303380c0f880b7017a1444154825504b21fdc20685f30c4e05540e58ce70301077615480bf062a0d5c3fb8339081a08042f940d58d8206ec48d87c0818723341fe88ca80cf0fe41234037820a019c0618de9017602fc0f68037048609844748d7b15b204240fe8a390c4e043406a8621091612d40ee80990efa24e41f541dd91d2098418a8cef06c207743e9828f120503566f48185035a0d84633817f176e203c5f340c380ce02fc0f6803704c22b6408480c301aa26b476185850a0224e444d8a511da60f4206ac0c300ce07b40848ad91af623a401b8261017e02ec17b88d503ba22ec1988aca8187019c56c8037017e06b406189b70705030e01b8067017e14bc0d680bb04c207f40f681090c4e23a46bd8a3900be2b6405a831506aa33bc11a87e106561f141c28a5101a902661f487c080cf23a401b826100ce08cc360830f0186026472780d7048207c4139810905de3b0c2c288768483098436082411d86360c77a8a5111e509061308231133108ce061809900ce00dc13088e919de0c546c888d903b9030e0618233006e019c04c83530c9e1f5431682610bae1b0418782410b5a169c37a89c1003508ce061806701320d4c32788e91bc2027c01b82611b261f5210ec09f1075030e01b826111d2026418a82f7045a133c052c58b0035026604c803704c2019c05286c1055e1f044cc864b0462193c4f840a584c207f46bd88e9062a33bc11982350be61f643618998813300dc130806705520d3404c82f312fa09cc6ed85ad14ee030a04cc067069a0aa401b826101320c3c31680a500c229444ee40c381ea16b41b0836c814b23a40f888a504e60bbc3094099806e09840fe8d7b11d2019c05b831504660bfc2f987d909261b0c4d4801a80cf029404c8067006e393c06b80c3061e18f417282e109aa194c474855b066d030e03380371bc9029601b806701320984677863d043a1ec417b80c3014908761578261045e0bdc2ad82770c39030e47481f108c209cc275886d098e195c3fa409986b2019c01b826105ee126c677863d0faa0f3426082610bae02dc154828d01321ec4052ca510945026624f82b71322101c1b086010131)) (q (ReplayFast.packedGroup 6 0xb41b283d31d8a197c32e8747009a1d220b5c03b086e0d9206cc047054e271a049c43912a60074779404d8d460e240ec871f05b205ac3c485bf022607e421b803b01b20c8c2bf8785009a0e8c2998b0c809b013404986c881b3180c0a5811303f200ec39887330e5e1c9c3d781bf0f2e2a4457680d90a6616c42be82bb0b450d0e0b5866f0df60d0c3e1808f009a06fa136c43704d90e8e37f87b515d909b629181130b7e09b21b2c6cf06c90e2e63c85bf185d03761ca805101b9082e29087650ec21c3c3d2820b0b2e3b42042c44d010907f60f681fc86f7105c68841d3852a0fb2051c1d3014505ce0ff817282b70d6c0ad4369889a130a0d4c6c303510d061878086865f1a7c43440f386ba03ca18dcd3307150c1e294831a85a319e43de423783da1a5a0fec1fd046d06d614a81b480ab01541bd425b8d761a2a0ebc5ef0d1506a63268e82833b05d456641958d2a0a1a0a2caa904c5050e0108310826b027c5d1411981ca22e207cc47d1c5903ae07284d0818f38b445440438086098a057cbcd07862f5202cc243010d015e73d8a7500ae01643c5409b88922bc40458de90bed020e1e3854c800b1f7c041800513aa02bc0d481a70d0a06740ca844d01360724243828f1d560be4206409b800a11340e880c6810700144ea8e2709f602bc0d481a7010635d454180eb089a06540ce805f034e0114755840d1c721e9c180809b065d03ae1838685148e03aa041c0af033a06542268045010502be0648005854e0aac2268045015602bc00281190116262c0a18e8b033a05140eb80cf04b617dc168898911161af41b487410dc6229c20080f882330d04002c069015e095c1268135048600145b08c77181e20c421385390a321edc059c7470bfa1d22002c0b300d202bc1268135054e0aac0028119092206a41e38c70823302bc09a82a7016601a412b82ab023100160598069015e095c09a82a7055602b40028119815a0c54743844d008a02e431d840d1a4a0462002c257049a04d410782a705561134022830f092206a405c863b000a119c1e38b5c800b14442138c0b077a00142b2800908960e8a1dec50908320ebc1de8c0489231844225881c800b0be417d8a47000a13fc71c40b380d202bc12b824d026a0a9c1558c0316ae02cc4e4849105d6174a248cc4d084e0b1a059c069015e095c1558b57026a093461380b3062a0aac6268c0308cf109c17582c784de0b1c38940b3826a0aac6268069049a300c29c8c4f054e305430b846718a216fc74384270352312c0598a0d0f49119e7548466890f313c233c3c718950efe0d48684868306a42334145828a0cc2163c74f0f6d0466528834080d3372415382ab13da13ec0348cf91d0e06a4206868506220c1c075c6a912d901a603480af9d0e06a44414069815e0efc05783190c1a021c15580ad089a011430881a9033a02e471a889f0c7614442b280690ab203ac43183d4815f0c6430689ed09f613e427b8dc9054e0aac056844d008a262c04581431d16223c11d873b035206540ce8eab0232075c3e4868513220b1c21886590fa901861318061015d121618a8319049a1cea241c6910d321a840e7446793ce2d0a226cef115720f1c55f4429817e3432212c1a7099d0c1e3338c871906198c642429f97d22e4414f8c72858709e416186a1100a083418340bd8aca0c3405e8afa828b0d6c0e081cd02ee051220bc0e5046510564aa8811035d0a3e1478935067a25b2147c65b068e2b2a051c0a3051d10360bb85d30661101e010831887e7008413243f1852a1ddc21243ed8eee362a1f5c891122a245c248890887d316f4298406d800e01b409943d3886e1aaa1e8c52913f909ae1358a3109763a4c1e984f4876f183432043b38a5609646dc438384ae021a1c0c253010d0d2612b802086731f3409c8874865314a431a844506523be212dcde903521a1431c84bf08922924233412984b604a469541cf83aa0f8c6a881b88253073c44183b3097a12d43388d411aae35442d2812907c5096e69680bf1bd211f464a41cf821e0d440e38641036505ce3028de6821f0d440878173039e0a54360856b0ada144a102c1551bad073e1a881730367345c6f4846c82e718d43d081730366216c372417382e606ce25e899482e737a405c80c10a5215bc3d0810f06a2220c12d81cf10b6370c0b981b2839f071420b410f91d6043a0e3c6911e3d043e0878d3f0ae6072a087c351021e14ac15a410f821e0d446928576821f14f469e8d3b0022071c102810e838f0d4419c81cf038d0ce64dd862506a206dc3388677052a075426b8edf0d75043e1a883390d823c7c1a88089126637a40878b1086730d4404489331bd215c42ba8543084635f2194c6770ce214fc1c04173839a05cc38142f780e22d52179c64f16790b7e5e0884a829b1ad40a641719256229c4a88985131205c44b242d188522462162c25f010d0a3e72282c503a90a0e12180871a9d09d631c8578844315744c4401989f613dc00c8220848f34bc7348e4284831a14722868a846b16fc08987b28467021c08441dd8806215a0c1c2df06b1060624283d482db0a54289406780ce25e20aac08704b62212098c8070f3504a657483c315e9046e1a4808a822f387c39e406583aa0bec30e4037985e2d4c1258bdc8043008431f803700ca046c08b86850352) (q (ReplayFast.packedGroup 6 0x12c06a4065809601921d6c04b10050e96025880a873b012c2db42d580960b521c9c04b0fc50e46025886485a3012c168438f80961e2a053c04b014d0c1e02583068717012c23f4383809626a2090c04b024108de025823686f7012c4a2435f809610821aec04b11010d6e025893e8697012c4e0431d80961fea18bc04b08ad0c4e0258612860b012c3fe42f180961fa2161c04b0c6508e6025823880bf012c02f4229809608a215cc04b0a910ab6025859c8547012c1f142a18096182a14ec04b0b9d0a5e025859e8527012c2cd42798096159a091c04b024509a6025840884bf012c3e442498096152a112c04b05e1075602581d48393012c0e440fb83c203ea10bcbeb053a31da102c8c7107a23120fcc0e5040905ee007817a832b16b4554880502aa097a075c5ed0bd203aa058c0e50d1202c20c0c0e50d12266c11687e704f2114428582c282f700744f541678c621ada088c45d12590296327884080d309841318639014900261218087001231dc1e189d2801306041248c0f02f62d3c1218111054237240c08aad049206546d4877900d2002441741118302090c5a781950f6e1d2c3ca839b0492085c0b381f9170e36a43bc8d75181e20bc5fe828d0cca15fc2f3855f022107e60c0824903f1085e0c08243169e092429689ed11ba07e61e58c0e837f172c3ee4195884e060476e8b4f03f20a8421b842d02ce06540df41f9969e060412180491b92059c215843d037f23e463541958b96155a0c0cb6107862d6a0bdc3cb11b9059e5b189e91821047e1268019042d04765e383c3178503de2da890681e3249c1a288de81bf012c0ca40b184ee0b34164822f0d3602c443c8336819b01cc37886e301ee391a05ec1e11b9a391a058c29504ee018c19b82ad02f60834013822f09b902be31b8de2805300a4023800303f6189c0e881cd10d6039c07086390a5a17e4222843b030100a6025804701fe008410b84f90f0d000e01480af000607ec0238627023a03940e686e7066202c43548924816307ec0238627023a073407286e7066202bc05880e701c202fc04580bd004a296c61940bd884e0474373811f06c2111c342843101e102c621489d4815f012c057804b03f6011c313811d01fe03840e28021155a085c27b837b0622101c30680bc815f14b41c7402981ca1b9c0fd80470c4e04740e682ab0849000e07380b10aa2039407380ff051a00a40fd80470c4e02c40b381bf019a239410d80e103a2071406f8305140e090c07a80e501ce03fc146802903f6011c31380b102ce06fc472821b019a037c1758a290676000c0c480af16be14dc5ac418998c614dc62940af81ea02bc63c8bbd18aa30bc01687890726014439040af8a6e30d2001c0cd11ca06242bd80af03f213bc6148c2f1856000c5a940af844a02bc5b08b5b16b22d8c5a98515133a0e42057c0af1871089663b8c7907162ef461785150e461e22057c0af0a2a145c63d40af986a000e62085b5044a1eec3c6802d0e3e02bc0018bb0831329340c440df8676080c05582db1d76253c4b7896301be09a438e8719054506fe02581c5039a27ec276418983122d845af8b5b16b22d8c5a98b510a2a15fc1c881f91339062661c84df037e062411ec3c3177d06fe1e18c7a8313309421b81bf1881059e0b38824819b09440664167851a00a405888e501ca1b9c6208297182502c61468029008e086407f8d751ae614ac052c04b0692098a04ac5210a3631da03cc2430b222d3a014c28d00520394052402981fe039c07281c501ea0af47678029012a305c1ce80b106f608f4280877b00a2059c017824b108601e42da86d50d960d2c6a38c5c82cf00a405881c506f6140415e80e701c22fb41da83ad17c902c607f8ecf057a025460b839d00522d3c0b380b101bb0f0c5f640b1809e14e407a802f0a3601e436a86db0e221e4c137856905d6185c18b4095809600a407f8ecf057a039c07280e1038a073407a84d302ce013c437877b07260254058802f048a01e436a86cb14c630641498c5c81632fb41da8be4812b012c2c383ad1b4e1744776402981fe3b3c15e8939051a039c07080f50486281c014839900360f0c1e083ab17da2efc352852708f231b421686d7091e013c12a8c0e805324e401481ad0d4a0f0415e4029809624e407f8ecf057a305c1ce8243051a03940e881c5039a03d43fe809500521dec190851f00a2113c36b818901b9025613282610f62133a025caa500960e0c43f80ab0779012e04a804b080214e42aa882713c60ae4189831d14aa1d6c41a80b107790c4e4f182b90802012c1248555012a086c1ae83ed0c2e0c4c130831d90fe10042aa80ab089a032450a83a5030a218215cc401009609241ae80f51d2a0fb204ac40100960d7415c80f510fe02ac226809507060c542ee89e30c2e090c1f642b990fe272c02584010a7214641ad835f0156113420683a5012a28d45458aa307060aac08989e3157e2a9c02782490afe0c742e087a9129a22844b485c30572079c2d9868d1c7d100636f887f01561134200440d815611342c64401812a2a9412c8a6e87db013c01885190a720e6c4e743bd889a02521d1c45513c101a603480bf139109d62228274871f01240fd86390892120c242437384b22b72191c051071e0dca049c45501250aee4a08d86837f0e64026c51d0b7e) (ReplayFast.packedGroup 6 0x2943e040998d0a122c0b0847d137a0f6c494855f1b3a224c10b8575084501e6342848b028602ec6f48149015635d42f2815312722b4c04f8a4d013200fc776807907d5054e44c892f12461afc0f441499bd2050c342848b029201dc4814149932e2084481414382520d4418c87c10c961a1469f81cb06a2050c159414797ce2edc3d68c66828b27344518e90820f2f0441440bb83da02ec08380e101ce051425a8e9a828b02ec4bd40f5834e0efa05dc0bb028e03d400d80b511360eac2c38da71e1612d4112868a81eb02ec071814701ea0e142808786826303fc130802904c503d605d80ff028a37a405f8a5118c6314c5ad80f50012092c61c88e517cd03d6018851900a203d436b8191064102ee0a280bf028e04c405a80bb03da37a4119810900fa02140ba8249029202d40a381ed046604240a280bf0262142c0918a85075606b41ea41498c4212f423241319bd214340fd82950d12351c0d68b3f0262205440b8e611025051e05f814503da37a40738233021201ac0bb814706ba14340fd8689029204c43f68b83102d05160f68de9028a054c07382330212217c0a3c177032e06b403e80e7016a02ec0f6850b0492048c1c3814702b505de03e80e7016a02ec0f68295010a05d41248621070e12d40adcd41094a140475b41539bd20d820a2c10701ce0d8207dc43b13c103be294854513f903ae21d83a281b3048c28540b195fa042a057c69b08f61c52034c1e70f45018e3478a9880c306f407d404b80ba0f7a009c0131222012c03089bf13660fdc7164061809601840f581e3119d01860258061115626c2030ce3f0e821dfc0258743130d012e009804b117e25744ac81e3010e38fc701873f12b61e7c2b0404b83e2105a009c9510096004c030897100c601a411883d11b9d01a622884e504c5018e072863900c6114416486a11bc6098429687670af20c5457d830c80c708c4117825515e2380c1c28a5080c3055403088b707022acc22880630eda0cec49d8345067a01d447889a5016a1982031c38108a22acc1b181550ed901860aa897110fa30e2009c01312a2012c0308987131220f44b8406180c60184072819304e605540348381015e0f743968b9d06c502be5d18359186501a613980e50326114465c8b010cc22e8c1ac406380c607b4072806919723592034c06900c607b4072822f1aca08dc1aa8de908c901a603181ed01ca010403484510592169c20a406980c601841188ad91a0e0554557838d12e1018e0f680e502ee01a4118822f0162018c0208737004e04840578ceb0f720fc42828ad902aa093c29740b180d208bc0f680e5069e02c455580b5035a0afc23a815b02460a0437983af00422122058c1ed016202d46b240b183da0394034824f02aa08b4118821b00c2142c0908123015e376c72282810a5e14142ec8607054102be6c98d4480d307b407284cb0292018403480af00d6262459288c2815f2aac010880c80d30394164827f08a21a6c0bb81ed066a04842858aab0042201405d8a831a05018619d806100d202c2030cee300c20cec03180af016324ac1a3898c815f07b407281fd0e522aac090850a80c323841a2892a80972544009804b00c101a60dd845080970cec05880e500d20c9c0258ab308a20b2413d817b0d3616ac0dd8845015e065410784d101b22abc0a9850a81b326540a240af862a0604578404b845a02bc1c083150c72012a057c33b016201a419380d9015e274415a825108da1194075821e815f036419d80b100d20c9c139846d0a7603ac057864081b30cec058806911ce0c9c0aa80ef067e23ec2ae83f9192501a607281ed0bea02fc0ce839c80c325440728d8512a201a411782ab0026018403f8381049e03bc0728e19004e05f41ab8e0b04ee03640808d4482fb0554045811d1a1e1f6a077c15501ca03ac32086071b6e134206cc277056101864a880690556004c0308105015f03942b684d10a1208bc2f980af0c122644307827308c902be05581830162262407788c280c30aac4a88061077a03ac2fb826480c3022c4a88069045a0aac107824d02fa03ac05780d91aee01840c78c8482fb1bbc6ed82a71a7102be072820f09a217342e4820d15f62b3443584590f560aca034c2ab12a2004c0fc817d01ca0b24228806904b6065418780af0095096e153810482fb0394164827708a216ac34d827b156605f412d835705e20d842538ca885e32cdc228417d82f6142c03f807d01ca0b2422885ab0d3609ec55982f103e23414091817d098e2e8442242f195660d842ef41f992a2039416480bf0bea07b4009819d073a0a940bd850b021a010455981f9030a090c682851f15ae17841dc42ab8026254423680e503020c54178820f09a21424155824f059211c41528c808557380c4e882ab1a8e3202178c181062a065410d82a0832b03942288195059106060f880e5030208b4228817b0d4216ac17882f5135626d401042f580fa01fc42642f1841e08341a485790ac90a86461816105ea2582077c8e1131a25942c980ee8207017c178404185420104022810287db229c4c488c3096625821dac4f1005e1daa11ac3b51c8900de11a803687c725ec0a1c9ef173d012e0258142877b012c1f940578096015a1dac04b0d29073e02581ce8693012c1a4432980960ca2040c04b01010086025802081ab)))) (q (q (ReplayFast.packedGroup 6 0x16a42d285eb1bd22bc46964037809601e427d80370102069c02d4081806e06840cb80bb015a00340158a150b5216942f5866b0b5a02041ae86a702460d7c59f815902ae166418a83a48103003405d80ad0b5216942f5802b07ae2cfc00f8e7880b72a1405d80ad001a00ac2d68d5f0efa16a42d285eb006e0cec0d6805a80f302ec056800d005616b46af877d0b5216942f586450b962a1401b833b035a069c02dc14502e100de006802b142a16b46af8de91b2a24e401b404b8056003403c8a15017601e4025805a80f301e44bd404b8102012c4bd4081809601e625a86a10d2601ce1a58b9e80971a4c350804b00d312d41a5801a80971a6c00680bb1b2a28a40cb81a10096169c2e380691725012e6ca81a1032e003451480bb00e6098402582ee80e702ec6ca8197034201a61348e7a8097098474f827901e500d611283908057043c1a8800d017604a400d802b056a0abc06089ef0b0236543268ae3058634140568319062a264c76b88ef08a60b6c677804b04c100ae00d8129001a00d401580b900d201c60388c65078231ca038c3c3073d01a625a84bd0cee35041c186291aa100d6006801b06a202ec024800508860acc5428580805704a41a8800d017602b415a8089134e14b431c83190af2354418a8b4503720c32006c0bb1bd2003423e8c38801b00ac038834f06a2341c05d8de9115e0032007c1c516760b3a006c071069e0d4419d8069006a003c00682430176196c0c2879b028e1f340398099113100ae05d807106a20d3c0348035005637a403c879b066501e644e891f115d01c6034800f1bd200d415a8821006e06da034c069069e01c43e681ad006a003c05d8de90cb606141bb87cd07760f840a3407397ce30ac5db817f0a4e29ca038c035001e01a40d6800d048602ec6f4818505be0fec7184069805602ec056868500e2027c034838f062a0be428882fd0e5203045474069819e1a1424580ab005602ec6f4816108fa1ae4034890080e31a1424580351bd20abc0b1405f8a7202ca01ac00d04b2095c00780bb1bd211f46338bb71d76319421b83c718c212f44cf402b8c7e003418786c1001e02ec0568de900560d446db8d3f0d0a345c0dd87c101aa122c324864b006a09343eb82d511fd00d61a8816d0376345c3428d3f006a003405d80ad056a0abc060819913e213440b3823103a204ac16a87d6805700ac582862d001a02ec056807100e6017c11883ac80e702ec6f4848b120611f4456807280e300ac3608035001a0c3c05d807105c225f44c0826080e300ac006800f048602ec6f4818500e20b7c4f9848b12061654039c47d07b501c601586c1006a003400780bb1bd201c424584bd06e225ca038c30f0d82077c3458bc10c9a0a1410283ed07f60e4c0638857130201cc767402b8d8200d4006830f001e061412b802b05c63aec34383c713e5017e0ef82cb059e03a412040358c9e347a015c00d061e0b8c25e84b504ae003c05d8de9030a00d4015845508fa29444854035897a122c0078de911fd00ae20f883f0839003e07a802b0d82003c68b87c10e0217543258152805706cc007c0f5035625ea006c143001a2ab407a800f0056067c0d581df006a0a4418883190fde1b0411a82fd014500d6006802b0356077c007808701ea050c55680bb00be109c09d831106321fbc30b832f00e22d8c5a68b53006a2d1a02fc143017622640a4892a8057003407a8143155a02ec6f488211a2e00aa007c00d01ea050c5568de9001e208434280378916240a015c899125e05e4495400f801a03d40d583c8801b003400786c10aed003e0a18079014a0034007802b0cfe192c0a0834f08262554247402b828600340a080a500f20d3c0d682911b0e2e7a007cadd001b01e4052800d0d82050c1a7800f0056158c60b402b80f200ac0cb81a102860d3c006867b017637a46c38e9912aa2a84280833b006e0b0411f835d05fa212201bc009020500ae03c800d014a050c1a786c11056003e6d482110426003c27c828906320a62006c143010200ac1088213001e13e400684b502a500360a1802b0422004403c834f042613ec173800f09f20a2427b800d0102017c05d8de914f63684186825f132222bc3df402b8056020405280bb1bd23c543cd402b8102029403c834f028600240158651052100ae02f800900560bfc141402b828601e41a780a500be0204004813f0176196c0c2831303aa0a4428f829f0f3a22343258289086a10440158036827f0c0c14981d5052200744c140819bd202ec0528079035a050c0ad817b0cfe04fc6ba80811d9e22244d7417b817637a423e415b9bd202ec03c833b0207123448a405f80be1a6c03c833b017637a40ef848b034a066c081815a80bf029403c834f028637a402f864d0c9605ec00480a305962454486891315b62422051c6990656028c167417b814a050c3e3817b0622104a0bdc14300f20d3c05287c7017637a40d0819712aa08e44c888af0579017e6f480bb00f219fc0ea848b034a066c0bd854f00be08fa0bdc33b02b7002478a875c82a70ebc5cf40a580f20cec0a180bb1bd222644978ce10e821dfc05241499bd205e449740a59bd224bc1ff8dec813337a4497848b07fe076a03cc1bb00f202644ba83e30599026634284b50916345c0a180bb1bd2240c00f8d75038e06ec49c80990d82) (q (ReplayFast.packedGroup 6 0x1f403f80ff08ea08dc00a8123013a1f9459386f309d6160436283870159027603b808701fe055439a807d03e2018c04f80bd046e0da40ba800f1e0a241415d80ed19022004769407780c6021c03f89c700c6387c682800f06b20c243ff4063813a018c007835900ee0c240aa80a79a1e24c204ec0631c3e064c070809d0d663a6a04ec0630326038404381550e6a05d470f800f00fa01fc04184af1d35020e0f884eb03621a3c3d38a9880f312e47114063801e021c0aa873503e201f407f8083013a12e423a84eb00f20484031409d81fe003c0f88155010e01fc1848359019602741ee84a1062e0e32041c0ff001e021c0aa873500fa010404186c5014a004e1ac8012814b03fc11b8468810703fc020800f010e055439a81f100fa01fc7378b271932004c2578475046e0484198828f014e008e1c684a080270c2408e8d0f1db5003e04381550e6a07c403e807f001a1b0c08d802306a6193c3bb80a5099e003c0d488ed096e3a140418ba3060a004c27d852f0dba093c20d83b708d1004e043815500fe340c16282dd056e0fd400940838d860034011808700fe055439a807d06a61ddc05284cf001e23b425b81a90236387c06084f91a060a4404140c187522e7a052c00d0d86046c09a8e1f1a0a02940608a4109f212240c940c18772275c31140a5826a387c68280c080470034361811b03e20a6c0118581026a0294060c4b7024d029600680c7014a188c1dc40a5814a20842f68a40814b003404381550e6a01f403f8d5109120304327877703920cd410c80a5108d031e00686810c96193c04180c192aa213c3ff4023801a1b0c08d80c1148214b4011882d0105030649c808700fa01fc0e9800d0d86046c06080250c45030646c811c817b142c07f812081772f7c1fa82e8816f151c1e840b39aaa07bc7828d57035d02b618a83c91aae2122015c02b171d029618082c4814702d4288835c813325fc4c485930ede2612044ce3711b500d601a840e810316fc762407983da38d414a8475036e04f40da4065912e231a020c08b03da0102030c20b1d1900a662f8bb704ce10b46d9401d8c6a139478587a106510046100801109ee14a42f685f10a5a0c54677831900520bec17c807d00fe00740b481f115e1007603f820101ce189c55782db067211a2008c0110ce201c2008c01103e20704007800d003a19dc0308a45020a1d9c19b8b23090e21ec4a4822318c10186007801103e201840808821056a0772030c01d0d8200440f881c3005217342fc843b07a211ac2a284f2805333bc4f2401d801e09d434140118b9a003c008884707160be432781c9065a0424323808680231734030800f0402038c0088065005217cc1578639062a33bc18c801d1e1604c2032c01101c6003c15a82b300ca18e418a8319041a09f2032c00f00220acc07085cd00c205cc38d8ed700ca19dc0934011839a003c03c8d8b00221f3407380e1039a09d43f940118b9a073400780791b160b9c008800d03a20c1203cc0e103a2173403080df053a14041bd8cef063201e42b7813080f30c5416d82010632142c082406182320394092401d803a0b6c145400f8ce619e433e8081001e39bc03c84db00c101e633c867d001e39bc03c8a29010219cc2e6820109ca022432286050132075c31c846506162c6420d8111079a08543b9409988d611b43fc82b9155e0c2c2a889e4811317b42f8846c801f003c03c408180f2173417280111d5a0d3410c8325069e19f41238cf50cf219cc19d80ab001e39bc74e848f0102075c041c62317650206247846280f319f44bd402b831a2eda007c00d001e0d34064400f8b9a3924006c079001e00ac00680bb1bd2020c1a780891ae2021c6a78c39010205bc2478d0714d50226006800f05a2020e006800f1ae2021c03c802b017620e417b40819882353c07b8c3e80f3003c0158cad0019018623586150095013626f804c80b7137c1a1403789be1b8201ac4df0da1003e00780bb1bd203e2007c00d001e17bc02d8037017637a40fb802b0bb60c6c3a086e3006a275450a81b7009617fc4af89b91c02271445a88d300c202f201ac00d001e17bc6f480bb03ee0c6c3a08035006e176c04180ab010201e4457895f04ce17fc0258c4881072084209846b1032012a040c00d001e17bc6f480bb03ee0c6c3a08035006e00ac2ed80ab00f2187c4af85550bfe012c49c8839013e10ec23583150272264c1bf80b71cf6379203cc9b9116a0334469404b8cf219cc0ea4035801a003c2f780bb1bd207dc015831b0e821dfc44e8ded10ba251c2dc893c801f003c01580bb1bd2226449781e51261003e02d80370056003405d80ad001e285429688c10cf219cc0e7400f80f2016c01b800d0176003c040809f036e19e4339803503aa1014025408185221a940508082801f00dc015800d0176003c14889390cf219cc01a81d51586012a007c00f006e00ac00682890c960a8c6a8400f80b600dc015800d0e521df41a782f311ae234404f86c11aa20a1c007883880f301e404d800c80f300ac00689d5006e02ec11d80ad1c82099412e8547060e26d2034cbbf086631ca02dc3c5006e003433b867103aa12f401580bb0bca00d450a8e7b0097099413082c30eb100de03880370d261a840344037801a02ec05680370a5219ac6ac4037801a00dc05d80ad0096) (ReplayFast.packedGroup 6 0x176c0018427000200945db801711ed00962238e30803300646d240238bb6000c21380010012318c00b8bb7088e01c2001cc5f00022d6c0118c670b7a000c5f3802f0a4a00945db8115085e00a4383870d0e161d8437487990e5604dc768846f030a126432d84c718c100a60128bb700062f9c0118c670002082400b896a804b00045ad800317ce00bc0118c67004a25ac764802518c6008c6338c5f00022d6c386874f14b100960008b5b00062f9c0118c6718be10ac0128c2b0052301c3f887070ec230e4746863f0f9500a66458c38804b3c0c00a4003804a2edc632800307962e3a001c00500060102012c023002e008c6338c5f085e00040048c62804730e40118c5f013610b45db4023800200a41218c390046352405b896a8047026c5db852d13da008c0124029987200040148be70012318c12c89108053000410182e911ee03bc760400180d6001c61c80591612021c631825717ce00a4000863900e21114174822102c100066318bb718ce000467182e8805330e40038bb7084e10dc633863908d230e402c808704ae2f9c0038bb700722c2463187750e0e1b2c2168c5f0702301c227845518a6338c69440138036024c038400996b600a45db8013185630e402487b7073614642aa811f180e002402f401380522edc5ad839b006225c40198c670b7e0d94009844718c100ce04d8c38805304b40198029187100ce5ad8c39006a1edc3a387610d960e6c2aa803118ce00cc629818900a20df43c7803b18be3c1c2de8823022a0f3c3b083790c3602341d383b118b100ee2aa8d2f0bae0bac603800908ed00d6296827500e100a65db8b5b0f6e1d1c3b086cb0aaa3aec01a8c67005218e4038853706fa11143e54035976e30ac0898b5b0f6e1d343cc87510dd61d1c38f80310aaa3aec01a85bf01021a8c1c482d904da122c0b5804d0c3205740ec805a80671edc3a886db0e8e1d8438880310aaa0b4c1b58033180e002462f81f5058e013c52e81151e0e1d4c54f86c900f6034c0f0814e806b31845db8c2b0b7e004c0b540339a5e0dac175826f180d00a6633802900571114038402998ce06fc62f86390a32155c2dd836f13122fec0a68160800f0f14778807080032d6c1c08437007615545ad8523001200040148007123a2f9a003c7750e161e6474083e9000d00a60008e94800f1d7c62f4001980e14e42aa800916b610dc01d82eb00522f9c3ba82e918721c1c38687110dd20d04115822702c2001c02980db0002157409b81d9006a061c03240298aaa0024603843705d611dc629891d00ba155420d80871e26010c0a88851198500964bd81bf18be18e42228d6d001a10b44704023971e04b4015818b18c209c4624401798be10b408a801716b6155401d812d18ce148c2de8c39004a2f9c0f9802309f231940198ec118a636cc17487d100520c8c1468ecd048a0b5c624808d05120c94615403398ce009400b855506ea0154121803280ab319c5f385bd085a00ec1f28a8d0b2e3a22019cbe7085a00ec6a48cfb0e4a30ac22780608047005c01180331dfe3b02019cc6718be005c0118c39004a2f9c21682e9048636946a44025822a005c5ad803b1dca14ac12c83b313da3b046298b8f07a601443a38751011e1bac60d8033054a3122011c63f1871005e5848c38802b22cc5c740138cc63192007c013001e05546208c3f002a16d403340159872004e0098023062a00541c087cf001e0554043807f004a008c3e7800f010e01fc00b83610f36099c17680ff0146312200bc1ed010e11cc235401580460e040078087048601f403f806b002e0d8406183cf01ce01cc3218c0f062a018c1758ea503da005402a847310ce221c42c4073801a018e007801708060d843e780730901005e49387cf010e01fc00b40238f9e021c03f80130046018c00bcc65002e003431540638046004c1a087cf001e01ac1b080c300c6052c0b28073810e0cec76980f102ee01d2031c9a307fa2682011c01307021f3c00781550046018c006810b18ee0e5c632406382aa021c03f8025802e0d840738ab3072e305c10e87808047004c3e7800f004600341fb826701623192011c08700fe0fdc00bc79b138e0af2009c1dd001f021c03f80770026003c1a0801703260384031401783e2117c00b4013804601dc00781f1010e01fc18a801309520c12009ce1f0026003c1c080770046009425683150d8611a430a8072804b1b0c47680110999004e01180770116055400940178196005c182402380ee00941ac8309001e1f3c0aa845b004620840534023810e01f40aa80d710a2008a03bc00f03e2021c03e807f001a01dc07f80790972118427583150d1e138c00a407980ee02d407f800d03e2021c03f8083164e3264257838f09d20a5403c850f094a02bc18e4079810612bc0068077164e03fc020807901660262041c00d001e01dc2fb80ff008207c4043807d09d6041c31e80a480f3003400780770bee03fc02080b503e2021c03c83bb020e036203cc00d001e01dc2fb80ff008202d40f8808700fe2c9c257838f052a143c14b8d9c80ef064c00681f1010e01f403f81cd01c201dc25c8e2b00f20ab40ff808280ef0384006800f0702021c03e807f00c60c5426682011316189c40d86b080c7387c362862d1cde0d6c5cf400f80c6045c04381550e6a01dc031800f03e2))) (q (ReplayFast.packedGroup 5 0x7463d40018002109c1e2801b00e2000c0238bbf1daa003c216852d001a31b42e58479087e13843aa4001806200041e2801b00e20e640018047004a02844fa8bbf001e11ec6208185001a066419b837318ee252c3db8c7b13e61d443e686eb1a3631b2014c097006d003e050800e800b0e64000400380060012013c0030bc9009600187de803f000c00f40238006279a007c0030189002606480038012008c001800e8013000c007897880072214001800915b9008e01180031c0600041f3896e804700041fe89768027000c02b400f9d76000e0078001078a000c00980dc8007000c4424021889e3a4a00ec01d004218d42bb8155001335ec00440218c6a0f442a085071e16140c1948882803b008401383d10a82141c31a8f0b0a060ca4077801d0a82151c2838f0b02aa15dc4bd80c9004a011c157825d0052141c281852900460f6404488ef1c5e0d9a014cd4707de0e82012c9e707be207a00ec02707a2150428386351e16140c194854701de14a423e83a112f603244f3802515660f7c02382af003a02a421d8578804f0f4431a800d0d3900964578d470741008e1188ab2802702fc00940218c6a0f4434e85430a82012a00ec4fd0b01005e16b8080802b01bc0364013810e00fc00d80a111c603fc03e8101002a005c1148012802f028406581230be6143475c8070802b040410080bc8027006c47180a1010e00fc065828d0026094c49081550486005c0008015003a0f0c607401d812a08f400e83c31861007629c80a103e62ccc3838761078631b42e287850af60ebc237842d0e09005604a81f318ee307c6068c2f18d62ef4738857f0b8a1c1c01e876118aa3acc00a4017855223ba00ace8d0e0a113c23788551d6d004e080807d01fe05540508203007e1cd401380850246090c000887d017500461e18000801309540108637136a0c5434e80111cc5000e043807d0bc50006000800300e211041e2400198722edc0048be7002a090c0018001002614d4386874f002e319c01283d2802f01c413882950039004e5db8009000223dc009802a80130054001800104b206fc6318c67086e002200ac023002e23ac6338437176e00a402280148053008c001801711d6319c21b843d176d005e00b80138026000a00bc029002e2edc011843718cd005e0118029002e2edc015cc6317ce146c0f9800112d62d6c629839500a200b4001840b09e20db41da87070e1a1c240f0812f02ba1b2c36c86cd0d9209ac0688097012200da014c029000225ac75d890e8053000c024843c804b004c760402398722b746318001001223da00bc003037e30e2001c003002e00ac63340178046) (q (ReplayFast.packedGroup 3 0x4001801f17da377c1e280fd19ca008400780ab001231ec2138069085a061400681a30172043431c86d318da048c54980cf002a04cc0058c5d0e8a05740af802880372efc0118bed00262d843b4831f00d210b462b8c6d0126006a011c01300022d82010c01316c20f14011800e80270f140098070803f0a341e280098e1a1d3c3748bbf006201ac00f8027001206140078c77003a31ec1e98d1b1d7e3a3c636400f8e1a1d3c38386cb177e1edc76a842d18da03ac07d802118ad000e5df800117da000c14683c5004e00240c284f118ee007463d89f30df2091462086f7181d000e5f68527006201ac10380fd1db2) (ReplayFast.packedGroup 1 0x44003801316c200140098b611882000463b801d18f62efc1b98bed0df209146078243002e18fc00c8c30800331045df801316c200b441885190036))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20889 : (runProg 6 (evenMask 217) (s20889,get4 s20889 0) p20889).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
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
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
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
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2513 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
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
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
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
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5899 := (m.poolC false [23] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h24 h26 h28 h32 h34 h38 h76 h88 h90 h96 h98 h100 h102 h104 h108 h118 h120
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s20889 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4136 u26 26) u90 90),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z6026,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u38 Z2046 38),(R (R (R Z7308 u24 24) u28 28) u88 88),(R u38 Z2046 38),(R u38 Z2046 38)⟩,(R u63 Z3024 63)⟩,⟨⟨(R Z188 u76 76),Z4672,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1064,Z6272,Z1064,Z1064⟩,⟨Z2342,(R Z7635 u28 28),Z2342,Z2342⟩,(R Z3225 u118 118)⟩,⟨⟨Z390,Z5186,Z390,Z390⟩,⟨Z1381,Z6530,Z1381,Z1381⟩,(R u113 Z2530 113),Z3464⟩,⟨⟨(R u79 Z659 79),(R (R (R Z5563 u26 26) u90 90) u120 120),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1812 u100 100),(R (R Z6903 u24 24) u88 88),(R Z1812 u100 100),(R Z1812 u100 100)⟩,(R u49 Z2719 49),Z3763⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4372 u26 26) u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z926,Z6086,Z926,Z926⟩,⟨Z2133,(R (R (R Z7409 u24 24) u88 88) u118 118),Z2133,Z2133⟩,(R (R Z3096 u28 28) u44 44)⟩,⟨⟨(R u65 Z227 65),(R (R Z4814 u26 26) u90 90),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1096,Z6346,Z1096,Z1096⟩,⟨(R u38 Z2363 38),Z7702,(R u38 Z2363 38),(R u38 Z2363 38)⟩,(R u127 Z3257 127)⟩,⟨⟨(R u65 Z446 65),(R Z5307 u120 120),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1465,(R Z6642 u104 104),Z1465,Z1465⟩,(R u49 Z2548 49),Z3560⟩,⟨⟨Z711,(R Z5613 u100 100),Z711,Z711⟩,⟨(R u38 Z1873 38),Z7012,(R u38 Z1873 38),(R u38 Z1873 38)⟩,(R u63 Z2826 63),Z3830⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4420 u26 26) u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z969,(R Z6142 u104 104),Z969,Z969⟩,⟨Z2169,(R (R (R (R Z7510 u24 24) u28 28) u88 88) u118 118),Z2169,Z2169⟩,Z3119⟩,⟨⟨Z290,(R (R (R (R Z4969 u26 26) u76 76) u90 90) u100 100),Z290,Z290⟩,⟨Z1167,(R (R (R Z6395 u24 24) u88 88) u118 118),Z1167,Z1167⟩,⟨(R Z2396 u102 102),(R Z7800 u104 104),(R Z2396 u102 102),(R Z2396 u102 102)⟩,(R u127 Z3291 127)⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R Z5381 u100 100),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨(R u32 Z1504 32),(R Z6712 u118 118),(R u32 Z1504 32),(R u32 Z1504 32)⟩,(R u113 Z2621 113),Z3618⟩,⟨⟨(R u79 Z742 79),Z5849,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u38 (R u34 Z1935 34) 38),(R (R Z7094 u24 24) u88 88),(R u38 (R u34 Z1935 34) 38),(R u38 (R u34 Z1935 34) 38)⟩,(R u49 Z2927 49),Z3876⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4576 u100 100),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1019 u88 88),(R Z6208 u104 104),(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨(R u108 Z2280 108),(R (R (R Z7548 u24 24) u88 88) u104 104),(R u108 Z2280 108),(R u108 Z2280 108)⟩,Z3190⟩,⟨⟨(R u79 Z328 79),(R (R Z5108 u26 26) u90 90),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R Z1282 u90 90),(R Z6450 u28 28),(R Z1282 u90 90),(R Z1282 u90 90)⟩,(R Z2476 u44 44),Z3395⟩,⟨⟨(R Z587 u44 44),(R (R Z5514 u26 26) u90 90),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u32 (R (R (R Z1627 u24 24) u28 28) u31 31) 32),(R (R (R Z6804 u24 24) u88 88) u118 118),(R u32 (R (R (R Z1627 u24 24) u28 28) u31 31) 32),(R u32 (R (R (R Z1627 u24 24) u28 28) u31 31) 32)⟩,Z2666,Z3697⟩,⟨⟨(R u15 Z763 15),Z5970,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2029,(R (R Z7204 u24 24) u88 88),Z2029,Z2029⟩,Z2986,Z4018⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4168,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z888 u26 26),Z6036,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z2050,(R (R Z7314 u24 24) u88 88),Z2050,Z2050⟩,(R u127 Z3049 127)⟩,⟨⟨(R (R Z192 u76 76) u100 100),(R (R (R Z4737 u26 26) u76 76) u90 90),(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨Z1074,Z6292,Z1074,Z1074⟩,⟨Z2347,(R (R Z7653 u28 28) u104 104),Z2347,Z2347⟩,(R u63 Z3233 63)⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R (R Z5208 u26 26) u90 90),(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨Z1390,Z6580,Z1390,Z1390⟩,(R u113 Z2534 113),Z3489⟩,⟨⟨Z683,(R (R (R Z5569 u26 26) u90 90) u120 120),Z683,Z683⟩,⟨Z1817,(R (R Z6932 u24 24) u88 88),Z1817,Z1817⟩,(R u113 Z2744 113),Z3773⟩⟩,⟨⟨⟨Z35,(R (R Z4394 u26 26) u90 90),Z35,Z35⟩,⟨Z940,(R Z6094 u118 118),Z940,Z940⟩,⟨(R u34 Z2141 34),(R (R Z7492 u24 24) u88 88),(R u34 Z2141 34),(R u34 Z2141 34)⟩,Z3101⟩,⟨⟨(R u65 Z239 65),(R (R Z4822 u26 26) u90 90),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1110,(R (R Z6368 u24 24) u88 88),Z1110,Z1110⟩,⟨Z2367,(R Z7714 u104 104),Z2367,Z2367⟩,(R u127 Z3261 127)⟩,⟨⟨(R u65 Z452 65),(R (R Z5332 u26 26) u90 90),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1480,Z6662,Z1480,Z1480⟩,(R u113 Z2569 113),Z3578⟩,⟨⟨Z715,Z5691,Z715,Z715⟩,⟨(R Z1918 u102 102),(R (R Z7020 u104 104) u118 118),(R Z1918 u102 102),(R Z1918 u102 102)⟩,(R u127 Z2849 127),Z3848⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4452,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z980,Z6158,Z980,Z980⟩,⟨(R u108 Z2178 108),(R (R (R Z7515 u24 24) u88 88) u104 104),(R u108 Z2178 108),(R u108 Z2178 108)⟩,(R u127 Z3151 127)⟩,⟨⟨(R Z297 u102 102),(R (R (R Z4977 u26 26) u76 76) u90 90),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R Z1176 u88 88),(R Z6402 u28 28),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R Z2400 u102 102),Z7814,(R Z2400 u102 102),(R Z2400 u102 102)⟩,Z3317⟩,⟨⟨Z512,Z5413,Z512,Z512⟩,⟨(R u32 Z1516 32),Z6731,(R u32 Z1516 32),(R u32 Z1516 32)⟩,(R u113 Z2632 113),Z3633⟩,⟨⟨(R u79 Z746 79),Z5883,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u38 (R u34 Z1942 34) 38),(R Z7150 u118 118),(R u38 (R u34 Z1942 34) 38),(R u38 (R u34 Z1942 34) 38)⟩,(R u113 Z2943 113),Z3881⟩⟩,⟨⟨⟨Z139,(R Z4584 u100 100),Z139,Z139⟩,⟨Z1025,Z6222,Z1025,Z1025⟩,⟨(R u108 (R (R Z2292 u76 76) u100 100) 108),(R (R Z7553 u24 24) u88 88),(R u108 (R (R Z2292 u76 76) u100 100) 108),(R u108 (R (R Z2292 u76 76) u100 100) 108)⟩,Z3197⟩,⟨⟨(R u79 Z340 79),(R (R Z5113 u26 26) u90 90),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1287,(R (R Z6466 u28 28) u104 104),Z1287,Z1287⟩,(R u108 Z2492 108),Z3418⟩,⟨⟨(R u15 Z620 15),(R (R (R Z5529 u26 26) u90 90) u120 120),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R u32 (R (R (R Z1631 u24 24) u28 28) u31 31) 32),Z6835,(R u32 (R (R (R Z1631 u24 24) u28 28) u31 31) 32),(R u32 (R (R (R Z1631 u24 24) u28 28) u31 31) 32)⟩,Z2671,Z3719⟩,⟨⟨(R u15 Z767 15),(R Z5984 u28 28),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u38 Z2034 38),(R (R Z7211 u24 24) u88 88),(R u38 Z2034 38),(R u38 Z2034 38)⟩,Z2992,(R Z4038 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4266,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z911 u90 90),(R (R Z6048 u24 24) u88 88),(R Z911 u90 90),(R Z911 u90 90)⟩,⟨(R Z2107 u33 33),(R (R Z7319 u24 24) u88 88),(R Z2107 u33 33),(R Z2107 u33 33)⟩,(R u127 Z3057 127)⟩,⟨⟨(R u1 Z201 1),(R (R Z4770 u26 26) u90 90),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1082,(R Z6302 u28 28),Z1082,Z1082⟩,⟨Z2352,(R (R Z7669 u28 28) u104 104),Z2352,Z2352⟩,(R u127 Z3249 127)⟩,⟨⟨(R u1 Z411 1),(R (R Z5228 u26 26) u90 90),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),Z6600,(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,(R u113 Z2538 113),Z3498⟩,⟨⟨Z694,(R (R Z5579 u26 26) u90 90),Z694,Z694⟩,⟨Z1824,(R (R Z6955 u24 24) u88 88),Z1824,Z1824⟩,(R u38 Z2761 38),Z3799⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),(R (R Z4404 u26 26) u90 90),(R u34 (R u1 Z39 1) 34),(R u34 (R u1 Z39 1) 34)⟩,⟨Z950,Z6102,Z950,Z950⟩,⟨(R u34 Z2153 34),(R (R (R Z7499 u24 24) u88 88) u118 118),(R u34 Z2153 34),(R u34 Z2153 34)⟩,(R u108 Z3109 108)⟩,⟨⟨(R u38 Z263 38),Z4879,(R u38 Z263 38),(R u38 Z263 38)⟩,⟨(R (R Z1125 u88 88) u118 118),(R (R (R Z6375 u24 24) u88 88) u104 104),(R (R Z1125 u88 88) u118 118),(R (R Z1125 u88 88) u118 118)⟩,⟨Z2380,Z7727,Z2380,Z2380⟩,(R u63 Z3267 63)⟩,⟨⟨Z472,(R (R (R Z5337 u26 26) u90 90) u120 120),Z472,Z472⟩,⟨Z1494,Z6690,Z1494,Z1494⟩,Z2594,Z3593⟩,⟨⟨Z719,(R Z5770 u100 100),Z719,Z719⟩,⟨Z1923,(R (R Z7082 u24 24) u88 88),Z1923,Z1923⟩,Z2860,Z3861⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4482,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1000,Z6172,Z1000,Z1000⟩,⟨(R Z2212 u44 44),(R (R Z7521 u24 24) u88 88),(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R u127 Z3162 127)⟩,⟨⟨(R u15 Z302 15),(R (R Z5039 u76 76) u120 120),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1181,Z6420,Z1181,Z1181⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7827 u104 104),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3325⟩,⟨⟨(R u79 Z550 79),(R (R Z5424 u26 26) u90 90),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1546,(R (R Z6779 u24 24) u88 88),Z1546,Z1546⟩,(R u113 Z2636 113),Z3641⟩,⟨⟨(R u79 Z751 79),Z5943,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1978,Z7162,Z1978,Z1978⟩,(R u113 Z2953 113),Z3886⟩⟩,⟨⟨⟨Z158,Z4636,Z158,Z158⟩,⟨Z1038,Z6232,Z1038,Z1038⟩,⟨Z2312,(R (R Z7561 u24 24) u88 88),Z2312,Z2312⟩,Z3209⟩,⟨⟨(R u79 Z346 79),(R Z5150 u100 100),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R (R Z1363 u28 28) u31 31),(R Z6478 u28 28),(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,(R u49 Z2515 49),Z3437⟩,⟨⟨(R u15 Z634 15),(R (R (R Z5544 u26 26) u90 90) u100 100),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u38 (R u34 Z1723 34) 38),(R Z6865 u104 104),(R u38 (R u34 Z1723 34) 38),(R u38 (R u34 Z1723 34) 38)⟩,(R Z2695 u120 120),Z3739⟩,⟨⟨(R u79 Z793 79),Z5998,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2038,Z7244,Z2038,Z2038⟩,Z3008,(R Z4072 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4314 u26 26) u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z915 u90 90),Z6058,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z2115,(R (R Z7403 u24 24) u88 88),Z2115,Z2115⟩,Z3082⟩,⟨⟨(R u1 Z213 1),(R (R Z4785 u26 26) u90 90),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1086,Z6326,Z1086,Z1086⟩,⟨Z2358,(R Z7684 u28 28),Z2358,Z2358⟩,(R u127 Z3253 127)⟩,⟨⟨(R u65 Z434 65),(R Z5273 u100 100),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),(R Z6622 u118 118),(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,(R u49 (R u34 Z2544 34) 49),Z3528⟩,⟨⟨Z706,(R (R Z5583 u26 26) u90 90),Z706,Z706⟩,⟨(R u34 Z1831 34),(R Z6978 u28 28),(R u34 Z1831 34),(R u34 Z1831 34)⟩,Z2775,Z3823⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z4412 u26 26) u90 90) u120 120),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z964,(R Z6122 u28 28),Z964,Z964⟩,⟨(R u108 Z2163 108),(R (R (R (R Z7505 u24 24) u28 28) u88 88) u104 104),(R u108 Z2163 108),(R u108 Z2163 108)⟩,(R u108 Z3113 108)⟩,⟨⟨Z281,(R (R (R Z4938 u26 26) u76 76) u90 90),Z281,Z281⟩,⟨Z1142,(R (R Z6386 u24 24) u88 88),Z1142,Z1142⟩,⟨Z2387,(R Z7779 u104 104),Z2387,Z2387⟩,(R u63 (R u32 Z3271 32) 63)⟩,⟨⟨(R Z485 u26 26),(R Z5353 u100 100),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨Z1499,(R Z6702 u118 118),Z1499,Z1499⟩,(R u49 Z2598 49),Z3614⟩,⟨⟨Z723,(R Z5784 u100 100),Z723,Z723⟩,⟨(R u38 (R u34 Z1930 34) 38),(R (R Z7089 u24 24) u88 88),(R u38 (R u34 Z1930 34) 38),(R u38 (R u34 Z1930 34) 38)⟩,(R Z2884 u24 24),Z3868⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4566 u100 100),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1011,Z6198,Z1011,Z1011⟩,⟨Z2241,(R (R (R Z7539 u24 24) u88 88) u104 104),Z2241,Z2241⟩,Z3175⟩,⟨⟨(R u15 Z315 15),Z5084,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R Z1260 u26 26),Z6438,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z7832 u104 104) u118 118),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3357⟩,⟨⟨(R u79 Z557 79),(R Z5466 u100 100),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R (R Z1552 u90 90) u96 96),(R (R Z6797 u24 24) u88 88),(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,Z2656,Z3651⟩,⟨⟨(R u15 Z759 15),Z5960,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z2024 u104 104),(R (R Z7188 u24 24) u88 88),(R Z2024 u104 104),(R Z2024 u104 104)⟩,Z2961,(R (R Z3994 u26 26) u90 90)⟩⟩,⟨⟨⟨Z164,Z4656,Z164,Z164⟩,⟨Z1052,Z6244,Z1052,Z1052⟩,⟨Z2326,(R (R Z7565 u24 24) u88 88),Z2326,Z2326⟩,Z3216⟩,⟨⟨(R Z377 u24 24),Z5174,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1370,(R Z6492 u28 28),Z1370,Z1370⟩,(R u113 Z2526 113),Z3456⟩,⟨⟨(R u79 Z648 79),(R (R (R (R Z5548 u26 26) u90 90) u100 100) u120 120),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1783,Z6884,Z1783,Z1783⟩,(R (R Z2699 u100 100) u120 120),Z3759⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z6008,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u38 Z2042 38),(R Z7288 u118 118),(R u38 Z2042 38),(R u38 Z2042 38)⟩,(R Z3015 u90 90),(R Z4100 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4140,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z864,Z6028,Z864,Z864⟩,⟨Z2047,(R (R Z7309 u24 24) u88 88),Z2047,Z2047⟩,(R u63 Z3025 63)⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z4676,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1070,Z6280,Z1070,Z1070⟩,⟨Z2343,(R Z7639 u28 28),Z2343,Z2343⟩,(R Z3227 u118 118)⟩,⟨⟨(R Z400 u88 88),Z5189,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1382,(R Z6574 u104 104),Z1382,Z1382⟩,(R u113 Z2531 113),Z3465⟩,⟨⟨(R u79 Z660 79),(R (R Z5564 u26 26) u90 90),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1813 u100 100),Z6909,(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R u113 Z2738 113),Z3764⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4381 u26 26) u90 90) u100 100),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z934,Z6088,Z934,Z934⟩,⟨Z2134,(R Z7470 u104 104),Z2134,Z2134⟩,(R (R Z3097 u28 28) u44 44)⟩,⟨⟨(R u65 Z232 65),(R (R (R Z4816 u26 26) u90 90) u100 100),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1097 u24 24),(R (R Z6350 u24 24) u88 88),(R Z1097 u24 24),(R Z1097 u24 24)⟩,⟨Z2364,Z7708,Z2364,Z2364⟩,(R u127 Z3258 127)⟩,⟨⟨(R u65 Z447 65),(R (R Z5313 u26 26) u90 90),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1471 u31 31),(R (R Z6646 u104 104) u118 118),(R Z1471 u31 31),(R Z1471 u31 31)⟩,(R u49 (R u34 Z2549 34) 49),Z3561⟩,⟨⟨Z712,(R (R Z5614 u100 100) u120 120),Z712,Z712⟩,⟨(R u38 Z1874 38),(R Z7014 u118 118),(R u38 Z1874 38),(R u38 Z1874 38)⟩,Z2829,Z3832⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4432 u100 100),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z970,(R Z6144 u104 104),Z970,Z970⟩,⟨Z2172,(R (R (R Z7511 u24 24) u28 28) u88 88),Z2172,Z2172⟩,(R u63 Z3127 63)⟩,⟨⟨Z294,(R (R (R Z4972 u26 26) u76 76) u90 90),Z294,Z294⟩,⟨Z1168,(R (R (R Z6396 u24 24) u88 88) u118 118),Z1168,Z1168⟩,⟨Z2397,(R (R Z7801 u104 104) u118 118),Z2397,Z2397⟩,(R u127 Z3293 127)⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z5399,(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1510,Z6713,Z1510,Z1510⟩,(R u113 Z2622 113),Z3619⟩,⟨⟨(R u79 Z743 79),Z5865,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u38 (R u34 Z1936 34) 38),(R Z7121 u104 104),(R u38 (R u34 Z1936 34) 38),(R u38 (R u34 Z1936 34) 38)⟩,(R u49 Z2930 49),Z3878⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4578 u100 100) u120 120),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1021 u88 88),Z6210,(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨(R u108 (R Z2289 u100 100) 108),(R (R (R Z7549 u24 24) u88 88) u104 104),(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,Z3194⟩,⟨⟨(R u79 Z331 79),(R (R Z5110 u26 26) u90 90),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R Z1283 u90 90),(R Z6458 u28 28),(R Z1283 u90 90),(R Z1283 u90 90)⟩,(R Z2477 u44 44),Z3397⟩,⟨⟨(R (R Z588 u28 28) u44 44),(R (R (R Z5522 u26 26) u90 90) u100 100),(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,⟨(R u32 (R (R (R Z1628 u24 24) u28 28) u31 31) 32),(R (R Z6805 u24 24) u88 88),(R u32 (R (R (R Z1628 u24 24) u28 28) u31 31) 32),(R u32 (R (R (R Z1628 u24 24) u28 28) u31 31) 32)⟩,Z2667,Z3704⟩,⟨⟨(R u32 (R u15 Z764 15) 32),(R (R Z5974 u24 24) u88 88),(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨(R u38 Z2031 38),(R (R Z7206 u24 24) u88 88),(R u38 Z2031 38),(R u38 Z2031 38)⟩,(R Z2989 u26 26),Z4024⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z4172,(R (R u1 Z18 1) u33 33),(R (R u1 Z18 1) u33 33)⟩,⟨(R Z889 u26 26),Z6040,(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z2083,(R (R Z7316 u24 24) u88 88),Z2083,Z2083⟩,(R u127 Z3050 127)⟩,⟨⟨(R (R Z193 u76 76) u100 100),(R Z4744 u76 76),(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨Z1075,(R (R Z6294 u24 24) u88 88),Z1075,Z1075⟩,⟨Z2348,(R Z7657 u28 28),Z2348,Z2348⟩,(R u63 Z3241 63)⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R (R Z5222 u26 26) u90 90),(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨Z1392,Z6590,Z1392,Z1392⟩,(R u113 Z2535 113),Z3493⟩,⟨⟨Z688,(R (R Z5570 u26 26) u90 90),Z688,Z688⟩,⟨(R u34 Z1819 34),(R (R (R Z6947 u24 24) u28 28) u88 88),(R u34 Z1819 34),(R u34 Z1819 34)⟩,(R u113 Z2745 113),Z3774⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4396 u26 26) u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z941,(R Z6096 u118 118),Z941,Z941⟩,⟨(R u34 Z2144 34),(R (R (R Z7494 u24 24) u88 88) u104 104),(R u34 Z2144 34),(R u34 Z2144 34)⟩,(R u108 Z3105 108)⟩,⟨⟨Z247,(R (R (R Z4823 u26 26) u90 90) u120 120),Z247,Z247⟩,⟨Z1119,(R (R Z6370 u24 24) u88 88),Z1119,Z1119⟩,⟨(R u38 Z2368 38),(R Z7715 u104 104),(R u38 Z2368 38),(R u38 Z2368 38)⟩,(R u127 Z3263 127)⟩,⟨⟨Z455,(R (R Z5333 u26 26) u90 90),Z455,Z455⟩,⟨Z1482,(R Z6666 u118 118),Z1482,Z1482⟩,(R u113 Z2571 113),Z3579⟩,⟨⟨Z716,Z5692,Z716,Z716⟩,⟨(R Z1919 u102 102),(R Z7032 u118 118),(R Z1919 u102 102),(R Z1919 u102 102)⟩,(R u127 Z2850 127),Z3854⟩⟩,⟨⟨⟨Z88,Z4454,Z88,Z88⟩,⟨Z986,(R Z6162 u118 118),Z986,Z986⟩,⟨Z2181,(R (R Z7518 u24 24) u88 88),Z2181,Z2181⟩,(R u127 Z3152 127)⟩,⟨⟨(R Z298 u102 102),(R (R Z5017 u76 76) u100 100),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R Z1177 u88 88),Z6406,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2401,(R Z7817 u118 118),Z2401,Z2401⟩,Z3318⟩,⟨⟨(R u15 Z518 15),Z5414,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R Z1525 u26 26),(R (R Z6734 u24 24) u88 88),(R Z1525 u26 26),(R Z1525 u26 26)⟩,(R u113 Z2633 113),Z3635⟩,⟨⟨(R u79 Z747 79),(R (R Z5899 u24 24) u88 88),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u38 (R u34 Z1943 34) 38),(R Z7154 u104 104),(R u38 (R u34 Z1943 34) 38),(R u38 (R u34 Z1943 34) 38)⟩,(R u113 Z2946 113),Z3882⟩⟩,⟨⟨⟨Z141,(R Z4588 u100 100),Z141,Z141⟩,⟨Z1031,(R Z6226 u118 118),Z1031,Z1031⟩,⟨(R u108 (R (R Z2293 u76 76) u100 100) 108),(R (R Z7554 u24 24) u88 88),(R u108 (R (R Z2293 u76 76) u100 100) 108),(R u108 (R (R Z2293 u76 76) u100 100) 108)⟩,Z3198⟩,⟨⟨(R u79 Z341 79),(R (R Z5114 u26 26) u90 90),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1341,(R (R Z6468 u28 28) u104 104),Z1341,Z1341⟩,(R Z2504 u104 104),Z3420⟩,⟨⟨(R u15 Z621 15),(R (R Z5530 u26 26) u90 90),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6836,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z2682,Z3721⟩,⟨⟨(R u32 (R u15 Z768 15) 32),Z5986,(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨Z2035,(R (R Z7212 u24 24) u88 88),Z2035,Z2035⟩,Z2997,(R Z4040 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4282,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z912 u90 90),Z6050,(R Z912 u90 90),(R Z912 u90 90)⟩,⟨(R Z2108 u33 33),(R (R (R Z7399 u24 24) u28 28) u88 88),(R Z2108 u33 33),(R Z2108 u33 33)⟩,(R u127 Z3062 127)⟩,⟨⟨(R u1 Z206 1),Z4776,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1083,Z6306,Z1083,Z1083⟩,⟨(R u38 Z2353 38),(R (R Z7670 u28 28) u104 104),(R u38 Z2353 38),(R u38 Z2353 38)⟩,(R u127 Z3250 127)⟩,⟨⟨(R u1 Z414 1),(R (R Z5230 u26 26) u90 90),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R Z1442 u90 90) u96 96),Z6608,(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,(R u113 Z2540 113),Z3505⟩,⟨⟨Z695,(R (R Z5580 u26 26) u90 90),Z695,Z695⟩,⟨Z1825,(R (R Z6956 u24 24) u88 88),Z1825,Z1825⟩,(R u38 Z2767 38),Z3800⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4406 u26 26) u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z951,Z6110,Z951,Z951⟩,⟨(R u34 Z2154 34),(R (R (R Z7501 u24 24) u28 28) u88 88),(R u34 Z2154 34),(R u34 Z2154 34)⟩,Z3110⟩,⟨⟨Z268,(R Z4898 u120 120),Z268,Z268⟩,⟨(R (R Z1126 u88 88) u118 118),(R (R (R Z6376 u24 24) u88 88) u104 104),(R (R Z1126 u88 88) u118 118),(R (R Z1126 u88 88) u118 118)⟩,⟨Z2381,(R Z7728 u118 118),Z2381,Z2381⟩,(R u63 (R u32 Z3268 32) 63)⟩,⟨⟨(R Z480 u26 26),(R (R Z5338 u26 26) u90 90),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1495,(R Z6694 u118 118),Z1495,Z1495⟩,(R u49 Z2595 49),Z3595⟩,⟨⟨Z720,(R (R Z5771 u100 100) u120 120),Z720,Z720⟩,⟨(R u38 (R u34 Z1925 34) 38),(R (R (R Z7083 u24 24) u28 28) u88 88),(R u38 (R u34 Z1925 34) 38),(R u38 (R u34 Z1925 34) 38)⟩,Z2870,Z3863⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4498,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1004,Z6174,Z1004,Z1004⟩,⟨(R Z2214 u44 44),(R (R (R Z7532 u24 24) u88 88) u104 104),(R Z2214 u44 44),(R Z2214 u44 44)⟩,(R u127 Z3163 127)⟩,⟨⟨(R u15 Z308 15),(R Z5052 u76 76),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1235,(R Z6422 u104 104),Z1235,Z1235⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z7828 u104 104) u118 118),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3328⟩,⟨⟨(R u79 Z551 79),(R (R Z5429 u26 26) u90 90),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R (R Z1547 u90 90) u96 96),(R (R Z6793 u24 24) u88 88),(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,Z2645,Z3642⟩,⟨⟨(R u79 Z754 79),Z5951,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2001,Z7169,Z2001,Z2001⟩,(R u113 Z2955 113),(R Z3976 u76 76)⟩⟩,⟨⟨⟨Z159,(R Z4638 u120 120),Z159,Z159⟩,⟨Z1046,Z6236,Z1046,Z1046⟩,⟨Z2315,(R (R (R Z7562 u24 24) u88 88) u118 118),Z2315,Z2315⟩,Z3210⟩,⟨⟨Z349,(R Z5153 u100 100),Z349,Z349⟩,⟨(R (R Z1364 u28 28) u31 31),(R Z6482 u28 28),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,(R u49 Z2518 49),Z3439⟩,⟨⟨(R u79 Z645 79),(R (R (R Z5545 u26 26) u90 90) u100 100),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u34 (R Z1736 u33 33) 34),(R Z6866 u104 104),(R u34 (R Z1736 u33 33) 34),(R u34 (R Z1736 u33 33) 34)⟩,(R (R Z2696 u100 100) u120 120),Z3741⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z6000,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2039,(R Z7270 u118 118),Z2039,Z2039⟩,Z3012,(R (R Z4084 u76 76) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4316 u26 26) u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z917,Z6070,Z917,Z917⟩,⟨Z2125,(R (R (R Z7404 u24 24) u88 88) u104 104),Z2125,Z2125⟩,(R Z3092 u44 44)⟩,⟨⟨(R u65 Z221 65),(R Z4789 u100 100),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1093,Z6334,Z1093,Z1093⟩,⟨(R u38 Z2359 38),(R (R Z7687 u28 28) u118 118),(R u38 Z2359 38),(R u38 Z2359 38)⟩,(R u127 Z3254 127)⟩,⟨⟨(R u65 Z437 65),(R (R Z5274 u100 100) u120 120),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1447,(R Z6624 u118 118),Z1447,Z1447⟩,(R u49 Z2545 49),Z3536⟩,⟨⟨Z707,(R (R (R Z5584 u26 26) u90 90) u120 120),Z707,Z707⟩,⟨(R u34 Z1834 34),(R (R Z6980 u28 28) u118 118),(R u34 Z1834 34),(R u34 Z1834 34)⟩,Z2806,Z3826⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),(R (R Z4414 u26 26) u90 90),(R u34 (R u1 Z44 1) 34),(R u34 (R u1 Z44 1) 34)⟩,⟨Z965,(R Z6124 u28 28),Z965,Z965⟩,⟨(R u108 Z2165 108),(R (R (R Z7506 u24 24) u28 28) u88 88),(R u108 Z2165 108),(R u108 Z2165 108)⟩,(R u108 Z3114 108)⟩,⟨⟨Z284,(R (R Z4942 u76 76) u100 100),Z284,Z284⟩,⟨Z1148,(R (R Z6388 u24 24) u88 88),Z1148,Z1148⟩,⟨Z2390,(R (R Z7780 u104 104) u118 118),Z2390,Z2390⟩,(R u63 Z3272 63)⟩,⟨⟨Z492,(R Z5375 u100 100),Z492,Z492⟩,⟨Z1500,(R Z6704 u118 118),Z1500,Z1500⟩,(R u49 Z2607 49),Z3615⟩,⟨⟨(R u15 Z731 15),(R (R Z5787 u100 100) u120 120),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u38 (R u34 Z1931 34) 38),(R (R Z7091 u24 24) u88 88),(R u38 (R u34 Z1931 34) 38),(R u38 (R u34 Z1931 34) 38)⟩,Z2912,Z3873⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4568 u100 100),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1016,Z6200,Z1016,Z1016⟩,⟨(R u108 Z2269 108),(R (R Z7542 u24 24) u88 88),(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3177⟩,⟨⟨(R u15 Z317 15),(R (R Z5102 u26 26) u90 90),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1273,(R Z6442 u118 118),Z1273,Z1273⟩,⟨(R u127 (R u79 Z2447 79) 127),Z7839,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3359⟩,⟨⟨(R Z562 u76 76),Z5481,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R (R Z6799 u24 24) u88 88) u104 104),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,Z2657,Z3680⟩,⟨⟨(R u15 Z760 15),Z5962,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z2025 u104 104),(R Z7195 u104 104),(R Z2025 u104 104),(R Z2025 u104 104)⟩,Z2965,(R (R Z3996 u26 26) u90 90)⟩⟩,⟨⟨⟨Z165,Z4660,Z165,Z165⟩,⟨Z1053,(R Z6248 u28 28),Z1053,Z1053⟩,⟨Z2329,(R (R (R Z7566 u24 24) u88 88) u118 118),Z2329,Z2329⟩,Z3219⟩,⟨⟨(R Z378 u24 24),Z5176,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1371,(R Z6506 u104 104),Z1371,Z1371⟩,(R u113 Z2527 113),Z3458⟩,⟨⟨(R u79 Z656 79),(R (R (R Z5549 u26 26) u90 90) u100 100),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1788 u33 33),(R (R Z6887 u24 24) u88 88),(R Z1788 u33 33),(R Z1788 u33 33)⟩,Z2700,Z3760⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z6014,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u38 Z2043 38),(R Z7290 u118 118),(R u38 Z2043 38),(R u38 Z2043 38)⟩,(R Z3016 u90 90),(R Z4104 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4160,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z885 u26 26),Z6030,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z2048,(R (R Z7312 u24 24) u88 88),Z2048,Z2048⟩,(R u63 Z3037 63)⟩,⟨⟨(R Z190 u100 100),(R Z4710 u120 120),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1071,Z6284,Z1071,Z1071⟩,⟨Z2344,(R (R Z7641 u28 28) u118 118),Z2344,Z2344⟩,(R Z3228 u118 118)⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R Z5198 u100 100),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1388,(R Z6576 u104 104),Z1388,Z1388⟩,(R u113 Z2532 113),Z3467⟩,⟨⟨Z671,(R (R Z5567 u26 26) u90 90),Z671,Z671⟩,⟨(R Z1814 u100 100),(R Z6915 u118 118),(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R u113 Z2739 113),Z3765⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4384 u26 26) u90 90) u100 100),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z935,Z6090,Z935,Z935⟩,⟨Z2135,(R (R (R Z7489 u24 24) u28 28) u88 88),Z2135,Z2135⟩,Z3099⟩,⟨⟨(R u65 Z237 65),(R (R Z4818 u26 26) u90 90),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1107,(R (R (R Z6354 u24 24) u28 28) u88 88),Z1107,Z1107⟩,⟨(R u38 Z2365 38),(R Z7710 u118 118),(R u38 Z2365 38),(R u38 Z2365 38)⟩,(R u127 Z3259 127)⟩,⟨⟨(R u65 Z449 65),(R (R Z5328 u26 26) u90 90),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1478,(R Z6650 u104 104),Z1478,Z1478⟩,(R u49 Z2550 49),Z3572⟩,⟨⟨Z713,(R Z5665 u100 100),Z713,Z713⟩,⟨(R u38 Z1879 38),Z7015,(R u38 Z1879 38),(R u38 Z1879 38)⟩,(R u127 Z2846 127),Z3842⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4440,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z973,Z6146,Z973,Z973⟩,⟨(R u108 Z2174 108),(R (R Z7513 u24 24) u88 88),(R u108 Z2174 108),(R u108 Z2174 108)⟩,(R u63 Z3128 63)⟩,⟨⟨(R Z295 u102 102),(R (R (R Z4975 u26 26) u76 76) u90 90),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1171,(R (R Z6398 u24 24) u88 88),Z1171,Z1171⟩,⟨(R Z2398 u102 102),(R Z7802 u104 104),(R Z2398 u102 102),(R Z2398 u102 102)⟩,(R u127 Z3296 127)⟩,⟨⟨(R Z510 u90 90),Z5402,(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R u32 Z1514 32),Z6714,(R u32 Z1514 32),(R u32 Z1514 32)⟩,(R u113 Z2623 113),Z3620⟩,⟨⟨(R u79 Z744 79),(R Z5869 u120 120),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u38 (R u34 Z1937 34) 38),Z7124,(R u38 (R u34 Z1937 34) 38),(R u38 (R u34 Z1937 34) 38)⟩,(R u49 Z2932 49),Z3879⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4580 u100 100) u120 120),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1022 u88 88),Z6212,(R Z1022 u88 88),(R Z1022 u88 88)⟩,⟨(R u108 (R (R Z2290 u76 76) u100 100) 108),(R (R (R (R Z7550 u24 24) u88 88) u104 104) u118 118),(R u108 (R (R Z2290 u76 76) u100 100) 108),(R u108 (R (R Z2290 u76 76) u100 100) 108)⟩,Z3195⟩,⟨⟨(R u79 Z334 79),(R (R Z5111 u26 26) u90 90),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R Z1285 u90 90),(R Z6460 u28 28),(R Z1285 u90 90),(R Z1285 u90 90)⟩,Z2478,Z3399⟩,⟨⟨(R (R Z590 u28 28) u44 44),(R (R Z5525 u26 26) u90 90),(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,⟨(R u32 (R (R Z1629 u28 28) u31 31) 32),Z6830,(R u32 (R (R Z1629 u28 28) u31 31) 32),(R u32 (R (R Z1629 u28 28) u31 31) 32)⟩,Z2668,Z3706⟩,⟨⟨(R u15 Z765 15),(R (R Z5976 u24 24) u88 88),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u38 Z2032 38),(R (R Z7207 u24 24) u88 88),(R u38 Z2032 38),(R u38 Z2032 38)⟩,(R Z2990 u26 26),Z4034⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4180 u120 120),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z902,Z6042,Z902,Z902⟩,⟨Z2084,(R (R Z7317 u24 24) u88 88),Z2084,Z2084⟩,(R u127 Z3051 127)⟩,⟨⟨Z194,(R Z4747 u76 76),Z194,Z194⟩,⟨Z1076,(R (R Z6296 u24 24) u88 88),Z1076,Z1076⟩,⟨(R u38 Z2350 38),(R (R Z7660 u28 28) u104 104),(R u38 Z2350 38),(R u38 Z2350 38)⟩,(R u63 (R Z3247 u31 31) 63)⟩,⟨⟨Z406,(R (R Z5223 u26 26) u90 90),Z406,Z406⟩,⟨Z1393,(R Z6594 u118 118),Z1393,Z1393⟩,(R u113 Z2536 113),Z3495⟩,⟨⟨Z689,(R (R Z5571 u26 26) u90 90),Z689,Z689⟩,⟨(R u34 Z1821 34),(R (R Z6948 u24 24) u88 88),(R u34 Z1821 34),(R u34 Z1821 34)⟩,(R Z2750 u118 118),Z3793⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4400 u26 26) u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z948,Z6098,Z948,Z948⟩,⟨(R u34 Z2145 34),(R (R Z7497 u24 24) u88 88),(R u34 Z2145 34),(R u34 Z2145 34)⟩,(R u108 Z3107 108)⟩,⟨⟨Z261,(R (R Z4824 u26 26) u90 90),Z261,Z261⟩,⟨(R Z1123 u88 88),(R (R Z6372 u24 24) u88 88),(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨Z2377,(R (R Z7716 u104 104) u118 118),Z2377,Z2377⟩,(R u63 Z3265 63)⟩,⟨⟨Z459,(R (R Z5335 u26 26) u90 90),Z459,Z459⟩,⟨Z1490,(R Z6668 u118 118),Z1490,Z1490⟩,(R u113 Z2576 113),Z3589⟩,⟨⟨Z717,(R Z5761 u100 100),Z717,Z717⟩,⟨(R Z1920 u102 102),(R (R Z7039 u24 24) u88 88),(R Z1920 u102 102),(R Z1920 u102 102)⟩,(R u127 Z2852 127),Z3858⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4460 u120 120),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z998,(R Z6164 u118 118),Z998,Z998⟩,⟨(R Z2187 u98 98),(R (R Z7519 u24 24) u88 88),(R Z2187 u98 98),(R Z2187 u98 98)⟩,(R u127 Z3153 127)⟩,⟨⟨(R Z299 u102 102),(R (R (R Z5018 u76 76) u100 100) u120 120),(R Z299 u102 102),(R Z299 u102 102)⟩,⟨(R Z1179 u88 88),Z6414,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z7819 u104 104),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3320⟩,⟨⟨(R u15 Z519 15),(R (R Z5419 u26 26) u90 90),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1535,(R (R Z6750 u24 24) u88 88),Z1535,Z1535⟩,(R u113 Z2634 113),Z3637⟩,⟨⟨(R u79 Z748 79),Z5903,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u38 Z1944 38),(R Z7157 u104 104),(R u38 Z1944 38),(R u38 Z1944 38)⟩,(R u113 Z2947 113),Z3883⟩⟩,⟨⟨⟨Z146,Z4624,Z146,Z146⟩,⟨Z1032,(R Z6228 u118 118),Z1032,Z1032⟩,⟨(R u108 (R (R Z2294 u76 76) u100 100) 108),(R (R (R Z7555 u24 24) u88 88) u118 118),(R u108 (R (R Z2294 u76 76) u100 100) 108),(R u108 (R (R Z2294 u76 76) u100 100) 108)⟩,Z3200⟩,⟨⟨(R u79 Z343 79),(R Z5128 u100 100),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1355,(R Z6470 u28 28),Z1355,Z1355⟩,(R u49 Z2509 49),Z3432⟩,⟨⟨(R u15 Z622 15),(R (R Z5531 u26 26) u90 90),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6849 u104 104),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z2688,Z3733⟩,⟨⟨(R u79 Z786 79),Z5994,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2036,(R (R (R Z7213 u24 24) u88 88) u118 118),Z2036,Z2036⟩,Z3002,(R Z4058 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4294,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z913,Z6052,Z913,Z913⟩,⟨Z2110,(R (R Z7400 u24 24) u88 88),Z2110,Z2110⟩,(R u127 Z3063 127)⟩,⟨⟨(R u1 Z207 1),Z4780,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1084,Z6318,Z1084,Z1084⟩,⟨(R u38 Z2356 38),(R (R (R Z7671 u28 28) u104 104) u118 118),(R u38 Z2356 38),(R u38 Z2356 38)⟩,(R u127 Z3251 127)⟩,⟨⟨(R u1 Z415 1),(R (R Z5231 u26 26) u90 90),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),Z6616,(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,(R u49 Z2542 49),Z3506⟩,⟨⟨Z702,(R (R (R Z5581 u26 26) u90 90) u120 120),Z702,Z702⟩,⟨Z1828,(R (R (R Z6957 u24 24) u88 88) u118 118),Z1828,Z1828⟩,(R u38 Z2769 38),Z3813⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4408 u26 26) u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z952,(R (R Z6114 u24 24) u88 88),Z952,Z952⟩,⟨Z2155,(R (R (R Z7503 u24 24) u28 28) u88 88),Z2155,Z2155⟩,(R u108 Z3111 108)⟩,⟨⟨Z275,Z4899,Z275,Z275⟩,⟨(R (R Z1128 u88 88) u118 118),(R (R Z6378 u24 24) u88 88),(R (R Z1128 u88 88) u118 118),(R (R Z1128 u88 88) u118 118)⟩,⟨Z2384,Z7729,Z2384,Z2384⟩,(R u63 Z3269 63)⟩,⟨⟨(R Z483 u26 26),(R (R Z5339 u26 26) u90 90),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1496,(R Z6696 u118 118),Z1496,Z1496⟩,(R u49 Z2596 49),Z3602⟩,⟨⟨Z721,(R Z5773 u100 100),Z721,Z721⟩,⟨(R u38 Z1927 38),(R (R Z7084 u24 24) u88 88),(R u38 Z1927 38),(R u38 Z1927 38)⟩,Z2871,Z3864⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4502 u120 120),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1005,(R (R Z6178 u24 24) u88 88),Z1005,Z1005⟩,⟨(R u108 Z2217 108),(R (R Z7536 u24 24) u88 88),(R u108 Z2217 108),(R u108 Z2217 108)⟩,(R u127 Z3165 127)⟩,⟨⟨(R u15 Z309 15),(R (R Z5074 u26 26) u90 90),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1248,Z6426,Z1248,Z1248⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z7829 u104 104),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3351⟩,⟨⟨(R u79 Z555 79),Z5436,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R (R Z1548 u90 90) u96 96),(R (R (R Z6794 u24 24) u28 28) u88 88),(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,Z2647,Z3644⟩,⟨⟨(R u79 Z755 79),Z5954,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2002,(R Z7172 u118 118),Z2002,Z2002⟩,(R u113 Z2956 113),Z3980⟩⟩,⟨⟨⟨Z160,(R Z4640 u120 120),Z160,Z160⟩,⟨Z1048,(R (R Z6238 u24 24) u88 88),Z1048,Z1048⟩,⟨Z2318,(R (R Z7563 u24 24) u88 88),Z2318,Z2318⟩,Z3213⟩,⟨⟨Z353,(R (R Z5154 u100 100) u120 120),Z353,Z353⟩,⟨(R (R Z1366 u28 28) u31 31),(R (R Z6486 u28 28) u118 118),(R (R Z1366 u28 28) u31 31),(R (R Z1366 u28 28) u31 31)⟩,(R u49 (R Z2524 u33 33) 49),Z3452⟩,⟨⟨(R u79 Z646 79),(R (R (R Z5546 u26 26) u90 90) u100 100),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1765,(R (R Z6867 u104 104) u118 118),Z1765,Z1765⟩,(R Z2697 u100 100),Z3756⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z6004 u104 104),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2040,(R Z7274 u104 104),Z2040,Z2040⟩,(R Z3013 u90 90),(R Z4092 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4344,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z922,Z6078,Z922,Z922⟩,⟨Z2130,(R (R Z7407 u24 24) u88 88),Z2130,Z2130⟩,(R (R Z3094 u28 28) u44 44)⟩,⟨⟨(R u65 Z225 65),Z4795,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1094,(R Z6342 u118 118),Z1094,Z1094⟩,⟨Z2360,(R Z7698 u104 104),Z2360,Z2360⟩,(R u127 Z3255 127)⟩,⟨⟨(R u65 Z440 65),Z5288,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1452,Z6626,Z1452,Z1452⟩,(R u49 Z2546 49),Z3538⟩,⟨⟨Z708,(R (R Z5586 u26 26) u90 90),Z708,Z708⟩,⟨Z1837,(R Z6990 u118 118),Z1837,Z1837⟩,(R u63 Z2814 63),Z3828⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),(R (R Z4416 u26 26) u90 90),(R u34 (R u1 Z45 1) 34),(R u34 (R u1 Z45 1) 34)⟩,⟨Z966,Z6138,Z966,Z966⟩,⟨(R u108 Z2166 108),(R (R (R Z7508 u24 24) u28 28) u88 88),(R u108 Z2166 108),(R u108 Z2166 108)⟩,(R u108 Z3116 108)⟩,⟨⟨Z285,(R Z4948 u76 76),Z285,Z285⟩,⟨(R (R Z1153 u24 24) u31 31),(R (R Z6390 u24 24) u88 88),(R (R Z1153 u24 24) u31 31),(R (R Z1153 u24 24) u31 31)⟩,⟨Z2393,(R Z7792 u118 118),Z2393,Z2393⟩,(R u63 (R u32 Z3273 32) 63)⟩,⟨⟨Z503,(R Z5378 u100 100),Z503,Z503⟩,⟨(R u32 Z1502 32),Z6706,(R u32 Z1502 32),(R u32 Z1502 32)⟩,(R u49 Z2609 49),Z3616⟩,⟨⟨(R u15 Z735 15),(R Z5832 u120 120),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u38 Z1932 38),(R (R Z7092 u24 24) u88 88),(R u38 Z1932 38),(R u38 Z1932 38)⟩,(R u49 Z2920 49),Z3874⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4572 u100 100),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1017 u88 88),Z6202,(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨(R u108 Z2271 108),(R (R (R Z7544 u24 24) u88 88) u118 118),(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z3182⟩,⟨⟨(R u15 Z318 15),(R (R Z5103 u26 26) u90 90),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1274,(R Z6444 u118 118),Z1274,Z1274⟩,⟨Z2454,(R Z7849 u118 118),Z2454,Z2454⟩,Z3372⟩,⟨⟨Z567,(R Z5491 u120 120),Z567,Z567⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z6802 u24 24) u88 88),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,Z2664,Z3682⟩,⟨⟨(R u32 (R u15 Z761 15) 32),Z5964,(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨(R Z2027 u104 104),(R (R Z7202 u24 24) u88 88),(R Z2027 u104 104),(R Z2027 u104 104)⟩,Z2968,Z4002⟩⟩,⟨⟨⟨Z173,(R Z4664 u120 120),Z173,Z173⟩,⟨Z1057,Z6260,Z1057,Z1057⟩,⟨Z2330,Z7584,Z2330,Z2330⟩,Z3222⟩,⟨⟨(R Z379 u24 24),Z5177,(R Z379 u24 24),(R Z379 u24 24)⟩,⟨Z1375,Z6522,Z1375,Z1375⟩,(R u113 Z2528 113),Z3460⟩,⟨⟨(R u79 Z657 79),(R (R (R Z5550 u26 26) u90 90) u100 100),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1789 u33 33),Z6893,(R Z1789 u33 33),(R Z1789 u33 33)⟩,(R u49 Z2701 49),Z3761⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z6022 u118 118),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u38 Z2044 38),(R (R Z7293 u24 24) u88 88),(R u38 Z2044 38),(R u38 Z2044 38)⟩,(R Z3017 u90 90),(R (R Z4112 u76 76) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4164,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z887,Z6034,Z887,Z887⟩,⟨Z2049,(R (R (R Z7313 u24 24) u88 88) u104 104),Z2049,Z2049⟩,(R u127 Z3045 127)⟩,⟨⟨(R (R Z191 u76 76) u100 100),(R Z4735 u76 76),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨Z1072,(R Z6288 u118 118),Z1072,Z1072⟩,⟨Z2345,(R Z7642 u28 28),Z2345,Z2345⟩,(R Z3229 u118 118)⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R Z5205 u120 120),(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨Z1389,Z6578,Z1389,Z1389⟩,(R u113 Z2533 113),Z3488⟩,⟨⟨Z677,(R (R Z5568 u26 26) u90 90),Z677,Z677⟩,⟨(R Z1815 u100 100),(R (R Z6918 u24 24) u88 88),(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R u113 Z2743 113),Z3767⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4392 u26 26) u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z939,Z6092,Z939,Z939⟩,⟨Z2136,(R (R Z7490 u24 24) u88 88),Z2136,Z2136⟩,(R u108 Z3100 108)⟩,⟨⟨(R u65 Z238 65),(R (R Z4819 u26 26) u90 90),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1108,(R (R Z6358 u24 24) u88 88),Z1108,Z1108⟩,⟨(R u38 Z2366 38),Z7711,(R u38 Z2366 38),(R u38 Z2366 38)⟩,(R u127 Z3260 127)⟩,⟨⟨(R u65 Z450 65),(R (R (R Z5330 u26 26) u90 90) u100 100),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1479,Z6658,Z1479,Z1479⟩,(R u49 (R u34 Z2551 34) 49),Z3575⟩,⟨⟨Z714,(R Z5668 u100 100),Z714,Z714⟩,⟨Z1886,(R Z7018 u104 104),Z1886,Z1886⟩,(R u127 Z2847 127),Z3847⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4444,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z974,Z6154,Z974,Z974⟩,⟨(R u108 Z2175 108),(R (R Z7514 u24 24) u88 88),(R u108 Z2175 108),(R u108 Z2175 108)⟩,(R u63 Z3140 63)⟩,⟨⟨(R Z296 u102 102),(R (R (R (R Z4976 u26 26) u76 76) u90 90) u120 120),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1174,(R (R Z6400 u24 24) u88 88),Z1174,Z1174⟩,⟨(R Z2399 u102 102),(R Z7813 u118 118),(R Z2399 u102 102),(R Z2399 u102 102)⟩,(R (R Z3316 u96 96) u120 120)⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R Z5412 u120 120),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨(R u32 Z1515 32),(R (R Z6717 u24 24) u88 88),(R u32 Z1515 32),(R u32 Z1515 32)⟩,(R u113 Z2624 113),Z3632⟩,⟨⟨(R u79 Z745 79),(R Z5870 u120 120),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u38 (R u34 Z1941 34) 38),(R Z7126 u118 118),(R u38 (R u34 Z1941 34) 38),(R u38 (R u34 Z1941 34) 38)⟩,(R u113 Z2940 113),Z3880⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4582 u100 100),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1023,Z6218,Z1023,Z1023⟩,⟨(R u108 (R Z2291 u76 76) 108),(R (R (R Z7551 u24 24) u88 88) u104 104),(R u108 (R Z2291 u76 76) 108),(R u108 (R Z2291 u76 76) 108)⟩,Z3196⟩,⟨⟨(R u79 Z335 79),(R (R (R Z5112 u26 26) u90 90) u120 120),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R Z1286 u90 90),(R Z6462 u28 28),(R Z1286 u90 90),(R Z1286 u90 90)⟩,(R Z2479 u44 44),Z3417⟩,⟨⟨Z618,(R (R Z5528 u26 26) u90 90),Z618,Z618⟩,⟨(R u32 (R (R Z1630 u24 24) u31 31) 32),(R Z6832 u104 104),(R u32 (R (R Z1630 u24 24) u31 31) 32),(R u32 (R (R Z1630 u24 24) u31 31) 32)⟩,Z2670,Z3716⟩,⟨⟨(R u32 (R u15 Z766 15) 32),(R Z5982 u28 28),(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨(R u38 Z2033 38),(R (R (R Z7208 u24 24) u88 88) u104 104),(R u38 Z2033 38),(R u38 Z2033 38)⟩,(R Z2991 u26 26),Z4036⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4258 u26 26) u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z903,(R (R Z6046 u24 24) u88 88),Z903,Z903⟩,⟨Z2096,(R (R (R Z7318 u24 24) u88 88) u118 118),Z2096,Z2096⟩,(R u127 Z3056 127)⟩,⟨⟨(R u1 Z200 1),Z4768,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1081,Z6298,Z1081,Z1081⟩,⟨Z2351,(R (R Z7665 u28 28) u118 118),Z2351,Z2351⟩,(R u127 Z3248 127)⟩,⟨⟨(R u1 Z408 1),(R (R (R Z5225 u26 26) u90 90) u100 100),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1429,(R Z6596 u118 118),Z1429,Z1429⟩,(R u113 Z2537 113),Z3496⟩,⟨⟨Z690,(R (R Z5577 u26 26) u90 90),Z690,Z690⟩,⟨(R u34 Z1822 34),(R (R (R Z6952 u24 24) u88 88) u104 104),(R u34 Z1822 34),(R u34 Z1822 34)⟩,(R u38 Z2756 38),Z3794⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4402 u26 26) u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z949,Z6100,Z949,Z949⟩,⟨Z2146,(R (R Z7498 u24 24) u88 88),Z2146,Z2146⟩,Z3108⟩,⟨⟨(R u38 Z262 38),(R (R Z4865 u100 100) u120 120),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨(R (R Z1124 u88 88) u118 118),(R (R (R Z6374 u24 24) u88 88) u104 104),(R (R Z1124 u88 88) u118 118),(R (R Z1124 u88 88) u118 118)⟩,⟨Z2378,(R Z7717 u104 104),Z2378,Z2378⟩,(R u63 Z3266 63)⟩,⟨⟨Z463,(R (R Z5336 u26 26) u90 90),Z463,Z463⟩,⟨Z1492,Z6670,Z1492,Z1492⟩,(R (R Z2593 u98 98) u118 118),Z3591⟩,⟨⟨Z718,(R Z5764 u100 100),Z718,Z718⟩,⟨(R Z1922 u102 102),(R (R Z7054 u24 24) u88 88),(R Z1922 u102 102),(R Z1922 u102 102)⟩,(R Z2855 u120 120),Z3860⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4476 u100 100),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z999,Z6166,Z999,Z999⟩,⟨Z2189,(R (R (R Z7520 u24 24) u88 88) u118 118),Z2189,Z2189⟩,(R u127 Z3154 127)⟩,⟨⟨Z300,(R Z5038 u76 76),Z300,Z300⟩,⟨(R Z1180 u88 88),Z6416,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z7820 u104 104),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3324⟩,⟨⟨(R u15 Z531 15),(R (R (R Z5421 u26 26) u90 90) u100 100),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1536,(R (R Z6765 u24 24) u88 88),Z1536,Z1536⟩,(R u113 Z2635 113),Z3639⟩,⟨⟨(R u79 Z749 79),(R Z5907 u28 28),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1977,Z7159,Z1977,Z1977⟩,(R u113 Z2952 113),Z3885⟩⟩,⟨⟨⟨Z147,Z4634,Z147,Z147⟩,⟨Z1037,Z6230,Z1037,Z1037⟩,⟨Z2295,(R (R Z7556 u24 24) u88 88),Z2295,Z2295⟩,Z3201⟩,⟨⟨(R u79 Z344 79),Z5131,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1356,(R Z6472 u28 28),Z1356,Z1356⟩,(R u49 Z2513 49),Z3434⟩,⟨⟨(R u15 Z633 15),(R (R (R Z5543 u26 26) u90 90) u100 100),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6853,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R (R Z2694 u100 100) u120 120),Z3735⟩,⟨⟨(R u79 Z788 79),Z5996,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2037,(R (R Z7214 u24 24) u88 88),Z2037,Z2037⟩,Z3003,(R (R (R Z4068 u26 26) u76 76) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4298,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z914 u90 90),(R Z6054 u28 28),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z2113,(R (R Z7402 u24 24) u88 88),Z2113,Z2113⟩,Z3071⟩,⟨⟨(R u1 Z212 1),(R Z4781 u120 120),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1085,(R Z6322 u104 104),Z1085,Z1085⟩,⟨(R u38 Z2357 38),(R (R Z7683 u28 28) u118 118),(R u38 Z2357 38),(R u38 Z2357 38)⟩,(R u127 Z3252 127)⟩,⟨⟨(R u1 Z426 1),(R (R (R Z5232 u26 26) u90 90) u120 120),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R (R Z1445 u76 76) u96 96),Z6620,(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩,(R u49 Z2543 49),Z3517⟩,⟨⟨Z705,(R (R Z5582 u26 26) u90 90),Z705,Z705⟩,⟨(R u34 Z1830 34),(R (R Z6958 u24 24) u88 88),(R u34 Z1830 34),(R u34 Z1830 34)⟩,(R u38 Z2773 38),Z3820⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),(R (R (R Z4410 u26 26) u90 90) u120 120),(R u34 (R u1 Z42 1) 34),(R u34 (R u1 Z42 1) 34)⟩,⟨Z960,Z6118,Z960,Z960⟩,⟨(R u34 Z2156 34),(R (R (R Z7504 u24 24) u28 28) u88 88),(R u34 Z2156 34),(R u34 Z2156 34)⟩,Z3112⟩,⟨⟨Z276,(R Z4921 u76 76),Z276,Z276⟩,⟨Z1129,(R (R Z6380 u24 24) u88 88),Z1129,Z1129⟩,⟨Z2386,(R Z7778 u104 104),Z2386,Z2386⟩,(R u63 Z3270 63)⟩,⟨⟨(R Z484 u26 26),Z5345,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1497,Z6698,Z1497,Z1497⟩,(R u49 Z2597 49),Z3613⟩,⟨⟨Z722,(R (R Z5783 u100 100) u120 120),Z722,Z722⟩,⟨(R u38 (R u34 Z1929 34) 38),(R (R (R Z7088 u24 24) u88 88) u104 104),(R u38 (R u34 Z1929 34) 38),(R u38 (R u34 Z1929 34) 38)⟩,(R Z2883 u24 24),Z3866⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4560 u100 100),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1010,Z6184,Z1010,Z1010⟩,⟨(R u108 Z2224 108),(R (R (R Z7537 u24 24) u88 88) u118 118),(R u108 Z2224 108),(R u108 Z2224 108)⟩,(R u127 Z3166 127)⟩,⟨⟨(R u15 Z314 15),(R Z5078 u100 100),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R Z1259 u26 26),Z6434,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z7830 u104 104) u118 118),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3352⟩,⟨⟨(R u79 Z556 79),Z5447,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R (R Z1549 u90 90) u96 96),(R (R Z6795 u24 24) u88 88),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,Z2655,Z3649⟩,⟨⟨(R u79 Z757 79),Z5956,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2019,(R (R Z7174 u24 24) u88 88),Z2019,Z2019⟩,(R u113 Z2958 113),Z3986⟩⟩,⟨⟨⟨Z161,Z4652,Z161,Z161⟩,⟨Z1051,(R (R Z6240 u24 24) u88 88),Z1051,Z1051⟩,⟨Z2319,(R (R (R Z7564 u24 24) u88 88) u118 118),Z2319,Z2319⟩,Z3215⟩,⟨⟨(R Z374 u24 24),(R Z5156 u100 100),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1369,(R Z6490 u28 28),Z1369,Z1369⟩,(R u113 Z2525 113),Z3454⟩,⟨⟨(R u79 Z647 79),(R (R (R Z5547 u26 26) u90 90) u100 100),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1770,(R Z6879 u118 118),Z1770,Z1770⟩,(R (R Z2698 u100 100) u120 120),Z3758⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z6006,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u38 Z2041 38),(R (R Z7276 u104 104) u118 118),(R u38 Z2041 38),(R u38 Z2041 38)⟩,(R Z3014 u90 90),(R Z4098 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4360 u120 120),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z925,Z6080,Z925,Z925⟩,⟨Z2131,(R (R Z7408 u24 24) u88 88),Z2131,Z2131⟩,(R (R Z3095 u28 28) u44 44)⟩,⟨⟨(R u65 Z226 65),(R Z4796 u120 120),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1095,(R Z6344 u118 118),Z1095,Z1095⟩,⟨(R u38 Z2362 38),Z7701,(R u38 Z2362 38),(R u38 Z2362 38)⟩,(R u127 Z3256 127)⟩,⟨⟨(R u65 Z441 65),(R Z5289 u120 120),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1464,(R Z6630 u104 104),Z1464,Z1464⟩,(R u49 (R u34 Z2547 34) 49),Z3553⟩,⟨⟨Z709,Z5591,Z709,Z709⟩,⟨Z1871,(R Z7009 u104 104),Z1871,Z1871⟩,(R u63 Z2815 63),Z3829⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4418 u26 26) u90 90),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z967,Z6140,Z967,Z967⟩,⟨Z2168,(R (R (R Z7509 u24 24) u28 28) u88 88),Z2168,Z2168⟩,(R u108 Z3117 108)⟩,⟨⟨Z287,(R Z4959 u76 76),Z287,Z287⟩,⟨(R (R Z1154 u24 24) u31 31),(R (R (R Z6394 u24 24) u88 88) u118 118),(R (R Z1154 u24 24) u31 31),(R (R Z1154 u24 24) u31 31)⟩,⟨(R Z2395 u102 102),(R Z7799 u104 104),(R Z2395 u102 102),(R Z2395 u102 102)⟩,(R u63 (R u32 Z3274 32) 63)⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R Z5379 u100 100) u120 120),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨(R u32 Z1503 32),(R Z6710 u118 118),(R u32 Z1503 32),(R u32 Z1503 32)⟩,(R u49 Z2610 49),Z3617⟩,⟨⟨(R (R u15 Z741 15) u31 31),(R Z5847 u120 120),(R (R u15 Z741 15) u31 31),(R (R u15 Z741 15) u31 31)⟩,⟨(R u38 Z1934 38),(R (R (R Z7093 u24 24) u88 88) u118 118),(R u38 Z1934 38),(R u38 Z1934 38)⟩,(R u49 Z2921 49),Z3875⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4574 u100 100),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1018 u88 88),(R Z6206 u104 104),(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨(R u108 Z2274 108),(R (R (R Z7546 u24 24) u88 88) u104 104),(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z3188⟩,⟨⟨(R u15 Z320 15),(R (R (R Z5105 u26 26) u90 90) u100 100),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1280,Z6446,Z1280,Z1280⟩,⟨(R Z2475 u44 44),(R Z7851 u118 118),(R Z2475 u44 44),(R Z2475 u44 44)⟩,Z3392⟩,⟨⟨Z576,(R (R Z5509 u26 26) u90 90),Z576,Z576⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z6803 u24 24) u88 88),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,Z2665,Z3684⟩,⟨⟨(R u15 Z762 15),Z5968,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z2028 u104 104),(R (R (R Z7203 u24 24) u28 28) u88 88),(R Z2028 u104 104),(R Z2028 u104 104)⟩,Z2977,(R Z4012 u100 100)⟩⟩,⟨⟨⟨Z179,Z4668,Z179,Z179⟩,⟨Z1063,Z6264,Z1063,Z1063⟩,⟨Z2339,(R Z7614 u104 104),Z2339,Z2339⟩,(R Z3224 u118 118)⟩,⟨⟨Z380,Z5183,Z380,Z380⟩,⟨Z1376,(R Z6526 u118 118),Z1376,Z1376⟩,(R u113 Z2529 113),Z3463⟩,⟨⟨(R u79 Z658 79),(R (R Z5559 u26 26) u90 90),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1809,(R Z6899 u118 118),Z1809,Z1809⟩,(R u49 Z2707 49),Z3762⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z6024 u118 118),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u38 Z2045 38),(R (R Z7307 u24 24) u88 88),(R u38 Z2045 38),(R u38 Z2045 38)⟩,Z3018,(R (R Z4134 u26 26) u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20889 ok20889)
